#!/usr/bin/env python3
"""Script to run proof search on benchmark files with optional Ghost-VC preprocessing."""

import subprocess
import sys
import shutil
import argparse
import re
import json
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
sys.path.insert(0, str(Path(__file__).parent.parent / "proof-search"))
sys.path.insert(0, str(Path(__file__).parent.parent / "offline-lemma"))
from benchmarks import BENCHMARK_CONFIGS, SHARED_CONFIG_FILE
from lemma_checker import ADMITTED, LemmaChecker, check_file


# =============================================================================
# Paths and Configuration
# =============================================================================

AUTOROCQ_PP_ROOT = Path(__file__).parent.parent
PROOF_SEARCH_DIR = AUTOROCQ_PP_ROOT / "proof-search"
CONFIG_FILE = SHARED_CONFIG_FILE
WORK_DIR = AUTOROCQ_PP_ROOT / "temp"

DEFAULT_OUTPUT_DIR = AUTOROCQ_PP_ROOT / "out"

# =============================================================================
# Coq Constants
# =============================================================================

OFFLINE_LEMMAS_FILENAME = "offline_lemmas.json"
PLAN_FILENAME = "proof_plan.txt"
ADMITTED_LEMMAS_DIR = "admitted_lemmas"


# =============================================================================
# Coq Functions
# =============================================================================

def compile_coq_file(coq_file: Path, config_path: Path = None) -> tuple[bool, str]:
    """Check a Rocq file with coq-lsp and return success plus any error messages."""
    errors = check_file(coq_file, config_path)
    return not errors, "\n".join(errors)


def _print_report(step: str, report) -> None:
    print(f"    {step}: {json.dumps(report.summary())}")
    for decl in report.results:
        if not decl.accepted and decl.status != "ignored":
            print(f"      {decl.status}: {', '.join(decl.names) or decl.original[:60]} {decl.reason.strip()[:120]}")


def recheck_offline_lemmas(env: LemmaChecker, lemmas_file: Path) -> None:
    """Recheck offline declarations in generation order and retain accepted ones."""
    record = json.loads(lemmas_file.read_text())
    steps: dict = {}
    for decl in record.get("declarations", []):
        # Retry declarations marked admitted from their original proof text.
        text = (decl.get("original") or decl["text"]) if decl["status"] == ADMITTED else decl["text"]
        steps.setdefault(decl["step"], []).append(text)
    for step, texts in steps.items():
        report = env.check("\n\n".join(texts))
        _print_report(step, report)
        env.accept(report)


def _recheck(env: LemmaChecker, proved: dict, removed: set) -> None:
    """Rebuild accepted declarations with updated proofs and without removed names."""
    texts = []
    for decl in env.accepted:
        name = decl.names[0] if decl.names else None
        if name in removed:
            continue
        if decl.status == ADMITTED:
            texts.append(proved.get(name, decl.original or decl.text))
        else:
            texts.append(decl.text)
    env.reset()
    if texts:
        env.accept(env.check("\n\n".join(texts)))


def prove_admitted_lemmas(env: LemmaChecker, vc_file: Path, config_path: Path, idx: int) -> dict:
    """Use the online agent to prove admitted offline lemmas one at a time.

    Each lemma is the only unproven target in its temporary VC.
    Remove failed lemmas and declarations that depend on them.
    """
    proved: dict = {}
    removed: set = set()
    attempted: set = set()
    discovered = set(env.admitted)
    while True:
        decls = env.accepted
        pending = [i for i, u in enumerate(decls)
                   if u.status == ADMITTED and u.names[0] in discovered and u.names[0] not in attempted]
        if not pending:
            break
        k = pending[0]
        name = decls[k].names[0]
        attempted.add(name)
        prefix = env.environment + "".join(f"\n{u.text}\n" for u in decls[:k])
        lemma_file = vc_file.with_name(f"{vc_file.stem}__{re.sub(r'[^A-Za-z0-9_]', '_', name)}.v")
        lemma_file.write_text(prefix + f"\n{decls[k].text}\n")
        out_dir = WORK_DIR / ADMITTED_LEMMAS_DIR / name
        print(f"  Proving admitted lemma {name}...")
        code = run_proof_search(idx, lemma_file, None, config_path, output_dir=out_dir)
        result = out_dir / lemma_file.name
        head = decls[k].text.rsplit("\nProof.", 1)[0]
        text = result.read_text() if code == 0 and result.exists() else ""
        if text and head in text:
            proved[name] = text[text.rindex(head):].strip()
            print(f"    proved {name}")
        else:
            removed.add(name)
            print(f"    could not prove {name}; dropping it and its dependents")
        _recheck(env, proved, removed)


    while env.admitted:
        removed.update(env.admitted)
        _recheck(env, proved, removed)
    return {"proved": sorted(proved), "removed": sorted(removed)}


def merge_offline_lemmas(vc_file: Path, lemmas_file: Path, config_path: Path,
                         idx: int, online: bool) -> None:
    """Merge accetpted offline declarations before the target VC."""
    with LemmaChecker(vc_file, config_path) as env:
        recheck_offline_lemmas(env, lemmas_file)
        if online and env.admitted:
            outcome = prove_admitted_lemmas(env, vc_file, config_path, idx)
            print(f"  Admitted lemmas: {json.dumps(outcome)}")
        names = [n for u in env.accepted for n in u.names]
        print(f"  Inserted {len(env.accepted)} definitions and lemmas before {env.target_name}: {', '.join(names)}")
        vc_file.write_text(env.assemble())


# =============================================================================
# Main Functions
# =============================================================================

def run_proof_search(idx: int, vc_file: Path, plan_file: Path, config: Path,
                     compile_only: bool = False, output_dir: Path = None) -> int:
    """Run proof search on a single file. Returns exit code."""
    if compile_only:
        success, error = compile_coq_file(vc_file, config)
        if success:
            print(f"  Compilation successful!")
        else:
            print(f"  Compilation failed: {error}")
        return 0 if success else 1
    
    cmd = [sys.executable, "-m", "main", str(vc_file), "--config", str(config)]
    if plan_file and plan_file.exists():
        cmd.extend(["--plan", str(plan_file)])
    if output_dir is not None:
        cmd.extend(["--output-dir", str(output_dir)])
    
    print(f"\n[{idx}] {vc_file.name}")
    result = subprocess.run(cmd, cwd=str(PROOF_SEARCH_DIR))
    return result.returncode


def get_latest_autorocq_dir(directory: Path) -> Path:
    """Find the latest autorocq-* directory in the given directory."""
    autorocq_dirs = sorted(directory.glob("autorocq-*"))
    return autorocq_dirs[-1] if autorocq_dirs else None


def main():
    # Parse command-line arguments
    parser = argparse.ArgumentParser(
        description="Run proof search on benchmark files",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=f"""
Available benchmarks:
{chr(10).join(f"  - {name}" for name in BENCHMARK_CONFIGS.keys())}

Examples:
  python run.py --benchmark svcomp-ablation --compile-only
  python run.py --benchmark svcomp-ablation --skip-preprocessing

By default, Ghost-VC files are checked against their VC and merged before proof search.
Use --skip-preprocessing to run only the original VC file.
        """
    )
    parser.add_argument(
        "--benchmark",
        type=str,
        required=True,
        choices=list(BENCHMARK_CONFIGS.keys()),
        help="Benchmark to run (sets root directories and benchmark file)"
    )
    parser.add_argument(
        "--max-items",
        type=int,
        default=None,
        help="Maximum number of items to process from the benchmark file (default: all items)"
    )
    parser.add_argument(
        "--output-dir",
        type=str,
        default=None,
        help=f"Output directory for results (default: {DEFAULT_OUTPUT_DIR})"
    )
    parser.add_argument(
        "--skip-preprocessing",
        action="store_true",
        help="Skip all Ghost-VC processing and use only the original VC file"
    )
    parser.add_argument(
        "--compile-only",
        action="store_true",
        help="Only compile the pre-procesed file, do not run the proof search"
    )
    
    args = parser.parse_args()
    
    # Get benchmark configuration
    benchmark_config = BENCHMARK_CONFIGS[args.benchmark]
    BENCHMARK_ROOT = benchmark_config["root"]
    BENCHMARK_FILE = benchmark_config["file"]
    GVC_RESULT_DIR = benchmark_config["gvc_result_dir"]
    CONFIG_TYPE = benchmark_config.get("config_type", "shared")
    
    # Set output directory (use command line arg if provided, otherwise use default)
    OUTPUT_DIR = Path(args.output_dir) if args.output_dir else DEFAULT_OUTPUT_DIR
    
    print(f"Benchmark: {args.benchmark} ({CONFIG_TYPE} config)")
    if args.max_items:
        print(f"Max items: {args.max_items}")
    
    # Read the benchmark file
    if not BENCHMARK_FILE.exists():
        print(f"Error: Benchmark file not found: {BENCHMARK_FILE}")
        sys.exit(1)
    
    # Check if shared config file exists
    if CONFIG_TYPE == "shared" and not CONFIG_FILE.exists():
        print(f"Error: Config file not found: {CONFIG_FILE}")
        sys.exit(1)
    
    # Create output directory if it doesn't exist
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    
    # Create or clean work directory
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    
    with open(BENCHMARK_FILE, 'r') as f:
        lines = f.readlines()
    
    # Filter out empty lines
    lines = [line.strip() for line in lines if line.strip()]
    
    # Apply max_items limit if specified
    if args.max_items:
        lines = lines[:args.max_items]
    print(f"Processing {len(lines)} items\n")

    
    # Statistics
    total = 0
    success = 0
    failed = 0
    skipped = 0
    
    for line in lines:
        total += 1
        
        # Construct full path to the original .v file
        original_vc_file = BENCHMARK_ROOT / line
        
        # Check if the file exists
        if not original_vc_file.exists():
            print(f"Warning: File not found, skipping: {original_vc_file}")
            skipped += 1
            continue
        
        if CONFIG_TYPE == "per_file":
            # Per-file config is in the same directory as the .v file
            config_path = original_vc_file.parent / "local.json"
            # Check if config exists
            if not config_path.exists():
                print(f"Warning: Config not found, skipping: {config_path}")
                skipped += 1
                continue
        else:
            config_path = CONFIG_FILE
        
        # Process file with unified logic
        file_stem = original_vc_file.stem  # filename without extension
        
        # Create a unique filename in work directory by including parent directory
        # e.g., strcat/strcat_assert_10.v -> strcat_strcat_assert_10.v
        relative_path = Path(line)
        parent_dir = relative_path.parent.name if relative_path.parent.name else "root"
        parent_dir_clean = parent_dir.replace("-", "_").replace(".", "_")
        work_filename = f"{parent_dir_clean}_{original_vc_file.name}"
        work_vc_file = WORK_DIR / work_filename
        shutil.copy2(original_vc_file, work_vc_file)
        
        # Ghost-VC preprocessing
        work_plan_file = None
        
        if not args.skip_preprocessing:
            gvc_dir = GVC_RESULT_DIR / parent_dir / file_stem
            gvc_lemmas_file = gvc_dir / OFFLINE_LEMMAS_FILENAME
            gvc_plan_file = gvc_dir / PLAN_FILENAME
            
            if gvc_lemmas_file.exists():
                print(f"\nPreprocessing {file_stem}...")
                try:
                    merge_offline_lemmas(work_vc_file, gvc_lemmas_file, config_path, total,
                                         online=not args.compile_only)
                except Exception as e:
                    # The plan can refer to offline lemmas that were not merged.
                    print(f"  Merge failed, using the original VC without the proof plan: {e}")
                    shutil.copy2(original_vc_file, work_vc_file)
                else:
                    if gvc_plan_file.exists():
                        shutil.copy2(gvc_plan_file, WORK_DIR / PLAN_FILENAME)
                        work_plan_file = WORK_DIR / PLAN_FILENAME
        
        # Run proof search with the config file on the copied file
        return_code = run_proof_search(total, work_vc_file, work_plan_file, config_path, args.compile_only)
        
        if return_code == 0:
            success += 1
        else:
            failed += 1
            
        if args.compile_only:
            continue
        
        # Determine the output directory for this file
        # e.g., hex2bin/hex2bin_assert.v -> out/hex2bin/hex2bin_assert/
        result_dir = OUTPUT_DIR / parent_dir / file_stem
        result_dir.mkdir(parents=True, exist_ok=True)
        
        # Move all files that start with the work filename prefix
        # e.g., strcat_strcat_assert_10.v, strcat_strcat_assert_10.json, etc.
        file_extensions = ['.v', '.json', '.png']
        for ext in file_extensions:
            pattern = f"*{ext}"
            for file in WORK_DIR.glob(pattern):
                # Restore original filename
                # e.g., strcat_strcat_assert_10.v -> strcat_assert_10.v
                original_name = file.name.replace(f"{parent_dir_clean}_", "", 1)
                dest_file = result_dir / original_name
                shutil.move(file, dest_file)
        

        admitted_lemmas_dir = WORK_DIR / ADMITTED_LEMMAS_DIR
        if admitted_lemmas_dir.exists():
            shutil.rmtree(result_dir / ADMITTED_LEMMAS_DIR, ignore_errors=True)
            shutil.move(str(admitted_lemmas_dir), str(result_dir / ADMITTED_LEMMAS_DIR))

        # Move the latest autorocq-* directory to the result directory
        latest_autorocq = get_latest_autorocq_dir(WORK_DIR)
        if latest_autorocq:
            result_autorocq = result_dir / latest_autorocq.name
            shutil.move(str(latest_autorocq), str(result_autorocq))
            proved = result_autorocq / work_vc_file.name
            if proved.exists():
                shutil.copy2(proved, result_dir / work_vc_file.name.replace(f"{parent_dir_clean}_", "", 1))
        else:
            print(f"Warning: No autorocq directory found in {WORK_DIR}")
        
        for backup_file in WORK_DIR.glob(f"*.backup"):
            backup_file.unlink()
        for temp_file in WORK_DIR.glob(f"temp_*"):
            temp_file.unlink()
        for text_file in WORK_DIR.glob(f"*.txt"):
            text_file.unlink()
    
    # Print summary
    print(f"\n{'='*60}")
    print("SUMMARY")
    print('='*60)
    print(f"Total files: {total}")
    print(f"Successful:  {success}")
    print(f"Failed:      {failed}")
    print(f"Skipped:     {skipped}")


if __name__ == "__main__":
    main()
