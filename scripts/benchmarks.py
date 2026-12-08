"""Benchmark paths and configurations for discovery and proof search."""

from pathlib import Path

AUTOROCQ_PP_ROOT = Path(__file__).parent.parent
PROOF_SEARCH_DIR = AUTOROCQ_PP_ROOT / "proof-search"
SVCOMP_ROOT = AUTOROCQ_PP_ROOT / "benchmarks" / "AutoRocq-bench" / "benchmarks" / "svcomp"
NTP4VC_ROOT = AUTOROCQ_PP_ROOT / "benchmarks" / "ntp4vc"

# Shared project config for SV-COMP VCs.
SHARED_CONFIG_FILE = PROOF_SEARCH_DIR / "configs" / "default_config.json"

# config_type: shared config for SV-COMP; each VC's local.json for NTP4VC.
# gvc_result_dir: offline discovery output and proof-search input.
BENCHMARK_CONFIGS = {
    "svcomp-ablation": {
        "root": SVCOMP_ROOT,
        "file": AUTOROCQ_PP_ROOT / "benchmarks" / "svcomp-ablation.txt",
        "gvc_result_dir": AUTOROCQ_PP_ROOT / "offline-lemma" / "svcomp",
        "source_base": None,
        "config_type": "shared",
    },
    "svcomp-remaining": {
        "root": SVCOMP_ROOT,
        "file": AUTOROCQ_PP_ROOT / "benchmarks" / "svcomp-remaining.txt",
        "gvc_result_dir": AUTOROCQ_PP_ROOT / "offline-lemma" / "svcomp",
        "source_base": None,
        "config_type": "shared",
    },
    "ntp4vc-ablation": {
        "root": NTP4VC_ROOT,
        "file": AUTOROCQ_PP_ROOT / "benchmarks" / "ntp4vc-ablation.txt",
        "gvc_result_dir": AUTOROCQ_PP_ROOT / "offline-lemma" / "ntp4vc",
        "source_base": NTP4VC_ROOT,
        "config_type": "per_file",
    },
    "ntp4vc-remaining": {
        "root": NTP4VC_ROOT,
        "file": AUTOROCQ_PP_ROOT / "benchmarks" / "ntp4vc-remaining.txt",
        "gvc_result_dir": AUTOROCQ_PP_ROOT / "offline-lemma" / "ntp4vc",
        "source_base": NTP4VC_ROOT,
        "config_type": "per_file",
    },
}
