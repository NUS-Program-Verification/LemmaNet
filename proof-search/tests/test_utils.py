import re
import shutil
from pathlib import Path

# Project root for tests
PROJECT_ROOT = Path(__file__).parent.parent
_PROOF_START = re.compile(r"(?<![\w'])Proof\.")
_PROOF_END = re.compile(r"(?<![\w'])(?:Qed|Admitted|Defined)\.")


def reset_coq_file_to_admitted(file_path: Path, backup: bool = True) -> bool:
    """
    Reset a Coq file so its first proof ends with Admitted. instead of Qed.
    This makes it an "unproven" proof that the Rocq backend can work with.
    
    Args:
        file_path: Path to the .v file
        backup: If True, create a .backup file before modifying
        
    Returns:
        True if successful, False otherwise.
    """
    file_path = Path(file_path)
    
    if not file_path.exists():
        return False

    content = file_path.read_text(encoding="utf-8")
    proof_start = _PROOF_START.search(content)
    if proof_start is None:
        return False

    proof_end = _PROOF_END.search(content, proof_start.end())
    if proof_end is None:
        return False

    if backup:
        backup_path = file_path.with_suffix(".v.backup")
        shutil.copy2(file_path, backup_path)

    clean_content = (
        content[:proof_start.start()]
        + "Proof.\nAdmitted."
        + content[proof_end.end():]
    )
    file_path.write_text(clean_content, encoding="utf-8")
    return True


def restore_coq_file_from_backup(file_path: Path) -> bool:
    """
    Restore a Coq file from its .backup file.
    
    Args:
        file_path: Path to the .v file
        
    Returns:
        True if restored, False if no backup exists.
    """
    file_path = Path(file_path)
    backup_path = file_path.with_suffix('.v.backup')
    
    if backup_path.exists():
        shutil.copy2(backup_path, file_path)
        backup_path.unlink()
        return True
    return False


def get_example_file() -> Path:
    """Get path to the standard example.v test file."""
    return PROJECT_ROOT / "examples" / "example.v"
