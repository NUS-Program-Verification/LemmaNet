"""Check Rocq declarations in the environment of a VC file."""

from __future__ import annotations

import re
import shutil
import tempfile
from dataclasses import dataclass, field
from types import SimpleNamespace
from pathlib import Path
from typing import Iterable, List, Optional, Sequence, Tuple

from coqpyt.coq.base_file import CoqFile
from coqpyt.coq.context import FileContext
from coqpyt.coq.structs import Step
from coqpyt.lsp.structs import DiagnosticSeverity, RangedSpan

from backend.coq_interface import coqproject_lines
from utils.config import CoqConfig, ProofAgentConfig
from utils.coq_utils import _referenced_terms, _source_sentence, _structured_dependencies, _utf16_column, extract_theorem_name

# Exclude these prefixes from dependency lookup and LLM context.
# stdpp's Decision and RelDecision classes produce large Search result sets.
EXCLUDED_PREFIXES = ("Stdlib.", "Corelib.", "Coq.", "Ltac2.", "stdpp.")

AUTO_TACTICS = (
    "intros; first [ solve [timeout 5 lia] | solve [timeout 5 nia] | solve [auto]"
    " | solve [eauto] | solve [timeout 5 (intuition lia)] | solve [tauto] ]"
)

TARGET_BEFORE = "__lemmanet_target_before"
TARGET_AFTER = "__lemmanet_target_after"

# These labels are sentence kinds in coq-lsp's Vernac AST.
_DECLARATIONS = {"VernacDefinition", "VernacFixpoint", "VernacCoFixpoint", "VernacInductive"}
_PROOF_END = {"VernacEndProof", "VernacAbort", "VernacAbortAll"}
_QUERIES = {
    "VernacPrint", "VernacSearch", "VernacCheckMayEval", "VernacLocate",
    "VernacGlobalCheck", "VernacPrintOption", "VernacShow",
}
_RULES = {
    "VernacAssumption": "assumptions (Parameter, Axiom, Hypothesis, Variable, Conjecture) are not allowed",
    "VernacContext": "assumptions (Context) are not allowed",
    "VernacRequire": "new imports are not allowed; use only what the VC already imports",
    "VernacImport": "new imports are not allowed; use only what the VC already imports",
    "VernacBeginSection": "Section is not allowed",
    "VernacDefineModule": "Module is not allowed",
    "VernacDeclareModule": "Module is not allowed",
    "VernacDeclareModuleType": "Module Type is not allowed",
    "VernacEndSegment": "Section and Module are not allowed",
    "VernacInclude": "Include is not allowed",
    "VernacSetOption": "Set/Unset of options is not allowed",
    "VernacAddOption": "changing options is not allowed",
    "VernacRemoveOption": "changing options is not allowed",
    "VernacOpenCloseScope": "Open/Close Scope is not allowed",
    "VernacDelimiters": "scope declarations are not allowed",
    "VernacBindScope": "scope declarations are not allowed",
    "VernacDeclareScope": "scope declarations are not allowed",
    "VernacNotation": "Notation/Infix is not allowed",
    "VernacSyntacticDefinition": "Notation is not allowed",
    "VernacReservedNotation": "Notation is not allowed",
    "VernacArguments": "Arguments is not allowed",
    "VernacSetOpacity": "Opaque/Transparent is not allowed",
    "VernacSetStrategy": "Strategy is not allowed",
    "VernacInstance": "typeclass instances are not allowed",
    "VernacDeclareInstance": "typeclass instances are not allowed",
    "VernacExistingInstance": "typeclass instances are not allowed",
    "VernacExistingClass": "typeclasses are not allowed",
    "VernacCoercion": "coercions are not allowed",
    "VernacIdentityCoercion": "coercions are not allowed",
    "VernacCanonical": "canonical structures are not allowed",
}


# Frama-C/WP library that the SV-COMP VCs and examples import, used when no config is given.
DEFAULT_LIBRARY_PATHS = [{
    "path": str(Path(__file__).resolve().parent.parent / "benchmarks" / "AutoRocq-bench" / "libautorocq"),
    "name": "libframac",
}]


def coqproject_for(vc_path, config_path, library_paths=None, extra_options=None) -> List[str]:
    """Build _CoqProject lines for a VC."""
    coq = ProofAgentConfig.from_file(str(config_path)).coq if config_path and Path(config_path).exists() else CoqConfig()
    workspace = coq.workspace or str(Path(vc_path).resolve().parent)
    if library_paths is None and not config_path:
        library_paths = DEFAULT_LIBRARY_PATHS
    return coqproject_lines(
        coq.library_paths if library_paths is None else library_paths,
        coq.coqproject_extra_options if extra_options is None else extra_options,
        workspace,
    )


# --------------------------------------------------------------------------
# Sentences and diagnostics from coq-lsp
# --------------------------------------------------------------------------

@dataclass
class Sentence:
    start: int  # offsets into the checked text
    end: int
    text: str
    expr: Optional[list]  # coq-lsp Vernac AST, None for unparsable text
    attrs: List[str] = field(default_factory=list)
    ast: Optional[RangedSpan] = None  # the coq-lsp span, as CoqPyt reads it

    @property
    def kind(self) -> Optional[str]:
        if not self.expr:
            return None
        try:
            return self.expr[1][0]
        except (TypeError, IndexError, KeyError):
            return None

    @property
    def ext_entry(self) -> Optional[str]:
        if not self.expr or self.kind != "VernacExtend":
            return None
        try:
            return self.expr[1][1]["ext_entry"]
        except (TypeError, IndexError, KeyError):
            return None


@dataclass
class Message:
    start: int
    end: int
    severity: int
    text: str


class _Positions:
    """Convert LSP (line, UTF-16 column) positions to string offsets."""

    def __init__(self, text: str):
        self.text = text
        self.lines = text.split("\n")
        self.starts = [0]
        for line in self.lines[:-1]:
            self.starts.append(self.starts[-1] + len(line) + 1)

    def offset(self, line: int, character: int) -> int:
        if line >= len(self.lines):
            return len(self.text)
        return self.starts[line] + _utf16_column(self.lines[line], character)


class RocqDocument(CoqFile):
    """A reusable coq-lsp document for successive VC checks."""

    def __init__(self, workdir: Path, project: Sequence[str], text: str = "", timeout: int = 600):
        workdir = Path(workdir).resolve()
        (workdir / "_CoqProject").write_text("\n".join(project) + "\n", encoding="utf-8")
        (workdir / "LemmaNetEnv.v").write_text(text, encoding="utf-8")
        super().__init__(str(workdir / "LemmaNetEnv.v"), timeout=timeout, workspace=str(workdir))
        self.workdir = workdir

    def check(self, text: str) -> Tuple[List[Sentence], List[Message]]:
        Path(self.path).write_text(text, encoding="utf-8")
        self._CoqFile__update_steps()  # CoqFile re-reads the whole file; its public edits go step by step
        positions = _Positions(text)
        sentences = []
        for step in self.steps:
            span = step.ast
            start = positions.offset(span.range.start.line, span.range.start.character)
            end = positions.offset(span.range.end.line, span.range.end.character)
            if start >= end:
                continue
            ast = span.span
            expr = attrs = None
            if isinstance(ast, dict) and isinstance(ast.get("v"), dict):
                expr = ast["v"].get("expr")
                attrs = [a["v"][0] for a in ast["v"].get("attrs") or [] if isinstance(a, dict) and "v" in a]
            sentences.append(Sentence(start, end, text[start:end], expr, attrs or [], span))
        messages = []
        for diagnostic in self.diagnostics:
            start = positions.offset(diagnostic.range.start.line, diagnostic.range.start.character)
            end = positions.offset(diagnostic.range.end.line, diagnostic.range.end.character)
            messages.append(Message(start, end, diagnostic.severity or DiagnosticSeverity.Error, diagnostic.message))
        return sentences, messages

    def close(self):
        try:
            super().close()
        except Exception:
            pass


def _sentence_at(sentences: Sequence[Sentence], offset: int) -> Optional[int]:
    for i, s in enumerate(sentences):
        if s.start <= offset < s.end or (offset == s.start == s.end):
            return i
    return None


# --------------------------------------------------------------------------
# Splitting code into declarations and lemmas
# --------------------------------------------------------------------------

def declared_names(sentence: Sentence) -> List[str]:
    """Return global names declared by this sentence in CoqPyt's parsed AST."""
    if not sentence.expr:
        return []
    try:
        return FileContext._FileContext__get_names(sentence.expr[1])  # private in CoqPyt
    except (TypeError, IndexError, KeyError):
        return []


def _ltac_definitions(sentence: Sentence) -> List[Tuple[str, Optional[str]]]:
    """Return each Ltac body's kind and declared name."""
    found: List[Tuple[str, Optional[str]]] = []
    try:
        for arg in (sentence.expr or [None, [None, None, []]])[1][2]:
            # Each argument contains a type and one or more tactic bodies.
            for body in arg[2]:
                # Each body contains its definition kind, name node, and tactic expression.
                kind, value = body[0], dict(body[1])["v"]
                if value[0] == "Ser_Qualid":  # ::= takes a qualified name
                    value = value[-1]
                found.append((kind, value[1] if value[0] == "Id" else None))
    except (TypeError, IndexError, KeyError, ValueError):
        pass
    return found


def _mutual(sentence: Sentence) -> bool:
    """Return whether a sentence contains a mutual definition, theorem, or tactic."""
    try:
        body = sentence.expr[1]
        if sentence.kind in ("VernacStartTheoremProof", "VernacInductive"):
            return len(body[2]) > 1
        if sentence.kind in ("VernacFixpoint", "VernacCoFixpoint"):
            return sum(1 for group in body[2:] if isinstance(group, list)
                       for item in group if isinstance(item, list)
                       for d in item if isinstance(d, dict) and "fname" in d) > 1
        if sentence.ext_entry == "VernacDeclareTacticDefinition":
            return len(_ltac_definitions(sentence)) > 1
    except (TypeError, IndexError, KeyError):
        pass
    return False


def _proved(end: Sentence) -> bool:
    """Return whether the proof ends with Qed. or Defined."""
    try:
        return end.kind == "VernacEndProof" and end.expr[1][1][0] == "Proved"
    except (TypeError, IndexError, KeyError):
        return False


def first_unproven(sentences: Sequence[Sentence]) -> Optional[Sentence]:
    """Return the head sentence of the first open or admitted proof.

    Skip proofs closed with Abort.
    """
    opened = None
    for s in sentences:
        if s.kind == "VernacStartTheoremProof" or _proves_body(s):
            opened = s
        elif opened is not None and s.kind in _PROOF_END:
            if s.kind == "VernacEndProof" and not _proved(s):
                return opened
            opened = None
    return opened


def _proves_body(sentence: Sentence) -> bool:
    """Return whether a Definition uses a separate proof script."""
    try:
        if sentence.expr and sentence.kind == "VernacDefinition":
            return sentence.expr[1][3][0] == "ProveBody"
    except (TypeError, IndexError, KeyError):
        pass
    return False


@dataclass
class Declaration:
    sentences: List[Sentence]
    text: str
    kind: str
    names: List[str]
    rule: Optional[str] = None

    @property
    def head(self) -> Sentence:
        return self.sentences[0]


def _classify(head: Sentence) -> Tuple[str, Optional[str]]:
    kind = head.kind
    if kind is None:
        return "rejected", "syntax error"
    if "program" in head.attrs:
        return "rejected", "Program is not allowed"
    if {"canonical", "coercion", "instance"} & set(head.attrs):
        return "rejected", "canonical structures, coercions and instances are not allowed"
    if _mutual(head):
        return "rejected", "mutual definitions, theorems and tactics (... with ...) are not allowed"
    if kind == "VernacStartTheoremProof":
        return "lemma", None
    if kind == "VernacDefinition":
        try:
            flavour = head.expr[1][1][1][0] if head.expr else None  # Definition, Example, Coercion, ...
        except (TypeError, IndexError):
            flavour = None
        if flavour not in ("Definition", "Example"):
            return "rejected", f"{flavour or 'this kind of definition'} is not allowed; use Definition"
        return ("proof-definition" if _proves_body(head) else "definition"), None
    if kind in ("VernacFixpoint", "VernacCoFixpoint"):
        return "definition", None
    if kind == "VernacInductive":
        try:
            flavour = head.expr[1][1][0] if head.expr else None
        except (TypeError, IndexError):
            flavour = None
        if flavour == "Class":
            return "rejected", "typeclasses are not allowed"
        return "definition", None
    if kind == "VernacHints":
        try:
            hint = head.expr[1][2][0] if head.expr else None
        except (TypeError, IndexError):
            hint = None
        if hint == "HintsResolve" and "export" in head.attrs:
            return "hint", None
        return "rejected", "only #[export] Hint Resolve and #[export] Hint Rewrite are allowed"
    if kind == "VernacExtend":
        if head.ext_entry == "HintRewrite":
            if "export" in head.attrs:
                return "hint", None
            return "rejected", "only #[export] Hint Resolve and #[export] Hint Rewrite are allowed"
        if head.ext_entry == "VernacDeclareTacticDefinition":
            definitions = _ltac_definitions(head)
            if not definitions or any(kind != "TacticDefinition" for kind, _ in definitions):
                return "rejected", "only new tactics (Ltac name := ...) are allowed; no ::= redefinitions"
            return "ltac", None
        return "rejected", "tactics outside a proof are not allowed"
    if kind in _QUERIES:
        return "query", "query commands are ignored"
    if kind in _PROOF_END or kind == "VernacProof":
        return "rejected", "proof command outside a lemma"
    return "rejected", _RULES.get(kind, f"{kind} is not allowed")


def split_declarations(sentences: Sequence[Sentence], text: str) -> List[Declaration]:
    """Group top-level sentences into declarations, keeping each proof with its declaration."""
    decls: List[Declaration] = []
    i = 0
    while i < len(sentences):
        head = sentences[i]
        kind, rule = _classify(head)
        group = [head]
        i += 1
        if kind in ("lemma", "proof-definition"):
            closed = False
            while i < len(sentences):
                s = sentences[i]
                if s.kind in _DECLARATIONS or s.kind in ("VernacStartTheoremProof", "VernacAssumption",
                                                         "VernacRequire", "VernacImport", "VernacHints"):
                    break
                group.append(s)
                i += 1
                if s.kind in _PROOF_END:
                    closed = True
                    break
            end = group[-1]
            if not closed:
                kind, rule = "rejected", "proof is not closed with Qed."
            elif not _proved(end):
                kind, rule = "rejected", "proofs must end with Qed. or Defined. (no Admitted/Abort)"
        decl_text = text[group[0].start:group[-1].end]
        names = declared_names(head) if kind in ("lemma", "definition", "proof-definition", "ltac") else []
        decls.append(Declaration(group, decl_text, kind, names, rule))
    return decls


# --------------------------------------------------------------------------
# Reports
# --------------------------------------------------------------------------

PROVED, PROVED_BY_AUTO, ADMITTED, ACCEPTED = "proved", "proved-by-auto", "admitted", "accepted"
ACCEPTED_STATUSES = (PROVED, PROVED_BY_AUTO, ADMITTED, ACCEPTED)


@dataclass
class CheckResult:
    names: List[str]
    kind: str
    status: str
    text: str  # Declaration text with its final proof or fallback
    reason: str = ""
    sentence: str = ""
    original: str = ""

    @property
    def accepted(self) -> bool:
        return self.status in ACCEPTED_STATUSES


@dataclass
class Report:
    results: List[CheckResult]
    theorem_unchanged: bool = True

    @property
    def accepted(self) -> List[CheckResult]:
        return [d for d in self.results if d.accepted] if self.theorem_unchanged else []

    @property
    def admitted(self) -> List[CheckResult]:
        return [d for d in self.accepted if d.status == ADMITTED]

    def feedback(self) -> str:
        """Build feedback for rejected declarations, failed proofs, or a changed target statement."""
        lines = []
        if not self.theorem_unchanged:
            lines.append("This code changes the statement of the theorem to prove and was rejected as a whole.")
        for u in self.results:
            label = ", ".join(u.names) or u.original.split("\n", 1)[0][:80]
            if u.status in (PROVED, PROVED_BY_AUTO, ACCEPTED):
                continue
            if u.status == ADMITTED:
                lines.append(f"- {label}: statement accepted, but the proof failed"
                             f" ({u.reason.strip()}) at `{u.sentence.strip()}`; the lemma is kept with its proof Admitted.")
            elif u.status == "ignored":
                continue
            else:
                where = f" at `{u.sentence.strip()}`" if u.sentence else ""
                lines.append(f"- {label}: {u.status}: {u.reason.strip()}{where}")
        return "\n".join(lines)

    def summary(self) -> dict:
        counts = {}
        for u in self.results:
            counts[u.status] = counts.get(u.status, 0) + 1
        return {"theorem_unchanged": self.theorem_unchanged, **counts}


# --------------------------------------------------------------------------
# Context shown to the LLM
# --------------------------------------------------------------------------

# Rocq keywords and commands that are not identifiers in Print output
_KEYWORDS = {
    'forall', 'fun', 'let', 'in', 'match', 'with', 'end', 'return', 'as', 'Prop', 'Set', 'SProp',
    'Type', 'if', 'then', 'else', 'fix', 'cofix', 'exists', 'exists2', 'for', 'is', 'at', 'by',
    'using', 'where', 'struct', 'mod', 'IF', 'Inductive', 'Record', 'Definition', 'Arguments',
    'Fixpoint', 'Axiom', 'Parameter', 'Variant', 'Notation', 'Constructors', 'Structure', 'Class',
    'Instance', 'Theorem', 'Lemma', 'Proof', 'Qed', 'Admitted', 'Defined', 'Print', 'Locate',
    'Search', 'Check', 'Fail', 'Local', 'Global', 'Module', 'End', 'Section', 'Variable',
    'Hypothesis', 'Context', 'Require', 'Import', 'Export', 'From', 'Open', 'Scope', 'Close',
    'Coercion', 'Canonical', 'Existing', 'Implicit', 'Unset', 'Printing', 'All',
}
_IDENT = re.compile(r"(?<![\w'.])[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")
_BINDERS = [
    re.compile(r"\(([A-Za-z_][\w' ]*?)\s*:(?!=)"),
    re.compile(r"\blet\s+([A-Za-z_][\w']*)"),
    re.compile(r"\|\s*@?[\w'.]+((?:\s+[A-Za-z_][\w']*)*)\s*=>"),
    re.compile(r"\b(?:forall|fun)\s+([A-Za-z_][\w' ]*?)\s*[:,]"),
]


def _referenced_identifiers(printed: str) -> set:
    """Return identifiers in Print output, excluding keywords and unqualified bound variables."""
    bound = set()
    for rx in _BINDERS:
        for m in rx.finditer(printed):
            bound.update(m.group(1).split())
    return {t for t in _IDENT.findall(printed)
            if t not in _KEYWORDS and not (t in bound and "." not in t)}


@dataclass
class LlmContext:
    definitions: List[Tuple[str, str]]   # (qualified name, Print output), library definitions, dependencies first
    declarations: List[Tuple[str, str]]  # (name, text), declarations of the VC file, in file order
    lemmas: List[Tuple[str, List[str]]]  # (name, selected Search entries)

    def text(self) -> str:
        parts = []
        if self.definitions:
            parts.append("(* Library definitions the target depends on, as printed in the VC environment *)")
            parts.extend(printed for _, printed in self.definitions)
        if self.declarations:
            parts.append("(* Declarations in the VC file that the target depends on *)")
            parts.extend(text for _, text in self.declarations)
        if any(entries for _, entries in self.lemmas):
            parts.append("(* Lemmas available in the VC environment about these definitions *)")
            for name, entries in self.lemmas:
                if entries:
                    parts.append(f"(* about {name} *)\n" + "\n".join(entries))
        return "\n\n".join(parts)


# --------------------------------------------------------------------------
# Checking against the VC
# --------------------------------------------------------------------------

@dataclass
class _Candidate:
    decl: Declaration
    mode: str = "original"  # original | auto | admitted
    status: Optional[str] = None
    reason: str = ""
    sentence: str = ""

    def text(self) -> str:
        if self.mode == "original":
            return self.decl.text
        head = self.decl.head.text
        if self.mode == "auto":
            return f"{head}\nProof. {AUTO_TACTICS}. Qed."
        return f"{head}\nProof. Admitted."


@dataclass
class _Accepted:
    names: List[str]
    text: str
    status: str
    original: str = ""


def check_file(path, config_path=None, library_paths=None) -> List[str]:
    """Check a Rocq file with its configured project and return error messages."""
    workdir = Path(tempfile.mkdtemp(prefix="lemmanet_check_"))
    try:
        text = Path(path).read_text(encoding="utf-8")
        doc = RocqDocument(workdir, coqproject_for(path, config_path, library_paths), text)
        try:
            _, messages = doc.check(text)
        finally:
            doc.close()
    finally:
        shutil.rmtree(workdir, ignore_errors=True)
    return [m.text for m in messages if m.severity == DiagnosticSeverity.Error]


class LemmaChecker:
    """Check candidate declarations against one VC and its target theorem."""

    def __init__(self, vc_path, config_path=None, library_paths=None, extra_options=None, timeout: int = 600):
        self.vc_path = Path(vc_path).resolve()
        self.text = self.vc_path.read_text(encoding="utf-8")
        project = coqproject_for(self.vc_path, config_path, library_paths, extra_options)
        self.workdir = Path(tempfile.mkdtemp(prefix="lemmanet_env_"))
        self._closed = False
        try:
            self.doc = RocqDocument(self.workdir, project, self.text, timeout)
        except Exception:
            shutil.rmtree(self.workdir, ignore_errors=True)
            raise
        self._accepted: List[_Accepted] = []
        try:
            self._split_target()
        except Exception:
            self.close()
            raise

    # -- setup ------------------------------------------------------------

    def _split_target(self):
        sentences, messages = self.doc.check(self.text)
        target = first_unproven(sentences)
        if target is None:
            raise ValueError(f"No unproven theorem found in {self.vc_path}")
        name = extract_theorem_name(target.text)
        if not name:
            raise ValueError(f"Cannot read the target theorem's name in {self.vc_path}")
        env_errors = [m for m in messages if m.severity == DiagnosticSeverity.Error and m.start < target.start]
        if env_errors:
            raise ValueError(f"The VC environment does not check: {env_errors[0].text}")
        self._sentences = sentences
        self._target = target
        self.environment = self.text[:target.start].rstrip() + "\n"
        self.target_name = name
        self.target_statement = target.text
        self.target_rest = self.text[target.start:]

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def close(self):
        if not self._closed:
            self._closed = True
            self.doc.close()
            shutil.rmtree(self.workdir, ignore_errors=True)

    # -- text building ----------------------------------------------------

    def _base(self) -> str:
        return self.environment + "".join(f"\n{k.text}\n" for k in self._accepted)

    def _renamed_target(self, name: str) -> str:
        pattern = re.compile(r"(?<![\w'.])" + re.escape(self.target_name) + r"(?![\w'])")
        return pattern.sub(name, self.target_statement, count=1)

    def assemble(self) -> str:
        """Return the VC with accepted declarations inserted before the target.

        Accepted lemmas with failed proofs remain marked Admitted.
        """
        parts = [self.environment]
        for k in self._accepted:
            parts.append(f"\n{k.text}\n")
        parts.append("\n" + self.target_rest)
        return "".join(parts)

    @property
    def admitted(self) -> List[str]:
        return [n for k in self._accepted if k.status == ADMITTED for n in k.names]

    @property
    def accepted(self) -> List[_Accepted]:
        """Return accepted declarations in order, with names, final text, and status."""
        return list(self._accepted)

    def reset(self):
        self._accepted = []

    # -- checking ---------------------------------------------------------

    def check(self, code: str) -> Report:
        """Check candidates after the accepted declarations and report each status."""
        base = self._base()
        parse_text = base + "\n" + code + "\n"
        sentences, _ = self.doc.check(parse_text)
        code_start = len(base) + 1
        decls = split_declarations([s for s in sentences if s.start >= code_start], parse_text)

        results: dict = {}
        candidates: List[_Candidate] = []
        for idx, decl in enumerate(decls):
            if decl.kind == "query":
                results[idx] = CheckResult(decl.names, decl.kind, "ignored", "", decl.rule or "", "", decl.text)
            elif decl.kind == "rejected":
                results[idx] = CheckResult(decl.names, decl.kind, "rejected", "", decl.rule or "",
                                          decl.head.text, decl.text)
            else:
                candidates.append(_Candidate(decl))
        index_of = {id(c): decls.index(c.decl) for c in candidates}

        # The target theorem is omitted from the check text, so reserve its name explicitly.
        removed: set = set()
        for c in candidates:
            if self.target_name in c.decl.names:
                c.status, c.reason = "name-exists", f"name already defined: {self.target_name} (the theorem to prove)"
                c.sentence = c.decl.head.text
                removed.update(c.decl.names)
        for _ in range(3 * len(candidates) + 2):
            active = [c for c in candidates if c.status is None]
            if not active:
                break
            text, layout = self._compose(base, active)
            sentences, messages = self.doc.check(text)
            errors = sorted((m for m in messages if m.severity == DiagnosticSeverity.Error and m.start >= len(base)),
                            key=lambda m: m.start)
            changed = False
            for c in active:
                probe_span, head_span, body_span = layout[id(c)]
                name_errors = [m for m in errors if probe_span[0] <= m.start < probe_span[1]]
                head = [m for m in errors if head_span[0] <= m.start < head_span[1]]
                body = [m for m in errors if body_span[0] <= m.start < body_span[1]]
                if name_errors:
                    names = self._existing_names(sentences, name_errors, c.decl.names)
                    c.status, c.reason = "name-exists", f"name already defined: {', '.join(names)}"
                    c.sentence = c.decl.head.text
                elif head:
                    missing = re.findall(r"reference (\S+) was not found", head[0].text)
                    c.status = "uses-removed" if any(n.split(".")[-1] in removed for n in missing) else "ill-typed"
                    c.reason, c.sentence = head[0].text, self._sentence_text(sentences, head[0])
                elif body and c.decl.kind == "lemma" and c.mode != "admitted":
                    # Retry one-name lemmas with AUTO_TACTICS.
                    # Keep the statement with Admitted if the proof still fails.
                    if c.mode == "original":
                        c.reason, c.sentence = body[0].text, self._sentence_text(sentences, body[0])
                    single = len(c.decl.names) == 1
                    c.mode = "auto" if c.mode == "original" and single else "admitted"
                    changed = True
                    continue
                elif body:
                    c.status = "ill-typed"
                    c.reason, c.sentence = body[0].text, self._sentence_text(sentences, body[0])
                else:
                    continue
                removed.update(c.decl.names)
                changed = True
            if not changed:
                break

        for c in candidates:
            idx = index_of[id(c)]
            if c.status is None:
                c.status = {"original": PROVED, "auto": PROVED_BY_AUTO, "admitted": ADMITTED}[c.mode]
                if c.decl.kind in ("definition", "hint", "ltac"):
                    c.status = ACCEPTED
            results[idx] = CheckResult(c.decl.names, c.decl.kind, c.status, c.text(), c.reason, c.sentence,
                                      c.decl.text)

        report = Report([results[i] for i in sorted(results)])
        if report.accepted:
            report.theorem_unchanged = self._theorem_unchanged([d.text for d in report.accepted])
        return report

    def _compose(self, base: str, active: Sequence[_Candidate]):
        """Build check text and return spans for name probes, declarations, and proofs."""
        parts = [base]
        offset = len(base)
        layout = {}

        def add(chunk: str):
            nonlocal offset
            parts.append(chunk)
            offset += len(chunk)

        for c in active:
            probe_start = offset
            for name in c.decl.names:
                # Check tactic names with Print Ltac; they use a separate namespace.
                add(f"\nFail Print Ltac {name}." if c.decl.kind == "ltac" else f"\nFail Check @{name}.")
            add("\n")
            head_start = offset
            text = c.text()
            head_len = len(c.decl.head.text)
            add(text)
            layout[id(c)] = ((probe_start, head_start), (head_start, head_start + head_len),
                             (head_start + head_len, offset))
            add("\n")
        return "".join(parts), layout

    def _sentence_text(self, sentences: Sequence[Sentence], message: Message) -> str:
        i = _sentence_at(sentences, message.start)
        return sentences[i].text if i is not None else ""

    def _existing_names(self, sentences, messages, names) -> List[str]:
        existing = []
        for m in messages:
            i = _sentence_at(sentences, m.start)
            if i is None:
                continue
            match = re.match(r"Fail (?:Check @|Print Ltac )([\w'.]+)\.", sentences[i].text)
            if match:
                existing.append(match.group(1))
        return existing or list(names)

    def _theorem_unchanged(self, decl_texts: Iterable[str]) -> bool:
        text = (
            self.environment
            + f"\n{self._renamed_target(TARGET_BEFORE)}\nAdmitted.\n"
            + "".join(f"\n{k.text}\n" for k in self._accepted)
            + "".join(f"\n{t}\n" for t in decl_texts)
            + f"\n{self._renamed_target(TARGET_AFTER)}\nAdmitted.\n"
            + "\nGoal True.\n"
            + f"  let a := type of @{TARGET_BEFORE} in let b := type of @{TARGET_AFTER} in constr_eq a b; exact I.\n"
            + "Qed.\n"
        )
        _, messages = self.doc.check(text)
        tail = text.rindex("\nGoal True.")
        return not any(m.severity == DiagnosticSeverity.Error and m.start >= tail for m in messages)

    def accept(self, report: Report) -> List[CheckResult]:
        """Add accepted declarations to this session in report order."""
        accepted = report.accepted
        for d in accepted:
            self._accepted.append(_Accepted(d.names, d.text, d.status, d.original))
        return accepted

    # -- context shown to the LLM ----------------------------------------

    def local_dependencies(self) -> List[Tuple[str, str]]:
        """Return local declarations used by the target with their source text.

        Follow dependencies through the VC's declarations.
        Return results in source order.
        """
        context = FileContext(str(self.vc_path))
        steps = {}
        for s in self._sentences:
            if s.start > self._target.start:
                break
            steps[s.start] = (Step(s.text, " ".join(s.text.split()), s.ast), s)
            context.process_step(steps[s.start][0])
        target = steps[self._target.start][0]
        proof = SimpleNamespace(context=_referenced_terms(context, target), step=target)
        sentence_of = {id(step): sentence for step, sentence in steps.values()}
        lines = self.text.split("\n")
        found = []
        for term in _structured_dependencies(proof, context, str(self.vc_path)):
            names = declared_names(sentence_of[id(term.step)])
            found.append((names[0] if names else "", _source_sentence(lines, term.step)))
        return found

    def library_dependencies(self, excluded: Sequence[str] = EXCLUDED_PREFIXES,
                             max_rounds: int = 12,
                             max_names: int = 600) -> List[str]:
        """Return qualified library constants used by the target and their transitive dependencies."""
        target = self._renamed_target(TARGET_BEFORE)
        printed = self.query([f"Print {TARGET_BEFORE}."], preamble=f"\n{target}\nAdmitted.\nSet Printing All.")[0] or ""
        resolved = self._resolve(_referenced_identifiers(printed) - {TARGET_BEFORE}, excluded)
        roots = sorted(set(resolved.values()))
        refs: dict = {}
        frontier = roots
        rounds = 0
        while frontier and rounds < max_rounds and len(refs) < max_names:
            rounds += 1
            outputs = self.query([f"Print {n}." for n in frontier], preamble="\nSet Printing All.")
            tokens = {n: _referenced_identifiers(out or "") for n, out in zip(frontier, outputs)}
            resolved = self._resolve(set().union(*tokens.values()), excluded)
            for n in frontier:
                refs[n] = {resolved[t] for t in tokens[n] if t in resolved} - {n}
            frontier = sorted(set().union(*refs.values()) - set(refs))
        order: List[str] = []

        def visit(name: str, path: set):
            if name in order or name in path:
                return
            for dep in sorted(refs.get(name, ())):
                visit(dep, path | {name})
            order.append(name)

        for name in roots:
            visit(name, set())
        local = f"{Path(self.doc.path).stem}."
        return [name for name in order if not name.startswith(local)]

    def _resolve(self, tokens: Iterable[str], excluded: Sequence[str]) -> dict:
        """Map tokens for non-excluded constants and inductives to qualified names."""
        tokens = sorted(tokens)
        resolved = {}
        for token, out in zip(tokens, self.query([f"Locate {t}." for t in tokens])):
            match = re.search(r"^(?:Constant|Inductive) (\S+)", out or "", re.M)
            if match and not match.group(1).startswith(tuple(excluded)):
                resolved[token] = match.group(1)
        return resolved

    def llm_context(self, per_constant: int = 20, budget: int = 30000,
                       excluded: Sequence[str] = EXCLUDED_PREFIXES) -> LlmContext:
        """Build the dependency context for the target.

        Include printed library definitions and local VC declarations.
        Rank Search results against the target, with at most per_constant results per constant.
        Library definitions and Search results count toward the character budget.
        Local VC declarations do not count toward that budget.
        """
        from agent.context_search import ResultReducer

        library = self.library_dependencies(excluded)
        printed = self.query([f"Print {n}." for n in library])
        definitions = [(n, out) for n, out in zip(library, printed) if out]
        declarations = self.local_dependencies()
        names = library + [n for n, _ in declarations if n]

        reducer = ResultReducer()
        ranked = []
        for name, out in zip(names, self.query([f"Search {n}." for n in names])):
            entries = reducer._parse_search_entries((out or "").splitlines())
            # Type/SProp eliminators duplicate the Prop induction principle.
            entries = [e for e in entries if not re.search(r"_(?:rect|rec|sind)$", e.get("name", ""))]
            entries = reducer._rank_entries(entries, self.target_statement)[:per_constant]
            ranked.append((name, [e["raw_line"] if not e.get("signature") else f"{e['full_name']}: {e['signature']}"
                                  for e in entries]))
        used = sum(len(out) for _, out in definitions)
        chosen = {name: [] for name, _ in ranked}
        for rank in range(per_constant):
            for name, entries in ranked:
                if rank < len(entries) and used + len(entries[rank]) + 1 <= budget:
                    chosen[name].append(entries[rank])
                    used += len(entries[rank]) + 1
        # List direct dependencies first.
        lemmas = [(name, chosen[name]) for name in reversed(names)]
        return LlmContext(definitions, declarations, lemmas)

    # -- queries ----------------------------------------------------------

    def query(self, commands: Sequence[str], preamble: str = "") -> List[Optional[str]]:
        """Run commands after accepted declarations and return one output per command."""
        base = self._base() + preamble + "\n"
        text = base + "".join(f"\n{c}" for c in commands) + "\n"
        sentences, messages = self.doc.check(text)
        mine = [s for s in sentences if s.start >= len(base)]
        outputs: List[Optional[str]] = []
        for s in mine[:len(commands)]:
            inside = [m for m in messages if s.start <= m.start < s.end]
            if any(m.severity == DiagnosticSeverity.Error for m in inside):
                outputs.append(None)
            else:
                outputs.append("\n".join(m.text for m in inside if m.severity >= DiagnosticSeverity.Information))
        outputs.extend([None] * (len(commands) - len(outputs)))
        return outputs
