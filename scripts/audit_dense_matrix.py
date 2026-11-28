#!/usr/bin/env python3
"""Reject source-level admissions or locally declared proof axioms.

Unlike checking only chosen theorem endpoints, this checks *every*
Lean source in the library. Lean nested comments and double-quoted
strings are skipped so examples in documentation do not trigger it.
This complements, and does not replace, `#print axioms`.
"""
from pathlib import Path
from collections import deque
import re

ROOT = Path(__file__).resolve().parents[1]
TARGET = re.compile(r"\b(sorry|sorryAx|admit|native_decide)\b|\b(axiom|constant)\s+[\w'.]+")
problems = []


def executable_text(text: str) -> str:
    out = []
    i = 0
    depth = 0
    in_string = False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif in_string:
            if text[i] == "\\" and i + 1 < len(text):
                out.extend("  ")
                i += 2
            elif text[i] == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("--", i):
            e = text.find("\n", i)
            if e < 0:
                e = len(text)
            out.extend(" " * (e - i))
            i = e
        elif text.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif text[i] == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    if depth or in_string:
        raise ValueError("unterminated comment/string")
    return "".join(out)


# The archived library is intentionally NOT required to be reachable.
# Every new module, and every old module actually imported by a new
# module, is scanned. The legacy umbrella is expressly forbidden.
roots = [ROOT / "DenseMatrix.lean", ROOT / "scripts/CheckDenseMatrixAxioms.lean", ROOT / "scripts/CheckDenseMatrixDependencies.lean"]
imports = {}
files = set()
pending = list(roots)
while pending:
    path = pending.pop()
    if path in files:
        continue
    files.add(path)
    imports[path] = set()
    code = executable_text(path.read_text(encoding="utf-8"))
    for line in code.splitlines():
        if not line.lstrip().startswith("import "):
            continue
        for mod in line.strip()[len("import "):].split():
            if mod == "ThreeUniformDiaries":
                raise SystemExit("FAIL: legacy umbrella imported by " + str(path))
            p = ROOT / (mod.replace(".", "/") + ".lean")
            if p.is_file():
                imports[path].add(p)
                pending.append(p)
            elif mod.startswith(("ThreeUniformDiaries.", "DenseMatrix.")):
                raise SystemExit("FAIL: missing local import " + mod)
    for match in TARGET.finditer(code):
        line = code.count("\n", 0, match.start()) + 1
        problems.append(f"{path.relative_to(ROOT)}:{line}: {match.group(0)}")
unreachable = set((ROOT / "DenseMatrix").rglob("*.lean")) - files
if unreachable:
    raise SystemExit("FAIL: uncompiled new files: " + ", ".join(map(str, sorted(unreachable))))
if problems:
    raise SystemExit("FAIL: untrusted proof admissions / local axioms:\n" + "\n".join(problems))
print(f"PASS: {len(files)} active local Lean files; no admissions, axioms or legacy umbrella")
for p in sorted(files):
    print(p.relative_to(ROOT))

# Diagnostic provenance: imports can be broader than actual proof-term
# dependencies. Report shortest paths and the largest direct-import
# closures so the next cleanup is aimed at the real source of bloat.
def closure(start):
    seen = set()
    todo = [start]
    while todo:
        p = todo.pop()
        if p not in seen:
            seen.add(p)
            todo.extend(imports.get(p, ()))
    return seen

start = ROOT / "DenseMatrix.lean"
parent = {start: None}
queue = deque([start])
while queue:
    p = queue.popleft()
    for q in sorted(imports.get(p, ())):
        if q not in parent:
            parent[q] = p
            queue.append(q)

legacy = {
    "ActualFiniteAuxRamsey", "ActualFiniteAuxRamseyAll",
    "ActualFiniteAuxRamseyUnconditional",
    "DiaryCompleteNativeStabilisation", "DiaryUnorderedNativeStabilisation",
    "DiaryFusionStabilisation", "DiaryFinitePointedRamsey",
    "DiaryExactLabelledBigRamseyDegreeNoGeneric",
    "DiaryExactUnlabelledCopySubtypeDegree",
}
print("Legacy import provenance (not necessarily used in proof terms):")
for p in sorted(parent):
    if p.parent == ROOT / "ThreeUniformDiaries" and p.stem in legacy:
        chain = []
        current = p
        while current is not None:
            chain.append(str(current.relative_to(ROOT)))
            current = parent[current]
        print("IMPORT PATH: " + " -> ".join(reversed(chain)))
print("Largest direct new-module import closures:")
for count, p in sorted(((len(closure(p)), p) for p in imports[start]), reverse=True)[:15]:
    print(f"  {count:4d} {p.relative_to(ROOT)}")
