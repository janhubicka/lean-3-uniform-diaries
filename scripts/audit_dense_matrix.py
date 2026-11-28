#!/usr/bin/env python3
"""Reject source-level admissions or locally declared proof axioms.

Unlike checking only chosen theorem endpoints, this checks *every*
Lean source in the library. Lean nested comments and double-quoted
strings are skipped so examples in documentation do not trigger it.
This complements, and does not replace, `#print axioms`.
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGET = re.compile(r"\b(sorry|sorryAx|admit)\b|\b(axiom|constant)\s+[\w'.]+")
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
roots = [ROOT / "DenseMatrix.lean", ROOT / "scripts/CheckDenseMatrixAxioms.lean"]
files = set()
pending = list(roots)
while pending:
    path = pending.pop()
    if path in files:
        continue
    files.add(path)
    code = executable_text(path.read_text(encoding="utf-8"))
    for line in code.splitlines():
        if not line.lstrip().startswith("import "):
            continue
        for mod in line.strip()[len("import "):].split():
            if mod == "ThreeUniformDiaries":
                raise SystemExit("FAIL: legacy umbrella imported by " + str(path))
            p = ROOT / (mod.replace(".", "/") + ".lean")
            if p.is_file():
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
