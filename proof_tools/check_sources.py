#!/usr/bin/env python3
"""Reject proof placeholders and trust-bypassing declarations in this project.

Lean's kernel and the separate #print axioms report provide the substantive
verification. This small source check is an additional, reproducible audit.
"""
from pathlib import Path
import re
import sys


def uncomment(text: str) -> str:
    out = []
    depth = 0
    string = False
    i = 0
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif string:
            if text[i] == "\\":
                i += 2
            elif text[i] == '"':
                string = False
                out.append(" ")
                i += 1
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif pair == "/-":
            depth = 1
            out.append(" ")
            i += 2
        elif pair == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            string = True
            out.append(" ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    if depth or string:
        raise ValueError("unclosed comment or string")
    return "".join(out)


root = Path(__file__).resolve().parents[1]
files = sorted((root / "Congest").rglob("*.lean"))
for entry in ("Congest.lean", "Audit.lean"):
    if (root / entry).is_file():
        files.append(root / entry)
forbidden = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide)\b"
    r"|debug\.skipKernelTC|implemented_by|\bextern\b"
)
errors = []
lines = 0
for path in files:
    source = path.read_text(encoding="utf-8")
    lines += source.count("\n")
    clean = uncomment(source)
    for hit in forbidden.finditer(clean):
        lineno = clean.count("\n", 0, hit.start()) + 1
        errors.append(f"{path.relative_to(root)}:{lineno}: {hit.group()}")
if errors:
    print("Source audit FAILED:\n" + "\n".join(errors))
    sys.exit(1)
print(f"Source audit passed: {len(files)} Lean files; {lines} source lines.")
print("No placeholders, custom axiom declarations, unsafe definitions, native_decide,")
print("external implementations, or kernel-checking bypasses were found.")
print("Public closed theorem: Congest.ClosedTheorem.theorem_1_1.")
print("Theorem hypotheses and logical dependencies are inspected separately in Audit.lean.")
