#!/usr/bin/env bash
# Phase 2 strict pure-Q & zero-trust-bloat gate for MLWR library modules (excluding MLWR/Meta/*).
# Rejects: ℝ / Real / rpow / ENNReal / NNReal imports or identifiers, native_decide, sorry, admit,
# bespoke axioms, @[csimp]/@[extern]/@[implemented_by], unsafe/partial/opaque, file-wide linter
# suppression, and maxHeartbeats bumps.
set -euo pipefail
cd "$(dirname "$0")/.."

python3 - <<'PY'
from pathlib import Path
import re

def strip_comments(s: str) -> list[tuple[int, str]]:
    """Return (1-indexed line_no, code_without_comments) preserving line numbers."""
    out = []
    i = 0
    d = 0
    line_no = 1
    cur = []
    while i < len(s):
        ch = s[i]
        if ch == "\n":
            out.append((line_no, "".join(cur)))
            cur = []
            line_no += 1
            i += 1
            continue
        if d == 0 and s.startswith("--", i):
            j = s.find("\n", i)
            if j < 0:
                break
            i = j
            continue
        if s.startswith("/-", i):
            d += 1
            i += 2
            continue
        if d > 0 and s.startswith("-/", i):
            d -= 1
            i += 2
            continue
        if d == 0:
            cur.append(ch)
        i += 1
    out.append((line_no, "".join(cur)))
    return out

files = sorted(
    p for p in [Path("MLWR.lean"), *Path("MLWR").rglob("*.lean")]
    if p.exists() and not p.as_posix().startswith("MLWR/Meta/")
)

banned_patterns = [
    ("Real/ℝ/rpow/ENNReal", re.compile(r"(?:\bReal\b|ℝ|\brpow\b|\bENNReal\b|\bNNReal\b|Mathlib\.Data\.Real|Mathlib\.Analysis\.)")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("sorry/admit", re.compile(r"\b(?:sorry|admit)\b")),
    ("bespoke axiom", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("csimp/extern/implemented_by", re.compile(r"@\[[^\]]*(?:csimp|extern|implemented_by)\b|attribute\s+\[[^\]]*csimp")),
    ("unsafe/partial/opaque", re.compile(r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:unsafe|partial|opaque)\b")),
    ("linter suppression", re.compile(r"\bset_option\s+linter\.")),
    ("maxHeartbeats", re.compile(r"\bmaxHeartbeats\b")),
]

violations = []
for p in files:
    # Skip TrustBoundary/CensusCheck for meta commands? Still enforce all bans there too!
    for lno, code in strip_comments(p.read_text()):
        for label, pat in banned_patterns:
            if pat.search(code):
                violations.append(f"{p}:{lno}: [{label}] {code.strip()}")

if violations:
    print("ERROR: pure-Q / trust-surface violations detected:")
    print("\n".join(violations))
    raise SystemExit(1)

print(f"OK: {len(files)} MLWR module(s) passed pure-Q & zero-trust-bloat checks.")
PY
