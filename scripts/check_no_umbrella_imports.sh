#!/usr/bin/env bash
# Check that no Lean file imports the Mathlib umbrella modules.
set -euo pipefail

python3 - <<'PY'
import os
from pathlib import Path
import re
import subprocess

paths = subprocess.check_output([
    "git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*.lean",
]).split(b"\0")
pattern = re.compile(r"^(public\s+)?(meta\s+)?import\s+Mathlib(\.Tactic)?(\s|$)")
violations = []
for raw in sorted(set(paths) - {b""}):
    path = Path(os.fsdecode(raw))
    try:
        lines = path.read_text().splitlines()
    except FileNotFoundError:
        continue
    violations.extend(f"{path}:{number}:{line}" for number, line in enumerate(lines, 1)
                      if pattern.search(line))
if violations:
    print("ERROR: bare 'import Mathlib' / 'import Mathlib.Tactic' umbrella imports are forbidden:")
    print("\n".join(violations))
    raise SystemExit(1)
print("OK: 0 umbrella imports.")
PY
