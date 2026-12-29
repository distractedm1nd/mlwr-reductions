#!/usr/bin/env bash
# Check that every Lean module under MLWR/ (and MLWR.lean) is reachable from defaultTargets in lakefile.toml.
set -euo pipefail
cd "$(dirname "$0")/.."

python3 - <<'PY'
from pathlib import Path
import re

lakefile = Path("lakefile.toml").read_text()
m_def = re.search(r'^defaultTargets\s*=\s*\[([^\]]*)\]', lakefile, re.M)
if not m_def:
    raise SystemExit("ERROR: defaultTargets not found in lakefile.toml")
default_targets = re.findall(r'"([^"]+)"', m_def.group(1))

# Parse [[lean_lib]] blocks
libs: dict[str, list[str]] = {}
for blk in lakefile.split("[[lean_lib]]")[1:]:
    m_name = re.search(r'^\s*name\s*=\s*"([^"]+)"', blk, re.M)
    if not m_name:
        continue
    name = m_name.group(1)
    m_globs = re.search(r'^\s*globs\s*=\s*\[([^\]]*)\]', blk, re.M)
    globs = re.findall(r'"([^"]+)"', m_globs.group(1)) if m_globs else [name]
    libs[name] = globs

def mod_to_path(mod: str) -> Path:
    return Path(*mod.split(".")).with_suffix(".lean")

def path_to_mod(p: Path) -> str:
    return ".".join(p.with_suffix("").parts)

all_files = sorted(p for p in [Path("MLWR.lean"), *Path("MLWR").rglob("*.lean")] if p.exists())
all_mods = {path_to_mod(p) for p in all_files}

# Seed roots from defaultTargets
roots: set[str] = set()
for t in default_targets:
    for g in libs.get(t, [t]):
        if g.endswith(".+"):
            prefix = g[:-2] + "."
            roots.update(m for m in all_mods if m.startswith(prefix))
        elif g.endswith(".*"):
            base = g[:-2]
            roots.update(m for m in all_mods if m == base or m.startswith(base + "."))
        else:
            if g in all_mods:
                roots.add(g)

# BFS over imports
import_re = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([A-Za-z0-9_.]+)')
visited: set[str] = set()
queue = list(roots)
while queue:
    mod = queue.pop()
    if mod in visited:
        continue
    visited.add(mod)
    p = mod_to_path(mod)
    if not p.exists():
        continue
    for line in p.read_text().splitlines():
        m = import_re.match(line)
        if m and m.group(1) in all_mods and m.group(1) not in visited:
            queue.append(m.group(1))

uncovered = sorted(all_mods - visited)
if uncovered:
    print("ERROR: Lean module(s) not reachable from defaultTargets:")
    print("\n".join(f"  - {m}" for m in uncovered))
    raise SystemExit(1)

print(f"OK: {len(default_targets)} default target(s); {len(all_mods)} module(s), all covered.")
PY
