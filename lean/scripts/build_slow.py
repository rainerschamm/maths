#!/usr/bin/env python3
"""Build the Lean project a few modules at a time, to keep memory use low.

Lake has no option to limit its parallel jobs, and a full `lake build` starts one `lean` process per
core. This script sorts the modules of `Maths/` by their imports (dependencies first) and calls
`lake build` on batches of at most N modules (default 3). Since the dependencies of a batch are
already built, at most N files compile at the same time. Already built modules cost only a quick
check, so the script can be stopped and restarted at any time.

Usage, in the `lean/` directory:
    python3 scripts/build_slow.py            # batches of 3
    python3 scripts/build_slow.py 1          # one module at a time (least memory)
    python3 scripts/build_slow.py 3 S184     # only modules whose name contains "S184" (and deps)
At the end it builds the root module `Maths` (which then only checks) and prints a summary.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent  # the lean/ directory


def modules():
    mods = {}
    for f in sorted((ROOT / "Maths").rglob("*.lean")):
        name = ".".join(f.relative_to(ROOT).with_suffix("").parts)
        deps = re.findall(r"^import\s+(Maths\.[\w.]+)", f.read_text(), re.M)
        mods[name] = [d for d in deps]
    return mods


def topo(mods):
    order, seen = [], set()

    def visit(m):
        if m in seen or m not in mods:
            return
        seen.add(m)
        for d in mods[m]:
            visit(d)
        order.append(m)

    for m in mods:
        visit(m)
    return order


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    pat = sys.argv[2] if len(sys.argv) > 2 else ""
    mods = modules()
    order = topo(mods)
    if pat:
        want = set()

        def need(m):
            if m in want or m not in mods:
                return
            want.add(m)
            for d in mods[m]:
                need(d)

        for m in order:
            if pat in m:
                need(m)
        order = [m for m in order if m in want]
    total = len(order)
    for i in range(0, total, n):
        batch = order[i:i + n]
        print(f"[{min(i + n, total)}/{total}] {' '.join(batch)}", flush=True)
        r = subprocess.run(["lake", "build", "--log-level=error", *batch], cwd=ROOT)
        if r.returncode != 0:
            print(f"Build failed in batch: {' '.join(batch)}", flush=True)
            sys.exit(r.returncode)
    if not pat:
        r = subprocess.run(["lake", "build", "--log-level=error", "Maths"], cwd=ROOT)
        if r.returncode != 0:
            sys.exit(r.returncode)
    print(f"Done: {total} modules built.")


if __name__ == "__main__":
    main()
