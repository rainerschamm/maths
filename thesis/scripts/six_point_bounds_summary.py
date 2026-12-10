"""Summary of thesis/six-point-bounds.txt (the output of `FirstMoment 6 open 12 16 20 24`).

Each line has, for one unsettled six-point class, log10 of the first-moment bound at four sizes.
The classes are sorted into: bound small and falling; small but flat; growing slowly; growing fast.
For the first kind the rate of decay is given as a power of n (from log2 n = 16 to 24).
"""
import collections, math, os, sys
if len(sys.argv) < 2:
    sys.exit("usage: six_point_bounds_summary.py FILE  (six-point-bounds.txt was removed when no class was left; "
             "git show 5b8d988:thesis/six-point-bounds.txt > FILE)")
path = sys.argv[1]
rows = []
for line in open(path):
    if line.startswith("#"): continue
    left, arrows = line.split("|"); f = left.split()
    rows.append((int(f[0]), f[1], [float(x) for x in f[2:]], arrows.strip()))
def kind(v):
    if v[-1] < -1 and v[-1] < v[1]: return "1 small and falling"
    if v[-1] < 0.5: return "2 small, not clearly falling"
    if v[-1] < 4: return "3 growing slowly (below 10^4 at n = 2^24)"
    return "4 growing fast"
count = collections.Counter((st, kind(v)) for _, st, v, _ in rows)
print(len(rows), "classes")
for key in sorted(count): print(f"{count[key]:5d}  {key[0]:14s} {key[1][2:]}")
rates = collections.Counter()
for _, st, v, _ in rows:
    if kind(v)[0] == "1": rates[round(-(v[3] - v[1]) / (8*math.log10(2)) * 2) / 2] += 1
print("decay of the falling ones, as a power of n (rounded to halves): number of classes")
for r in sorted(rates): print(f"   n^-{r:<5} {rates[r]}")
