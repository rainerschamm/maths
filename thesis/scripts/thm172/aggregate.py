import re, sys, collections, math
agg = collections.defaultdict(lambda: [0]*8)
for line in open(sys.argv[1]):
    m = re.match(r"k=\s*(\d+) loops=\w+ samples=(\d+): no sink (\d+) .*?anchor (\d+) .*?sinkless (\d+) .*?Thm 102 (\d+) .*?other (\d+) .*?; (\d+\.\d)s", line)
    if not m: continue
    k = int(m.group(1)); v = [int(m.group(i)) for i in range(2, 8)]
    a = agg[k]
    for i in range(6): a[i] += v[i]
    a[6] += float(m.group(8)); a[7] += 1
print("| k | samples | no sink | anchor (share of no sink) | sinkless | other | CPU s per frame |")
print("|---|---|---|---|---|---|---|")
for k in sorted(agg):
    S, ns, an, sl, t1, ot, sec, jobs = agg[k]
    def f(x):
        p = x/ns; se = math.sqrt(p*(1-p)/ns)
        return f"{p:.3f} ± {se:.3f}"
    print(f"| {k} | {S:,} | {ns:,} | {f(an)} | {f(sl)} | {f(ot+t1)} | {sec/S:.3g} |")
