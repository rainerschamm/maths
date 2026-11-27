"""Theorem I of eight-frames.md: an anchor v together with a seed S without a loop and its class C.
Goes through all independent sets S of a random frame (p = 1/2); for each, C = Z(S) minus S and every
point v is tried as the anchor. A partition is verified with the direct test of the definition.

Frames (non-central points y1..y4; y_h = host, y = anchor, s = seed, c = class):
  30205, 30167, 16187, 15163, 15227.
Usage: python3 anchor_seed_sim.py <frame code> [n frames]
"""
import random, sys
from anchored_frames_sim import check
FR = {  # code: (missing arrows, y, h, s, c)
    30205: ("12 32 34 44", 2, 1, 4, 3),
    30167: ("14 22 32 34 44", 4, 1, 2, 3),
    16187: ("13 23 24 43 44", 3, 1, 4, 2),
    15163: ("13 23 24 33 43 44", 3, 1, 4, 2),
    15227: ("13 24 33 43 44", 3, 1, 4, 2),
}
def sim(n, rnd, miss, y, h, s, c):
    adj = [0]*n; into = [0]*n
    for i in range(n):
        for j in range(n):
            if rnd.random() < 0.5: adj[i] |= 1 << j; into[j] |= 1 << i
    full = (1 << n) - 1
    yloop = (y, y) not in miss; s_pre = (s, y) not in miss; c_pre = (c, y) not in miss
    cand = [v for v in range(n) if not adj[v] >> v & 1]; found = [0]
    def bits(m): return [w for w in range(n) if m >> w & 1]
    def test(S):
        C = full & ~sum(1 << w for w in range(n) if adj[w] & S) & ~S
        if not C or any(not adj[w] & C for w in range(n)): return
        for v in range(n):
            if (S | C) >> v & 1 or bool(adj[v] >> v & 1) != yloop: continue
            if (into[v] & S) != (S if s_pre else 0) or (into[v] & C) != (C if c_pre else 0): continue
            pre = into[v] & ~(1 << v) & ~(S | C); zv = full & ~into[v] & ~(1 << v) & ~(S | C)
            cl = [None]*5; cl[0] = bits(pre); cl[h] = bits(zv); cl[y] = [v]; cl[s] = bits(S); cl[c] = bits(C)
            if check(n, adj, cl, miss): found[0] += 1
    def rec(idx, S, mem):
        for t in range(idx, len(cand)):
            v = cand[t]
            if adj[v] & S or any(adj[u] >> v & 1 for u in mem): continue
            S2 = S | 1 << v; test(S2); rec(t + 1, S2, mem + [v])
    rec(0, 0, [])
    return found[0]
if __name__ == "__main__":
    if len(sys.argv) < 2: sys.exit("usage: " + sys.argv[0] + " <frame code> [n frames]")
    code = int(sys.argv[1]); ms, y, h, s, c = FR[code]
    miss = set((int(a[0]), int(a[1])) for a in ms.split()); rnd = random.Random(3)
    runs = [(int(sys.argv[2]), int(sys.argv[3]))] if len(sys.argv) > 3 else [(64, 100), (128, 50), (256, 24)]
    for n, tr in runs:
        cs = [sim(n, rnd, miss, y, h, s, c) for _ in range(tr)]
        print(f"frame {code} n={n}: with a partition {sum(1 for x in cs if x)}/{tr}, mean number {sum(cs)/tr:.2f}", flush=True)
