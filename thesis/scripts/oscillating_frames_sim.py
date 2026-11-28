"""Theorem 73: the four frames 14139, 13111, 15159, 30077 (p = 1/2).
A configuration is an anchor v, an independent set S and a set C with Z(S) minus S = C + {v}:
v sends no arrow into S, no point of C sends an arrow to v, the arrows from S to v and the loop
at v are as the frame prescribes, and every point sends an arrow into C.

Part 1 (simulation): goes through all independent sets S of a random frame and every v in the class
of S, and verifies a partition with the direct test of the definition.
Part 2 (exact): the expected number of configurations, summed over all sizes of S and C.

Usage: python3 oscillating_frames_sim.py <frame code> [n frames]     simulation
       python3 oscillating_frames_sim.py exact                        expected numbers only
"""
import math, random, sys
from anchored_frames_sim import check
FR = {  # code: (missing arrows, y, h, s, c)
    14139: ("13 23 24 34 43 44", 3, 1, 4, 2),
    13111: ("14 23 24 33 34 43 44", 4, 1, 3, 2),
    15159: ("14 23 24 33 43 44", 4, 1, 3, 2),
    30077: ("12 24 32 34 44", 2, 1, 4, 3),
}
def expected(n):
    """Sum over k, c of n C(n-1,k) C(n-1-k,c) 2^-((k+c+1)(k+1)) (1-2^-k)^(n-k-c-1) (1-2^-c)^n."""
    lg = lambda a, b: math.lgamma(a + 1) - math.lgamma(b + 1) - math.lgamma(a - b + 1) if a < 1e7 else b*math.log(a) - b*(b-1)/(2*a) - math.lgamma(b + 1)
    L = math.log2(n); tot = 0.0
    for k in range(1, int(L) + 8):
        for c in range(1, int(4*L) + 40):
            if k + c + 1 >= n: break
            t = math.log(n) + lg(n - 1, k) + lg(n - 1 - k, c) - (k + c + 1)*(k + 1)*math.log(2) \
                + (n - k - c - 1)*math.log1p(-0.5**k) + n*math.log1p(-0.5**c)
            tot += math.exp(t)
    return tot
def sim(n, rnd, miss, y, h, s, c):
    adj = [0]*n; into = [0]*n
    for i in range(n):
        for j in range(n):
            if rnd.random() < 0.5: adj[i] |= 1 << j; into[j] |= 1 << i
    full = (1 << n) - 1
    yloop = (y, y) not in miss; s_pre = (s, y) not in miss
    cand = [v for v in range(n) if not adj[v] >> v & 1]; found = [0]
    def bits(m): return [w for w in range(n) if m >> w & 1]
    def test(S):
        Z = full & ~sum(1 << w for w in range(n) if adj[w] & S) & ~S      # the class of S
        for v in bits(Z):
            C = Z & ~(1 << v)
            if not C or bool(adj[v] >> v & 1) != yloop: continue
            if into[v] & C or (into[v] & S) != (S if s_pre else 0): continue
            if any(not adj[w] & C for w in range(n)): continue
            T = S | C
            pre = into[v] & ~(1 << v) & ~T; zv = full & ~into[v] & ~(1 << v) & ~T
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
    if len(sys.argv) < 2: sys.exit(__doc__)
    if sys.argv[1] == "exact":
        for n in (64, 128, 256, 512, 1024, 2**14, 2**20): print(f"n={n}: expected number of configurations {expected(n):.4f}")
        sys.exit()
    code = int(sys.argv[1]); ms, y, h, s, c = FR[code]
    miss = set((int(a[0]), int(a[1])) for a in ms.split()); rnd = random.Random(5)
    runs = [(int(sys.argv[2]), int(sys.argv[3]))] if len(sys.argv) > 3 else [(64, 400), (128, 200), (256, 100)]
    for n, tr in runs:
        cs = [sim(n, rnd, miss, y, h, s, c) for _ in range(tr)]
        print(f"frame {code} n={n}: with a partition {sum(1 for x in cs if x)}/{tr}, mean number {sum(cs)/tr:.3f}, "
              f"expected number of configurations {expected(n):.3f}", flush=True)
