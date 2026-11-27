"""Independent brute-force checks about p-morphic images (no use of the Java code)."""
import itertools

def partitions(n):
    """All set partitions of range(n) as lists of class indices (restricted growth strings)."""
    def rec(i, a, mx):
        if i == n: yield tuple(a); return
        for c in range(mx + 2):
            a.append(c); yield from rec(i + 1, a, max(mx, c)); a.pop()
    yield from rec(0, [], -1)

def image(R, n, a):
    """If partition a is a kernel partition of (n,R), return the quotient frame (m, set of arrows), else None."""
    m = max(a) + 1
    Q = set()
    for X in range(m):
        for Y in range(m):
            has = [any((u, v) in R for v in range(n) if a[v] == Y) for u in range(n) if a[u] == X]
            if all(has): Q.add((X, Y))
            elif any(has): return None
    return m, Q

def canon(m, Q):
    best = None
    for p in itertools.permutations(range(m)):
        key = tuple(sorted((p[i], p[j]) for i, j in Q))
        if best is None or key < best: best = key
    return m, best

def images(R, n):
    out = {}
    for a in partitions(n):
        im = image(R, n, a)
        if im: out.setdefault(canon(*im), a)
    return out

def central(n, extra):
    R = {(0, k) for k in range(n)} | {(k, 0) for k in range(n)} | set(extra)
    return R

def has_kernel(R, n):
    for mask in range(1, 1 << n):
        A = [i for i in range(n) if mask >> i & 1]
        if any((s, t) in R for s in A for t in A): continue
        if all(any((s, t) in R for t in A) for s in range(n) if s not in A): return A
    return None

K2 = canon(2, {(0, 0), (0, 1), (1, 0)})
print("== Goranko 2020, Prop 4.7: F_n = central 0 plus path 1->2->...->n, no other loops ==")
for n in range(1, 8):
    R = central(n + 1, {(k, k + 1) for k in range(1, n)})
    ims = images(R, n + 1)
    proper = sorted(k for k in ims if k[0] < n + 1)
    print(f"F_{n}: kernel {has_kernel(R, n+1)}; maps onto K2: {K2 in ims} via classes {ims.get(K2)}; "
          f"number of proper images (up to iso): {len(proper)}")

print("== is  forall x exists y (Rxy and not Ryy)  preserved by onto p-morphisms? ==")
G = {(0, 1), (1, 0)}                       # 2-cycle, no loops: the sentence holds
print("2-cycle images:", sorted(images(G, 2)))   # includes the single reflexive point, where it fails

print("== central point + directed cycle of length m on the other points (no loops) ==")
for m in (3, 4, 5, 6, 7, 9):   # m = 9 takes about a minute
    R = central(m + 1, {(1 + i, 1 + (i + 1) % m) for i in range(m)})
    ims = images(R, m + 1)
    print(f"C_{m}: kernel {has_kernel(R, m+1)}; images:")
    for (k, arrows), a in sorted(ims.items()):
        print("    ", k, "points:", arrows, " classes", a)
