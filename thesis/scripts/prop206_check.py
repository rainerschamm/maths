# Proposition 206: one variable, modal depth 3. Standard library only.
# A frame: points 0..n-1, point 0 central; sees[u] = set of successors; col[u] in {0, 1} (1 = p true).
# 1-type of u: (colour, set of colours of its successors); names g (sees both), d (sees only 0), e (sees only 1).
# 1. The profiles (sets of 1-types of all points) on all frames with a central point and up to 3 non-central
#    points: 13 of the 63 sets occur; a valuation has the profile {g0, d1} iff its p-points are a kernel.
# 2. Eleven of the 13 occur on anchor frames (Lemma 10), given here explicitly with their valuations; (A1), (A2)
#    are checked by search.
# 3. The type t (colour 1; every successor has colour 0 and sees exactly the 1-types g0, g1, d1): realised on K_5,
#    and on no frame with (A1), (A2) and up to 4 non-central points, for any valuation and point.
# 4. A search for t in random frames (p = 1/2): an independent set I containing w such that every successor of w
#    has an arrow into I; p true on I and on the points that no point of I sees.
# Usage: python3 prop206_check.py [frames per size in part 4, default 20]
import itertools, random, sys

def t1(sees, col, u): return (col[u], frozenset(col[v] for v in sees[u]))
def profile(sees, col): return frozenset(t1(sees, col, u) for u in range(len(sees)))
def name(t): return ('g' if len(t[1]) == 2 else 'd' if 0 in t[1] else 'e') + str(t[0])
def pname(pr): return '{' + ', '.join(sorted(name(t) for t in pr)) + '}'
G0, G1, D1 = (0, frozenset({0, 1})), (1, frozenset({0, 1})), (1, frozenset({0}))

def central_frames(k):
    n = k + 1
    for bits in range(1 << (k * k)):
        yield [set(range(n))] + [{0} | {v for v in range(1, n) if bits >> ((u - 1) * k + v - 1) & 1} for u in range(1, n)]

def is_anchor_frame(sees):
    """(A1), (A2) of Lemma 10 for some set S of non-central points without... (any S; B = the rest, with point 0)."""
    n = len(sees)
    for r in range(n):
        for S in itertools.combinations(range(1, n), r):
            B = [u for u in range(n) if u not in S]
            if not all(v in sees[u] for u in B for v in B): continue
            if all(any(all((s in sees[c]) == (s in al) for s in S) and all(c in sees[s] for s in S) for c in B)
                   for q in range(len(S) + 1) for al in itertools.combinations(S, q)): return True
    return False

def has_t(sees, col):
    n = len(sees); want = frozenset({G0, G1, D1})
    return any(col[w] == 1 and sees[w] and all(col[v] == 0 and frozenset(t1(sees, col, y) for y in sees[v]) == want for v in sees[w])
               for w in range(n))

def frame(n, arrows):
    """Central point 0 with all arrows; the listed arrows among 1..n-1."""
    sees = [set(range(n))] + [{0} for _ in range(1, n)]
    for u, v in arrows: sees[u].add(v)
    return sees

EXPLICIT = [   # (description, frame, colours): anchor frames for eleven profiles
    ('complete, one colour 0', frame(2, [(1, 1)]), [0, 0]),
    ('complete, one colour 1', frame(2, [(1, 1)]), [1, 1]),
    ('complete, two colours', frame(2, [(1, 1)]), [0, 1]),
    ('frame 11: loops, 1 -> 2', frame(3, [(1, 1), (1, 2), (2, 2)]), [0, 1, 0]),
    ('frame 11, colours exchanged', frame(3, [(1, 1), (1, 2), (2, 2)]), [1, 0, 1]),
    ('frame 10: 1 -> 2, loop at 2', frame(3, [(1, 2), (2, 2)]), [0, 1, 0]),
    ('frame 10, colours exchanged', frame(3, [(1, 2), (2, 2)]), [1, 0, 1]),
    ('anchor 1; 2 covers the empty set; 3 extra', frame(4, [(1, 2), (2, 2), (2, 3), (3, 2), (3, 3)]), [0, 1, 0, 1]),
    ('the same, colours exchanged', frame(4, [(1, 2), (2, 2), (2, 3), (3, 2), (3, 3)]), [1, 0, 1, 0]),
]
def two_anchor_frame():
    # anchors 1, 2; covering points 0 (both), 3 (only 1), 4 (only 2), 5 (none); extra 6; B = {0, 3, 4, 5, 6} complete
    B = [3, 4, 5, 6]; arr = [(u, v) for u in B for v in B] + [(1, c) for c in (3, 4, 5)] + [(2, c) for c in (3, 4, 5)] + [(3, 1), (4, 2)]
    return frame(7, arr)
EXPLICIT += [('two anchors, four covering points, one extra', two_anchor_frame(), [0, 1, 0, 0, 0, 0, 1]),
             ('the same, colours exchanged', two_anchor_frame(), [1, 0, 1, 1, 1, 1, 0])]

def search_t(n, rng, budget=20000):
    out = [rng.getrandbits(n) for _ in range(n)]
    inn = [sum(1 << u for u in range(n) if out[u] >> v & 1) for v in range(n)]; full = (1 << n) - 1
    for w in range(n):
        if out[w] >> w & 1: continue
        cand = [c for c in range(n) if c != w and not out[c] >> c & 1 and not out[w] >> c & 1 and not out[c] >> w & 1]
        steps = [0]
        def dfs(Imask, need, cand):
            steps[0] += 1
            if steps[0] > budget: return None
            if not need: return Imask
            v = (need & -need).bit_length() - 1
            for i, c in enumerate(cand):
                if out[v] >> c & 1:
                    r = dfs(Imask | 1 << c, need & ~inn[c], [d for d in cand if d != c and not out[c] >> d & 1 and not out[d] >> c & 1])
                    if r is not None: return r
            return None
        Imask = dfs(1 << w, out[w] & ~inn[w], cand)
        if Imask is None: continue
        seen = 0
        for i in range(n):
            if Imask >> i & 1: seen |= out[i]
        P = Imask | (full & ~seen)
        sees = [{v for v in range(n) if out[u] >> v & 1} for u in range(n)]; col = [P >> u & 1 for u in range(n)]
        want = frozenset({G0, G1, D1})
        if sees[w] and all(col[v] == 0 and frozenset(t1(sees, col, y) for y in sees[v]) == want for v in sees[w]): return True
    return False

if __name__ == '__main__':
    per = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    print('1. Profiles on frames with a central point')
    profs = set(); kern = 0
    for k in (1, 2, 3):
        for sees in central_frames(k):
            n = k + 1
            for val in range(1 << n):
                col = [val >> u & 1 for u in range(n)]; pr = profile(sees, col); profs.add(pr)
                P = {u for u in range(n) if col[u]}
                is_kernel = bool(P) and all(not (sees[u] & P) for u in P) and all(sees[u] & P for u in range(n) if u not in P)
                assert (pr == frozenset({G0, D1})) == is_kernel; kern += is_kernel
    print(f'   {len(profs)} profiles occur (k <= 3): ' + '; '.join(sorted(pname(p) for p in profs)))
    print(f'   the profile {{d1, g0}} occurs exactly for the {kern} valuations whose p-points are a kernel')
    assert len(profs) == 13
    print('2. Anchor frames for eleven profiles')
    got = set()
    for desc, sees, col in EXPLICIT:
        assert is_anchor_frame(sees); got.add(profile(sees, col)); print(f'   {pname(profile(sees, col)):22s} {desc}')
    kernel_profiles = {frozenset({G0, D1}), frozenset({G1, (0, frozenset({1}))})}
    assert got == profs - kernel_profiles and len(got) == 11
    print('3. The type t')
    k5 = frame(3, [(1, 1)]); assert has_t(k5, [0, 1, 1])
    cnt = anc = 0
    for k in (1, 2, 3, 4):
        for sees in central_frames(k):
            cnt += 1
            if not is_anchor_frame(sees): continue
            anc += 1
            assert not any(has_t(sees, [val >> u & 1 for u in range(k + 1)]) for val in range(1 << (k + 1)))
    print(f'   t is realised on K_5; on none of the {anc} labelled frames with (A1), (A2) among the {cnt} with up to 4 non-central points', flush=True)
    print('4. The type t in random frames (the search described above)')
    rng = random.Random(206)
    for n in (30, 60, 100, 150):
        print(f'   n = {n}: found in {sum(search_t(n, rng) for _ in range(per))} of {per} random frames', flush=True)
