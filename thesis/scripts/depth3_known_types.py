# The normal forms of the 3-types with one variable that frames known not to be absent realise, apart from the
# frames of Theorems 212, 214, 222 and 224 (counted separately), p = 1/2. Standard library only; needs the compiled
# Java classes (java/target/classes; build with ./mvnw compile in java/).
# Sources, each recomputed here:
#   1. every class with at most six points that the classifier does not call absent (CentralFrames m all,
#      m = 2..6), all valuations, all points;
#   2. the frame F_t of Theorem 208 and the sixteen frames of Theorem 210, all valuations;
#   3. a random sample of anchor frames in the sense of Lemma 10 (|S| = 1..4, B complete, a covering point for every
#      vector, 0 to 3 further points of B, other arrows random; 150,000 frames, 150 random valuations each, seed 11; about 17 minutes);
#   4. the seven-point classes that are not absent, from a scratch scan of December 2026 that is not reproduced here
#      (thesis/depth-three-seven-point-types.txt, one type per line).
# Writes thesis/depth-three-known-types.txt (one normal form per line, in the encoding read by thm221_check.parse).
# A first version of the list (558 normal forms, December 2026) came from scratch programs; its sample of anchor
# frames contained frames that are not anchor frames (two of its types are kernel types, realised only by frames
# with a kernel), and 96 further normal forms of it are not confirmed by this recomputation (HISTORY, step 177).
import sys, os, itertools, random, subprocess, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import normalise
from thm221_check import parse
from thm225_check import sigma_x_candidates, k2_forced

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..', '..')
ABSENT = {'KERNEL', 'TRANSFER', 'BESPOKE', 'SPARSE', 'MERGED', 'CYCLE', 'CUTOFF', 'CRITERION', 'LEAVES', 'TIE'}

def types_of(succ, cols):
    n = len(succ); out = set()
    for col in cols:
        t1 = [(col[u], frozenset(col[v] for v in succ[u])) for u in range(n)]
        t2 = [(col[u], frozenset(t1[v] for v in succ[u])) for u in range(n)]
        for u in range(n): out.add(normalise((col[u], frozenset(t2[v] for v in succ[u]))))
    return out

def allvals(n): return itertools.product((0, 1), repeat=n)

def encode(t):
    c, T = t
    xs = []
    for (cc, S) in T:
        mask = 0
        for (c1, K) in S:
            mask |= 1 << ((c1 << 2) | sum(1 << k for k in K))
        xs.append(cc | (mask << 1))
    return f'{c}:[{", ".join(str(x) for x in sorted(xs))}]'

if __name__ == '__main__':
    small = set()
    for m in range(2, 7):
        out = subprocess.run(['java', '-cp', os.path.join(root, 'java', 'target', 'classes'),
                              'com.corbalab.thesis.CentralFrames', str(m), 'all'],
                             capture_output=True, text=True, check=True).stdout.splitlines()
        for line in out[1:]:
            code, st, arr = line.split(' ', 2)
            if st in ABSENT: continue
            succ = [set(range(m))] + [{0} for _ in range(m - 1)]
            if arr.strip() != '-':
                for pr in arr.split(): succ[int(pr[0])].add(int(pr[1]))
            small |= types_of(succ, allvals(m))
    print(f'1. classes with at most six points that are not absent: {len(small)} normal forms')
    with contextlib.redirect_stdout(io.StringIO()):
        import thm210_check, thm208_check
    ft = set()
    for E in ('x00', 'x10'):
        for lw, a, g in itertools.product((0, 1), repeat=3):
            names, sees = thm210_check.frame(E, lw, a, g)
            succ = [set(j for j in range(len(names)) if sees[i][j]) for i in range(len(names))] \
                if not isinstance(sees[0], (set, frozenset)) else [set(s) for s in sees]
            ft |= types_of(succ, allvals(len(names)))
    sees = thm208_check.frame_ft()
    succ = [set(j for j in range(len(sees)) if sees[i][j]) for i in range(len(sees))] \
        if not isinstance(sees[0], (set, frozenset)) else [set(s) for s in sees]
    ft |= types_of(succ, allvals(len(sees)))
    print(f'2. F_t and the frames of Theorem 210: {len(ft)} normal forms, {len(ft - small)} new')
    rnd = random.Random(11); anc = set()
    for trial in range(150000):
        s = rnd.randint(1, 4); extra = rnd.randint(0, 3)
        vecs = [a for a in itertools.product((0, 1), repeat=s) if not all(a)]
        B = 1 + len(vecs) + extra; n = B + s
        succ = [set(range(B)) if u < B else set() for u in range(n)]
        succ[0] |= set(range(n))
        for v in range(n): succ[v].add(0)
        for i, a in enumerate(vecs):
            for k in range(s):
                if a[k]: succ[1 + i].add(B + k)
                succ[B + k].add(1 + i)
        for u in range(1 + len(vecs), B):
            for k in range(s):
                if rnd.random() < 0.5: succ[u].add(B + k)
        for k in range(s):
            for v in list(range(B, n)) + list(range(1 + len(vecs), B)):
                if rnd.random() < 0.5: succ[B + k].add(v)
        anc |= types_of(succ, [tuple(rnd.randint(0, 1) for _ in range(n)) for _ in range(150)])
    print(f'3. anchor frames: {len(anc)} normal forms, {len(anc - small - ft)} new')
    seven = {normalise(parse(l)) for l in open(os.path.join(here, '..', 'depth-three-seven-point-types.txt')) if l.strip()}
    print(f'4. seven-point classes (scratch scan): {len(seven)} normal forms, {len(seven - small - ft - anc)} new')
    known = small | ft | anc | seven
    bad = [t for t in known if all(k2_forced(*sx) for sx in sigma_x_candidates(t))]
    assert not bad, bad
    with open(os.path.join(here, '..', 'depth-three-known-types.txt'), 'w') as f:
        for t in sorted(known, key=encode): f.write(encode(t) + '\n')
    print(f'{len(known)} normal forms written; none is a kernel type')
