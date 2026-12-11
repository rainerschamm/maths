"""Dependency map of the statements (standard library only).

Reads thesis/statements/NNN-*.md and builds a citation graph from the statement and proof text of each file
(everything before the remarks; the title line and the origin line are skipped). A citation is a link to another
statement file or a phrase such as "Theorem 93", "Lemmas 84 and 113", "Theorems 126 to 129". A citation of a
statement with a larger number is kept only if that statement is a lemma (lemmas introduced for a proof are
numbered after it); other forward citations are cross-references, not dependencies. The graph over-approximates:
a statement cited in passing in a proof counts as a dependency.

The roots are the statements behind the rules of CentralFrames.status (ROOTS below, by rule). The closure of the
roots used for the six-point frames is printed, with the number of six-point classes each rule settles
(first rule that applies) and settles alone (no other rule of the same side applies); those counts are copied
from java Attrib runs and are given in RULE_COUNTS.

Usage: python3 statement_dependencies.py [markdown]
"""
import glob, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
STATEMENTS = os.path.join(HERE, '..', 'statements')

F = {}
for f in sorted(glob.glob(os.path.join(STATEMENTS, '[0-9][0-9][0-9]-*.md'))):
    F[int(os.path.basename(f)[:3])] = (os.path.basename(f), open(f).read())
KIND = {n: s.split('\n')[0][2:].split(':')[0].split()[0] for n, (fn, s) in F.items()}
TITLE = {n: s.split('\n')[0][2:].split(':', 1)[1].strip() if ':' in s.split('\n')[0] else '' for n, (fn, s) in F.items()}
AI = {n: bool(re.search(r'second AI session', s, re.I)) for n, (fn, s) in F.items()}


def body(s, n=None):
    s = '\n'.join(s.split('\n')[3:])
    # start at the statement itself (skip the introduction, which compares with earlier results)
    starts = [i for i in (s.find('## Statement'), s.find('**' + KIND.get(n, '') + ' ' + str(n)) if n else -1) if i >= 0]
    if starts:
        s = s[min(starts):]
    cut = len(s)
    for mk in ['\n## Remarks', '\n**Remarks.**', '\n*Remarks.*', '\n## Remark']:
        i = s.find(mk)
        if i >= 0:
            cut = min(cut, i)
    if cut == len(s):
        j = s.rfind('Q.E.D.')
        if j >= 0:
            cut = j + 6
    return s[:cut]


KW = r'(?:Theorems?|Lemmas?|Corollar(?:y|ies)|Propositions?)'


def cites(t, me):
    out = set()
    for m in re.finditer(r'\((\d{3})-[a-z0-9-]+\.md\)', t):
        out.add(int(m.group(1)))
    for m in re.finditer(KW + r'\s+((?:\d+(?:\s*(?:,|and|to|/|or)\s*)?)+)', t):
        txt = m.group(1)
        for a, b in re.findall(r'(\d+)\s*to\s*(\d+)', txt):
            if int(b) - int(a) < 40:
                out.update(range(int(a), int(b) + 1))
        out.update(int(x) for x in re.findall(r'\d+', txt))
    return {x for x in out if x in F and x != me and (x < me or KIND[x] == 'Lemma')}


G = {n: cites(body(s, n), n) for n, (fn, s) in F.items()}
G[161].discard(1)   # "Theorem 1" of Arratia, Goldstein and Gordon

# Absence at three to five points (used by the transfer rule through the images of a frame).
SMALL_ABSENT = [3, 5, 7, 9, 17, 25, 27, 50, 66, 67, 68, 69, 70, 75, 76]
ROOTS = {
    'hasKernel (KERNEL)': [3], 'hasAbsentImage (TRANSFER)': SMALL_ABSENT, 'sparse (SPARSE)': [17],
    'merged (MERGED)': [25], 'criticalCycle (CYCLE)': [27], 'sparseSubset (SPARSE)': [50],
    'cutOff (CUTOFF)': [66, 67, 68, 69, 70, 75, 76], 'criterion(false) (CRITERION)': [88],
    'criterion(true) (LEAVES)': [90, 108, 109, 110, 144], 'chainTie (TIE)': [91], 'twoLeafTie (TIE)': [106],
    'seedTie (TIE)': [111], 'pairTwoLeafTie (TIE)': [145], 'cutOffMissedByAnchor (CUTOFF)': [146],
    'chainSourceAbsent (CUTOFF)': [148], 'missedAnchorAndSeed (CUTOFF)': [151],
    'anchors (ANCHOR)': [10], 'seed (SEED)': [39, 41, 42, 44], 'outTree (SEED)': [61, 82], 'secondMoment (MOMENT)': [45, 52, 53],
    'anchoredOutSeed (ANCHORED)': [58], 'chainSeed, chainSeed5, chainSeed15831 (CHAIN)': [59, 82, 125],
    'determinedChain (MOMENT)': [62, 82], 'anchorSeed (MOMENT)': [64, 83], 'chainWithChoice (MOMENT)': [77, 82],
    'mutualPair (MOMENT)': [79, 82], 'chainWithTwoChoices (MOMENT)': [104], 'treeFrame (MOMENT)': [105],
    'mutualPairDoubled (MOMENT)': [115], 'mutualPairBoth (MOMENT)': [117], 'mutualPairTyped (MOMENT)': [118],
    'mutualPairMissed (MOMENT)': [119], 'threeCyclePendant (MOMENT)': [121], 'trianglePendant (MOMENT)': [123],
    'mutualPairMissedFourth (MOMENT)': [131], 'mutualPairPendantMissed (MOMENT)': [135],
    'bipartitePath (MOMENT)': [136], 'coreWithLeaf (MOMENT)': [138], 'outForest (SEED)': [85],
    'anchoredOutForest (ANCHORED)': [85], 'anchoredInStar (ANCHORED)': [86], 'joinPresent (JOIN)': [100, 101],
    'sourceAdded (SOURCE)': [103], 'anchorSeedSource (SOURCE)': [107], 'anchorSeedSourceFree (SOURCE)': [139],
    'seedClass (CHAIN)': [112, 114], 'seedClassMissed (CHAIN)': [124], 'seedClassKernel (CHAIN)': [126],
    'seedClassAvoided (CHAIN)': [127], 'seedClassIndependentMissed (CHAIN)': [128], 'seedClassInnerSet (CHAIN)': [129],
    'seedSplitClass (CHAIN)': [130], 'seedClassTypedAtT (CHAIN)': [132], 'seedThreeLevelChain (CHAIN)': [133],
    'anchorSeedSplitClass (ANCHORED)': [140], 'mutualPairSeedHosts (MOMENT)': [141],
    'anchorSeedTwoParts (ANCHORED)': [142], 'thinAnchor215 (MOMENT)': [143], 'chainSourcePresent (CHAIN)': [149],
    'anchorSetInSeedClass (ANCHORED)': [150], 'seedTwoPartsTwoLeaves (CHAIN)': [153], 'pairRegionLeaf (MOMENT)': [155],
    'seedClassSharedLeaf (CHAIN)': [158], 'DeterminedSchemes.present (MOMENT)': [184, 185, 186, 187],
    'hostedOutForest (SEED)': [190], 'anchoredHostedOutForest (ANCHORED)': [190], 'DeterminedSchemes.theorem191 (MOMENT)': [191], 'joinOfSchemes (JOIN)': [192], 'IndependentSetFrames.imageOfFt (MOMENT)': [208], 'IndependentSetFrames.imageOfVariant (MOMENT)': [210], 'CriticalTypes.realisesT2 (ALMOST_ABSENT)': [209], 'HostedLeafFrames.imageOfHostedLeafFrame (MOMENT)': [178], 'withCompletePoints (Corollaries 165, 166)': [165, 166],
    'oscillating (OSCILLATING)': [71, 72, 73, 74, 83],
    'cutOffReachedByAnchor (OSCILLATING)': [147], 'anchoredMutualPair && criterionWithTies (OSCILLATING)': [92, 93, 94],
}
# (first rule that applies, the only rule of its side that applies) for the 291,968 six-point classes. For the presence
# rules the second number counts all presence rules, the late general ones (Theorems 184 to 187, 190, 191, Proposition 192,
# Theorems 208, 210, 178, Corollaries 165, 166) included; recomputed 11 December 2026 (scratch program PresenceAttrib):
# of the 648 present classes 98 rest on a single rule, 229 on two, 321 on three or more.
RULE_COUNTS = {
    'hasKernel (KERNEL)': (108154, 0), 'hasAbsentImage (TRANSFER)': (151733, 0), 'sparse (SPARSE)': (29836, 0),
    'merged (MERGED)': (311, 3), 'criticalCycle (CYCLE)': (4, 4), 'sparseSubset (SPARSE)': (851, 0), 'cutOff (CUTOFF)': (30, 0),
    'criterion(false) (CRITERION)': (101, 0), 'criterion(true) (LEAVES)': (236, 235), 'chainTie (TIE)': (16, 16),
    'twoLeafTie (TIE)': (2, 2), 'seedTie (TIE)': (4, 4), 'pairTwoLeafTie (TIE)': (1, 1), 'cutOffMissedByAnchor (CUTOFF)': (8, 8),
    'chainSourceAbsent (CUTOFF)': (2, 2), 'missedAnchorAndSeed (CUTOFF)': (1, 1), 'anchors (ANCHOR)': (51, 0), 'seed (SEED)': (24, 0),
    'outTree (SEED)': (1, 0), 'secondMoment (MOMENT)': (1, 0), 'anchoredOutSeed (ANCHORED)': (195, 0),
    'chainSeed, chainSeed5, chainSeed15831 (CHAIN)': (5, 0), 'determinedChain (MOMENT)': (2, 0), 'anchorSeed (MOMENT)': (26, 18),
    'chainWithChoice (MOMENT)': (1, 0), 'mutualPair (MOMENT)': (2, 0), 'chainWithTwoChoices (MOMENT)': (1, 1), 'treeFrame (MOMENT)': (14, 0),
    'mutualPairDoubled (MOMENT)': (1, 0), 'mutualPairBoth (MOMENT)': (1, 0), 'mutualPairTyped (MOMENT)': (1, 1),
    'mutualPairMissed (MOMENT)': (1, 0), 'threeCyclePendant (MOMENT)': (1, 1), 'trianglePendant (MOMENT)': (3, 3),
    'mutualPairMissedFourth (MOMENT)': (4, 2), 'mutualPairPendantMissed (MOMENT)': (2, 0), 'bipartitePath (MOMENT)': (1, 1),
    'coreWithLeaf (MOMENT)': (4, 4), 'outForest (SEED)': (5, 0), 'anchoredOutForest (ANCHORED)': (120, 0),
    'anchoredInStar (ANCHORED)': (61, 0), 'joinPresent (JOIN)': (3, 0), 'sourceAdded (SOURCE)': (4, 0),
    'anchorSeedSource (SOURCE)': (11, 0), 'anchorSeedSourceFree (SOURCE)': (14, 12), 'seedClass (CHAIN)': (20, 11),
    'seedClassMissed (CHAIN)': (1, 0), 'seedClassKernel (CHAIN)': (1, 1), 'seedClassAvoided (CHAIN)': (1, 1),
    'seedClassIndependentMissed (CHAIN)': (1, 1), 'seedClassInnerSet (CHAIN)': (1, 1), 'seedSplitClass (CHAIN)': (2, 1),
    'seedClassTypedAtT (CHAIN)': (5, 4), 'seedThreeLevelChain (CHAIN)': (3, 2), 'anchorSeedSplitClass (ANCHORED)': (4, 0),
    'mutualPairSeedHosts (MOMENT)': (1, 1), 'anchorSeedTwoParts (ANCHORED)': (26, 14), 'thinAnchor215 (MOMENT)': (11, 7),
    'chainSourcePresent (CHAIN)': (5, 5), 'anchorSetInSeedClass (ANCHORED)': (3, 3), 'seedTwoPartsTwoLeaves (CHAIN)': (1, 1),
    'pairRegionLeaf (MOMENT)': (1, 1), 'seedClassSharedLeaf (CHAIN)': (1, 1),
    'DeterminedSchemes.present (MOMENT)': (0, 0),   # placed last; at six points it applies only to 72 classes settled earlier
    'DeterminedSchemes.theorem191 (MOMENT)': (0, 0),
    'joinOfSchemes (JOIN)': (0, 0),
    'IndependentSetFrames.imageOfVariant (MOMENT)': (0, 0),   # placed after all others; its images with at most six points were settled earlier
    'CriticalTypes.realisesT2 (ALMOST_ABSENT)': (0, 0),   # placed last; no frame with at most six points that is not absent realises T_2
    'IndependentSetFrames.imageOfFt (MOMENT)': (0, 0),   # placed after all others; its 17 image classes with at most six points were settled earlier
    'hostedOutForest (SEED)': (0, 0), 'anchoredHostedOutForest (ANCHORED)': (0, 0),   # placed after all others; at six points they apply only to 450 classes settled earlier
    'HostedLeafFrames.imageOfHostedLeafFrame (MOMENT)': (0, 0),   # placed after all others; its images with at most six points were settled earlier
    'withCompletePoints (Corollaries 165, 166)': (0, 0),   # no six-point class reaches it
    'oscillating (OSCILLATING)': (16, None),
    'cutOffReachedByAnchor (OSCILLATING)': (8, None), 'anchoredMutualPair && criterionWithTies (OSCILLATING)': (6, None),
}


def closure(roots):
    seen, stack = set(), list(roots)
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(G[x])
    return seen


def depth(n, memo={}):
    if n in memo:
        return memo[n]
    memo[n] = 0
    memo[n] = 1 + max((depth(x) for x in G[n] if x != n), default=0)
    return memo[n]


def chain(n):
    path = [n]
    while G[path[-1]]:
        nxt = max(G[path[-1]], key=depth)
        if nxt in path:
            break
        path.append(nxt)
    return path


ALL = closure([x for r in ROOTS.values() for x in r])

def markdown():
    link = lambda n: f"[{n}](statements/{F[n][0]})"
    rows = []
    for r, roots in ROOTS.items():
        c = closure(roots); f, so = RULE_COUNTS[r]
        rows.append((f, r, roots, len(c), sum(AI[x] for x in c), so))
    rows.sort(key=lambda t: -t[0])
    imp, sol = {}, {}
    for r, roots in ROOTS.items():
        f, so = RULE_COUNTS[r]
        for x in closure(roots):
            imp[x] = imp.get(x, 0) + f
            if so:
                sol[x] = sol.get(x, 0) + so
    out = [HEADER]
    rest = sorted(set(F) - ALL)
    ai = sum(AI[x] for x in ALL)
    out.append(f"- **{len(ALL)} of the {len(F)} statements** are in the closure of the rules used for the six-point frames. "
               f"The {len(rest)} others ({', '.join(map(str, rest))}) are the logic of $ML^{{as}}$, the regularities of the axioms, "
               "the bounds on the upper limit of the six frames of Corollary 94 (which do not change a status), and results not used by the classifier.\n")
    out.append(f"- Of the {len(ALL)}, **{ai} record a referee check** by a second AI session and {len(ALL) - ai} record none.\n")
    out.append(SUMMARY)
    out.append("## The rules\n\n| Rule (status) | Statements | Six-point classes: first rule / only rule | Statements in the closure | of them refereed |\n|---|---|---|---|---|\n")
    for f, r, roots, cl, a, so in rows:
        name, st = r.split(' (')
        out.append(f"| `{name}` ({st[:-1]}) | {', '.join(link(x) for x in roots)} | {f:,} / {'–' if so is None else so} | {cl} | {a} |\n")
    out.append("\nOSCILLATING has no \"only rule\" count, since there is no rule on the other side to compare with.\n\n")
    out.append("## The statements that carry the most weight\n\nNumber of six-point classes whose first rule has the statement in its closure:\n\n| Statement | Classes | Refereed |\n|---|---|---|\n")
    for n, c in sorted(imp.items(), key=lambda t: (-t[1], t[0]))[:20]:
        out.append(f"| {KIND[n]} {link(n)}: {TITLE[n]} | {c:,} | {'yes' if AI[n] else 'no'} |\n")
    out.append("\nNumber of six-point classes that depend on the statement **alone** (their only rule has it in its closure). A mistake in one of these would change a status:\n\n| Statement | Classes | Refereed |\n|---|---|---|\n")
    for n, c in sorted(sol.items(), key=lambda t: (-t[1], t[0]))[:25]:
        out.append(f"| {KIND[n]} {link(n)}: {TITLE[n]} | {c} | {'yes' if AI[n] else 'no'} |\n")
    out.append("\n## Chains of reference\n\nThe longest chains (each step goes to the cited statement with the deepest chain below it). A proof written as changes to an earlier one has to be read with its chain:\n\n")
    for dep, n in sorted(((depth(n), n) for n in ALL), reverse=True)[:12]:
        out.append(f"- {n} (depth {dep}): " + " → ".join(link(x) for x in chain(n)) + "\n")
    out.append(TAIL)
    return ''.join(out)


HEADER = """# Dependencies of the statements

*December 2026. Generated by [scripts/statement_dependencies.py](scripts/statement_dependencies.py) (`python3 statement_dependencies.py markdown`) from the statement files; the counts of classes come from the classifier. A map for a reviewer: what the six-point classification rests on, which statements carry the most weight, and how long the chains of reference are.*

## How the map is made

- **Edges.** A statement depends on every statement cited in its statement or proof: links to statement files, and phrases such as "Theorem 93", "Lemmas 84 and 113", "Theorems 126 to 129". The introduction before the statement and the remarks are not read. A citation of a statement with a larger number counts only if that statement is a lemma (a lemma introduced for a proof is numbered after it); other forward citations are cross-references. The map **over-approximates**: a statement cited in passing in a proof counts as a dependency.
- **Roots.** Each rule of `CentralFrames.status` is attached to the statements that justify it (the table below). The transfer rule (a frame that maps onto a smaller absent frame) rests on [Lemma 9](statements/009-transfer-down.md) and on the absence results used for three to five points. The rules applied to the frame without its complete points also use [Corollary 82](statements/082-families-with-complete-points.md).
- **Counts.** For each rule: the number of six-point classes for which it is the first rule that applies, and the number for which it is the only rule of its side (absence or presence) that applies (for presence, counting the late general rules as well). A class with a single rule depends on that rule alone; a class with several stays settled if one of them fails.
- **Checks.** "Refereed" means that the file records a check by a second AI session. Statements 73 to 80 were also checked by a second AI session (README), but their files do not say so. The older statements were refereed in a separate pass in December 2026 (HISTORY step 90). **No statement has been reviewed by a person.**

## Summary

"""
SUMMARY = """- **By weight**, the classification rests on old, short, general results: the kernel theorem (108,154 classes), the transfer lemma with the absence results for three to five points (151,733), and the sparse-frame theorems (30,687). With merged hosts, critical cycles and the cut-off theorems they settle 290,919 of the 291,968 classes, and these were refereed in December 2026 (HISTORY step 90), together with the classifier rules that apply them.
- **By fragility**, the risk lies in the long tail: 98 of the 648 present classes (counting the later general rules, which cover many classes settled earlier in the chain) and all the newest absent ones rest on a single rule, often a theorem written for one or a few classes, at the end of a chain of proofs written as changes to earlier ones.

"""
TAIL = """
[Lemma 38](statements/038-set-equations.md) (a partition is a solution of the set equations) is under almost everything. The second moment of frame 215 (Theorem 45 with Lemmas 29, 30 and 46 to 49) lies under most of the second-moment proofs, through Theorems 52 and 59.

## What this suggests for a review

1. **Lemma 38 and the general absence results** (Theorem 3 with Theorem 1 and Lemma 2; Lemma 9; Theorems 17 and 50 with Lemmas 18 and 19): short and general, under almost all the classes; checking them checks most of the classification by number. Refereed in December 2026 (HISTORY step 90).
2. **The second moment of frame 215** (Lemmas 29, 30, 33, Theorem 45 with Lemmas 46 to 49) and **Theorem 52** (with Lemma 51): about 300 to 350 classes rest on them alone, through the second-moment and chain theorems built on them. Refereed in December 2026 (HISTORY step 90).
3. **The first-moment criterion** (Lemmas 65, 87, 89, Theorems 88, 90, 91): 258 classes rest on it alone; refereed by an AI session.
4. **The chain and mutual-pair second moments** (Theorem 77 with Lemma 78, Theorem 79 with Lemma 80): under most of the newer presence proofs.
5. **The single-class theorems at the end of long chains** (for example 129, 144, 158): each settles one or a few classes, so a mistake costs few classes, but they are the least checked. Theorems 155 and 158 and Corollary 160 were rewritten as self-contained proofs in December 2026 (HISTORY step 89).
"""


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'markdown':
    print(markdown(), end='')
elif __name__ == '__main__':
    print(len(ALL), 'statements in the closure of the six-point rules;', len(F) - len(ALL), 'outside')
    for r, roots in ROOTS.items():
        c = closure(roots)
        print(f'{r:55s} {str(roots):28s} closure {len(c):3d}  AI-checked only in closure: {sum(AI[x] for x in c):3d}  counts {RULE_COUNTS.get(r)}')
    users = {n: sum(1 for r in ROOTS.values() if n in closure(r)) for n in ALL}
    print('most used:', sorted(users.items(), key=lambda t: -t[1])[:25])
    print('deepest:', sorted(((depth(n), n) for n in ALL), reverse=True)[:12])
    for n in [155, 158, 161, 153, 143, 142, 151]:
        print(n, '->', chain(n))
    print('outside:', sorted(set(F) - ALL))
