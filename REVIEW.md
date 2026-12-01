# What to check, and in what order

This is a guide for a reader who wants to check the new work (November 2026) and has limited time. [README.md](README.md) says what is claimed; this file says what the claims rest on, which proofs to read first, what has been done to test them, and where they are most likely to be wrong.

**Status of everything below: not reviewed by a person.** The proofs were written by an AI assistant in conversation with the author. Each proof from statement 73 onwards was afterwards given to a second, independent AI session with the instruction to find errors, to recompute every formula, and to test the statement numerically. That is a useful filter and it found real mistakes, but it is not a review.

## 1. The claims in one table

For a finite frame $\mathcal F$ with a central point, $\mathcal F$ is *absent* if a random frame almost surely has no $\mathcal F$-partition (then $\chi_{\mathcal F}$ is almost surely valid), *present* if it almost surely has one, and *oscillating* if the probability has no limit. Classes are counted up to relabelling; $p=\tfrac12$.

| Non-central points | Classes | Absent | Present | Oscillating | Not settled |
|---|---|---|---|---|---|
| 2 | 10 | 7 | 3 | 0 | 0 |
| 3 | 104 | 92 | 12 | 0 | 0 |
| 4 | 3,044 | 2,966 | 74 | 4 | 0 |
| 5 | 291,968 | 291,290 | 646 | 30 | 2 |

The classifier ([java/](java/), `CentralFrames`) assigns each class to the first theorem whose hypotheses it satisfies. So a class is "settled" only as far as that theorem is right, and as far as the program checks its hypotheses correctly.

## 2. What rests on what

Almost everything uses one reformulation:

- [Lemma 38](thesis/statements/038-set-equations.md): clusters $(P_t)$ form an $\mathcal F$-partition iff $Z(P_t)=\bigcup_{c\in N_t}P_c$ for every $t$, where $Z(X)$ is the set of points sending no arrow into $X$. Half a page. **Read this first.**

After that the results fall into five groups that can be checked independently of each other.

| Group | Statements | What it gives | Method | Length |
|---|---|---|---|---|
| A | [88](thesis/statements/088-first-moment-criterion.md), [87](thesis/statements/087-cycles-of-absent-arrows.md) | absence for every $p$, by a condition on the arrows that a program checks; 286,025 of the absent six-point classes, 101 of them settled by nothing else | first moment (union bound) | 210 + 100 lines |
| B | [90](thesis/statements/090-criterion-with-leaves.md), [89](thesis/statements/089-capped-clusters-on-cycles.md), [91](thesis/statements/091-chain-with-hosted-point.md), [108](thesis/statements/108-jointly-forced-clusters.md), [109](thesis/statements/109-joint-pairs.md), [110](thesis/statements/110-pinned-leaves.md); [144](thesis/statements/144-merged-leaves-as-pins.md), [145](thesis/statements/145-mutual-pair-two-leaves-tie.md), [146](thesis/statements/146-cut-off-cluster-missed-by-the-anchor.md), [148](thesis/statements/148-seed-chain-with-cut-off-source.md), [151](thesis/statements/151-mutually-missed-anchor-and-seed-absent.md) | the same with a hypothesis that depends on $p$; 217 further six-point classes at $p=\tfrac12$, 5 more with jointly forced clusters, 11 more with joint pairs, 1 more with a pinned leaf and a free partner, and 22 more where gain and cost tie (Theorems 91, 106, [111](thesis/statements/111-seed-on-forced-cycles.md)); from the second round (December 2026, drafted and refereed by AI sessions, all new axioms): 2 by merged leaves as pins (144), 1 tie (145), 8 by Theorem 71 with a cluster cut off from seed and anchor (146), 2 by a seed chain with a cut-off source (148) and 1 by an anchor and a seed that miss each other (151, frames of any size, a capped union bound) | first moment | 160 + 130 + 140 lines |
| C | [93](thesis/statements/093-mutual-pair-with-anchor.md), [94](thesis/statements/094-no-limit-below-one.md), [71](thesis/statements/071-almost-absent.md), [72](thesis/statements/072-almost-absent-density.md), [73](thesis/statements/073-present-at-exceptional-sizes.md), [74](thesis/statements/074-oscillating-at-half.md), [83](thesis/statements/083-anchor-families.md), [147](thesis/statements/147-cut-off-cluster-reached-by-the-anchor.md) | frames with **no limiting probability at $p=\tfrac12$**: four with four non-central points, an infinite family, and 8 six-point classes by Theorem 147 (second round) | first moment for most sizes, second moment for the exceptional sizes | 240 lines for Theorem 73, the others short |
| D | [45](thesis/statements/045-frame-215-present.md), [52](thesis/statements/052-type-e.md), [62](thesis/statements/062-frames-30639-16239-present.md), [64](thesis/statements/064-anchor-with-seed.md), [77](thesis/statements/077-frame-30191-present.md)/[78](thesis/statements/078-coinciding-arrows-chain.md), [79](thesis/statements/079-mutual-pair-frames-present.md)/[80](thesis/statements/080-coinciding-arrows-mutual-pair.md); [112](thesis/statements/112-seed-class-and-typed-points.md), [113](thesis/statements/113-confined-covering.md), [114](thesis/statements/114-seed-class-and-a-pair.md); [115](thesis/statements/115-mutual-pair-doubled.md), [116](thesis/statements/116-coinciding-arrows-five-sets.md), [117](thesis/statements/117-mutual-pair-both-types.md), [118](thesis/statements/118-mutual-pair-and-typed-points.md), [119](thesis/statements/119-mutual-pair-with-a-point-missed-by-r.md); [120](thesis/statements/120-coinciding-arrows-three-cycle.md), [121](thesis/statements/121-three-cycle-with-pendant.md), [122](thesis/statements/122-coinciding-arrows-triangle.md), [123](thesis/statements/123-triangle-with-pendant.md); [124](thesis/statements/124-seed-class-and-a-missed-point.md), [125](thesis/statements/125-frame-15831-second-moment.md), [126](thesis/statements/126-seed-class-and-a-kernel.md), [127](thesis/statements/127-seed-class-and-an-avoided-set.md), [128](thesis/statements/128-seed-class-and-an-independent-missed-set.md), [129](thesis/statements/129-seed-with-an-independent-set-in-its-class.md); [130](thesis/statements/130-seed-with-a-split-class.md) to [141](thesis/statements/141-mutual-pair-and-seed-quadratic-margin.md); [142](thesis/statements/142-anchor-seed-two-parts.md), [143](thesis/statements/143-thin-anchor-on-frame-215.md), [149](thesis/statements/149-seed-chain-with-source.md), [150](thesis/statements/150-anchor-set-in-the-class-of-a-seed.md), [152](thesis/statements/152-coinciding-arrows-two-parts-two-leaves.md)/[153](thesis/statements/153-seed-with-two-reached-parts-and-leaves.md) | presence of single frames by a second moment; 112 and 114 are two families (20 six-point classes); 115 and 117 are Theorem 79 for two more classes, written as changes to it (117 with Lemma 116 in place of Lemma 80); 118 is a family that contains both and Theorem 79 for frame 46973, with a smaller third cluster and a simpler second moment; 119 is 118 with other sizes for one more class, and converges very slowly; 121 is a new second moment for one class (a cycle of three clusters), written out except for the far pairs, with a new and shorter treatment of the close pairs that should be read carefully; 123 does the same for three classes with a triangle, where no cluster determines the configuration; 124 is a variant of 112 for one class; 125 is a complete proof for frame 15831 (which Theorem 59 only sketched) and is the shortest self-contained example of the far/close method; 126 extends it to a class where the small set is not determined by the seed (read its close pairs carefully); 127 is 126 with one arrow turned round, which changes the device in the close pairs; 128 is the third variant (the seed avoids the small set) and 129 the fourth (the small set lies in the class of the seed); 130 to 141 were drafted in one round by separate AI sessions, each draft checked by a further session; 142, 143, 149 and 150 in a second round the same way (45 classes; 143 introduces a thin anchor of about $\log_2L$ points, and its first draft overcounted partitions; in 150 the referee corrected the event $E_*$; 153 with Lemma 152 settles 16121311, and its referee corrected a sentence on overlapping failures that also stood in Theorem 138); Theorem 139 (14 classes) and the new lemmas 134 and 137 and the lemma inside 133 matter most | second moment over seeds | 200 to 270 lines each for 77 and 79 |
| E | [10](thesis/statements/010-anchor-construction.md), [36](thesis/statements/036-frame-319-present.md), [39](thesis/statements/039-in-seeds.md)–[44](thesis/statements/044-precise-link.md), [58](thesis/statements/058-anchored-out-seed.md)–[61](thesis/statements/061-frame-40703-present.md), [84](thesis/statements/084-covering-general-constant.md)–[86](thesis/statements/086-anchored-in-stars.md) | presence of families, for every $p$ | explicit constructions with covering lemmas | 70 to 90 lines each for 85 and 86 |

The older absence results (kernel, transfer, sparse frames, merged hosts, critical cycles: statements 3 to 27, 50; and the single-shape first-moment theorems 66 to 70, 75, 76) settle most classes by number. They are not listed as a group because group A re-proves most of them by a different argument: Theorem 88 holds for 3 of 7, 72 of 92, 2,755 of 2,966 and 286,025 of 291,253 absent classes at the four sizes. So checking group A checks most of the absence side at once.

## 3. Suggested order

### First: group A (Theorem 88 with Lemma 87)

*Why first.* It is self-contained (it uses nothing but the definition of a partition), elementary (a union bound, binomial sums, and one calculus lemma), it holds for every $p$, and it carries the largest number of classes.

*What to check.*

1. Section 1 of the proof: the gap in the cluster sizes. Is it legitimate to sum over $M+1$ thresholds and over all sets $S$ of small clusters?
2. Section 2: the three necessary conditions and their independence.
3. Section 3: the excluded sets, in particular (E3), which is where the gap is used, and the notion of a *forced* cluster.
4. Section 5: the crude bound. The claim is that a quadratic form is negative on a box whose side may be a power of $\log n$; the proof reduces this to finitely many corner values.
5. Lemma 87 and section 6: clusters on a cycle of absent arrows, where the number of choices and the cost of the absent arrows cancel to leading order.

*What has been done.* Four rounds of checking by independent AI sessions as the theorem grew. Each recomputed the proof and wrote the criterion again from the statement; the last two compared their program with the classifier on every division of every class with up to six points (18 million) with no disagreement. The criterion holds for none of the 604 classes that other theorems show to be present or oscillating, and for none of the frames satisfying a presence rule in random samples of 200,000 to 400,000 frames with seven and with eight points.

*Where it could be wrong.* The test "never holds for a present frame" would catch a criterion that is too generous only where the presence theorems reach. A shared misunderstanding in statement and program would not show in the comparison of programs. And the theorem was found by experiment: its hypotheses were adjusted until they worked, which is how one finds a true statement and also how one fits a false one.

### Second: group C (the oscillating frames)

*Why second.* It is the most surprising claim: for the uniform distribution, some formulae $\chi_{\mathcal F}$ are neither almost surely valid nor almost surely refuted, already for frames with four non-central points. It also has the smallest margins.

*What to check.* [Theorem 71](thesis/statements/071-almost-absent.md) (the probability tends to $0$ along sizes of density $1$) is a first-moment bound and short. [Theorem 73](thesis/statements/073-present-at-exceptional-sizes.md) (the probability tends to $1$ along the other sizes) is a second-moment argument of 240 lines with the same plan as [Theorem 64](thesis/statements/064-anchor-with-seed.md); the difference is that the expected number of configurations is only a power of $\log n$, so the estimates of the overlapping pairs have no room. [Corollary 74](thesis/statements/074-oscillating-at-half.md) puts the two together.

*What has been done.* One round of independent checking for Theorem 73 (four imprecisions found and corrected, no error). An exact computation and a simulation ([oscillating_frames_sim.py](thesis/scripts/oscillating_frames_sim.py)); at the sizes that can be simulated the expected number of configurations is below $1$, so the simulation tests the formulas, not the limit.

*A second case.* [Theorem 93](thesis/statements/093-mutual-pair-with-anchor.md) and [Corollary 94](thesis/statements/094-no-limit-below-one.md) give six six-point frames without a limiting probability whose probability at the exceptional sizes is at least a positive constant but, by the numbers, does not approach $1$. The proof is a second moment at an expected number of order $1$, written as changes to Theorem 79; a reader has to carry the changes through, and every error term has to be small in absolute terms. This is the newest and least tested claim in the repository.

*Where it could be wrong.* In the second moment of Theorem 73. If it fails, the four frames (and the family of Theorem 83) are not oscillating but "absent along a set of sizes of density $1$, unknown elsewhere". Theorem 71 does not depend on it.

### Third: group B (Theorem 90 with Lemma 89)

Only section 6 differs from Theorem 88, but it has five kinds of bookkeeping (leaves, pins, capped leaves, tied leaves, merged leaves) and the hypothesis depends on $p$. Three of the four rounds of checking were about this part. The comparison (S) of gains and costs is exact at $p=\tfrac12$ only in the sense that the classifier evaluates it in floating point with a tolerance; the checking sessions evaluated it in exact arithmetic and agreed.

[Theorem 91](thesis/statements/091-chain-with-hosted-point.md) belongs here too. It treats one shape where gain and cost in (S) are equal, and gets absence from the powers of $\log n$: the bound is $C/\sqrt{\log n}$. A sign error in a power of $\log n$ would turn "absent" into "unknown", so its claim (three Stirling factors $K^{-1/2}$ against one factor $L$) is the thing to check; the exact sum was evaluated up to $n=2^{640}$ and falls like $(\log n)^{-3/2}$.

[Theorem 92](thesis/statements/092-ties-almost-absent.md) says what a tie gives in general: absence outside a set of sizes of density $0$. It is short, and rests on an addendum to Lemma 89. It covers the four five-point frames of Theorem 71 (group C) by a different proof, which is a check on both.

[Theorem 108](thesis/statements/108-jointly-forced-clusters.md) adds two roles to Theorem 90, both from the size of the large clusters: a leaf capped because a large cluster sends no arrow into it (it then counts as a capped index of Lemma 89), and a paid point that is *jointly forced* with such a leaf, which must have more than any fixed number $J$ of points because the more than $B'$ points of the large cluster must all hit it. The new parts are the enlarged gap constant (it grows with $J$) and the treatment of the "thin" configurations; they settle five classes. [Theorem 109](thesis/statements/109-joint-pairs.md) goes one step further: when both clusters of such a pair are capped, the gap (now with thresholds $B_{j+1}\approx L^{4}B_j^{4}$) forces their sizes to lie between a large multiple of $\log\log n$ and $L$ and to add up to nearly $L$, so an absent arrow between them costs more than any power of $n$; a core point with several capped leaves is bounded by a multinomial count. Its addendum lets Theorems 91, 92 and 106 use these sets; that is how two more classes become ties of Theorem 91. [Theorem 110](thesis/statements/110-pinned-leaves.md) adds a leaf that must send an arrow into every point of a paid cluster (it absorbs the forcing only up to the weight $2^{-|P_u|}$, so its core point costs $n^{|P_u|}$, paid by one absent arrow of the paid cluster; a crude bound replaces Lemma 87 for that cycle), and a point of a joint pair that needs no role. [Theorem 111](thesis/statements/111-seed-on-forced-cycles.md) is a tie of the kind of Theorem 91: three forced clusters on cycles give $K^{-3/2}$ at the best positions of $n$, and a seed without a loop that two of them must reach is shown to contribute only a bounded factor (Step 1 there); the thing to check is the bound on the cross terms $2^{-Q}$ in Step 3, which is what keeps the sum from being a power of $\log n$ as in Lemma 87.

### Fourth: group D (second moments for single frames)

These decide the last frames with three and four non-central points. They are long, each has its own sizes and constants, and several have margins of a few hundredths in an exponent ([Theorem 77](thesis/statements/077-frame-30191-present.md) lists its margins in its last remarks). Their conclusions take effect only for sizes far beyond anything that can be computed, so no numerical experiment supports the limit; the scripts ([frame215_expected.py](thesis/scripts/frame215_expected.py), [frame30191_expected.py](thesis/scripts/frame30191_expected.py), [mutual_pair_frames.py](thesis/scripts/mutual_pair_frames.py), [lemma78_check.py](thesis/scripts/lemma78_check.py)) check the exact expected numbers and the combinatorial lemmas. If one of these proofs fails, one frame (and the classes that map onto it or contain it with complete points) moves from "present" to "open"; nothing else depends on them.

Theorems [112](thesis/statements/112-seed-class-and-typed-points.md) and [114](thesis/statements/114-seed-class-and-a-pair.md) are of a simpler kind: the second moment is that of [Theorem 55](thesis/statements/055-frame-221-every-p.md) (a) for a seed whose class has a prescribed size, with other sizes, and everything after it is a construction that works with probability near $1$. The points to check are that Theorem 55's step 3 really applies with those sizes, the bookkeeping of which arrows have been looked at, and [Lemma 113](thesis/statements/113-confined-covering.md), a self-contained second moment for a rare event (a covering set whose missing points all lie in a set of $n^{0.79}$ points), with the condition $\beta<\frac14$. A simulation of one class of Theorem 112 found partitions, but rarely at the sizes reached; nothing can be simulated for Theorem 114.

### Also: joins

[Lemma 100](thesis/statements/100-join-lemma.md) (joins of present frames, via Harris's inequality) and [Lemma 101/Theorem 101](thesis/statements/101-three-joins-present.md) are short and self-contained; the point to check is the claim that every condition tying the two parts together asks for arrows to be present (step 2 of Lemma 100).

### Fifth: group E (constructions)

Explicit constructions, for every $p$, with constants that are towers of exponentials ([Theorem 85](thesis/statements/085-out-forests.md) says so in its remarks). They cannot be simulated. The anchor construction ([Lemma 10](thesis/statements/010-anchor-construction.md)) and the early seed theorems were simulated at small sizes ([anchored_frames_sim.py](thesis/scripts/anchored_frames_sim.py), [chain_frames_sim.py](thesis/scripts/chain_frames_sim.py), [anchor_seed_sim.py](thesis/scripts/anchor_seed_sim.py)).

## 4. Kinds of evidence, and what each does not show

| Evidence | Where | What it does not show |
|---|---|---|
| Independent AI session recomputes a proof | statements 73 to 90 | that a person would accept the proof; two sessions of the same model can share a blind spot |
| Independent re-implementation of a hypothesis | Theorems 88, 90 | that the hypothesis implies the conclusion |
| No class satisfies a rule for absence and a rule for presence (unit test, all classes up to six points) | all rules of the classifier | anything about classes that only one side reaches |
| Exact expected numbers of partitions or configurations | scripts, `FirstMoment`, the thesis programs | existence: a large expected number is compatible with absence (frame 29951), and the limits are far beyond computable sizes |
| Simulation with a direct test of the definition of a partition | constructions and anchors at $n\le$ a few hundred | the limit |
| `FirstMoment` values for the unsettled six-point classes | [six-point-bounds.txt](thesis/six-point-bounds.txt) | it is a numerical evaluation with a single size threshold, not a bound; it was wrong once ([HISTORY.md](HISTORY.md), corrections) |

## 5. Known weak points

- **Reversed forecasts.** [HISTORY.md](HISTORY.md) records several confident statements that were later reversed (frame 30139 "absent", the open six-point frames "mostly present", a rule "not worth a lemma"). The proofs were not affected, but the commentary around them should be read with that in mind.
- **Proofs written as changes to other proofs.** Listed in the README under "How fully the proofs are written out". Groups A and B and Theorems 71 and 73 are written out in full; Theorem 83 is written as changes to Theorems 64 and 73.
- **Bounds that hold only for astronomically large $n$.** Most of group D and all of group E.
- **Only $p=\tfrac12$** for the classification. Theorem 88 and the constructions of group E hold for every $p$; Theorem 90, groups C and D are for $p=\tfrac12$ or for ranges of $p$ stated in each file.
- **The logic side is barely touched.** [thesis/logic.md](thesis/logic.md) and statements 95 to 98 draw the elementary consequences (the finite frames of $ML^{as}$; several almost sure logics; the conjectured axiomatisation is not finite; finite axiomatisability of $ML^{as}$ would make absence decidable). One point to check against the thesis: $\chi_{\mathcal F}$ is read with $\mathbf A=\Box\Box$, and Lemma 3.26 of the thesis then needs frames that are 2-step complete (any two points, equal or not, joined by a path of length exactly two), not merely of diameter 2 as stated there. They are short and worth a logician's five minutes, in particular the claim that $ML^{as}$ and the logic of validity at almost all sizes differ. Nothing addresses derivability, completeness or the conjecture of Goranko (2020).

## 6. What need not be read

[HISTORY.md](HISTORY.md) (the order in which things were found), [thesis/classification.md](thesis/classification.md) and the frame-size narratives (tables and examples; no proofs), the Java sources (the hypotheses they check are stated in the theorems), and the original thesis files in `thesis/original/`.
