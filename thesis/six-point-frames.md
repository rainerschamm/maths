# Six-point frames

*Written in November 2026. It is not part of the 2002 thesis and has not been reviewed by anyone else. This document continues [five-point-frames.md](five-point-frames.md). It records what the theorems say about the frames with six points, and what is left. Two theorems were proved for it: [Theorem 85](statements/085-out-forests.md) and [Theorem 86](statements/086-anchored-in-stars.md).*

## Setting

A six-point frame with a central point has five non-central points and 25 possible arrows among them: $2^{25}$ frames in **291,968 classes** up to relabelling. `CentralFrames` lists them all and classifies each by the first rule that applies ([classification.md](classification.md) has the rules). As for five points, the classification is for $p=\tfrac12$.

## The answer so far

| Status | Classes | By |
|---|---|---|
| absent | 291,290 | a kernel (108,154); a map onto a smaller absent frame (151,733); the sparse-frame theorem (30,687); merged hosts (311); critical cycles (4); Theorems [66](statements/066-cut-off-piece.md) and [67](statements/067-cut-off-cluster.md) (30); the first-moment criterion where nothing else applies: [Theorem 88](statements/088-first-moment-criterion.md), every $p$ (101), [Theorem 90](statements/090-criterion-with-leaves.md), $p=\tfrac12$ (217), [Theorem 108](statements/108-jointly-forced-clusters.md), $p=\tfrac12$ (5), [Theorem 109](statements/109-joint-pairs.md), $p=\tfrac12$ (11), [Theorem 110](statements/110-pinned-leaves.md), $p=\tfrac12$ (1), [Theorem 91](statements/091-chain-with-hosted-point.md), $p=\tfrac12$ (16), [Theorem 106](statements/106-two-leaves-tie.md), $p=\tfrac12$ (2), and [Theorem 111](statements/111-seed-on-forced-cycles.md), $p=\tfrac12$ (4); and, after the second round of December 2026, [Theorem 144](statements/144-merged-leaves-as-pins.md) (2, counted under Theorem 90's leaves), [Theorem 145](statements/145-mutual-pair-two-leaves-tie.md) (1, a tie), [Theorem 146](statements/146-cut-off-cluster-missed-by-the-anchor.md) (8), [Theorem 148](statements/148-seed-chain-with-cut-off-source.md) (2) and [Theorem 151](statements/151-mutually-missed-anchor-and-seed-absent.md) (1) |
| present | 648 | the anchor construction (51); the seed theorems, [Corollary 82](statements/082-families-with-complete-points.md) for frame 40703, and out-forests, [Theorem 85](statements/085-out-forests.md) (a) (30); an anchor with an out-seed, with an out-forest ([Theorem 85](statements/085-out-forests.md) (b)) or with an in-star frame ([Theorem 86](statements/086-anchored-in-stars.md)) (376); type E, [Corollary 82](statements/082-families-with-complete-points.md) and [Theorem 83](statements/083-anchor-families.md) (a) (32); joins, [Theorem 101](statements/101-three-joins-present.md) (3); an added source, [Theorem 103](statements/103-adding-a-source.md) (4); frame 16119775, [Theorem 104](statements/104-frame-16119775-present.md) (1); tree frames, [Corollary 105](statements/105-tree-frames.md) (14; all also satisfy Theorems [184](statements/184-plain-determined-schemes.md) to [187](statements/187-tiny-hosted-points.md)); an anchor with a seed and a source, [Theorem 107](statements/107-anchor-seed-source.md) (11; contained in [Theorem 139](statements/139-anchor-seed-source-without-arrow-to-anchor.md)); a seed without a loop with a class of prescribed size, [Theorem 59](statements/059-chains.md) with a complete point (5), [Theorem 112](statements/112-seed-class-and-typed-points.md) (6) and [Theorem 114](statements/114-seed-class-and-a-pair.md) (14) [Theorem 124](statements/124-seed-class-and-a-missed-point.md) (1), [Theorem 126](statements/126-seed-class-and-a-kernel.md) (1), [Theorem 127](statements/127-seed-class-and-an-avoided-set.md) (1), [Theorem 128](statements/128-seed-class-and-an-independent-missed-set.md) (1) and [Theorem 129](statements/129-seed-with-an-independent-set-in-its-class.md) (1); frame 46973 with a doubled point, [Theorem 115](statements/115-mutual-pair-doubled.md) (1); frames 46973 and 40699 combined, [Theorem 117](statements/117-mutual-pair-both-types.md) (1); a mutual pair with typed further points, [Theorem 118](statements/118-mutual-pair-and-typed-points.md) (1; it also covers the last two); frame 46973 with a point that only $r$ misses, [Theorem 119](statements/119-mutual-pair-with-a-point-missed-by-r.md) (1); a cycle of three absent arrows with a hosted point, [Theorem 121](statements/121-three-cycle-with-pendant.md) (1); a triangle of absent arrows with a hosted point, [Theorem 123](statements/123-triangle-with-pendant.md) (3); one round of Theorems [130](statements/130-seed-with-a-split-class.md) to [141](statements/141-mutual-pair-and-seed-quadratic-margin.md) (40: 2, 4, 5, 3, 2, 1, 4, 14, 4 and 1 by Theorems 130, 131, 132, 133, 135, 136, 138, 139, 140, 141; the four of Theorem 140 also satisfy Theorem 142, which contains it); and [Theorem 142](statements/142-anchor-seed-two-parts.md) (26), [Theorem 143](statements/143-thin-anchor-on-frame-215.md) (11), [Theorem 149](statements/149-seed-chain-with-source.md) (5), [Theorem 150](statements/150-anchor-set-in-the-class-of-a-seed.md) (3), [Theorem 153](statements/153-seed-with-two-reached-parts-and-leaves.md) (1), [Theorem 155](statements/155-frame-40699-with-a-leaf.md) (1), [Theorem 158](statements/158-seed-class-shared-leaf.md) (1) |
| oscillating (no limiting probability) | 30 | [Theorem 83](statements/083-anchor-families.md) (b) (16: upper limit $1$); [Theorem 147](statements/147-cut-off-cluster-reached-by-the-anchor.md) (8: upper limit $1$); [Corollary 94](statements/094-no-limit-below-one.md) (6: upper limit exactly $0.0860$, [Theorem 161](statements/161-poisson-limit.md)) |
| absent at almost all sizes only | 0 | the 16 classes that had only [Theorem 71](statements/071-almost-absent.md) are now absent (8, Theorem 146) or oscillating (8, Theorem 147) |
| open | 0 | |

The 31,403 absent classes that have no kernel and no smaller absent image are minimal: by [Corollary 12](statements/012-minimal-absent-frames.md) each gives an axiom that does not follow from the others.

By the number $f$ of missing arrows among the non-central points:

| $f$ | absent | present | oscillating | Theorem 71 only | open |
|---|---|---|---|---|---|
| 0 | 0 | 1 | 0 | 0 | 0 |
| 1 | 1 | 1 | 0 | 0 | 0 |
| 2 | 4 | 5 | 0 | 0 | 0 |
| 3 | 19 | 17 | 0 | 0 | 0 |
| 4 | 95 | 62 | 0 | 0 | 0 |
| 5 | 397 | 151 | 1 | 0 | 0 |
| 6 | 1514 | 171 | 7 | 0 | 0 |
| 7 | 4223 | 139 | 12 | 0 | 0 |
| 8 | 9543 | 75 | 8 | 0 | 0 |
| 9 | 17849 | 23 | 2 | 0 | 0 |
| 10 | 28370 | 3 | 0 | 0 | 0 |
| 11 | 38486 | 0 | 0 | 0 | 0 |
| 12–25 | 190789 | 0 | 0 | 0 | 0 |
| **all** | **291290** | **648** | **30** | **0** | **0** |

So 99.75% of the classes are absent, and the classification is complete: no class is open.

## What makes this list trustworthy

- **The rules are those of the theorems**, which are stated for frames of any size (the kernel, transfer, sparse, merged, cycle, anchor, seed and anchored rules, [Corollary 82](statements/082-families-with-complete-points.md), [Theorem 83](statements/083-anchor-families.md), [Theorem 85](statements/085-out-forests.md), [Theorem 86](statements/086-anchored-in-stars.md), [Theorem 88](statements/088-first-moment-criterion.md) and [Theorem 90](statements/090-criterion-with-leaves.md)), or for particular five-point frames with complete points added.
- **No conflict.** For all 291,968 classes it was checked that no frame satisfies both a rule for absence and a rule for presence, and that no oscillating frame satisfies either. This is a unit test. A conflict would mean that one of the general theorems is wrong. The criterion of Theorems 88 and 90 is the strongest such test so far: it holds for 286,882 of the 291,290 absent classes (286,817 for Theorem 90 as first written; 286,882 with Theorems 108, 109, 110 and 144, recounted 11 December 2026) and for none of the 678 present or oscillating ones; nor for any present frame in random samples of 200,000 frames with seven and with eight points.
- **The transfer rule** is computed from the quotients of a frame (the divisions of its points into blocks that respect the arrows), which is equivalent to trying all maps onto all smaller absent frames. For three, four and five points it gives exactly the earlier counts.
- **Theorems 66 and 67** were written with the constant $\lambda=\frac9{10}$ of five-point frames. For six points $\lambda=\frac{11}{12}$, and the proofs apply as they stand, because a cluster with at least $\frac{11}{12}L$ points has at least $\frac9{10}L$.

None of this makes the underlying theorems more reviewed than they were.

## The classes that are not settled

They were listed, with their absent arrows, in `six-point-open.txt` (`CentralFrames 6 open`; removed when empty, the last version with content is in git history, commit 5b8d988). After the second round of December 2026 ("Second round: Theorems 142 to 151" below) none remains: 16121311 was settled just after the round, by Theorem 153, and 16121695 and 20904703 by the two-stage proofs of Theorems 158 and 155. The rest of this section describes the 70 that were unsettled before that round, as they were then.

**The 16 classes with Theorem 71 only** (now absent by Theorem 146 or oscillating by Theorem 147) (34 before Theorem 90, which shows eighteen of them to be absent) have a seed $s$ without a loop whose class contains a point that is cut off from the cluster that everybody reaches. For the 16 oscillating ones the remaining points fit [Theorem 83](statements/083-anchor-families.md); for these they do not, and the second moment of [Theorem 73](statements/073-present-at-exceptional-sizes.md) would have to be redone.

**The 54 open classes (before the second round).** Some features:

- 40 have exactly one point with a host, 10 have two, and 4 have none.
- 2 have loops everywhere, 23 have one point without a loop, 29 have two.
- Removing one point at a time gives five-point frames, all of which are classified. Before Theorems 88 and 90, when 505 classes were open, this was counted: for 261 of the 505, every such frame that is not absent is present by a *construction* (the anchor construction, a seed theorem, or an anchor with an out-seed). For 214 there were both construction and second-moment frames among them, for 28 an oscillating one, and for 2 only second-moment frames.

So the typical open six-point frame is not a second-moment frame of five points with one more point. An earlier assessment (in the README and in `classification.md`) guessed the opposite, from a sample; the full list corrected it. A second guess, that most open frames are present and only lack a construction, was also wrong: see the first-moment values below.

### What has been done

The first list of open classes had 691 entries. Its largest group, 220 classes, consisted of a point with a host on top of one of three five-point anchor frames: a chain (one point misses a second, which misses a third); one point missed by two others; and two clusters with no arrows between them.

- [Theorem 85](statements/085-out-forests.md) (out-forests). A frame is present, for every $p$, if every non-central point has a loop, each is missed by at most one other, and no point is its own ancestor; and also if one further point with a host is added, with any arrows to the rest. The clusters are built from the roots down, with [Lemma 84](statements/084-covering-general-constant.md) at every point that has children. It contains Theorems 36, 41, 58 and 61, and settles 125 classes, among them the chains.
- [Theorem 86](statements/086-anchored-in-stars.md) (in-star frames next to an anchor). A frame is present, for every $p$, if a point with a host is added to a frame in which every point has a loop, every point misses at most one other, and a point that is missed misses nobody. The cluster of a missed point is chosen so that every point *outside the pools of the points that miss it* sends an arrow into it; then the points that send none lie where the anchor needs them. It settles 61 classes, among them "one point missed by two others".

### What is left, by the hosted point

For the open classes that have a point with a host, remove that point (the natural anchor) and look at what remains:

**The 40 open classes with exactly one hosted point** (the column "Open now" is as before the second round; the last column says what settled them since):

| What remains | Open now | Remarks |
|---|---|---|
| an absent five-point frame | 0 | All 25 classes that were here are now present: 20839933, 20840189 and 20840317 by [Theorem 123](statements/123-triangle-with-pendant.md), 25017853 by [Theorem 121](statements/121-three-cycle-with-pendant.md), 20446973 by [Theorem 119](statements/119-mutual-pair-with-a-point-missed-by-r.md), 24625019 by [Theorem 115](statements/115-mutual-pair-doubled.md), 20905711 by [Theorem 117](statements/117-mutual-pair-both-types.md), 20445039 by [Theorem 118](statements/118-mutual-pair-and-typed-points.md), and 17 by Theorems [112](statements/112-seed-class-and-typed-points.md) (6) and [114](statements/114-seed-class-and-a-pair.md) (11): see "A seed without a loop and its class" below |
| frame 30591 (frame 215 with a further point) | 22 | all now settled: 20 present by [Theorem 142](statements/142-anchor-seed-two-parts.md), 16236157 and 4126639 absent by [Theorem 144](statements/144-merged-leaves-as-pins.md) |
| frame 16255 | 7 | all now settled: 3667631 and 8246779 absent by [Theorem 148](statements/148-seed-chain-with-cut-off-source.md), the other five present by [Theorem 149](statements/149-seed-chain-with-source.md) (eight more are present by [Theorem 139](statements/139-anchor-seed-source-without-arrow-to-anchor.md)); the 16 classes with Theorem 71 only were also of this kind (Theorems 146 and 147) |
| frame 30207 (frame 215 with a complete point) | 11 | all present by [Theorem 143](statements/143-thin-anchor-on-frame-215.md) (a thin anchor) |
| frame 30719 | 0 | all five present by [Theorem 132](statements/132-frame-15831-with-typed-points.md) |
| frame 46975: two clusters with no arrows between them, and a third that misses one of them | 0 | all four present by [Theorem 131](statements/131-mutual-pair-with-a-missed-fourth-point.md) |
| frame 30655: an in-seed *without a loop*, its class, and a point that misses the class (frame 221 with a complete point) | 0 | all three present by [Theorem 133](statements/133-three-level-chain.md) |

**The 10 open classes with two hosted points.** The remainder depends on which of the two is removed:

| The two remainders | Open now | Classes |
|---|---|---|
| frame 30655 and an absent frame | 0 | All eight classes that were here are present; see "Classes with a second, small independent set" below: 8109821 by [Theorem 129](statements/129-seed-with-an-independent-set-in-its-class.md); 8109819 by [Theorem 128](statements/128-seed-class-and-an-independent-missed-set.md); 8252919 by [Theorem 126](statements/126-seed-class-and-a-kernel.md); 16117239 by [Theorem 127](statements/127-seed-class-and-an-avoided-set.md); 8371963 by [Theorem 124](statements/124-seed-class-and-a-missed-point.md); 16113403, 16121595 and 16244475 by Theorem 114.) |
| frames 14207 and 30591 | 4 | 3382775, 3534331, 7712251, 7728635: present by Theorem 142 |
| frames 16255 and 46975 | 2 | 3530231 absent by [Theorem 151](statements/151-mutually-missed-anchor-and-seed-absent.md), 8232443 present by [Theorem 150](statements/150-anchor-set-in-the-class-of-a-seed.md) (4054519 and 8248827 present by Theorem 139) |
| frames 30591 and 46975 | 0 | all four present by [Theorem 140](statements/140-anchor-seed-split-class.md) |
| frames 14207 and 16255 | 1 | 3657211 present by Theorem 150 (3792375, 7847613 present by Theorem 139) |
| frames 16255 and 30591 | 1 | 7978487 present by Theorem 142 (3923447, 8252923 present by Theorem 139) |
| frames 30719 and 46975 | 0 | 7724535 present by [Theorem 141](statements/141-mutual-pair-and-seed-quadratic-margin.md), 16113143 by [Theorem 130](statements/130-seed-with-a-split-class.md) |
| frames 14207 and 30719 | 1 | 3665403 present by Theorem 150 |
| frames 30591 and 30719 | 1 | 8109559 present by Theorem 142 |
| frame 30655 both ways | 0 | 16236283 present by Theorem 130 |

The 4 classes without a hosted point are 16121311, 16121695 (seed classes), 18841591 and 20904703 (mutual pairs); 18841591 is absent by [Theorem 145](statements/145-mutual-pair-two-leaves-tie.md) (a tie), and the other three are the classes still open. 20904703 was thought to be absent, but its capped expected number grows once an unjustified restriction is removed ([class20904703_capped.py](scripts/class20904703_capped.py)); the other seven of that group are present by Theorems 136 and 138 and Theorem 135.

*Earlier counts.* Before Theorems 88 and 90, with 505 classes open and each class with two hosted points counted in one row only, the rows were: an absent remainder 157, frame 30655 97, frame 46975 88, frame 30207 52, the other anchor frames (30591, 16255, 30719, 14207) 89, and 22 without a hosted point. Of these, Theorems [88](statements/088-first-moment-criterion.md) and [90](statements/090-criterion-with-leaves.md) settled 119, 61, 78 and 30 in the first four rows, [Theorem 91](statements/091-chain-with-hosted-point.md) 6 on frame 30655 and 8 on frame 30207, and [Corollary 94](statements/094-no-limit-below-one.md) shows 6 on frame 46975 to have no limiting probability. The counts in the two tables above are of the current list.

**Why a seed without a loop is different.** In [Theorem 86](statements/086-anchored-in-stars.md) the cluster of a seed is chosen thin by Lemma 84, among the subsets of a set of $KL$ points. An independent set cannot be found that way (a subset of $KL$ points is independent with probability $q^{\rho^{2}}$), so the cluster $S$ of a seed without a loop is a typical independent set, and its class $C=Z(S)\setminus S$, and the set $B=Z(C)$ in frame 30655, are typical too: they fall on all sides of an anchor. If the anchor is a single point $v$, every point of $S$, $C$ and $B$ must have the prescribed arrow to $v$, and must receive none from $v$ where $y$ has no arrow to its point. With $\sigma_s,\sigma_c,\sigma_b\in\{1,2\}$ counting these conditions, the expected number of such configurations has exponent

$$
\ln2+\Phi_1(\gamma)-(\sigma_s+\sigma_c+\sigma_b)\ln2\ \le\ (3-\sigma_s-\sigma_c-\sigma_b)\ln2\ \le\ 0,
$$

with equality only if $y$ has arrows to $s$, $c$ and $b$ and the lattice has the point $2$. So with a single-point anchor these 97 frames are at best borderline, like the frames of [Theorem 76](statements/076-class-feeding-two-clusters.md). They may still be present with a larger cluster for the hosted point; in the 97 classes the arrows between that point and the others take almost every possible form, and each form would need its own analysis. This estimate is a first-moment heuristic, not a proof of anything.

## A seed without a loop and its class

In 17 of the 25 classes whose remainder was absent, the point with a host is not an anchor. It is the *class* $c$ of a seed $s$ without a loop: $c$ is the only other point with no arrow to $s$, so $P_c=Z(P_s)\setminus P_s$. Without $c$ the seed is a kernel, which is why the remainder is absent. With $c$, these are frames of the kind of frame 30139 in [Theorem 59](statements/059-chains.md): an independent set $S$ whose class $C$ has a prescribed number of points (a fraction of $\log_2n$) is not rare, and the other clusters are cut out of the *pools* of points with given arrows to and from $C$. A pool has between $n^{0.2}$ and nearly $n$ points.

- [Theorem 112](statements/112-seed-class-and-typed-points.md): every further point differs from a complete point only in its arrows to and from $c$ (four *types*), except that one of them may receive no arrow from $s$; and one of them misses $c$ without being otherwise special (its cluster takes all the points that send no arrow into $C$ and are not needed elsewhere). Present for $p=\tfrac12$, for any number of points. It contains frames 221, 30139, 30203 and 16253, and settles six classes: 16047863, 16048119, 16113399, 16121591, 8370043, 8372091.
- [Theorem 114](statements/114-seed-class-and-a-pair.md): the same, with one absent arrow $a\to b$ among the further points. Now $P_a$ must be exactly the set of points that send no arrow into $P_b$, and it must lie in the pool of $a$. A typical set $P_b$ is missed mostly by points outside that pool. [Lemma 113](statements/113-confined-covering.md) shows, by a second moment, that some set of the right size is missed only by points of the pool: one candidate has probability about $2^{-0.4L^{2}}$, and there are about $2^{0.8L^{2}}$ candidates. It settles 14 classes, one for each pair of types of $a$ and $b$ except two that were known: 16045815, 16046071, 16047991, 16054263, 16111351, 16111607, 16113271, 16113403, 16119543, 16121463, 16121595, 16242423, 16242679, 16244475.

The first-moment values of these 20 classes grow fast. Without the point that takes the rest of $Z(C)$ the frames are absent (213, 29883, 29951).

## A triangle with a pendant point: four classes, all present

Four classes were left of the 25 whose remainder without the hosted point is absent: 20839933, 20840189, 20840317 and 25017853. In each, $y_1$ is a host for $y_2$, all loops are present, and among $y_2,\dots,y_5$ four arrows are absent, which as an undirected graph form a triangle $y_3y_4y_5$ with $y_2$ attached to one of its points. By [Lemma 38](statements/038-set-equations.md):

| Class | absent among $y_2..y_5$ | the equations ($Z(P_2)=P_1$ and $Z(P_1)=\emptyset$ in all four) |
|---|---|---|
| 20839933 | 43 53 54 25 | $Z(P_3)=P_4\cup P_5$, $Z(P_4)=P_5$, $Z(P_5)=P_2$ |
| 20840189 | 43 53 54 24 | $Z(P_3)=P_4\cup P_5$, $Z(P_4)=P_5\cup P_2$, $Z(P_5)=\emptyset$ |
| 20840317 | 43 53 54 23 | $Z(P_3)=P_4\cup P_5\cup P_2$, $Z(P_4)=P_5$, $Z(P_5)=\emptyset$ |
| 25017853 | 43 54 35 25 | $Z(P_3)=P_4$, $Z(P_4)=P_5$, $Z(P_5)=P_2\cup P_3$ |

The three clusters of the triangle must have about $\log_2n$ points. (An earlier version of this section said the same of $P_2$. That was wrong: $P_2$ must be small, but it may have, say, $0.9\log_2n$ points, and then $P_1=Z(P_2)$ is large and needs no attention. Theorem 121 uses this.) With all four near $\log_2n$, four sets and four absent arrows balance exactly as in [Theorem 79](statements/079-mutual-pair-frames-present.md), and a cluster that is the union of two others can be divided in about $4^{L}$ ways. The exact expected number of such configurations (`scripts/triangle_pendant_expected.py`) is the same for the four classes, and grows at every position of $n$ that was computed:

| $L$ | 32 to 33 | 64 to 65 | 128 to 129 | 256 to 257 |
|---|---|---|---|---|
| $\ln E$ (smallest to largest of 8 positions) | 23.9 to 28.5 | 58.7 to 70.1 | 129.3 to 155.7 | 282.7 to 329.0 |
| divided by $L$ | 0.74 to 0.87 | 0.91 to 1.08 | 1.01 to 1.21 | 1.10 to 1.28 |

So these were candidates for presence by a second moment of the kind of Theorem 79, not for absence. (The table is for the sizes with the largest expected number; the proofs below use other sizes, with $P_2$ smaller.) **25017853 is present** ([Theorem 121](statements/121-three-cycle-with-pendant.md), with [Lemma 120](statements/120-coinciding-arrows-three-cycle.md)). There the absent arrows of the triangle form a cycle, and the cluster $P_3$ determines all the others ($P_4=Z(P_3)$, $P_5=Z(P_4)$, $P_2=Z(P_5)\setminus P_3$), as $R$ does in Theorem 79. The proof is a second moment over the configurations $(P_3,P_4,P_5,P_2)$ with $|P_2|=0.9\log_2n$; two configurations interfere when the second is close to the first or to the first turned by one or two steps along the cycle, and one count of arrows covers all three cases. **20839933, 20840189 and 20840317 are present** ([Theorem 123](statements/123-triangle-with-pendant.md), with [Lemma 122](statements/122-coinciding-arrows-triangle.md)). There the triangle is not a cycle and no single cluster determines the others. That turned out not to matter: a triangle that is not a cycle cannot be mapped onto itself except by the identity, so the only dangerous second configurations are those close to the first in all three sets, and for them every new point has more than $\frac78\log_2n$ arrows that must be absent and are not already absent for the first configuration. In two of the three classes the cluster $P_5$ must be missed by nobody although it has only about $\log_2n$ points, which costs a factor between $n^{-2}$ and $n^{-1}$; the number of ways of dividing the other clusters outweighs it.

## Classes with a second, small independent set

Of the five open classes with two hosted points whose remainders are frame 30655 and an absent frame, one is present: 8371963 ([Theorem 124](statements/124-seed-class-and-a-missed-point.md)) is the frame of Theorem 112 with a point $r$ that the seed misses, and one further point that misses $r$; the cluster of that point takes the points that send no arrow into $P_r$, so $P_r$ can be small. The other four are now present as well (Theorems [126](statements/126-seed-class-and-a-kernel.md), [127](statements/127-seed-class-and-an-avoided-set.md), [128](statements/128-seed-class-and-an-independent-missed-set.md) and [129](statements/129-seed-with-an-independent-set-in-its-class.md)). The first look at the four (written before the proofs; the last column describes what a partition needs, not how it is obtained):

| Class | absent arrows | what a partition needs besides a seed without a loop and its class |
|---|---|---|
| 8109819 | 13 24 35 44 54 55 | as 8371963, but $P_r$ must be independent: an independent set of about $\log_2L$ points among the points that receive no arrow from $S$, into which every point of $C$ and of $Z(C)$ sends an arrow |
| 8109821 | 12 24 35 44 54 55 | the seed is $P_4$; its class is $P_2\cup P_5$, where $P_5$ is independent with about $\log_2L$ points and receives an arrow from every point of $P_4$, $P_2$ and $P_1=Z(P_2)$ |
| 8252919 | 14 25 33 43 54 55 | the seed is $P_3$ with class $P_4$; $Z(P_4)=P_1\cup P_5$ where $P_5$ is independent and every point of $P_1$ sends an arrow into it: $P_5$ is a kernel of the frame induced on $Z(P_4)$ |
| 16117239 | 14 25 33 43 45 55 | the seed is $P_3$ with class $P_4$; $P_5$ is independent, receives no arrow from $P_4$, and no point misses both $P_4$ and $P_5$ |

In each, the second independent set has only about $\log_2L$ to $2\log_2L$ points, and for a given seed the expected number of suitable sets is a power of $L$ (positive or negative) or about $1/\sqrt{\log L}$, not close to $1$. So "given the seed, the rest works with probability near $1$" fails, and the second moment has to be taken over configurations that include the small set. That is the situation of frame 15831, whose second moment is now written out in full ([Theorem 125](statements/125-frame-15831-second-moment.md)). The first-moment values of all four grow (`six-point-bounds.txt`), so they are candidates for presence, not for absence.

**8252919 is present** (Theorem 126). The proof is that of Theorem 125 with a configuration (seed, class, kernel). Two things are different. The kernel $T$ is taken with $2\log_2L+2$ points inside a set $Z(C)$ of $2L$ to $4L$ points; such a set is very unlikely for a given seed (about $e^{-c\log^{2}L}$), which costs only a power of $L$ in the exponent of the expected number. And $T$ is not determined by the seed, so two configurations can differ in $T$ alone; for the pairs of configurations with nearly the same seed the second kernel is kept explicit, each of its new points has about $n$ choices and must send no arrow into the class or into the kernel, which leaves a factor $2/L$ for each. **16117239 is present** (Theorem 127). It is 8252919 with the arrow between the class point and the small set turned round: the class sends no arrow into $T$. The sizes and the expected number are the same. In the close pairs the arrows that cost now begin in the class of the second seed, which is summed out and not a fixed set; so the requirements that every point sends an arrow into $C$ or $T$ are dropped for all points before the count (they have probability near $1$ as a whole), and what remains says nothing about those arrows.

**8109819 is present** (Theorem 128). Here the small set $T$ must receive no arrow from the seed. The row for this class in the table above asked for such a set *for a given seed*, with all of $C$ and $Z(C)$ sending arrows into it, and found thin margins; that was the wrong question. With $T$ in the configuration (about $2\log_2L$ points, no point missing both $C$ and $T$) the proof is that of Theorem 127, and simpler in one place, since the conditions on $T$ involve the seed and not the class.

**8109821 is present** (Theorem 129). The seed is $P_4$ and its class is $P_2\cup P_5$, where $P_5$ is the small independent set and $P_2$ has about $\log_2n$ points; the seed determines the class but not how it is divided. The proof is that of Theorem 128. The cheapest change of a configuration is to exchange a point of $P_5$ for a point of $P_2$; it leaves a factor $1/L$.

So all four classes of the table are settled by one method: a second moment over configurations (seed, class, small independent set) in which no point misses both the class and the small set, with sizes $L-\log_2L$, $L-\log_2L$ and $2\log_2L$; the expected number is $e^{1.25L-C\log^{2}L}$ in each, and exceeds $1$ from about $L=98$.

## One round of 40 classes: Theorems 130 to 141

These were drafted in parallel by separate AI sessions, one group of open classes each, and every draft was checked by a further session before it was taken in (see HISTORY step 84). All 40 classes are present; each theorem is a variant of an earlier construction.

| Theorem | Idea | Classes |
|---|---|---|
| [130](statements/130-seed-with-a-split-class.md) | a seed whose class is split into parts by size; only the patterns of missed parts that have a free point occur | 16236283, 16113143 |
| [131](statements/131-mutual-pair-with-a-missed-fourth-point.md) | Theorem 79's mutual pair, a fourth point $v$ and a fifth point that misses $v$; $Z(T)$ of typical size, or a small independent $V$ | 24625021, 20905723, 8255343, 16119663 |
| [132](statements/132-frame-15831-with-typed-points.md) | frames 15831 and 30653 with further points cut out of pools at the third cluster | 3667887, 4128687, 8252911, 16242555, 16244603 |
| [133](statements/133-three-level-chain.md) | a seed, its class, a third level $T=Z(C)$ of about $L$ points and a small fourth set; a new lemma on coinciding arrows | 8255407, 16119727, 16242685 |
| [135](statements/135-mutual-pair-pendant-missed.md), [Lemma 134](statements/134-coinciding-arrows-pendant-missed.md) | a mutual pair with a point that only one cluster misses (a fifth set of the configuration) | 20446943, 20905949 |
| [136](statements/136-bipartite-path.md) | a path of absent arrows from two sources; the expected number is $2^{\Theta(L^{2})}$ and every pair of configurations shares at most $\frac45$ of its forbidden arrows | 20971231 |
| [138](statements/138-core-with-leaf.md), [Lemma 137](statements/137-coinciding-arrows-core-with-leaf.md) | the mirror images of Theorems 121 and 123: a triangle or 3-cycle, a cluster hit by all, and its leaf (the whole set of points without an arrow from it) | 20839903, 20840159, 20840287, 20905943 |
| [139](statements/139-anchor-seed-source-without-arrow-to-anchor.md) | Theorem 107 without the arrow from the source to the anchor | 4054519, 8248827, 3792119, 3792375, 3923191, 3923447, 4054263, 4062587, 7845551, 7847613, 8248699, 8252795, 8252923, 8256891 |
| [140](statements/140-anchor-seed-split-class.md) | an anchor that splits the class of a seed into a part that sends to it and a part with no arrows to or from it | 7708151, 8232439, 16096759, 16113147 |
| [141](statements/141-mutual-pair-and-seed-quadratic-margin.md) | a mutual pair, a seed and two hosts, with sizes proportional to $L$; the expected number is $2^{\Theta(L^{2})}$ and one bound on the common forbidden arrows covers all pairs of configurations | 7724535 (and 8248827, 16113147 again) |

Classes of the round that were **not** settled (all but 20904703, 16121311 and 16121695 were settled in the second round, below):

- 18841591, 20904703 (no hosted point) and 3530231 (two hosted points): every construction tried has a falling expected number of configurations; they look absent, at least at almost all sizes. Not proved. (For 18841591, frame 40699 with its last point doubled, a first count that treated the divisions of one set between the two doubled points as separate configurations was wrong.)
- 16121311, 16121695: seed classes in which the seed determines neither the division of its class nor a further cluster; the counts of configurations grow. A proof would need the machinery of Theorems 126 to 129 together with leaves.
- 8232443: a single-point anchor gives a falling count; an anchor of a few points gives about $e^{1.2L}$, but its second moment is not written.

## Second round: Theorems 142 to 151

The same procedure as the first round (HISTORY step 85): drafts by separate AI sessions, each checked by a further, independent session before it was taken in. 51 classes were settled: 45 present, 14 absent (all new axioms) and 8 oscillating; the 16 classes that had only Theorem 71 are among them.

| Theorem | Status | Idea | Classes |
|---|---|---|---|
| [142](statements/142-anchor-seed-two-parts.md) | present | an anchor with a seed whose class has two parts, told apart by their arrows to and from the anchor (or twins, divided by a fixed rule) | 3382775, 3398895, 3534331, 3601839, 3602351, 3923183, 7712111, 7712251, 7716087, 7728495, 7728635, 7978231, 7978487, 8101111, 8109559, 8166903, 8232183, 8240375, 8252783, 8363255, 16102907, 16111099, 16113019, 16117103, 16119291, 16121211 |
| [143](statements/143-thin-anchor-on-frame-215.md) | present | frame 215 with a complete point and a *thin anchor*: the hosted point gets a cluster of about $\log_2L$ points, which makes the requirements into it cheap | 8370167, 8108023, 16056315, 16052207, 16119805, 16119741, 16121341, 8109791, 8187887, 16121725, 8371934 |
| [144](statements/144-merged-leaves-as-pins.md) | absent | Theorem 90: merged leaves that all send an arrow to a paid cluster pin it | 16236157, 4126639 |
| [145](statements/145-mutual-pair-two-leaves-tie.md) | absent (tie) | Theorem 106 with the head replaced by a mutual pair | 18841591 |
| [146](statements/146-cut-off-cluster-missed-by-the-anchor.md) | absent | Theorem 71 with a cluster that neither the seed nor the anchor reaches: the exceptional sizes disappear | 3259631, 3276015, 3529975, 3538167, 3657071, 3800303, 8232315, 8363387 |
| [147](statements/147-cut-off-cluster-reached-by-the-anchor.md) | oscillating | Theorem 73 with a cluster that the seed does not reach; upper limit $1$ | 3398903, 3407095, 3661047, 3669239, 7978223, 7994607, 8240507, 8369661 |
| [148](statements/148-seed-chain-with-cut-off-source.md) | absent | a seed, the points that miss its class, and a source cut off from them | 3667631, 8246779 |
| [149](statements/149-seed-chain-with-source.md) | present | a seed, its class, a set $T=Z(C)$ of three points, and a source | 4128559, 8250863, 8251375, 8254971, 8371837 |
| [150](statements/150-anchor-set-in-the-class-of-a-seed.md) | present | an anchor of three points inside the class of a seed | 3657211, 8232443, 3665403 |
| [151](statements/151-mutually-missed-anchor-and-seed-absent.md) | absent (any size) | an anchor and a seed with no arrows between them, and a cluster that both miss; the existence of that cluster is capped at probability $1$ | 3530231 |
| [153](statements/153-seed-with-two-reached-parts-and-leaves.md), [Lemma 152](statements/152-coinciding-arrows-two-parts-two-leaves.md) | present | a seed whose class has two parts that everybody reaches, each with a leaf; the class divided by the order of the points, each leaf the whole region of its part | 16121311 |
| [155](statements/155-frame-40699-with-a-leaf.md), [Lemma 154](statements/154-subset-of-a-region-with-a-leaf.md) | present | frame 40699 with a leaf below its last cluster; two stages: cores $(R,Q,T,D)$ with the whole region $D$, then a subset $V$ of $D$ with its whole leaf, joined by Markov's inequality | 20904703 |
| [158](statements/158-seed-class-shared-leaf.md), Lemmas [156](statements/156-coinciding-arrows-seed-class-region.md), [157](statements/157-completions-inside-a-region.md) | present | a seed, its class and the region of the class as a core; then a subset $T$ of the region with its derived set and leaf, by a second moment given the core | 16121695 |

A further refereed construction (an anchor that splits the class of a seed by its arrows) covers ten classes that are all in Theorem 142; it is not taken in as a theorem.

The classes that were still open after this round, all settled since (16121311 by Theorem 153, 20904703 by Theorem 155, 16121695 by Theorem 158):

- **20904703** (24 31 42 53 54, all loops), now present by Theorem 155. Not absent, as was thought: the capped expected number grows ([class20904703_capped.py](scripts/class20904703_capped.py)). The difficulty is that one cluster ($V=P_3$, a subset of the points that receive no arrow from $T=P_5$) is not determined by the rest of the configuration.
- **16121311**, **16121695** (seed classes, $y_5$ without a loop): the seed determines neither the division of its class nor a leaf; the counts grow. 16121311 is now present by Theorem 153. For 16121695 every choice that makes the configuration determined by the seed has exponent at most $0$; the growth comes only from the many subsets $P_3$ of one region $R$ of about $1.5L$ points. Theorem 158 counts cores $(S,C,R)$ and then shows by a second moment over the subsets of $R$ (Lemma 157) that one of them works.

## The first-moment criterion

[Theorem 88](statements/088-first-moment-criterion.md) is a condition on the arrows of a frame under which the frame is absent, for every $p$; [Theorem 90](statements/090-criterion-with-leaves.md) extends its last part, with a condition that depends on $p$. Both consider every way of calling some clusters *small* (at most a power of $\log n$ points) and the others *large*, and ask that each way is impossible or outweighed:

- **Impossible:** two large clusters without an arrow between them; no large cluster with arrows to and from all small ones; or a large cluster without an arrow to or from a *forced* small cluster. A small cluster $P_t$ is forced when a point that receives arrows from all small clusters and sends arrows into all of them but $P_t$ has no cluster to go to; then $P_t$ must have about $L$ points.
- **Outweighed, crudely:** a small cluster with $k$ points can be chosen in $n^{k}$ ways, and an absent arrow between clusters with $k$ and $k'$ points costs $q^{kk'}$. The condition is that the cost wins by a factor $q^{L^{2}/2}$ whatever the sizes, which is a statement about a quadratic form at finitely many points. A cluster with one absent arrow to a forced cluster (a *pendant*, typically the host) is paid for exactly by the forcing of that cluster.
- **Outweighed, sharply:** (in Theorem 88 only cycles, pendants and paid clusters without pins; the leaves and pins are Theorem 90) some forced clusters, the *core*, lie on cycles of absent arrows, where count and cost cancel to leading order and a power of $\log n$ is left ([Lemma 87](statements/087-cycles-of-absent-arrows.md)). Every other small cluster has a role.
  - A *paid* cluster has $e\ge2$ absent arrows to forced clusters; each of its points costs a factor $n^{-(e-1)}$. In addition, every forced cluster with an arrow *to* it (a *pin*) must send that arrow from each of its about $L$ points; for a single-point cluster and $p=\tfrac12$ that is another factor $1/n$ per pin.
  - A *pendant* hangs by one absent arrow on a forced cluster outside the core and is paid for exactly by its forcing.
  - A *leaf* hangs by one absent arrow on a core cluster. With $d\ge1$ further absent arrows it uses up the fraction $q^{d}$ of the forcing of that cluster, which then costs a factor $n^{\log_{1/q}(1/(1-q^{d}))}$. If the leaf is forced and a second forced cluster hangs on it (a *chain*), or if the leaf is forced and has an absent arrow to a paid cluster (a *tied* leaf), the cost is at most $n^{\log_{1/q}4}$, which is $n^{2}$ for $p=\tfrac12$ ([Lemma 89](statements/089-capped-clusters-on-cycles.md)); in the second case the absent arrow still counts for the paid cluster.

  The gains of the paid clusters must exceed the costs of the leaves. This comparison depends on $p$; the classifier makes it for $p=\tfrac12$.

The criterion holds for 286,817 of the 291,272 absent six-point classes of the time (Theorem 88 alone for 286,025), with [Theorem 108](statements/108-jointly-forced-clusters.md) for 286,833, with [Theorem 109](statements/109-joint-pairs.md) for 286,858, with [Theorem 110](statements/110-pinned-leaves.md) for 286,874, and with [Theorem 144](statements/144-merged-leaves-as-pins.md) for 286,882 of the 291,290 absent classes now (recounted 11 December 2026; the criterion holds for no class that is not absent); 335 of them are settled by nothing else. Of the 335, 101 are settled by Theorem 88 and are absent for every $p$, 217 need Theorem 90, 5 need Theorem 108, 11 need Theorem 109 and 1 needs Theorem 110. The 306 come from four of the groups of the table above, and eighteen of them had Theorem 71 only. The criterion holds for none of the 678 classes that other theorems show to be present or oscillating.

The chain deserves a remark. A cluster without a loop, a second that misses it and a third that misses the second is frame 221, which is present: a random frame has about $n^{1.8}$ to $n^{2}$ such chains. In the six-point classes built on it, the point with a host must be a single point with no arrows to or from two of the three clusters, or receiving an arrow from every point of them; each such condition costs a factor $1/n$, and three or more of them outweigh the chains.

## First-moment values for the classes still unsettled

`FirstMoment` (in `java/`) evaluates the main terms of the sum in the proof of Theorem 88 numerically, for any frame at $p=\tfrac12$: small clusters have at most $1.3L+6$ points, their sizes are summed over exactly, every other point must fit some large cluster, and each large cluster must find enough points. The divisions that Theorem 88 excludes are left out. This is not a bound in the strict sense (the theorem needs a gap between small and large sizes to exclude them, the program has one threshold), and a large value means nothing, because the sum counts choices that further conditions would rule out: for the absent frame 29951 it grows, for the reason explained in [Theorem 76](statements/076-class-feeding-two-clusters.md).

**Checks of the program.** For the five-point frames of Theorems [70](statements/070-cut-off-chain.md) and [75](statements/075-isolated-pair-independent-exception.md) the value is about $10^{-3}$ and falls. For the five-point oscillating frames it is between $0.1$ and $0.5$. For no class with five or six points that a theorem shows to be present is it below $1$ (checked with the first version of the program; the corrected version can only give larger values).

**The result** for the 70 unsettled classes, at $n=2^{12},2^{16},2^{20},2^{24}$ (`six-point-bounds.txt`, in git history, commit 5b8d988 and earlier; `scripts/six_point_bounds_summary.py`):

| | open (54) | Theorem 71 only (16) |
|---|---|---|
| below $0.1$ and falling | **0** | 0 |
| growing slowly (below $10^{4}$ at $n=2^{24}$) | 8 | 0 |
| growing fast | 46 | 16 |

*How the numbers moved.* The first version of the program left out every division in which a small cluster has no arrow to a large one, which is justified only when the small cluster is forced. With it, 349 of the then 539 unsettled classes had a falling value. The corrected program shows 14 of them as growing. Of the other 335, 306 are now proved absent (292 by Theorems 88 and 90, 14 by Theorem 91), 6 have no limiting probability (Corollary 94), and 23 are left. Theorems 88 and 90 also settle 26 classes whose value was not falling (12 of them by merged leaves, see below): a large value means nothing, because the program has a single threshold between small and large clusters.

## Frame 16119775: exact counts

One of the 19 host-free open classes (absent arrows 21 32 43 45 55): frame 30191 with a source $y_1$ that only $y_2$ misses, where $y_2$ plays the cluster $D$ of [Theorem 77](statements/077-frame-30191-present.md). [Lemma 103](statements/103-adding-a-source.md) does not apply because $D$ has about $L$ points in that proof, too many to leave room for the new cluster. A partition is a chain $S$, $C=Z(S)\setminus S$, $P_3$, $P_2$, $P_1$, each cluster inside the set of points that receive no arrow from the previous one and reached by every other point; the last can be taken maximal. Each step of the chain is break-even to leading order, so the outcome is decided by smaller terms.

`scripts/frame16119775_expected.py` computes, under the usual independence approximation, the expected number of partitions and a *capped* count, $\sum_S P(S,C\text{ ok})\min\big(1,\sum_{P_3}P(P_3\text{ ok})\min(1,E[\#P_2\mid R_3])\big)$, which bounds the probability of a partition from above. Natural logarithms, minimum and maximum over 8 positions of $n$ in a period of $L=\log_2n$:

| $L$ | 16 | 32 | 48 | 64 | 96 | 128 |
|---|---|---|---|---|---|---|
| expected number | $-6.1$ to $-5.2$ | $-2.3$ to $2.2$ | $3.1$ to $11.2$ | $8.2$ to $21.2$ | $20.0$ to $41.4$ | $31.8$ to $61.9$ |
| capped count | $-7.9$ to $-6.4$ | $-6.1$ to $-3.3$ | $-3.0$ to $0.6$ | $1.0$ to $4.8$ | $8.3$ to $13.9$ | $14.2$ to $23.0$ |

Both grow like a power of $n$ at every position (the capped count like $n^{0.11}$ to $n^{0.18}$ at $L=128$), so the first moment gives no evidence of absence. The largest terms have the shape of the configurations of Theorem 77: about $L-\log_2(2L)$ points in $S$, a set $B$ of points receiving no arrow from $C$ that is about one and a half times its expected size, and a set $R_3$ of non-receivers of $P_3$ more than twice its expected size, with about one chain per such seed. This pointed to presence, and the second-moment argument has now been carried out: [Theorem 104](statements/104-frame-16119775-present.md) (frame 16119775 is present at $p=\tfrac12$). (A growing count is not proof of presence; see the remarks on frame 215 with an anchor, which turned out absent.)

## Frames 16118783 and 16241663: exact counts

The two open tree frames that fail condition (C2) of [Theorem 105](statements/105-tree-frames.md). In both, a cluster $X$ (the cluster of $y_3$) must leave room for two leaf clusters $P_1,P_2$: both lie in the set $R$ of points that receive no arrow from $X$, and every point outside $X$ sends an arrow into each. In 16118783, $X$ is chosen inside the non-receivers of the root cluster; in 16241663, $X$ is the root cluster, determined by the seed.

`scripts/two_leaves_expected.py` computes the expected number of partitions and the capped count $\sum P(\text{seed part ok})\min\big(1,\sum_XP(X\text{ ok})\min(1,E[\#(P_1,P_2)\mid R])\big)$, an upper bound for the probability of a partition under the usual independence approximation. Natural logarithms, minimum and maximum over 8 positions of $n$ in a period of $L=\log_2n$:

| $L$ | 16 | 32 | 64 | 96 | 128 | 192 |
|---|---|---|---|---|---|---|
| 16118783, expected number | $41$ to $45$ | $80$ to $84$ | $162$ to $168$ | $241$ to $256$ | $320$ to $343$ | $477$ to $519$ |
| 16118783, capped count | $-11.6$ to $-10.4$ | $-17.6$ to $-12.3$ | $-28.3$ to $-13.7$ | $-37.2$ to $-14.6$ | $-47.4$ to $-15.6$ | $-68.5$ to $-16.2$ |
| 16241663, capped count | $-11.6$ to $-10.4$ | $-17.5$ to $-12.3$ | $-28.1$ to $-13.6$ | $-37.1$ to $-14.5$ | $-46.9$ to $-15.6$ | $-68.1$ to $-16.1$ |

(The expected numbers of the two frames agree to the digits shown.) The expected number grows like $n^{2.5}$: a seed that has one suitable $R$ has very many pairs $(P_1,P_2)$ in it. The capped count falls at every position: like a power of $n$ at most positions (about $n^{-0.33}$ at the worst), and at the best positions only like a power of $\log n$ (the maximum over 32 positions is $-13.7$ at $L=64$ and $-15.2$ at $L=128$, roughly $L^{-2}$). So both frames are **probably absent** (now proved: [Theorem 106](statements/106-two-leaves-tie.md)), with the slow, position-dependent decay of the ties of Theorems 91 and 92: two leaves need a region of about $2L$ points, which the cluster $X$ provides only if it is reached at a cost that just balances the choices. This is evidence, not a proof; the absence rules of the classifier (in particular the criterion of [Theorem 90](statements/090-criterion-with-leaves.md) with ties) do not reach them.

## The largest remaining group: a hosted point with two parents

The largest group of open classes with one shape has 13 members (8257011, 8369917, 8370167, 8370173, 8372091, 16056315, 16119805, 16121463, 16121591, 16121725, 16242679, 16242685, 16244603): one seed, a point $y$ with a host $h$ and one further parent $a$, two roots. The natural construction is an anchor: $P_y=\{v\}$, $P_h$ the points that send no arrow to $v$ (except $P_a$), and every other cluster inside a half or a quarter of the points fixed by its arrows to and from $v$. Restricting a cluster to a half costs nothing by itself (the sizes adjust), but a cluster that is determined exactly (all non-senders into its child) must have *all* its members in its half, which costs $e^{-(1-d)mL}$, against the gain $n$ from the choice of $v$.

`scripts/anchored_tree_check.py` evaluates this as an exponent model when the frame without $y$ and $h$ is a tree frame ([Theorem 105](statements/105-tree-frames.md)). It is consistent with all known cases of the same shape with five points: it is positive only for frames already proved present (15227, 16251, 30167, 30205, 30685, 30703), and negative for all absent and oscillating ones (it is also negative for some present frames, which are present by other constructions, so a negative value decides nothing). On the 13 classes:

- positive: 8369917 ($+0.27$) and 8370173 ($+0.51$). The second is frame 30205 of [Theorem 64](statements/064-anchor-with-seed.md) with a source missed only by the seed; [Lemma 103](statements/103-adding-a-source.md) does not apply directly, because the new cluster must lie among the senders to $v$ and so has only about $U/2$ candidates, less than $(1+\delta)L$ at some positions; a version of Theorem 64 with a larger window for $U$ should give it;
- negative: 8370167, 16056315, 16119805 ($-0.53$), 16121725 ($-1.05$), 16242685 ($-0.18$);
- not of this shape (the frame without $y$ and $h$ is not a tree frame): the other six.

8370173 is now proved present ([Theorem 107](statements/107-anchor-seed-source.md): Theorem 64 with a source missed by the seed, the new cluster taken as all its candidates with a prescribed size), together with four further classes of the same form (4193527, 8370109, 3931383, 3931639); and 8369917 by the same theorem extended to $y\not\to z$, together with five further classes (8369839, 8371901, 4062455, 3800311, 3800567). No proof has been written for the others, except that 8372091, 16121463, 16121591 and 16242679 are now present by Theorems 112 and 114 (a seed without a loop and its class, above): in them the "host" construction was the wrong one.

## The open classes with a falling first-moment value

Of the 150 classes that were open before [Theorem 108](statements/108-jointly-forced-clusters.md), 23 had a first-moment value (`six-point-bounds.txt`, sizes up to $L=24$) that is small and falling. For each of them the criterion of Theorems 88 and 90 fails for exactly one or two sets $S$:

- 15 fail only for a set of three points (for example $\{y_3,y_4,y_5\}$ with $y_5$ forced and a mutual pair $y_4\leftrightarrow y_5$, as in 7847675), and three more (7728631, 8101627, 8363771) also for a set of four;
- 1 (8109757) fails for $\{y_2,y_4,y_5\}$;
- 4 (8189935, 8255215, 8257011, 8371927, all with the same first-moment values) fail for a set of four points, three of them forced and the seed not: the seed's parent is a root whose cluster can be large, so the seed may be tiny, and the three forced clusters form a chain in which the last must avoid the arrows of the other two.

For the last four the exact first moment of that case is a tie, but one that goes the way of absence: its largest value over the positions of $n$ is $e^{-13.8}$, $e^{-16.0}$, $e^{-18.1}$, $e^{-20.4}$, $e^{-22.4}$ at $L=32,64,128,256,512$ (`scripts/group_d_expected.py`), and all four are absent by [Theorem 111](statements/111-seed-on-forced-cycles.md), with a bound $C/(\log n)^{3/2}$. (An earlier version of this paragraph said that the sum rises at one position of $n$, $\ln$ $-4.2$, $-3.3$, $-2.1$ at $L=64,128,256$; that computation was not kept and was wrong.)

**The sums for the uncovered sets alone.** `FirstMoment` with `-Dfirstmoment.uncovered=true -Dfirstmoment.masks=true` sums only the sets $S$ that the criterion leaves uncovered, one line per set (named by its large clusters). Over eight positions of $n$ in each period, near $L=32,64,96$, the largest value of $\log_{10}$ of the sum (8255215, 8257011 and 8371927 have the same values as 8189935 in `six-point-bounds.txt` and were not rerun):

| Classes | Uncovered set (large clusters) | $L\approx32$ | $L\approx64$ | $L\approx96$ | Rate |
|---|---|---|---|---|---|
| 7847675, 16105211 | $\{1,2\}$ | $-9.0$ | $-18.5$ | $-28.1$ | $n^{-1.0}$ |
| 7978747, 8101371 | $\{1,2\}$ | $-10.0$ | $-19.4$ | $-29.1$ | $n^{-1.0}$ |
| 8240891 | $\{1,2\}$ | $-8.7$ | $-18.2$ | $-27.8$ | $n^{-1.0}$ |
| 3923451 | $\{1,2\}$ | $-13.3$ | $-26.7$ | $-40.2$ | $n^{-1.4}$ |
| 7577083, 7712247, 7839483, 8232699 | $\{1,2\}$ | $-15.9$ | $-29.2$ | $-42.4$ | $n^{-1.4}$ |
| 3534327, 7716603, 16097019 | $\{1,2\}$ | $-24.0$ | $-46.6$ | $-69.1$ | $n^{-2.35}$ |
| 3796471, 7843579 | $\{1,2\}$ | $-158$ | $-739$ | $-1771$ | faster than any power |
| 8109757 | $\{1,3\}$ | $-103$ | $-486$ | $-1174$ | faster than any power |
| 7728631 | $\{1,2\}$; $\{1\}$ | $-10.0$; $-17.8$ | $-19.4$; $-36.3$ | $-29.1$; $-55.6$ | $n^{-1.0}$; $n^{-2.0}$ |
| 8101627, 8363771 | $\{1,2\}$; $\{2\}$ | $-6.6$; $-3.7$ | $-11.6$; $-4.2$ | $-15.6$; $-4.4$ | $n^{-0.45}$; slow |
| 8189935 (group D) | $\{1\}$ | $-6.0$ | $-7.0$ | $-7.5$ | slow |

So 17 classes look absent with room to spare (five of them, 7577083, 7716603, 7839483, 7843579 and 7847675, are now proved absent by [Theorem 108](statements/108-jointly-forced-clusters.md); eleven more by [Theorem 109](statements/109-joint-pairs.md), and 7728631 by [Theorem 110](statements/110-pinned-leaves.md)): every uncovered set falls like a power of $n$ at every position, and the smallest rate is $n^{-1}$. The smallest value over the positions falls much faster in every class, so a slow fall of the largest value at a single position is the sign of a tie. In 8101627 and 8363771 the four-point set (small $y_1,y_3,y_4,y_5$) is a tie of that kind, and so is the seed set of group D; the largest value falls only by a factor 3 to 5 from $L=32$ to $96$, like a power of $L$. 8101627 and 8363771 are now proved absent: their four-point set satisfies Theorem 91, and their three-point set is settled by Theorem 109 (its addendum lets Theorem 91 use it). The four group D classes are absent by [Theorem 111](statements/111-seed-on-forced-cycles.md), a tie of the kind of Theorem 91. All of this is numerical: `FirstMoment` uses one threshold between small and large clusters and does not bound the medium sizes, which is the gap that Theorem 88 closes with its crude bounds.

(Before this, `FirstMoment` computed the factor $W^N$ in double precision with $W$ within about $2^{-L}$ of 1, which rounds to 1 from about $L=50$ on; it now sums the deficit $1-W$ as positive terms. The values for $L\le48$, and so `six-point-bounds.txt`, are unchanged.)

## The ties

In 26 classes the only obstacle was a division in which the costs of Theorem 90 *equal* the gains. The powers of $n$ cancel, and what happens depends on the powers of $\log n$ and on the position of $n$. Three behaviours were found.

| Classes | Shape | Exact expected number at the best sizes, $L\approx20,\dots,640$ | Result |
|---|---|---|---|
| 14 | a chain (a cluster without a loop, a second that misses it, a third that misses the second) and a hosted point tied to all three | $1.7\times10^{-3}$ falling to $1.1\times10^{-5}$, like $L^{-3/2}$ | **absent** ([Theorem 91](statements/091-chain-with-hosted-point.md)) |
| 6 | two clusters without arrows between them, a forced cluster hanging on one of them, and a hosted point tied to all three (class 16103279) | $0.049,\ 0.039,\ 0.046,\ 0.054,\ 0.061,\ 0.067$, and $0.085$ at $L\approx40960$: apparently approaching a constant near $0.09$ | **no limiting probability**: it tends to $0$ at almost all sizes ([Theorem 92](statements/092-ties-almost-absent.md)) and is at least a positive constant at infinitely many ([Theorem 93](statements/093-mutual-pair-with-anchor.md), [Corollary 94](statements/094-no-limit-below-one.md)); the upper limit is $1-e^{-0.0899}=0.0860$ ([Theorem 161](statements/161-poisson-limit.md)) |
| 6 | equality without a chain or tied leaf | the numerical value, maximised over a period, falls like a power of $n$ for all six | at first open; now **absent**: two by [Theorem 106](statements/106-two-leaves-tie.md) and four by [Theorem 111](statements/111-seed-on-forced-cycles.md), ties decided by powers of $\log n$ |

For comparison, the four oscillating five-point frames are ties of the same kind (they satisfy Theorem 92), and their expected number at the best sizes grows like $0.18\sqrt L$.

The middle row is the interesting one. Theorem 93 proves, by a second moment at an expected number of order $1$, that at suitable sizes a partition exists with probability at least a constant $c_*>0$. So these six frames have no limiting probability. [Theorem 159](statements/159-upper-limit-below-one.md) bounds the first moment with its constant over all partitions: at sizes $n=2^{q+1}(q+a\sqrt q)$ only one kind of configuration counts, its expected number tends to $\lambda(a)=\varphi(a)^2\Phi(a)$, and so the upper limit is at most $\lambda^*=\max_a\lambda(a)=0.0899$ (at $a^*=0.307$; the values $0.05$ to $0.085$ computed earlier approach it slowly, like $\log q/\sqrt q$). [Corollary 160](statements/160-upper-limit-lower-bound.md) redoes Theorem 93's second moment to the constant and gives at least $\lambda^*/(1+\lambda^*)=0.08247\ldots$. So the upper limit is strictly between $0$ and $1$, a kind of behaviour not seen before in this work. [Theorem 161](statements/161-poisson-limit.md) proves the Poisson limit: the event of a configuration depends only on the arrows that end in its points, so the events of disjoint configurations are independent and the Chen–Stein method applies with pairs only. The upper limit is exactly $1-e^{-\lambda^*}=0.0860$, every value in $[0,0.0860]$ is a limit point, and when a partition exists it is almost always unique. Five further classes satisfy Theorem 93 but not Theorem 92; they are still open, but they are not absent.

**Why the 23 others with a falling value are not reached.** Besides the six ties of the last row: in most of them two clusters are not forced singly, but their sizes must add up to about $L$. A rule for this in the crude part settled three classes and was left out; the others would need it in the sharp part.

## Presence: what the open classes would need

A census of the 197 open classes, looking for ways to reduce them to frames that are already known to be present.

- **No reduction by interchangeable points.** 155 classes have no two points with the same arrows to and from all others. In 24 classes two points are interchangeable and joined by all four arrows, and merging them gives a frame that is present (20) or oscillating (4). But in the known partitions of those frames the cluster concerned has about $\log n$ points, so it cannot simply be divided in two as in [Lemma 81](statements/081-adding-complete-points.md); the construction would have to be redone with two such clusters.
- **By the frame that remains without the hosted point** (the table above): 40 on frame 30591 and 14 on frame 30207, which are both frame 215 with a further point; 34 on 16255, 8 on 30719, 7 on 14207; 30 on 30655; 4 on 46975; 38 where the remainder is absent; 22 without a hosted point.
- **Frame 215 with an anchor: the expected number misleads.** For class 3382511 (absent arrows 15 24 25 34 35 44 45 53 54 55) the natural configuration is: a single point $v$ for the hosted point; an independent set $S$ with no arrows to or from $v$, into which every in-neighbour of $v$ sends an arrow; and a division of the other points that send no arrow into $S$ into two clusters, as in frame 215. The exact expected number of such configurations (`scripts/frame215_anchor_expected.py`) grows like $n^{0.85}$ to $n^{1.0}$ at every position of $n$. This looked like presence. But a single pair $(v,S)$ can have very many divisions, and the expected number of pairs that admit *any* division falls, like $n^{-0.4}$ at $n\approx2^{40}$ and approaching $n^{-0.25}$ (`scripts/frame215_anchor_seeds.py`). So the frame is absent. This is now a rule of Theorem 90 (*merged leaves*: clusters that hang on the same cluster are counted through their union), which settles 12 classes, this one among them. The other 28 classes on frame 30591 and the 14 on 30207 do not satisfy it and remain open; for them the same question (pairs, not divisions) has to be asked before any second moment is attempted.

There is no general presence criterion corresponding to Theorem 88. Twenty open classes have since been shown to be present by one construction (Theorems 112 and 114, above).

## What to do next

1. Have Theorems 88, 90 and 91 checked, in that order ([REVIEW.md](../REVIEW.md)).
2. The six classes of Corollary 94 are done (Theorem 161: upper limit $0.0860$). The ten other classes with (P1) to (P3) of Theorem 93 are present; Theorem 161 part 4 gives their lower bound $1-e^{-\lambda(a)}$ at the sizes $n_q$, which is not needed.
3. The classification is complete; what it rests on now is the checking. The two-stage proofs (Theorems 155 and 158) are new in kind and should be read first among the presence proofs.
4. Have the newest theorems checked by a person, the absence theorems first (144 to 148, 151), since each gives new axioms.
5. Theorem 114 with more than one absent arrow among the further points (a forest of them), and Lemma 113 for thinner pools: not needed at six points.

## Reproducing

```sh
cd java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 6        # the counts (a few seconds)
java -cp target/classes com.corbalab.thesis.CentralFrames 6 open   # the unsettled classes (none now)
java -cp target/classes com.corbalab.thesis.FirstMoment 6 open     # their first-moment values (none now; about ten minutes when there were 201)
python3 ../thesis/scripts/six_point_bounds_summary.py              # the table of this document
java -cp target/classes com.corbalab.thesis.SampleFrames 7 300     # a random sample for seven points
```
