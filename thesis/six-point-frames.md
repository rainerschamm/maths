# Six-point frames

*Written in November 2026. It is not part of the 2002 thesis and has not been reviewed by anyone else. This document continues [five-point-frames.md](five-point-frames.md). It records what the theorems say about the frames with six points, and what is left. Two theorems were proved for it: [Theorem 85](statements/085-out-forests.md) and [Theorem 86](statements/086-anchored-in-stars.md).*

## Setting

A six-point frame with a central point has five non-central points and 25 possible arrows among them: $2^{25}$ frames in **291,968 classes** up to relabelling. `CentralFrames` lists them all and classifies each by the first rule that applies ([classification.md](classification.md) has the rules). As for five points, the classification is for $p=\tfrac12$.

## The answer so far

| Status | Classes | By |
|---|---|---|
| absent | 291,019 | a kernel (108,154); a map onto a smaller absent frame (151,733); the sparse-frame theorem (30,687); merged hosts (311); critical cycles (4); Theorems [66](statements/066-cut-off-piece.md) and [67](statements/067-cut-off-cluster.md) (30); the first-moment criterion, [Theorem 88](statements/088-first-moment-criterion.md), where nothing else applies (100) |
| present | 494 | the anchor construction (51); the seed theorems, [Corollary 82](statements/082-families-with-complete-points.md) for frame 40703, and out-forests, [Theorem 85](statements/085-out-forests.md) (a) (30); an anchor with an out-seed, with an out-forest ([Theorem 85](statements/085-out-forests.md) (b)) or with an in-star frame ([Theorem 86](statements/086-anchored-in-stars.md)) (376); type E, [Corollary 82](statements/082-families-with-complete-points.md) and [Theorem 83](statements/083-anchor-families.md) (a) (37) |
| oscillating | 16 | [Theorem 83](statements/083-anchor-families.md) (b) |
| Theorem 71 only | 34 | [Theorem 71](statements/071-almost-absent.md): the probability tends to $0$ at almost all sizes; nothing is known at the others |
| open | 405 | |

The 31,132 absent classes that have no kernel and no smaller absent image are minimal: by [Corollary 12](statements/012-minimal-absent-frames.md) each gives an axiom that does not follow from the others.

By the number $f$ of missing arrows among the non-central points:

| $f$ | absent | present | oscillating | Theorem 71 only | open |
|---|---|---|---|---|---|
| 0 | 0 | 1 | 0 | 0 | 0 |
| 1 | 1 | 1 | 0 | 0 | 0 |
| 2 | 4 | 5 | 0 | 0 | 0 |
| 3 | 19 | 17 | 0 | 0 | 0 |
| 4 | 95 | 60 | 0 | 0 | 2 |
| 5 | 394 | 97 | 1 | 0 | 57 |
| 6 | 1466 | 128 | 4 | 2 | 92 |
| 7 | 4136 | 107 | 6 | 9 | 116 |
| 8 | 9465 | 57 | 4 | 13 | 87 |
| 9 | 17807 | 18 | 1 | 8 | 40 |
| 10 | 28358 | 3 | 0 | 2 | 10 |
| 11 | 38485 | 0 | 0 | 0 | 1 |
| 12–25 | 190789 | 0 | 0 | 0 | 0 |
| **all** | **291019** | **494** | **16** | **34** | **405** |

So 99.67% of the classes are absent, and everything not settled has between 4 and 11 missing arrows.

## What makes this list trustworthy

- **The rules are those of the theorems**, which are stated for frames of any size (the kernel, transfer, sparse, merged, cycle, anchor, seed and anchored rules, [Corollary 82](statements/082-families-with-complete-points.md), [Theorem 83](statements/083-anchor-families.md), [Theorem 85](statements/085-out-forests.md), [Theorem 86](statements/086-anchored-in-stars.md) and [Theorem 88](statements/088-first-moment-criterion.md)), or for particular five-point frames with complete points added.
- **No conflict.** For all 291,968 classes it was checked that no frame satisfies both a rule for absence and a rule for presence, and that no oscillating frame satisfies either. This is a unit test. A conflict would mean that one of the general theorems is wrong. The criterion of Theorem 88 is the strongest such test so far: it holds for 281,807 of the absent classes and for none of the 510 present or oscillating ones; nor for any present frame in random samples of 400,000 frames with seven and with eight points.
- **The transfer rule** is computed from the quotients of a frame (the divisions of its points into blocks that respect the arrows), which is equivalent to trying all maps onto all smaller absent frames. For three, four and five points it gives exactly the earlier counts.
- **Theorems 66 and 67** were written with the constant $\lambda=\frac9{10}$ of five-point frames. For six points $\lambda=\frac{11}{12}$, and the proofs apply as they stand, because a cluster with at least $\frac{11}{12}L$ points has at least $\frac9{10}L$.

None of this makes the underlying theorems more reviewed than they were.

## The 439 classes that are not settled

They are listed, with their absent arrows, in [six-point-open.txt](six-point-open.txt) (`CentralFrames 6 open`).

**The 34 classes with Theorem 71 only** have a seed $s$ without a loop whose class contains a point that is cut off from the cluster that everybody reaches. For the 16 oscillating ones the remaining points fit [Theorem 83](statements/083-anchor-families.md); for these 34 they do not, and the second moment of [Theorem 73](statements/073-present-at-exceptional-sizes.md) would have to be redone.

**The 405 open classes.** Some features:

- 324 have exactly one point with a host, 59 have two, and 22 have none.
- 69 have loops everywhere, 209 have one point without a loop, 125 have two, 2 have three.
- Removing one point at a time gives five-point frames, all of which are classified. Before Theorem 88, when 505 classes were open, this was counted: for 261 of the 505, every such frame that is not absent is present by a *construction* (the anchor construction, a seed theorem, or an anchor with an out-seed). For 214 there were both construction and second-moment frames among them, for 28 an oscillating one, and for 2 only second-moment frames.

So the typical open six-point frame is not a second-moment frame of five points with one more point. An earlier assessment (in the README and in `classification.md`) guessed the opposite, from a sample; the full list corrected it. A second guess, that most open frames are present and only lack a construction, was also wrong: see the first-moment values below.

### What has been done

The first list of open classes had 691 entries. Its largest group, 220 classes, consisted of a point with a host on top of one of three five-point anchor frames: a chain (one point misses a second, which misses a third); one point missed by two others; and two clusters with no arrows between them.

- [Theorem 85](statements/085-out-forests.md) (out-forests). A frame is present, for every $p$, if every non-central point has a loop, each is missed by at most one other, and no point is its own ancestor; and also if one further point with a host is added, with any arrows to the rest. The clusters are built from the roots down, with [Lemma 84](statements/084-covering-general-constant.md) at every point that has children. It contains Theorems 36, 41, 58 and 61, and settles 125 classes, among them the chains.
- [Theorem 86](statements/086-anchored-in-stars.md) (in-star frames next to an anchor). A frame is present, for every $p$, if a point with a host is added to a frame in which every point has a loop, every point misses at most one other, and a point that is missed misses nobody. The cluster of a missed point is chosen so that every point *outside the pools of the points that miss it* sends an arrow into it; then the points that send none lie where the anchor needs them. It settles 61 classes, among them "one point missed by two others".

### What is left, by the hosted point

For the open classes that have a point with a host, remove that point (the natural anchor) and look at what remains:

| What remains | Open before Theorem 88 | Open now | Remarks |
|---|---|---|---|
| an absent five-point frame | 157 | 57 | 100 are absent by [Theorem 88](statements/088-first-moment-criterion.md) |
| frame 30655: an in-seed *without a loop*, its class, and a point that misses the class (frame 221 with a complete point) | 97 | 97 | see below |
| frame 46975: two clusters with no arrows between them, and a third that misses one of them | 88 | 88 | two anchors, or the second moment of [Theorem 79](statements/079-mutual-pair-frames-present.md) with an anchor |
| frame 30207 (frame 215 with a complete point) | 52 | 52 | the second moment of frame 215 with an anchor; probably too few configurations |
| other anchor frames (30591, 16255, 30719, 14207) | 89 | 89 | |

The 22 classes without a hosted point are of the kind of frames 215, 30191 and 46973.

**Why a seed without a loop is different.** In [Theorem 86](statements/086-anchored-in-stars.md) the cluster of a seed is chosen thin by Lemma 84, among the subsets of a set of $KL$ points. An independent set cannot be found that way (a subset of $KL$ points is independent with probability $q^{\rho^{2}}$), so the cluster $S$ of a seed without a loop is a typical independent set, and its class $C=Z(S)\setminus S$, and the set $B=Z(C)$ in frame 30655, are typical too: they fall on all sides of an anchor. If the anchor is a single point $v$, every point of $S$, $C$ and $B$ must have the prescribed arrow to $v$, and must receive none from $v$ where $y$ has no arrow to its point. With $\sigma_s,\sigma_c,\sigma_b\in\{1,2\}$ counting these conditions, the expected number of such configurations has exponent

$$
\ln2+\Phi_1(\gamma)-(\sigma_s+\sigma_c+\sigma_b)\ln2\ \le\ (3-\sigma_s-\sigma_c-\sigma_b)\ln2\ \le\ 0,
$$

with equality only if $y$ has arrows to $s$, $c$ and $b$ and the lattice has the point $2$. So with a single-point anchor these 97 frames are at best borderline, like the frames of [Theorem 76](statements/076-class-feeding-two-clusters.md). They may still be present with a larger cluster for the hosted point; in the 97 classes the arrows between that point and the others take almost every possible form, and each form would need its own analysis. This estimate is a first-moment heuristic, not a proof of anything.

## The first-moment criterion

[Theorem 88](statements/088-first-moment-criterion.md) is a condition on the arrows of a frame under which the frame is absent, for every $p$. It considers every way of calling some clusters *small* (at most a power of $\log n$ points) and the others *large*, and asks that each way is impossible or outweighed:

- **Impossible:** two large clusters without an arrow between them; no large cluster with arrows to all small ones; or a large cluster without an arrow to or from a *forced* small cluster. A small cluster is forced when the points that send no arrow into it have no cluster to go to, so that it must have about $L$ points.
- **Outweighed, crudely:** a small cluster with $k$ points can be chosen in $n^{k}$ ways, and an absent arrow between clusters with $k$ and $k'$ points costs $q^{kk'}$. The condition is that the cost wins by a factor $q^{L^{2}/2}$ whatever the sizes, which is a statement about a quadratic form at finitely many points. A cluster with one absent arrow to a forced cluster (a *pendant*, typically the host) is paid for exactly by the forcing of that cluster.
- **Outweighed, sharply:** the forced clusters lie on cycles of absent arrows, where count and cost cancel to leading order and a power of $\log n$ is left ([Lemma 87](statements/087-cycles-of-absent-arrows.md)); and a cluster that is not forced has two absent arrows to forced ones, so that each of its points costs a factor $1/n$.

The criterion holds for 281,807 of the 291,019 absent six-point classes, and for 100 classes that nothing else settles. All 100 are in the first group of the table above. It holds for none of the 510 classes that other theorems show to be present or oscillating.

## First-moment values for the classes still unsettled

`FirstMoment` (in `java/`) evaluates the main terms of the sum in the proof of Theorem 88 numerically, for any frame at $p=\tfrac12$: small clusters have at most $1.3L+6$ points, their sizes are summed over exactly, every other point must fit some large cluster, and each large cluster must find enough points. The divisions that Theorem 88 excludes are left out. This is not a bound in the strict sense (the theorem needs a gap between small and large sizes to exclude them, the program has one threshold), and a large value means nothing, because the sum counts choices that further conditions would rule out: for the absent frame 29951 it grows, for the reason explained in [Theorem 76](statements/076-class-feeding-two-clusters.md).

**Checks of the program.** For the five-point frames of Theorems [70](statements/070-cut-off-chain.md) and [75](statements/075-isolated-pair-independent-exception.md) the value is about $10^{-3}$ and falls. For the five-point oscillating frames it is between $0.1$ and $0.5$. For no class with five or six points that a theorem shows to be present is it below $1$ (checked with the first version of the program; the corrected version can only give larger values).

**The result** for the 439 unsettled classes, at $n=2^{12},2^{16},2^{20},2^{24}$ ([six-point-bounds.txt](six-point-bounds.txt); `scripts/six_point_bounds_summary.py`):

| | open (405) | Theorem 71 only (34) |
|---|---|---|
| below $0.1$ and falling | **217** | **18** |
| small, not clearly falling | 4 | 0 |
| growing slowly (below $10^{4}$ at $n=2^{24}$) | 11 | 0 |
| growing fast | 173 | 16 |

So **more than half of the classes still unsettled are probably absent as well.** For most of them the value falls like a power of $n$, between $n^{-1}$ and $n^{-3.5}$; for about two dozen it falls slowly.

*A correction.* The first version of the program left out every division in which a small cluster has no arrow to a large one. That is justified only when the small cluster is forced. With the first version, 349 of the then 539 unsettled classes had a falling value; 100 of those are now proved absent, and of the other 249 the corrected program still shows 235 as falling. The other 14 moved to "growing".

**Why Theorem 88 does not reach the 235.** In the cases looked at, the division with only the central point and the host large is not sharply bounded: the forced clusters are not covered by cycles of absent arrows, because one forced cluster has a single absent arrow to a cycle. Its choices are then paid for by the forcing of its neighbour, as for a pendant; the neighbour is no longer forced, and its size becomes a free variable whose cost has to be recovered from the absent arrows of the hosted point. The exponents are then of the kind of $\Phi_1$ and $\Phi_2$ and can depend on the position of $n$.

## What to do next

1. Extend the sharp part of Theorem 88 to forced clusters that hang on a cycle by one absent arrow. That is the case of most of the 235 classes with a falling value.
2. Have Theorem 88 checked. It was found by experiment in one session and its proof has several parts with different scales.
3. For the 173 open classes whose value grows, nothing is known. They are the candidates for presence, and include the 88 with two clusters without arrows between them and the 52 built on frame 215.

## Reproducing

```sh
cd java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 6        # the counts (a few seconds)
java -cp target/classes com.corbalab.thesis.CentralFrames 6 open   # the list in six-point-open.txt
java -cp target/classes com.corbalab.thesis.FirstMoment 6 open     # the bounds in six-point-bounds.txt (about ten minutes)
python3 ../thesis/scripts/six_point_bounds_summary.py              # the table of this document
java -cp target/classes com.corbalab.thesis.SampleFrames 7 300     # a random sample for seven points
```
