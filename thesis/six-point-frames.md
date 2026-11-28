# Six-point frames

*Written in November 2026. It is not part of the 2002 thesis and has not been reviewed by anyone else. This document continues [five-point-frames.md](five-point-frames.md). It records what the theorems say about the frames with six points, and what is left. Two theorems were proved for it: [Theorem 85](statements/085-out-forests.md) and [Theorem 86](statements/086-anchored-in-stars.md).*

## Setting

A six-point frame with a central point has five non-central points and 25 possible arrows among them: $2^{25}$ frames in **291,968 classes** up to relabelling. `CentralFrames` lists them all and classifies each by the first rule that applies ([classification.md](classification.md) has the rules). As for five points, the classification is for $p=\tfrac12$.

## The answer so far

| Status | Classes | By |
|---|---|---|
| absent | 290,919 | a kernel (108,154); a map onto a smaller absent frame (151,733); the sparse-frame theorem (30,687); merged hosts (311); critical cycles (4); Theorems [66](statements/066-cut-off-piece.md) and [67](statements/067-cut-off-cluster.md) (30) |
| present | 494 | the anchor construction (51); the seed theorems, [Corollary 82](statements/082-families-with-complete-points.md) for frame 40703, and out-forests, [Theorem 85](statements/085-out-forests.md) (a) (30); an anchor with an out-seed, with an out-forest ([Theorem 85](statements/085-out-forests.md) (b)) or with an in-star frame ([Theorem 86](statements/086-anchored-in-stars.md)) (376); type E, [Corollary 82](statements/082-families-with-complete-points.md) and [Theorem 83](statements/083-anchor-families.md) (a) (37) |
| oscillating | 16 | [Theorem 83](statements/083-anchor-families.md) (b) |
| Theorem 71 only | 34 | [Theorem 71](statements/071-almost-absent.md): the probability tends to $0$ at almost all sizes; nothing is known at the others |
| open | 505 | |

The 31,032 absent classes that have no kernel and no smaller absent image are minimal: by [Corollary 12](statements/012-minimal-absent-frames.md) each gives an axiom that does not follow from the others.

By the number $f$ of missing arrows among the non-central points:

| $f$ | absent | present | oscillating | Theorem 71 only | open |
|---|---|---|---|---|---|
| 0 | 0 | 1 | 0 | 0 | 0 |
| 1 | 1 | 1 | 0 | 0 | 0 |
| 2 | 4 | 5 | 0 | 0 | 0 |
| 3 | 19 | 17 | 0 | 0 | 0 |
| 4 | 95 | 60 | 0 | 0 | 2 |
| 5 | 394 | 97 | 1 | 0 | 57 |
| 6 | 1453 | 128 | 4 | 2 | 105 |
| 7 | 4106 | 107 | 6 | 9 | 146 |
| 8 | 9436 | 57 | 4 | 13 | 116 |
| 9 | 17789 | 18 | 1 | 8 | 58 |
| 10 | 28350 | 3 | 0 | 2 | 18 |
| 11 | 38483 | 0 | 0 | 0 | 3 |
| 12–25 | 190789 | 0 | 0 | 0 | 0 |
| **all** | **290919** | **494** | **16** | **34** | **505** |

So 99.64% of the classes are absent, and everything not settled has between 4 and 11 missing arrows.

## What makes this list trustworthy

- **The rules are those of the theorems**, which are stated for frames of any size (the kernel, transfer, sparse, merged, cycle, anchor, seed and anchored rules, [Corollary 82](statements/082-families-with-complete-points.md), [Theorem 83](statements/083-anchor-families.md), [Theorem 85](statements/085-out-forests.md) and [Theorem 86](statements/086-anchored-in-stars.md)), or for particular five-point frames with complete points added.
- **No conflict.** For all 291,968 classes it was checked that no frame satisfies both a rule for absence and a rule for presence, and that no oscillating frame satisfies either. This is a unit test. A conflict would mean that one of the general theorems is wrong.
- **The transfer rule** is computed from the quotients of a frame (the divisions of its points into blocks that respect the arrows), which is equivalent to trying all maps onto all smaller absent frames. For three, four and five points it gives exactly the earlier counts.
- **Theorems 66 and 67** were written with the constant $\lambda=\frac9{10}$ of five-point frames. For six points $\lambda=\frac{11}{12}$, and the proofs apply as they stand, because a cluster with at least $\frac{11}{12}L$ points has at least $\frac9{10}L$.

None of this makes the underlying theorems more reviewed than they were.

## The 539 classes that are not settled

They are listed, with their absent arrows, in [six-point-open.txt](six-point-open.txt) (`CentralFrames 6 open`).

**The 34 classes with Theorem 71 only** have a seed $s$ without a loop whose class contains a point that is cut off from the cluster that everybody reaches. For the 16 oscillating ones the remaining points fit [Theorem 83](statements/083-anchor-families.md); for these 34 they do not, and the second moment of [Theorem 73](statements/073-present-at-exceptional-sizes.md) would have to be redone.

**The 505 open classes.** Some features:

- 424 have exactly one point with a host, 59 have two, and 22 have none.
- 113 have loops everywhere, 265 have one point without a loop, 125 have two, 2 have three.
- Removing one point at a time gives five-point frames, all of which are classified. For 261 of the 505, every such frame that is not absent is present by a *construction* (the anchor construction, a seed theorem, or an anchor with an out-seed). For 214 there are both construction and second-moment frames among them, for 28 an oscillating one, and for 2 only second-moment frames.

So the typical open six-point frame is not a second-moment frame of five points with one more point. It is a frame whose five-point parts can each be built directly, in ways that do not fit together. An earlier assessment (in the README and in `classification.md`) guessed the opposite, from a sample; the full list corrects it.

### What has been done

The first list of open classes had 691 entries. Its largest group, 220 classes, consisted of a point with a host on top of one of three five-point anchor frames: a chain (one point misses a second, which misses a third); one point missed by two others; and two clusters with no arrows between them.

- [Theorem 85](statements/085-out-forests.md) (out-forests). A frame is present, for every $p$, if every non-central point has a loop, each is missed by at most one other, and no point is its own ancestor; and also if one further point with a host is added, with any arrows to the rest. The clusters are built from the roots down, with [Lemma 84](statements/084-covering-general-constant.md) at every point that has children. It contains Theorems 36, 41, 58 and 61, and settles 125 classes, among them the chains.
- [Theorem 86](statements/086-anchored-in-stars.md) (in-star frames next to an anchor). A frame is present, for every $p$, if a point with a host is added to a frame in which every point has a loop, every point misses at most one other, and a point that is missed misses nobody. The cluster of a missed point is chosen so that every point *outside the pools of the points that miss it* sends an arrow into it; then the points that send none lie where the anchor needs them. It settles 61 classes, among them "one point missed by two others".

### What is left, by the hosted point

For the 483 open classes that have a point with a host, remove that point (the natural anchor) and look at what remains:

| What remains | Classes | Remarks |
|---|---|---|
| an absent five-point frame | 157 | the least understood case |
| frame 30655: an in-seed *without a loop*, its class, and a point that misses the class (frame 221 with a complete point) | 97 | see below |
| frame 46975: two clusters with no arrows between them, and a third that misses one of them | 88 | two anchors, or the second moment of [Theorem 79](statements/079-mutual-pair-frames-present.md) with an anchor |
| frame 30207 (frame 215 with a complete point) | 52 | the second moment of frame 215 with an anchor; probably too few configurations |
| other anchor frames (30591, 16255, 30719, 14207), or two hosted points | about 90 | |

The 22 classes without a hosted point are of the kind of frames 215, 30191 and 46973.

**Why a seed without a loop is different.** In [Theorem 86](statements/086-anchored-in-stars.md) the cluster of a seed is chosen thin by Lemma 84, among the subsets of a set of $KL$ points. An independent set cannot be found that way (a subset of $KL$ points is independent with probability $q^{\rho^{2}}$), so the cluster $S$ of a seed without a loop is a typical independent set, and its class $C=Z(S)\setminus S$, and the set $B=Z(C)$ in frame 30655, are typical too: they fall on all sides of an anchor. If the anchor is a single point $v$, every point of $S$, $C$ and $B$ must have the prescribed arrow to $v$, and must receive none from $v$ where $y$ has no arrow to its point. With $\sigma_s,\sigma_c,\sigma_b\in\{1,2\}$ counting these conditions, the expected number of such configurations has exponent

$$
\ln2+\Phi_1(\gamma)-(\sigma_s+\sigma_c+\sigma_b)\ln2\ \le\ (3-\sigma_s-\sigma_c-\sigma_b)\ln2\ \le\ 0,
$$

with equality only if $y$ has arrows to $s$, $c$ and $b$ and the lattice has the point $2$. So with a single-point anchor these 97 frames are at best borderline, like the frames of [Theorem 76](statements/076-class-feeding-two-clusters.md). They may still be present with a larger cluster for the hosted point; in the 97 classes the arrows between that point and the others take almost every possible form, and each form would need its own analysis. This estimate is a first-moment heuristic, not a proof of anything.

## A first-moment bound for every unsettled class

For the last five-point frames, exact expected counts decided which way to look. `FirstMoment` (in `java/`) does this for any frame.

**What it computes.** In a partition call a cluster *small* if it has at most $B=1.3L+6$ points and *large* otherwise. Fix which clusters are large, and fix sets $P_c$ of given sizes for the small ones. Every other point $z$ has a *pattern*: the set of small clusters into which it sends an arrow. The sets $P_c$ can be the small clusters of a partition only if every point of $P_c$ has the pattern that $c$ prescribes, and every other point has the pattern of some large cluster. That has probability

$$
\prod_{c,t\text{ small}}\Big((1-2^{-k_t})^{k_c}\ \text{or}\ 2^{-k_ck_t}\Big)\cdot W^{N},
$$

where $W$ is the probability that a point has the pattern of a large cluster and $N$ is the number of other points. Summing over the choices of the sets, over all sizes up to $B$, and over the choices of which clusters are large, bounds the probability of a partition. (The program also requires each large cluster to receive more than $B$ points. It treats as impossible a large cluster that some cluster does not reach, which is accurate up to factors $2^{-B}$.) Unlike the expected number of partitions, this does not count the ways of dividing points among large clusters with the same pattern. It can still be far too large for other reasons: for the absent frame 29951 it grows, for the reason explained in [Theorem 76](statements/076-class-feeding-two-clusters.md). So a small value is evidence of absence, and a large value is evidence of nothing.

**Checks of the program.** For the five-point frames of Theorems [70](statements/070-cut-off-chain.md) and [75](statements/075-isolated-pair-independent-exception.md) the bound is about $10^{-3}$ and falls. For the five-point oscillating frames it is between $0.1$ and $0.5$ at ordinary sizes. And for all 588 classes with five or six points that are classified present or oscillating by a theorem, the bound at $n=2^{20}$ (six points) or $2^{24}$ (five points) is above $1$ for every present one. Had a theorem classified a frame as present whose bound falls to $0$, this would have shown it.

**The result** for the 539 unsettled classes, at $n=2^{12},2^{16},2^{20},2^{24}$ ([six-point-bounds.txt](six-point-bounds.txt); `scripts/six_point_bounds_summary.py`):

| | open (505) | Theorem 71 only (34) |
|---|---|---|
| bound below $0.1$ and falling | **331** | **18** |
| bound small, not clearly falling | 4 | 0 |
| bound growing slowly (below $10^{4}$ at $n=2^{24}$) | 12 | 0 |
| bound growing fast | 158 | 16 |

So **about two thirds of the unsettled six-point classes are very probably absent.** For most of them the bound falls like a power of $n$, between $n^{-1}$ and $n^{-5}$; for some two dozen it falls slowly, as for the frames that are absent only by a power of $\log n$.

**Why.** In nearly all of the 349 the largest term has the same shape: the cluster of the hosted point is a single point $v$, and two or three other clusters have about $L$ points each and must lie entirely on one side of $v$ (in one of the four cells of [Theorem 83](statements/083-anchor-families.md)). Each such cluster costs a factor $2^{-L}=1/n$ for each of its two possible conditions, against $n$ choices of $v$. For example, in class 1357295 (absent arrows 15 25 32 35 42 43 45 52 53 54 55) the point $y_5$ has the host $y_1$, and the clusters of $y_2,y_3,y_4$ must have no arrows to or from $v$: the bound is $n\cdot n^{-6}$, and the computed values are $10^{-15.0}$, $10^{-20.5}$, $10^{-26.1}$, $10^{-32.4}$. In the constructions of Theorems 58, 85 and 86 this cost does not arise because the clusters next to the anchor are chosen *thin*, among very many candidates; here the clusters have no such freedom, because other clusters miss them or they miss each other.

**What this is not.** These are values of a bound at four sizes, not proofs. A proof needs the bound for all large $n$, and for that the sum has to be controlled analytically, as in Theorems 66 to 70 for particular shapes of frames. No general theorem of that kind is proved here. What the formulation in terms of patterns suggests is a general statement: the exponent of the bound is the value of a small linear programme over the sizes of the clusters (single points, or multiples of $L$), and a frame is absent whenever that value is negative. Proving this would turn the table into a theorem for hundreds of classes at once, and it is the natural next step.

## What to do next

1. Prove the general first-moment statement just described, at least for the shape that dominates the table (one single-point anchor with a host, and clusters of about $L$ points pinned to one side of it).
2. For the 158 open classes whose bound grows, nothing is known. They are the candidates for presence, and include the 88 with two clusters without arrows between them and the 52 built on frame 215.

## Reproducing

```sh
cd java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 6        # the counts (a few seconds)
java -cp target/classes com.corbalab.thesis.CentralFrames 6 open   # the list in six-point-open.txt
java -cp target/classes com.corbalab.thesis.FirstMoment 6 open     # the bounds in six-point-bounds.txt (about ten minutes)
python3 ../thesis/scripts/six_point_bounds_summary.py              # the table of this document
java -cp target/classes com.corbalab.thesis.SampleFrames 7 300     # a random sample for seven points
```
