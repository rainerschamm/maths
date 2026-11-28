# Six-point frames

*Written in November 2026. It is not part of the 2002 thesis and has not been reviewed by anyone else. This document continues [five-point-frames.md](five-point-frames.md). It records what the theorems say about the frames with six points, and what is left. One theorem was proved for it: [Theorem 85](statements/085-out-forests.md).*

## Setting

A six-point frame with a central point has five non-central points and 25 possible arrows among them: $2^{25}$ frames in **291,968 classes** up to relabelling. `CentralFrames` lists them all and classifies each by the first rule that applies ([classification.md](classification.md) has the rules). As for five points, the classification is for $p=\tfrac12$.

## The answer so far

| Status | Classes | By |
|---|---|---|
| absent | 290,919 | a kernel (108,154); a map onto a smaller absent frame (151,733); the sparse-frame theorem (30,687); merged hosts (311); critical cycles (4); Theorems [66](statements/066-cut-off-piece.md) and [67](statements/067-cut-off-cluster.md) (30) |
| present | 433 | the anchor construction (51); the seed theorems, [Corollary 82](statements/082-families-with-complete-points.md) for frame 40703, and out-forests, [Theorem 85](statements/085-out-forests.md) (a) (30); an anchor with an out-seed or with an out-forest, [Theorem 85](statements/085-out-forests.md) (b) (315); type E, [Corollary 82](statements/082-families-with-complete-points.md) and [Theorem 83](statements/083-anchor-families.md) (a) (37) |
| oscillating | 16 | [Theorem 83](statements/083-anchor-families.md) (b) |
| Theorem 71 only | 34 | [Theorem 71](statements/071-almost-absent.md): the probability tends to $0$ at almost all sizes; nothing is known at the others |
| open | 566 | |

The 31,032 absent classes that have no kernel and no smaller absent image are minimal: by [Corollary 12](statements/012-minimal-absent-frames.md) each gives an axiom that does not follow from the others.

By the number $f$ of missing arrows among the non-central points:

| $f$ | absent | present | oscillating | Theorem 71 only | open |
|---|---|---|---|---|---|
| 0 | 0 | 1 | 0 | 0 | 0 |
| 1 | 1 | 1 | 0 | 0 | 0 |
| 2 | 4 | 5 | 0 | 0 | 0 |
| 3 | 19 | 17 | 0 | 0 | 0 |
| 4 | 95 | 60 | 0 | 0 | 2 |
| 5 | 394 | 92 | 1 | 0 | 62 |
| 6 | 1453 | 111 | 4 | 2 | 122 |
| 7 | 4106 | 87 | 6 | 9 | 166 |
| 8 | 9436 | 44 | 4 | 13 | 129 |
| 9 | 17789 | 13 | 1 | 8 | 63 |
| 10 | 28350 | 2 | 0 | 2 | 19 |
| 11 | 38483 | 0 | 0 | 0 | 3 |
| 12–25 | 190789 | 0 | 0 | 0 | 0 |
| **all** | **290919** | **433** | **16** | **34** | **566** |

So 99.64% of the classes are absent, and everything not settled has between 4 and 11 missing arrows.

## What makes this list trustworthy

- **The rules are those of the theorems**, which are stated for frames of any size (the kernel, transfer, sparse, merged, cycle, anchor, seed and anchored rules, [Corollary 82](statements/082-families-with-complete-points.md), [Theorem 83](statements/083-anchor-families.md) and [Theorem 85](statements/085-out-forests.md)), or for particular five-point frames with complete points added.
- **No conflict.** For all 291,968 classes it was checked that no frame satisfies both a rule for absence and a rule for presence, and that no oscillating frame satisfies either. This is a unit test. A conflict would mean that one of the general theorems is wrong.
- **The transfer rule** is computed from the quotients of a frame (the divisions of its points into blocks that respect the arrows), which is equivalent to trying all maps onto all smaller absent frames. For three, four and five points it gives exactly the earlier counts.
- **Theorems 66 and 67** were written with the constant $\lambda=\frac9{10}$ of five-point frames. For six points $\lambda=\frac{11}{12}$, and the proofs apply as they stand, because a cluster with at least $\frac{11}{12}L$ points has at least $\frac9{10}L$.

None of this makes the underlying theorems more reviewed than they were.

## The 600 classes that are not settled

They are listed, with their absent arrows, in [six-point-open.txt](six-point-open.txt) (`CentralFrames 6 open`).

**The 34 classes with Theorem 71 only** have a seed $s$ without a loop whose class contains a point that is cut off from the cluster that everybody reaches. For the 16 oscillating ones the remaining points fit [Theorem 83](statements/083-anchor-families.md); for these 34 they do not, and the second moment of [Theorem 73](statements/073-present-at-exceptional-sizes.md) would have to be redone.

**The 566 open classes.** Some features:

- 472 have exactly one point with a host, 72 have two, and 22 have none.
- 141 have loops everywhere, 298 have one point without a loop, 125 have two, 2 have three.
- Removing one point at a time gives five-point frames, all of which are classified. For 322 of the 566, every such frame that is not absent is present by a *construction* (the anchor construction, a seed theorem, or an anchor with an out-seed). For 214 there are both construction and second-moment frames among them, for 28 an oscillating one, and for 2 only second-moment frames.

So the typical open six-point frame is not a second-moment frame of five points with one more point. It is a frame whose five-point parts can each be built directly, in ways that do not fit together. An earlier assessment (in the README and in `classification.md`) guessed the opposite, from a sample; the full list corrects it.

### What has been done: out-forests

The first list of open classes had 691 entries. Its largest group, 220 classes, consisted of a point with a host on top of one of three five-point anchor frames. In about half of them the frame without the hosted point is a *chain*: one point misses a second, which misses a third. That is a tree of forced sets two steps deep, like frame 40703 ([Theorem 61](statements/061-frame-40703-present.md)), but with an anchor on top, which [Theorem 58](statements/058-anchored-out-seed.md) allows only for trees one step deep.

- [Theorem 85](statements/085-out-forests.md): a frame is present, for every $p$, if every non-central point has a loop, each is missed by at most one other, and no point is its own ancestor (an *out-forest*); and also if one further point with a host is added, with any arrows to the rest. The proof builds the clusters from the roots down, using [Lemma 84](statements/084-covering-general-constant.md) at every point that has children. It contains Theorems 36, 41, 58 and 61.

It settles 125 classes: 5 out-forests and 120 out-forests with an anchor.

### What is left, by the hosted point

For the 544 open classes that have a point with a host, remove that point (the natural anchor) and look at what remains:

| What remains | Classes | What it would take |
|---|---|---|
| an absent five-point frame | 157 | unknown; the hosted point is then not a mere addition |
| frame 30655, an in-seed frame ([Theorem 39](statements/039-in-seeds.md)) | 97 | in-seeds built on the prescribed side of an anchor |
| frame 46975: two clusters with no arrows between them, and a third that misses one of them | 88 | two anchors, or the second moment of [Theorem 79](statements/079-mutual-pair-frames-present.md) with an anchor |
| frame 30207 (frame 215 with a complete point) | 52 | the second moment of frame 215 with an anchor; probably too few configurations |
| frame 49087: one point missed by two others | 48 | an in-seed with a loop on the prescribed side of an anchor |
| other anchor frames (30591, 16255, 30719, 14207), or two hosted points | about 100 | |

The 22 classes without a hosted point are of the kind of frames 215, 30191 and 46973.

## What to do next

The second and the fifth row (145 classes) both ask for in-seeds next to an anchor, which should be a construction like Theorem 85 with [Lemma 40](statements/040-in-seeds-construction.md) in place of Lemma 84. The first row (157 classes) is the least understood.

## Reproducing

```sh
cd java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 6        # the counts (a few seconds)
java -cp target/classes com.corbalab.thesis.CentralFrames 6 open   # the list in six-point-open.txt
java -cp target/classes com.corbalab.thesis.SampleFrames 7 300     # a random sample for seven points
```
