# Six-point frames

*Written in November 2026. It is not part of the 2002 thesis and has not been reviewed by anyone else. This document continues [five-point-frames.md](five-point-frames.md). It contains no new proofs: it records what the theorems proved so far say about the frames with six points, and what is left.*

## Setting

A six-point frame with a central point has five non-central points and 25 possible arrows among them: $2^{25}$ frames in **291,968 classes** up to relabelling. `CentralFrames` lists them all and classifies each by the first rule that applies ([classification.md](classification.md) has the rules). As for five points, the classification is for $p=\tfrac12$.

## The answer so far

| Status | Classes | By |
|---|---|---|
| absent | 290,919 | a kernel (108,154); a map onto a smaller absent frame (151,733); the sparse-frame theorem (30,687); merged hosts (311); critical cycles (4); Theorems [66](statements/066-cut-off-piece.md) and [67](statements/067-cut-off-cluster.md) (30) |
| present | 308 | the anchor construction (51); the seed theorems and [Corollary 82](statements/082-families-with-complete-points.md) for frame 40703 (25); an anchor with an out-seed (195); type E, [Corollary 82](statements/082-families-with-complete-points.md) and [Theorem 83](statements/083-anchor-families.md) (a) (37) |
| oscillating | 16 | [Theorem 83](statements/083-anchor-families.md) (b) |
| Theorem 71 only | 34 | [Theorem 71](statements/071-almost-absent.md): the probability tends to $0$ at almost all sizes; nothing is known at the others |
| open | 691 | |

The 31,032 absent classes that have no kernel and no smaller absent image are minimal: by [Corollary 12](statements/012-minimal-absent-frames.md) each gives an axiom that does not follow from the others.

By the number $f$ of missing arrows among the non-central points:

| $f$ | absent | present | oscillating | Theorem 71 only | open |
|---|---|---|---|---|---|
| 0 | 0 | 1 | 0 | 0 | 0 |
| 1 | 1 | 1 | 0 | 0 | 0 |
| 2 | 4 | 5 | 0 | 0 | 0 |
| 3 | 19 | 17 | 0 | 0 | 0 |
| 4 | 95 | 52 | 0 | 0 | 10 |
| 5 | 394 | 74 | 1 | 0 | 80 |
| 6 | 1453 | 76 | 4 | 2 | 157 |
| 7 | 4106 | 52 | 6 | 9 | 201 |
| 8 | 9436 | 23 | 4 | 13 | 150 |
| 9 | 17789 | 6 | 1 | 8 | 70 |
| 10 | 28350 | 1 | 0 | 2 | 20 |
| 11 | 38483 | 0 | 0 | 0 | 3 |
| 12–25 | 190789 | 0 | 0 | 0 | 0 |
| **all** | **290919** | **308** | **16** | **34** | **691** |

So 99.64% of the classes are absent, and everything not settled has between 4 and 11 missing arrows.

## What makes this list trustworthy

- **The rules are those of the theorems**, which are stated for frames of any size (the kernel, transfer, sparse, merged, cycle, anchor, seed and anchored rules, [Corollary 82](statements/082-families-with-complete-points.md) and [Theorem 83](statements/083-anchor-families.md)), or for particular five-point frames with complete points added.
- **No conflict.** For all 291,968 classes it was checked that no frame satisfies both a rule for absence and a rule for presence, and that no oscillating frame satisfies either. This is a unit test. A conflict would mean that one of the general theorems is wrong.
- **The transfer rule** is computed from the quotients of a frame (the divisions of its points into blocks that respect the arrows), which is equivalent to trying all maps onto all smaller absent frames. For three, four and five points it gives exactly the earlier counts.
- **Theorems 66 and 67** were written with the constant $\lambda=\frac9{10}$ of five-point frames. For six points $\lambda=\frac{11}{12}$, and the proofs apply as they stand, because a cluster with at least $\frac{11}{12}L$ points has at least $\frac9{10}L$.

None of this makes the underlying theorems more reviewed than they were.

## The 725 classes that are not settled

They are listed, with their absent arrows, in [six-point-open.txt](six-point-open.txt) (`CentralFrames 6 open`).

**The 34 classes with Theorem 71 only** have a seed $s$ without a loop whose class contains a point that is cut off from the cluster that everybody reaches. For the 16 oscillating ones the remaining points fit [Theorem 83](statements/083-anchor-families.md); for these 34 they do not, and the second moment of [Theorem 73](statements/073-present-at-exceptional-sizes.md) would have to be redone.

**The 691 open classes.** Some features:

- 568 have exactly one point with a host, 97 have two, and 26 have none. (At five points the frames that needed second-moment arguments were mostly those without one.)
- 204 have loops everywhere, 360 have one point without a loop, 125 have two, 2 have three.
- Removing one point at a time gives five-point frames, all of which are classified. For 443 of the 691, every such frame that is not absent is present by a *construction* (the anchor construction, a seed theorem, or an anchor with an out-seed). For 218 there are both construction and second-moment frames among them, for 28 an oscillating one, and for 2 only second-moment frames.

So the typical open six-point frame is not a second-moment frame of five points with one more point. It is a frame whose five-point parts can each be built directly, in ways that do not fit together: for instance two points with hosts whose anchors constrain each other, or a forest of forced sets that is one step deeper than [Theorem 42](statements/042-forests.md) and [Theorem 44](statements/044-precise-link.md) allow. An earlier version of this assessment (in the README and in `classification.md`) guessed the opposite, from a sample; the full list corrects it.

The largest groups, by the kinds of five-point frames obtained by removing a point:

| Present five-point frames obtained | Classes | Example (absent arrows) |
|---|---|---|
| anchor construction, and anchor with an out-seed | 220 | 1416431 (15 24 25 34 35 43 45 52 53 54 55) |
| anchor with an out-seed, and a seed theorem | 87 | 3382779 (13 25 34 35 44 45 53 54 55) |
| anchor with an out-seed only | 67 | 1357295 (15 25 32 35 42 43 45 52 53 54 55) |
| anchor construction, and a second moment | 42 | 3534331 (13 25 33 43 45 53 54 55) |
| anchor with an out-seed, a second moment, and a seed theorem | 32 | 3600239 (15 23 33 42 45 53 54 55) |
| all three constructions | 30 | 7716347 (13 25 35 43 45 54 55) |

(In every group some of the five-point frames obtained are also absent, which by itself says nothing: a frame can be present although a frame obtained by removing a point is absent.)

## What to do next

The first group is the place to start: 220 classes in which one point has a host, and what remains is an anchor frame or an out-seed frame, but not in the way [Theorem 58](statements/058-anchored-out-seed.md) requires. A theorem for *two* anchors with an out-seed, or for an anchor whose host is itself constrained, would probably settle many of them at once. Whether these frames are present or absent is not known; at five points the comparable frames went both ways.

## Reproducing

```sh
cd java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 6        # the counts (a few seconds)
java -cp target/classes com.corbalab.thesis.CentralFrames 6 open   # the list in six-point-open.txt
java -cp target/classes com.corbalab.thesis.SampleFrames 7 300     # a random sample for seven points
```
