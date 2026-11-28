# The classification in pictures

*Written in November 2026. It is not part of the 2002 thesis and has not been reviewed by anyone else. This note contains no new proofs. It shows the state of the classification of the frames with a central point and up to four other points, and records the patterns that are visible in it.*

A frame with a central point and $m$ other points is determined by the arrows among those $m$ non-central points. Let $P_n$ be the probability that a random frame with $n$ points has an $\mathcal F$-partition.

## The categories

| Category | Definition | What it means for $\chi_{\mathcal F}$ |
|---|---|---|
| **absent** | $P_n\to0$ | almost surely valid: an axiom candidate for $ML^{as}$ |
| **present** | $P_n\to1$ | almost surely not valid |
| **oscillating** | $P_n$ has no limit: $\liminf P_n=0$ and $\limsup P_n=1$ | no asymptotic probability; neither of the above |
| *almost absent* | $P_n\to0$ along a set of sizes of density $1$; nothing known at the other sizes | a holding label: such a frame is absent or oscillating (or has some other behaviour at the exceptional sizes), and which is not known. No frame with at most five points has this label now |
| *open* | none of these is proved | |

The first three exclude each other, but they are not exhaustive: $P_n$ could also converge to a number strictly between $0$ and $1$, or oscillate between other values. No frame is known to do that.

**Oscillating frames for $p\ne\tfrac12$.** The cause is arithmetic. A partition needs clusters whose sizes are integers near $\log_{1/q}n$ and whose sizes must hit certain targets within a bounded factor; changing a size by one point changes the target by the factor $1/q$. For some $q$ there are sizes $n$ at which no choice fits, and sizes at which one does ([Theorem 52](statements/052-type-e.md)).

**Four frames oscillate at $p=\tfrac12$.** For the five-point frames 13111, 14139, 15159 and 30077 the expected number of configurations tends to $0$ along most sizes and grows like $\sqrt{\log n}$ along the others. At the first kind of size $P_n\to0$ ([Theorem 71](statements/071-almost-absent.md)), at the second $P_n\to1$ ([Theorem 73](statements/073-present-at-exceptional-sizes.md)), so $P_n$ has no limit ([Corollary 74](statements/074-oscillating-at-half.md)). The second kind of size is rare (density $0$, roughly one size in $\sqrt{\log_2n}$). These four frames carried the label *almost absent* until Theorem 73 was proved. The proof of Theorem 73 is a second-moment argument with a small margin and has not been reviewed; if it fails, the four frames fall back to *almost absent*.

The classification below is for $p=\tfrac12$, which is the uniform distribution on frames.

## The figures

- [three-point-frames.svg](three-point-frames.svg): the 16 frames with two non-central points (10 up to relabelling).
- [four-point-frames.svg](four-point-frames.svg): the 104 frames with three non-central points.
- [five-point-frames.svg](five-point-frames.svg): the 3044 frames with four non-central points. This file is large (3.4 MB); open it directly and zoom. Hovering over a frame shows its code.

In the last two figures only the non-central points are drawn, since the central point has all arrows in every frame. The frames are arranged in rows by the number of **missing arrows** among the non-central points (loops included), and inside a row by classification.

![The 104 four-point frames](four-point-frames.svg)

![The 3044 five-point frames](five-point-frames.svg)

The colours:

| Colour | Classification | Where proved |
|---|---|---|
| dark blue | absent: the frame has a kernel | [Theorem 3](statements/003-frames-with-kernel.md) |
| light blue | absent: it maps onto a smaller absent frame, so its axiom is redundant | [Lemma 9](statements/009-transfer-down.md) |
| purple | absent: sparse-frame theorem | [Theorem 17](statements/017-sparse-frames.md), [Theorem 50](statements/050-sparse-subset.md) |
| pink | absent: host merged into the centre | [Theorem 25](statements/025-merged-hosts.md) |
| ochre | absent: critical cycle | [Theorem 27](statements/027-critical-cycles.md) |
| brown | absent: first-moment theorems for a small sub-configuration | Theorems [66](statements/066-cut-off-piece.md) to [70](statements/070-cut-off-chain.md), [75](statements/075-isolated-pair-independent-exception.md), [76](statements/076-class-feeding-two-clusters.md) |
| green | present: anchor construction | [Lemma 10](statements/010-anchor-construction.md) |
| light green | present: seed theorems, and frame 40703 | [Theorem 39](statements/039-in-seeds.md), [Theorem 41](statements/041-out-seed.md), [Theorem 42](statements/042-forests.md), [Theorem 44](statements/044-precise-link.md), [Theorem 61](statements/061-frame-40703-present.md) |
| dark teal | present: second-moment theorems (215, 30207 and ten more) | [Theorem 45](statements/045-frame-215-present.md), [Theorem 52](statements/052-type-e.md), [Theorem 62](statements/062-frames-30639-16239-present.md), [Theorem 64](statements/064-anchor-with-seed.md), [Theorem 77](statements/077-frame-30191-present.md), [Theorem 79](statements/079-mutual-pair-frames-present.md) |
| pale teal | present: anchor with an out-seed | [Theorem 58](statements/058-anchored-out-seed.md) |
| lime | present: chain from a seed without a loop | [Theorem 59](statements/059-chains.md) |
| yellow | oscillating at $p=\tfrac12$ | [Theorem 71](statements/071-almost-absent.md), [Theorem 73](statements/073-present-at-exceptional-sizes.md) |
| orange | open (none at up to five points) | |

The purple, pink and ochre frames are the ones that give **new independent axioms**: they are absent and have no smaller absent image.

## The numbers

| Non-central points | 2 | 3 | 4 |
|---|---|---|---|
| frames up to relabelling | 10 | 104 | 3044 |
| absent | 7 | 92 | 2966 |
| present | 3 | 12 | 74 |
| oscillating | 0 | 0 | 4 |
| almost absent | 0 | 0 | 0 |
| open | 0 | 0 | 0 |
| absent with no smaller absent image | 2 | 22 | 408 |

## Pattern 1: the number of missing arrows

Let $f$ be the number of missing arrows among the $m$ non-central points, out of $m^{2}$ possible.

**Four points** ($m=3$):

| $f$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| absent | 0 | 1 | 4 | 12 | 23 | 24 | 17 | 8 | 2 | 1 |
| present | 1 | 1 | 4 | 5 | 1 | 0 | 0 | 0 | 0 | 0 |

**Five points** ($m=4$):

| $f$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14–16 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| absent | 0 | 1 | 4 | 18 | 68 | 184 | 364 | 513 | 584 | 515 | 373 | 203 | 95 | 32 | 12 |
| present | 1 | 1 | 5 | 14 | 27 | 18 | 7 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| oscillating | 0 | 0 | 0 | 0 | 0 | 1 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| open | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

What this shows:

- **Many missing arrows force absence.** With $m=2,3,4$, every frame with at least $3$, $5$, $8$ missing arrows is proved absent. The sparse-frame theorem explains the bulk of this: $m+1$ missing arrows suffice when there is no host.
- **Present frames have fewer missing arrows, but not as few as it first seemed.** The largest $f$ of a frame proved present is $2$, $4$, $7$ for $m=2,3,4$. Before [Theorem 58](statements/058-anchored-out-seed.md) it was $6$ for $m=4$, and the pattern $2m-2$ suggested itself; frame 5495, with seven missing arrows, ended that.
- **The frames not yet settled sit in between**: at five points nothing is open; the oscillating frames have $f=5$ to $7$.

So $f\ge2m-1$ does not force absence: it fails for $m=4$.

## Pattern 2: hosts

A non-central point $c$ is a *host* for $y$ if $c$ has every arrow to and from the non-central points except the arrow $c\to y$ ([Theorem 17](statements/017-sparse-frames.md)). A point *has a host* if some other point is a host for it.

| Points that have a host | absent | present | oscillating + open |
|---|---|---|---|
| **four points:** none | 85 | 3 | 0 |
| one | 7 | 9 | 0 |
| **five points:** none | 2769 | 9 | 0 + 0 |
| one | 196 | 56 | 4 + 0 |
| two | 1 | 9 | 0 |

- **Without a host a frame is almost always absent**: 2769 of 2778 at five points. Among the nine present exceptions are the complete frame, frames of the kind of [Theorem 41](statements/041-out-seed.md), where one cluster receives arrows from everybody, and the frames 30207 and 30191, which are frame 215 with one more point. At four points the three are the complete frame, frame 319 and frame 215.
- **Almost all present frames have a host** (65 of 74 at five points). A host is what allows a cluster to be small, and every construction of a partition so far uses a small cluster.

So the presence of a host is the best single indicator. It separates the "easy absent" frames from the rest much more sharply than the number of missing arrows does.

## Pattern 3: loops

| Non-central points without a loop | absent | present | oscillating + open |
|---|---|---|---|
| **four points:** 0 | 10 | 6 | 0 |
| 1 | 30 | 6 | 0 |
| 2 | 36 | 0 | 0 |
| 3 | 16 | 0 | 0 |
| **five points:** 0 | 187 | 31 | 0 + 0 |
| 1 | 712 | 38 | 2 + 0 |
| 2 | 1097 | 5 | 2 + 0 |
| 3 | 752 | 0 | 0 |
| 4 | 218 | 0 | 0 |

- **With enough points without a loop, every frame is absent**: two or more for $m=2$ and $m=3$, three or more for $m=4$. A cluster of a point without a loop is an independent set, which can have at most about $\log_{1/q}n$ points, and the frames cannot accommodate that many small clusters.
- Present frames have at most one point without a loop, with five exceptions at five points (three from [Theorem 64](statements/064-anchor-with-seed.md), where one of the two is a single-point anchor, and frame 15831).

## Six points: a sample

With five non-central points there are $2^{25}$ frames in about 280,000 classes, too many for the classifier to list in its present form. `SampleFrames` (in `java/`) draws, for each number $f$ of missing arrows, 300 frames with exactly $f$ missing arrows at random and classifies them with the same rules, using the absent frames with at most five points for the transfer rule. The frames are labelled frames, not classes, and every percentage is good to about $\pm2$ points.

| $f$ | absent | present | oscillating, or [Theorem 71](statements/071-almost-absent.md) only | unsettled | present by the family rules (of 300) |
|---|---|---|---|---|---|
| 0 | 0% | 100% | 0% | 0% | |
| 1 | 32% | 68% | 0% | 0% | |
| 2 | 36.3% | 63.7% | 0% | 0% | |
| 3 | 44.7% | 49.0% | 0% | 6.3% | |
| 4 | 57.0% | 37.3% | 0% | 5.7% | 24 |
| 5 | 69.0% | 15.3% | 0% | **15.7%** | 10 |
| 6 | 83.3% | 4.7% | 0.7% | 11.3% | 1 |
| 7 | 93.3% | 1.0% | 0.7% | 5.0% | |
| 8 | 97.0% | 1.0% | 0.3% | 1.7% | |
| 9 | 99.3% | 0% | 0.3% | 0.3% | |
| 10–25 | 100% | 0% | 0% | 0% | |

Weighted by the number of frames with each $f$: **99.61% absent, 0.11% present, 0.04% oscillating or Theorem 71 only, 0.23% unsettled.** That is on the order of 600 to 700 unsettled classes.

- **Absence** comes almost entirely from kernels and from maps onto smaller absent frames; the sparse-frame theorem takes most of the rest. From ten missing arrows on, every sampled frame is absent.
- **The family rules** ([Corollary 82](statements/082-families-with-complete-points.md), [Theorem 83](statements/083-anchor-families.md)) account for the last column. Without them the unsettled share at $f=4$ would be about 14% and at $f=5$ about 19%.
- **Oscillating frames occur** in a random sample: of the six frames in the fourth column, one is oscillating by Theorem 83 (b); for the other five only Theorem 71 applies, and their behaviour at the exceptional sizes is not known.
- **What is unsettled** is concentrated at 3 to 7 missing arrows. These frames are probably mostly present. Many should be one of the second-moment structures (Theorems [59](statements/059-chains.md), [62](statements/062-frames-30639-16239-present.md), [77](statements/077-frame-30191-present.md), [79](statements/079-mutual-pair-frames-present.md)) with a sixth point that is not complete, which those theorems do not cover.
- **Other runs** with a different seed give the same picture, with differences of a few points in single rows (for instance 13% to 16% unsettled at $f=5$).

## What the patterns suggest

1. **Absence is the rule, and it has a simple cause in most cases**: no host, and more missing arrows than a few logarithmic clusters can pay for. This is the sparse-frame theorem and its subset version.
2. **Presence needs a small cluster and a place for the points that miss it**, that is, a host. All the existence proofs (anchors, seed theorems) build on this.
3. **The open cases are mostly frames with a host in which the small cluster is still constrained from two sides.** In the language of [four-point-frames.md](four-point-frames.md), some cluster must lie in $Z(P_t)\cap Z(P_{t'})$. Frame 215, the last four-point frame to be settled, is of this kind (although it has no host), and its proof in [Theorem 45](statements/045-frame-215-present.md) is the model for them.

None of the three patterns is a theorem as stated. They are observations on the frames with at most five points.

## Other values of $p$

Most of the proofs hold for every fixed $p$, and then so does the category. Where the range of $p$ is known to matter:

| Frames | present | oscillating | absent | Where |
|---|---|---|---|---|
| 215 and 30207 (frames of type E) | $p<0.7485$ | $0.7486<p<0.9509$ | probably for $p>0.951$ (proved except at one position of $n$) | [Theorem 52](statements/052-type-e.md) |
| 221 | $p<0.9313$ | $p>0.9314$ | never | [Theorem 55](statements/055-frame-221-every-p.md) |
| 30651, 30655 ([Theorem 39](statements/039-in-seeds.md) with a seed without a loop that a bulk point misses) | $p<0.9313$ | $p>0.9314$ | never | [Theorem 57](statements/057-in-seeds-every-p.md) |

For the following results only $p=\tfrac12$ is claimed; their exponents depend on $p$ and the category may change: Theorems [59](statements/059-chains.md), [62](statements/062-frames-30639-16239-present.md) and [64](statements/064-anchor-with-seed.md) , [77](statements/077-frame-30191-present.md) and [79](statements/079-mutual-pair-frames-present.md) (present), [66](statements/066-cut-off-piece.md), [67](statements/067-cut-off-cluster.md), [70](statements/070-cut-off-chain.md) and [76](statements/076-class-feeding-two-clusters.md) (absent), [71](statements/071-almost-absent.md) and [73](statements/073-present-at-exceptional-sizes.md) (oscillating). Proved for every $p$: the kernel, sparse, merged-host and cycle results and Theorems [68](statements/068-two-seeds-one-class.md), [69](statements/069-isolated-pair.md) and [75](statements/075-isolated-pair-independent-exception.md) (absent); the anchor construction and Theorems [41](statements/041-out-seed.md), [42](statements/042-forests.md), [44](statements/044-precise-link.md), [58](statements/058-anchored-out-seed.md) and [61](statements/061-frame-40703-present.md) (present).

So the picture above, and with it the set of axioms, belongs to $p=\tfrac12$.

## Reproducing

```sh
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 4 all > /tmp/classes4.txt
java -cp target/classes com.corbalab.thesis.CentralFrames 5 all > /tmp/classes5.txt
cd .. && python3 thesis/scripts/frames_overview_svg.py 4 /tmp/classes4.txt thesis/four-point-frames.svg
python3 thesis/scripts/frames_overview_svg.py 5 /tmp/classes5.txt thesis/five-point-frames.svg
cd java && java -cp target/classes com.corbalab.thesis.SampleFrames 6 300 11   # the six-point sample (about 8 minutes)
```
