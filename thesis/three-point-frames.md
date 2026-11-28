# Three-point frames

*Written in November 2026. It is not part of the 2002 thesis and has not been reviewed by anyone else. This is the first of three documents that follow the work through the frame sizes: this one, [four-point-frames.md](four-point-frames.md) and [five-point-frames.md](five-point-frames.md). Every theorem, lemma, proposition and corollary has a global number and its own file, with its proof, in [statements/](statements/README.md); the documents link to them. The overall picture is in [classification.md](classification.md) and the [README](../README.md).*

## The question

A frame with a central point $x$ and two other points $y_1,y_2$ is determined by the four possible arrows among $y_1,y_2$ (two loops and two arrows between them). That gives sixteen frames, ten up to exchanging $y_1$ and $y_2$. The Java programs number them by a 4-bit **pattern**: bit 0 is the loop at $y_1$, bit 1 the arrow $y_1\to y_2$, bit 2 the arrow $y_2\to y_1$, bit 3 the loop at $y_2$. The thesis treats patterns 0 and 2 ($K_3$ and $K_4$, section 3.3.6 and Appendix 5.1) and leaves the others to numerical experiments (p. 35).

For each frame $\mathcal F$ the question is whether a random frame with $n$ points almost surely has an $\mathcal F$-partition (the frame is **present**) or almost surely has none (it is **absent**, and then $\chi_{\mathcal F}$ is almost surely valid). Notation is collected in [statements/README.md](statements/README.md).

## The answer

All sixteen frames are settled, for every fixed $0<p<1$: eleven are absent and five are present.

For a 3-point frame with central point $x$, the point $x$ has a loop, so a kernel must be a subset of $\{y_1,y_2\}$:

| Kernel | Condition | Patterns |
|---|---|---|
| $\{y_1,y_2\}$ | no arrows at all among $y_1,y_2$ | 0 ($K_3$) |
| $\{y_2\}$ | $y_2$ has no loop and $y_1\to y_2$ is present | 2 ($K_4$), 3, 6 ($K_6$), 7 |
| $\{y_1\}$ | $y_1$ has no loop and $y_2\to y_1$ is present | 4, 6 ($K_6$), 12, 14 |

So [Theorem 3](statements/003-frames-with-kernel.md) applies to patterns 0, 2, 3, 4, 6, 7, 12 and 14.

The status of all sixteen frames is then:

| Patterns | Existence of a partition | Reason |
|---|---|---|
| 0, 2, 4, 6 | almost surely false | [Theorem 3](statements/003-frames-with-kernel.md) (also: the expectation tends to $0$) |
| 3, 7, 12, 14 | almost surely false | [Theorem 3](statements/003-frames-with-kernel.md) (although the expectation grows) |
| 1, 8 ($K_5$) | almost surely false | [Theorem 5](statements/005-k5-absent.md); $K_5$ has no kernel |
| 9 ($K_9$) | almost surely false | [Theorem 7](statements/007-k9-absent.md); $K_9$ has no kernel |
| 5, 10, 11, 13, 15 | almost surely true | explicit partitions, [Theorem 8](statements/008-three-point-present.md) |

![The sixteen 3-point central frames, coloured by status](three-point-frames.svg)

The figure redraws the frames of p. 35 of the thesis, numbered by pattern and coloured by the status above. The grey label under each frame is the growth label from the thesis, based on the 2002 numerics. On p. 35 the frames are in a different order: going along a row, the second column adds a loop at $y_1$ and the third adds $y_1\to y_2$; going down, the second row adds a loop at $y_2$ and the third adds $y_2\to y_1$.

## Absence

**Kernels.** A *kernel* of a frame is a non-empty set that is independent (no arrows inside it, loops included) and dominating (every other point sends an arrow into it). A random frame almost surely has none:

- [Theorem 1](statements/001-no-kernels.md): the expected number of kernels is $O(1/\sqrt{\log n})$. This is a result of Le Bars (2002); the proof here was found independently and gives an explicit rate for every $p$. It uses [Lemma 2](statements/002-poisson-sum.md), a bound for a sum of Poisson probabilities that recurs in later proofs.
- [Theorem 3](statements/003-frames-with-kernel.md): a frame that has a kernel is therefore absent, and [Corollary 4](statements/004-kernel-axioms.md) draws the consequence for its formula.

This settles eight of the sixteen frames at once (patterns 0, 2, 3, 4, 6, 7, 12, 14). All eight formulae follow from the formula of the two-point frame $K_2$ (the remark in [Theorem 3](statements/003-frames-with-kernel.md)), so none of them is a new axiom.

Four of the eight (patterns 3, 7, 12, 14) have an expected number of partitions that *grows*. The reason is that in the rare frames with a kernel the other points can be divided in exponentially many ways. This was the first sign that counting partitions does not decide the question.

**The frames without a kernel.** Three frames (patterns 1, 8 and 9) are absent for other reasons, by bounding the expected number of partitions. The same method also gives a direct proof for pattern 6:

- [Theorem 5](statements/005-k5-absent.md): $K_5$ (pattern 1, and its mirror image pattern 8). Probability $O((\log n)^{3}/n)$.
- [Theorem 7](statements/007-k9-absent.md): $K_9$ (pattern 9), two points with loops and no arrows between them. Probability $O(1/\log n)$; the proof needs a pairing of two Poisson-type sums.
- [Theorem 6](statements/006-pattern-6-absent.md): pattern 6. It has a kernel, so it is covered by [Theorem 3](statements/003-frames-with-kernel.md); this direct proof was written first and is where [Lemma 2](statements/002-poisson-sum.md) originated.

$K_5$ and $K_9$ do not map onto a smaller absent frame, so their formulae are independent axioms ([Corollary 12](statements/012-minimal-absent-frames.md) in the next document).

## Presence

- [Theorem 8](statements/008-three-point-present.md): patterns 5, 10, 11, 13 and 15 are present, with probability tending to $1$ exponentially fast. The partitions are built from one or two single-point clusters. The construction is generalised in [Lemma 10](statements/010-anchor-construction.md).

## What three points showed

- **The expected number of partitions misleads.** It grows for four absent frames. What decides is the probability that a partition exists.
- **Loops matter.** In random digraphs without loops kernels almost surely exist (Fernandez de la Vega 1990). Here an independent set of $k$ points needs $k^{2}$ absent arrows instead of $k(k-1)$, and the extra factor $q^{k}$ turns existence into non-existence.
- **Three sizes of cluster.** In every partition that occurs, a cluster is a single point, or has about $\log_{1/q}n$ points, or a constant fraction of all points.

## Reproducing

```sh
cd java && ./mvnw verify                                   # builds and runs the tests
./mvnw exec:java -Dexec.args="50 0 15"                      # the 2001 program GeneralMorphismFrame: expected numbers for all sixteen patterns
python3 ../thesis/scripts/three_point_frames_svg.py ../thesis/three-point-frames.svg
```
