# Almost sure frame validities: the 2002 thesis, revisited

This repository contains

- the MSc dissertation *Zero-One Laws and Almost Sure Validities on Finite Structures* (R. Schamm, Rand Afrikaans University, 2002), with its Java experiments, and
- follow-up work done in November 2026 on the question the thesis left open: **which finite frames with a central point give almost surely valid formulae $\chi_{\mathcal F}$?**

The follow-up work was done in conversation with Claude Code (Anthropic's AI assistant). The proofs were drafted by the AI, checked against exact computations wherever that was possible, and read by me. **None of it has been reviewed by a logician or probabilist.** This README says what is claimed, how far each claim has been checked, and what we think should come next.

## 1. The question

Notation follows the thesis and Goranko (2020). A *random frame* has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $p$. $ML^{r}$ is the logic of the countable random frame and $ML^{as}$ the logic of the formulae that are almost surely valid in the finite.

- For a finite frame $\mathcal F$, the formula $\chi_{\mathcal F}$ fails in a frame $\mathcal G$ exactly when $\mathcal F$ is a p-morphic image of $\mathcal G$, that is, when $\mathcal G$ has an *$\mathcal F$-partition* (kernel partition).
- $\chi_{\mathcal F}\notin ML^{r}$ exactly when $\mathcal F$ has a *central point* (a point with arrows to and from every point, itself included).
- So the candidates for axioms of $ML^{as}$ beyond $ML^{r}$ are the $\chi_{\mathcal F}$ for frames $\mathcal F$ with a central point whose partitions almost surely do **not** exist. We call such a frame **absent**, and a frame whose partitions almost surely exist **present**.

Goranko (2020) conjectures that $ML^{r}$ together with these formulae axiomatises $ML^{as}$ (Conjecture 4.5), shows that they capture $ML^{as}$ semantically over finite frames (Proposition 4.6), and asks how to identify them. Only the *minimal* absent frames matter: those with no smaller absent p-morphic image.

The 2002 thesis computed the expected number of partitions $E[X^n_{\mathcal F}]$ for the sixteen 3-point frames and labelled them by growth rate. It proved one case ($K_4$, Appendix 5.1). What "growth" means for the existence of a partition was left open.

## 2. Results

Status labels: **proved** means there is a written proof in this repository, unreviewed. **numerical** means supported by computed expectations only.

### What was already known (found in the literature check, section 4)

| Result | Source |
|---|---|
| Double kernels are almost surely absent ($\chi_{K_3}\in ML^{as}\setminus ML^{r}$) | Goranko and Kapron (2003) |
| Kernels are almost surely absent in random frames ($\chi_{K_2}\in ML^{as}$); the zero-one law fails for frame validity | Le Bars (2002) |
| $\mathcal G\twoheadrightarrow\mathcal F$ iff $\chi_{\mathcal F}\models\chi_{\mathcal G}$; only minimal frames are needed | Goranko (2020), Propositions 4.2 and 4.4 |

### Three points: all sixteen frames are classified

![The sixteen 3-point central frames, coloured by status](thesis/three-point-frames.svg)

"Pattern" is the 4-bit code of the arrows among $y_1,y_2$ used by the Java programs. The grey labels are the growth labels from p. 35 of the thesis.

| Frames | Result | Status | Where |
|---|---|---|---|
| 0, 2, 3, 4, 6, 7, 12, 14 (the frames with a kernel) | absent; $P(\text{kernel})=O(1/\sqrt{\log n})$ for every fixed $p$ | proved (re-proves Le Bars's theorem, with a rate) | [kernel-proof.md](thesis/kernel-proof.md) |
| 1, 8 ($K_5$: one loop) | absent; $E=O((\log n)^3/n)$ | proved, **new as far as we know** | [one-loop-frame-proof.md](thesis/one-loop-frame-proof.md) |
| 9 ($K_9$: two loops, no arrows between) | absent; $E=O(1/\log n)$ | proved, **new as far as we know** | [pattern-9-frame-proof.md](thesis/pattern-9-frame-proof.md) |
| 5, 10, 11, 13, 15 | **present**; failure probability exponentially small | proved, **new as far as we know** | [existence-proof.md](thesis/existence-proof.md) |
| 6 ($K_6$) directly | $E=O(1/\log n)$, sharp | proved (superseded by the kernel result; it introduced the Poisson technique) | [pattern-6-frame-proof.md](thesis/pattern-6-frame-proof.md) |

Consequences:

- **The minimal absent frames with at most three points are $K_2$, $K_5$ and $K_9$.** $K_3$, $K_4$, $K_6$ and the other five frames with a kernel all map onto $K_2$, so their formulae follow from $\chi_{K_2}$. $K_5$ and $K_9$ have no kernel, so $\chi_{K_5}$ and $\chi_{K_9}$ are axioms of $ML^{as}$ that are independent of $\chi_{K_2}$ and of each other.
- **The growth labels of 2002 do not decide existence.** Every "No growth" frame is indeed absent. But four frames with *growing* expectation (3, 7, 12, 14) are absent too: they have a kernel, and in the rare frames with a kernel there are exponentially many partitions. The five present frames needed a different argument altogether, an explicit construction.

### Four points: classification and a first new axiom

There are 104 frames up to relabelling. Details are in [four-point-frames.md](thesis/four-point-frames.md).

| | Classes | Status |
|---|---|---|
| absent because they have a kernel | 47 | proved |
| absent because they map onto $K_5$ or $K_9$ (so redundant) | 23 | proved |
| present, by the anchor construction (Lemma 2) | 9 | proved |
| open in the classifier | 25 | 2 proved absent, 23 see below |

The 25 open frames are exactly the ones where new axioms can come from. For them we computed the first-moment sum at $p=\tfrac12$ up to $n=10^{13}$ to $10^{100}$:

- **18 frames decay like $e^{-c(\log n)^2}$.** Two of them are **proved** absent: **frame 20** (arrows $y_1\to y_3$ and a loop at $y_2$) in [frame-20-proof.md](thesis/frame-20-proof.md), and **frame 98** (the directed 3-cycle) in [cycle-frames-proof.md](thesis/cycle-frames-proof.md). Neither has a kernel or a smaller absent image, so $\chi_{20}$ and $\chi_{98}$ are new independent axioms. The other 16 are numerical.
- **Frames 311 and 371** decay slowly with oscillations, like the kernel count. Numerical.
- **Frames 93 and 107** have two large clusters. Frame 93 decays like $(\log n)^2/n$. Frame 107 decays like $1/\sqrt{\log n}$, and a closed model ("a kernel inside a kernel") matches the computed values to four decimals. Numerical.
- **Frames 215, 221 and 319** have growing expectation. Undecided; the 3-point case shows that growth proves nothing.

Running the same classifier on 5 points leaves 1127 of 3044 classes open.

### Any number of points: an infinite independent family

Let $C_m$ be a central point plus a directed cycle of length $m$ on the other points, without loops ($C_3$ is frame 98). In [cycle-frames-proof.md](thesis/cycle-frames-proof.md):

- $C_m$ is absent for every $m\ge3$. More generally, so is every central frame whose other points carry a loopless oriented graph on at least three points. **Proved.**
- The p-morphic images of $C_m$ are the reflexive point, $C_d$ for $d\mid m$, and $K_2$ when $m$ is even. **Proved**, and checked by brute force for $m\le9$.
- So for odd primes $p$ the frames $C_p$ are minimal absent frames, and **the formulae $\chi_{C_p}$ are infinitely many axioms of $ML^{as}$ beyond $ML^{r}$, none of which follows from the others.** This is the statement of Proposition 4.7 of Goranko (2020) for a family that works (see section 4). **New as far as we know.**

### Two general lemmas

- **Transfer.** If $\mathcal F$ maps onto an absent frame, $\mathcal F$ is absent and its formula is redundant. With the equivalence in Goranko (2020) this gives: an absent frame's formula is redundant exactly when the frame has a smaller absent image ([frame-20-proof.md](thesis/frame-20-proof.md), Part 1).
- **Anchor construction.** A sufficient condition for a frame to be present: some of its points can be realised as single "anchor" points, and every other point of the random frame can then be sorted by its arrows to and from the anchors ([four-point-frames.md](thesis/four-point-frames.md), Lemma 2). It covers exactly the present frames found so far.

### Software

[java/](java/) is a Maven project (JDK 21, `./mvnw verify`, 46 tests). It contains the 2001 programs and the new ones: `CentralFrames` (classification for any number of points) and `FullSum`, `TruncatedSum`, `HybridSum` (first-moment sums up to $n=10^{100}$). See [java/README.md](java/README.md).

## 3. How we got here

1. Converted the thesis to Markdown ([thesis/zeroone.md](thesis/zeroone.md)) and ported the Java experiments.
2. Proved $K_5$ absent by the first-moment method, as an exercise extending Appendix 5.1.
3. Proved $K_6$ absent. Its expectation is of order $1/\log n$, so the proof needs Poisson estimates. This led to the 2-point frame and to kernels.
4. Proved that kernels are almost surely absent, which settled eight 3-point frames at once and explained the "growing" ones.
5. Proved $K_9$ absent (same technique, with an extra off-diagonal argument) and the five remaining frames present (explicit partitions). That completed three points.
6. Classified the 4-point frames, generalised the two constructions into lemmas, built evaluators for large $n$, and proved frame 20.
7. Wrote this README, and for it did the literature check that should have come first.
8. Prompted by that check, proved the cycle frames absent and determined their images, which gives an infinite independent family.

## 4. Retrospective

### What the literature check changed

We compared our notes with Goranko and Kapron (2003), Le Bars (2002) and Goranko (2020) only at the end. The outcome:

1. **The kernel theorem is Le Bars's.** Goranko (2020) states that $\chi_{K_2}\in ML^{as}$ was proved by Le Bars (2002). Our proof in `kernel-proof.md` was found independently and gives an explicit rate for all $p$, but the result is not new. We have not seen Le Bars's proof and cannot compare the methods.
2. **The redundancy criterion is in Goranko (2020).** Part 1 of `frame-20-proof.md` is essentially Proposition 4.4 and the remark on minimal frames after Proposition 4.6.
3. **A possible problem with Proposition 4.7 of Goranko (2020).** The proposition gives frames $F_n$ (a central point $0$ and a path $1\to2\to\dots\to n$, no other loops) and states that the formulae $\chi_{F_n}$ are independent because the $F_n$ have no proper images. Unless we misread the definition, every $F_n$ has the kernel $\{n,n-2,n-4,\dots\}$, so it maps onto $K_2=F_1$ by sending the kernel to $y$ and the rest to $x$. Then $\chi_{F_1}\models\chi_{F_n}$ for all $n$, and the family is not independent. (Checked by brute force for $n\le7$ with `thesis/scripts/pmorphic_images.py`.) The cycle frames $C_p$ of section 2 give a family for which the statement does hold. The supporting step also seems to fail: $\forall x\exists y(Rxy\wedge\neg Ryy)$ is not preserved under bounded morphic images, because of the negative atom. The 2-cycle without loops satisfies it and maps onto the single reflexive point, which does not. The same sentence fails in the complete 3-point frame, which is present.
4. **So the question "are these all the missing axioms?" in section 4.2 of that paper seems to have the answer no.** $K_5$, $K_9$, frame 20 and the cycle frames are not detected by a first-order sentence preserved under bounded morphisms; they need the probabilistic argument. This agrees with the paper's alternative, that the axioms "may hinge on rather difficult combinatorial-probabilistic calculations".
5. **Not every frame need be present or absent.** Le Bars's formula has no asymptotic probability. In `four-point-frames.md` we guessed a present/absent dichotomy; it should be a trichotomy with "no limit" as a third case. We have not found a frame $\mathcal F$ whose partition probability has no limit, but the slowly oscillating expectations (kernels, frames 107, 311, 371) show the mechanism: an expectation that oscillates at constant order instead of decaying would do it.

### Are we on the right path?

We think so, with a narrower claim to novelty than we assumed.

- The programme is the one in Goranko (2020): determine the minimal absent frames. By Proposition 4.6 there, that is the combinatorial core of axiomatising $ML^{as}$.
- What we add is a first systematic answer for small frames: the complete 3-point list, two new minimal axioms there, the 4-point classification with two more proved axioms and about twenty numerical candidates, an infinite independent family of axioms, and techniques that go beyond single cases.
- We have **not** touched the completeness side (derivability, Kripke completeness, recursive axiomatisability). Whether an infinite list of such axioms is complete is a separate problem.

### What to be careful about

- All proofs are unreviewed. The independent checks are: exact rational arithmetic for small $n$, exact sums against the bounds at many $n$, brute-force p-morphism searches, and for $n=4$ an exhaustive check over all 65,536 frames.
- Several closed-form bounds only become smaller than 1 for very large $n$ (frame 20: beyond $10^{12}$; $K_9$: far beyond anything computable). The limit statements are unaffected, and the intermediate bounds are effective early.
- The numerics are for $p=\tfrac12$ in double precision, with stated ranges of validity.
- The 4-point classification depends on the 3-point proofs.

## 5. Next steps

1. **One lemma for the fast decayers** instead of sixteen separate proofs. The proof for the cycle frames already covers every loopless oriented frame; the remaining fast decayers all have loops, as frame 20 does.
2. **More infinite families.** The cycle frames show that minimal absent frames exist at every size $p+1$. Which other families are there, and is there a description of all minimal absent frames?
3. **Rigorous proofs for frames 107, 93, 311 and 371**, using the Poisson technique (107 needs it twice, nested).
4. **Frames 215, 221 and 319.** Either a structural obstruction, as for kernels, or a second-moment or constructive proof of existence.
5. **A general rule.** In every case so far, each cluster of a typical partition is either of size $O(\log n)$ or linear. A rule in terms of such small/big labellings would classify frames by a finite check, and should also say when no limit exists. A concrete test: look for a 5-point frame with oscillating expectation of constant order.
6. **Housekeeping.** Pages 34 and 35 of the thesis are missing from the LaTeX source and the Markdown conversion (they are in the PDF). The proofs should be typeset and reviewed.

Questions for a reader who knows the area:

- Are $\chi_{K_5}$ and $\chi_{K_9}$ known?
- Is our reading of Proposition 4.7 correct?
- Does the independent family $\{\chi_{C_p}\}$ help with Conjecture 4.8, or is more needed? It does not exclude a finite axiomatisation by formulae of another shape.

## 6. Layout

| Path | Contents |
|---|---|
| [thesis/original/](thesis/original/) | The 2002 files: LaTeX source, PostScript figures, the PDF of the thesis |
| [thesis/zeroone.md](thesis/zeroone.md), [thesis/Summary.md](thesis/Summary.md) | Markdown conversions of the thesis and its abstract |
| `thesis/*-proof.md`, [thesis/four-point-frames.md](thesis/four-point-frames.md) | The 2026 notes listed above |
| [thesis/scripts/](thesis/scripts/) | Two Python scripts (standard library only): the brute-force p-morphism check and the generator of the figure |
| [java/](java/) | The experiments and evaluators |

Suggested reading order: [kernel-proof.md](thesis/kernel-proof.md), [one-loop-frame-proof.md](thesis/one-loop-frame-proof.md), [pattern-9-frame-proof.md](thesis/pattern-9-frame-proof.md), [existence-proof.md](thesis/existence-proof.md), [four-point-frames.md](thesis/four-point-frames.md), [frame-20-proof.md](thesis/frame-20-proof.md), [cycle-frames-proof.md](thesis/cycle-frames-proof.md). The last one is the shortest and is self-contained.

## References

- V. Goranko and B. Kapron, *The modal logic of the countable random frame*, Archive for Mathematical Logic 42 (2003), 221–243.
- J.-M. Le Bars, *The 0-1 law fails for frame satisfiability of propositional modal logic*, Proceedings of LICS 2002, 225–234.
- V. Goranko, *The modal logic of almost sure frame validities in the finite*, Advances in Modal Logic 13 (2020), 249–268. <http://www.aiml.net/volumes/volume13/Goranko.pdf>
- W. Fernandez de la Vega, *Kernels in random graphs*, Discrete Mathematics 82 (1990), 213–217.
- R. Schamm, *Zero-one laws and almost sure validities on finite structures*, MSc dissertation, Rand Afrikaans University, 2002. [PDF](thesis/original/zeroone_from_uj.pdf)
