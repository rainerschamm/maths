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

### Four points: 22 new axioms, 1 frame open

There are 104 frames up to relabelling. Details are in [four-point-frames.md](thesis/four-point-frames.md), [sparse-frames-proof.md](thesis/sparse-frames-proof.md), [host-frames-proof.md](thesis/host-frames-proof.md) and [critical-frames-proof.md](thesis/critical-frames-proof.md).

| | Classes | Status |
|---|---|---|
| absent because they have a kernel | 47 | proved |
| absent because they map onto $K_5$ or $K_9$ (so redundant) | 23 | proved |
| absent by the sparse-frame theorem (below); all 18 are minimal | 18 | proved, **new as far as we know** |
| absent by merging the host into the centre (below): frames 93 and 107, both minimal | 2 | proved, **new as far as we know** |
| absent by the critical-cycle theorem (below): frames 311 and 371, both minimal | 2 | proved, **new as far as we know** |
| present, by the anchor construction | 9 | proved |
| present, by separate proofs: frames 221 and 319 (below) | 2 | proved (221 for $p<1-1/e$), **new as far as we know** |
| open: frame 215 | 1 | conjectured present, see below |

The 18 frames are 20, 21, 28, 29, 73, 82, 83, 89, 98, 99, 105, 113, 115, 121, 211, 214, 285 and 309 (codes as in `four-point-frames.md`). None of the 22 has a smaller absent image, so **each gives an axiom of $ML^{as}$ that is independent of $ML^{r}$ and of the formulae of all frames that are not its images.**

They were found numerically first: for the 25 frames not settled by kernels, transfer or anchors we computed the first-moment sum at $p=\tfrac12$ up to $n=10^{13}$ to $10^{100}$. Exactly the 18 decay like $e^{-c(\log n)^2}$; frame 93 decays like $(\log n)^2/n$, frame 107 like $1/\sqrt{\log n}$, and frames 311 and 371 like $(\log n)^{-3/2}$ with oscillations. The last three, **215, 221 and 319**, have a *growing* first-moment sum. That alone decides nothing; they are treated below. Frames 221 and 319 are proved present, and 215 is conjectured present.

### The sparse-frame theorem

This is the most general result so far ([sparse-frames-proof.md](thesis/sparse-frames-proof.md)). Let $\mathcal F$ have a central point and $m$ other points. Call one of the other points a *host* if it has every arrow to and from the other points, its own loop included, except exactly one arrow leading out of it. If

- at least $m+1$ of the $m^2$ possible arrows among the other points are absent, and
- $\mathcal F$ has no host,

then $\mathcal F$-partitions almost surely do not exist, with probability at most $e^{-c(\log n)^2}$, for every fixed $p$. **Proved.**

- The proof is two pages and does not count partitions. Without a host no cluster can have fewer than about $\log_{1/q}n$ points, and with $m+1$ absent arrows the clusters cannot all be that large.
- The earlier results for $K_5$, frame 20 and the cycle frames are special cases.
- Both conditions are sharp: with exactly $m$ absent arrows one gets the slowly decaying frames ($K_2$, $K_6$, $K_9$, 311, 371), and a host is what makes the present frames and frames 93 and 107 work.
- It bounds the probability, not the expectation. Three 4-point frames it covers have a *growing* expected number of partitions.
- At five points it leaves 138 of 3044 classes open; before it, 1127 were open.

### Frames with a host

The two 4-point frames with a host are settled in [host-frames-proof.md](thesis/host-frames-proof.md). A host has almost all the arrows of the central point, so its cluster is merged into the central cluster, and only the conditions that survive are kept. They concern two sets of points.

- **Frame 93:** the surviving conditions are exactly those used in the $K_5$ proof, which therefore applies unchanged. The probability of a partition is $O((\log n)^3/n)$. **Proved.**
- **Frame 107:** the surviving conditions describe a *nested kernel*: a set $U$ that is a kernel once a second set $W$ is removed, where $W$ is a kernel of the frame on $U\cup W$. The expected number of such pairs is $O(1/\sqrt{\log n})$, by a Poisson estimate inside a Poisson estimate. **Proved.** The exact expectation agrees to three decimals with the values computed earlier for frame 107.
- As a rule in the classifier, merging leaves 99 five-point classes open.

### Critical cycles

Frames 311 and 371 have loops at all three non-central points and exactly one arrow between each pair (a transitive tournament and a 3-cycle). They have 3 absent arrows, one too few for the sparse-frame theorem. In [critical-frames-proof.md](thesis/critical-frames-proof.md):

- Neither frame has a host, so by the first half of the sparse-frame proof all clusters have about $\log_{1/q}n$ points or more.
- For such clusters the count factorises into three Poisson probabilities arranged in a cycle, each pairing the size of one cluster with the parameter of the next. Unless the three sizes are equal, one factor is exponentially small.
- So the probability of a partition is $O((\log n)^{-3/2})$. **Proved**, for every cycle length $\ell\ge3$ with rate $(\log n)^{-\ell/2}$.
- The exact count agrees with the first-moment sums computed earlier for both frames. With this rule 89 five-point classes remain open.

### Any number of points: an infinite independent family

Let $C_m$ be a central point plus a directed cycle of length $m$ on the other points, without loops ($C_3$ is frame 98). In [cycle-frames-proof.md](thesis/cycle-frames-proof.md):

- $C_m$ is absent for every $m\ge3$. More generally, so is every central frame whose other points carry a loopless oriented graph on at least three points. **Proved.**
- The p-morphic images of $C_m$ are the reflexive point, $C_d$ for $d\mid m$, and $K_2$ when $m$ is even. **Proved**, and checked by brute force for $m\le9$.
- So for odd primes $p$ the frames $C_p$ are minimal absent frames, and **the formulae $\chi_{C_p}$ are infinitely many axioms of $ML^{as}$ beyond $ML^{r}$, none of which follows from the others.** This is the statement of Proposition 4.7 of Goranko (2020) for a family that works (see section 4). **New as far as we know.**

### Frames 319 and 221: present

[open-frames.md](thesis/open-frames.md) treats the other two frames with a growing first-moment sum.

- **Frame 319 is present. Proved.** A partition is built in five stages that use disjoint sets of arrows: a set $T$ that receives an arrow from every point (found with a small second-moment argument for its last few points), then two sets among the points that $T$ misses. All three clusters have about $\log_{1/q}n$ points, so this is the first present frame outside the anchor construction. In simulation every random frame with 48 or more points had a partition.
- **Frame 221 is present. Proved** for $p<1-1/e$, which includes $p=\tfrac12$. One independent set determines the whole partition. The proof counts independent sets of a size for which everything they force is typical: a given one then works with probability tending to $1$, and such sets exist by the classical second-moment argument for independent sets. In simulation 82% of random frames have a partition at $n=64$ and all 2000 at $n=256$.

### The seed theorems

[seed-lemma.md](thesis/seed-lemma.md) states the idea behind these two proofs in general.

- **A partition is a solution of a system of set equations.** For a set $S$ of points let $Z(S)$ be the set of points that send no arrow into $S$, and for a point $t$ of the frame let $N_t$ be the set of points with no arrow to $t$. Then clusters $(P_t)$ form a partition exactly when $Z(P_t)=\bigcup_{c\in N_t}P_c$ for every $t$. Since $|Z(S)|$ is typically $n\,q^{|S|}$, this ties the cluster sizes together, and it is the form in which all the later proofs read a frame.
- **Theorems A to D** are sufficient conditions for presence, checkable on the frame. All start from *seed* clusters of about $\log_{1/q}n$ points, chosen so that every set they force has its typical size. **Proved.**
  - A (in-seeds) contains the proof for frame 221, and B (out-seed) the one for 319.
  - C (forests) lets a forced set be split among several clusters, over any number of levels.
  - D adds one link where a forced set must have a precise size. A given seed then succeeds only with probability $n^{-c}$, but disjoint seeds succeed independently, so many are tried.
- They settle 10 of the 89 open five-point frames.
- Combining anchors with seeds cannot help below six points: such a frame needs at least five non-central points.
- Most of the frames still open have a cluster that must lie in $Z(P_t)\cap Z(P_{t'})$ for two different clusters, the difficulty of frame 215.

### The open five-point frames

[five-point-open.md](thesis/five-point-open.md) is a survey of what is left: **70 of 3044 classes**.

- Eleven open frames have a cycle of missing arrows. The critical-cycle theorem applies to none of them as it stands.
- Looking at them gave a **stronger sparse-frame theorem**: it is enough that some set of points without hosts has more missing arrows than points. **Proved** (a two-line extension). It settles two of the eleven and seven other frames.
- For one more (15799) the expected number of partitions was computed exactly up to $n=2^{263}$: it tends to $0$ like $0.1/(\log_2n)^2$. Very probably absent; a proof in the style of $K_9$ is not written.
- Four of the eleven have fast-growing sums, four are unclear.
- Of the 70, 55 have the frame-215 difficulty.

### Frame 215: probably present, in a new way

Frame 215 is the hardest of the three, and we have no proof either way. [frame-215.md](thesis/frame-215.md) contains what is established.

- **Proved:** a frame has a 215-partition exactly when it has an independent set with certain properties (a *suitable* set); the cluster of $y_3$ determines the rest. The expected number $E[Y_n]$ of suitable sets is an explicit sum, and it bounds the probability of a partition.
- **Simulated:** deciding 1500–2000 random frames exactly for each $n$ up to 1024, the fraction with a partition is 2–5% and agrees with $E[Y_n]$. Suitable sets occur singly.
- **Computed:** $E[Y_n]$ stays below $\tfrac14$ up to $n=2^{16}$ and then grows without bound ($3$ at $2^{20}$, $130$ at $2^{30}$, $10^{10}$ at $2^{60}$).
- **Conjectured:** frame 215 is present. The probability of a partition would pass $\tfrac12$ near $n=2^{18}$. A proof needs a second-moment argument. It was started and not completed; the note says which part is easy and where the difficulty lies.

If this is right, $\chi_{215}$ is not an axiom although it holds in about 95% of the frames with 1000 points. The growing first-moment sum (about $n^{1.9}$) turned out to count many partitions per suitable set, and says little about existence.

### Two further lemmas

- **Transfer.** If $\mathcal F$ maps onto an absent frame, $\mathcal F$ is absent and its formula is redundant. With the equivalence in Goranko (2020) this gives: an absent frame's formula is redundant exactly when the frame has a smaller absent image ([frame-20-proof.md](thesis/frame-20-proof.md), Part 1).
- **Anchor construction.** A sufficient condition for a frame to be present: some of its points can be realised as single "anchor" points, and every other point of the random frame can then be sorted by its arrows to and from the anchors ([four-point-frames.md](thesis/four-point-frames.md), Lemma 2). It covers exactly the present frames found so far.

### Software

[java/](java/) is a Maven project (JDK 21, `./mvnw verify`, 78 tests). It contains the 2001 programs and the new ones: `CentralFrames` (classification for any number of points) and `FullSum`, `TruncatedSum`, `HybridSum` (first-moment sums up to $n=10^{100}$) and `Frame215Search`, `OpenFrameSearch` (exact searches and simulation for frames 215, 221 and 319). See [java/README.md](java/README.md).

## 3. How we got here

1. Converted the thesis to Markdown ([thesis/zeroone.md](thesis/zeroone.md)) and ported the Java experiments.
2. Proved $K_5$ absent by the first-moment method, as an exercise extending Appendix 5.1.
3. Proved $K_6$ absent. Its expectation is of order $1/\log n$, so the proof needs Poisson estimates. This led to the 2-point frame and to kernels.
4. Proved that kernels are almost surely absent, which settled eight 3-point frames at once and explained the "growing" ones.
5. Proved $K_9$ absent (same technique, with an extra off-diagonal argument) and the five remaining frames present (explicit partitions). That completed three points.
6. Classified the 4-point frames, generalised the two constructions into lemmas, built evaluators for large $n$, and proved frame 20.
7. Wrote this README, and for it did the literature check that should have come first.
8. Prompted by that check, proved the cycle frames absent and determined their images, which gives an infinite independent family.
9. Looked for one lemma covering the 18 fast-decaying 4-point frames. The first attempts, by first moments, failed because several of these frames have a looped point whose cluster could be large. The proof that worked asks instead where the points that send no arrow into a small cluster can go.
10. Settled the two frames with a host, 93 and 107, by merging the host's cluster into the central one. For 107 this made the "kernel inside a kernel" model from the numerics into a proof.
11. Settled 311 and 371 by combining "no small cluster without a host" with a cyclic version of the $K_9$ estimate.
12. For frame 215, found that one cluster determines the others, which allows an exact search. Simulation and an exact expectation point to "present, but only for very large $n$".
13. Did the same for 221 and 319. Both are plainly present in simulation. 319 could be proved present by a staged construction. For 221 the planned overlap analysis turned out to be unnecessary once the right sets were counted.
14. Stated the two existence proofs as general theorems, then extended them to forests of forced sets and to one link of precise size. Together they reach 10 of the 89 open five-point frames. That is fewer than hoped, and it shows where the general rule is still missing on the "present" side: two sets with a common $Z$.
15. Tried the critical-cycle method on the eleven open frames with a cycle of missing arrows. It applied to none directly, but led to a stronger sparse-frame theorem (9 more frames) and to an exact computation for one frame that corrected a first, wrong, guess of "no limit".

## 4. Retrospective

### What the literature check changed

We compared our notes with Goranko and Kapron (2003), Le Bars (2002) and Goranko (2020) only at the end. The outcome:

1. **The kernel theorem is Le Bars's.** Goranko (2020) states that $\chi_{K_2}\in ML^{as}$ was proved by Le Bars (2002). Our proof in `kernel-proof.md` was found independently and gives an explicit rate for all $p$, but the result is not new. We have not seen Le Bars's proof and cannot compare the methods.
2. **The redundancy criterion is in Goranko (2020).** Part 1 of `frame-20-proof.md` is essentially Proposition 4.4 and the remark on minimal frames after Proposition 4.6.
3. **A possible problem with Proposition 4.7 of Goranko (2020).** The proposition gives frames $F_n$ (a central point $0$ and a path $1\to2\to\dots\to n$, no other loops) and states that the formulae $\chi_{F_n}$ are independent because the $F_n$ have no proper images. Unless we misread the definition, every $F_n$ has the kernel $\{n,n-2,n-4,\dots\}$, so it maps onto $K_2=F_1$ by sending the kernel to $y$ and the rest to $x$. Then $\chi_{F_1}\models\chi_{F_n}$ for all $n$, and the family is not independent. (Checked by brute force for $n\le7$ with `thesis/scripts/pmorphic_images.py`.) The cycle frames $C_p$ of section 2 give a family for which the statement does hold. The supporting step also seems to fail: $\forall x\exists y(Rxy\wedge\neg Ryy)$ is not preserved under bounded morphic images, because of the negative atom. The 2-cycle without loops satisfies it and maps onto the single reflexive point, which does not. The same sentence fails in the complete 3-point frame, which is present.
4. **So the question "are these all the missing axioms?" in section 4.2 of that paper seems to have the answer no.** $K_5$, $K_9$, the 22 four-point frames and the cycle frames are not detected by a first-order sentence preserved under bounded morphisms; they need the probabilistic argument. This agrees with the paper's alternative, that the axioms "may hinge on rather difficult combinatorial-probabilistic calculations".
5. **Not every frame need be present or absent.** Le Bars's formula has no asymptotic probability. In `four-point-frames.md` we guessed a present/absent dichotomy; it should be a trichotomy with "no limit" as a third case. We have not found a frame $\mathcal F$ whose partition probability has no limit, but the slowly oscillating expectations (kernels, frames 107, 311, 371) show the mechanism: an expectation that oscillates at constant order instead of decaying would do it.

### Are we on the right path?

We think so, with a narrower claim to novelty than we assumed.

- The programme is the one in Goranko (2020): determine the minimal absent frames. By Proposition 4.6 there, that is the combinatorial core of axiomatising $ML^{as}$.
- What we add is a first systematic answer for small frames: the complete 3-point list, two new minimal axioms there, the 4-point classification with 22 new minimal axioms, two new present frames and one frame left open (conjectured present), an infinite independent family of axioms, and a general theorem that settles nine tenths of the 5-point frames that were open.
- We have **not** touched the completeness side (derivability, Kripke completeness, recursive axiomatisability). Whether an infinite list of such axioms is complete is a separate problem.

### What to be careful about

- All proofs are unreviewed. The independent checks are: exact rational arithmetic for small $n$, exact sums against the bounds at many $n$, brute-force p-morphism searches, and for $n=4$ an exhaustive check over all 65,536 frames.
- Several closed-form bounds only become smaller than 1 for very large $n$ (frame 20: beyond $10^{12}$; the sparse-frame theorem at four points: beyond $10^{60}$; $K_9$: far beyond anything computable). The limit statements are unaffected, and the intermediate bounds are effective early.
- The numerics are for $p=\tfrac12$ in double precision, with stated ranges of validity.
- The 4-point classification depends on the 3-point proofs.

## 5. Next steps

1. **Frame 215**, the last open 4-point frame. It needs a genuine second-moment computation ([frame-215.md](thesis/frame-215.md)); the shortcut that settled 221 does not apply. With it the 4-point classification would be complete: 92 classes absent, 12 present.
2. **Two sets with a common $Z$.** This is what 55 of the 70 open five-point frames need, and what frame 215 needs. It is the one missing mechanism on the "present" side; the others (splitting forced sets, precise sizes) are now covered by [seed-lemma.md](thesis/seed-lemma.md).
3. **A general rule.** Five mechanisms are now known: no small cluster without a host (sparse frames), merging a host into the centre, Poisson products along cycles of absent arrows (critical frames), and for present frames anchors and seeds. The equations $Z(P_t)=\bigcup_{c\in N_t}P_c$ are the natural language for the rule: a frame should be present exactly when they can be solved in typical sizes. Frame 15799 should be provable absent by the $K_9$ method with one extra factor ([five-point-open.md](thesis/five-point-open.md)).
4. **More infinite families.** The cycle frames show that minimal absent frames exist at every size $p+1$. Four points give 22, and five points at least 311. Is there a description of all minimal absent frames?
5. **No-limit frames.** Look for a frame whose partition probability has no limit; the critical frames are the place to look.
6. **Sharper rates and effective bounds.** Several closed forms only take effect for astronomically large $n$.
7. **Housekeeping.** Pages 34 and 35 of the thesis are missing from the LaTeX source and the Markdown conversion (they are in the PDF). The proofs should be typeset and reviewed.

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

Suggested reading order: [kernel-proof.md](thesis/kernel-proof.md), [one-loop-frame-proof.md](thesis/one-loop-frame-proof.md), [pattern-9-frame-proof.md](thesis/pattern-9-frame-proof.md), [existence-proof.md](thesis/existence-proof.md), [four-point-frames.md](thesis/four-point-frames.md), [frame-20-proof.md](thesis/frame-20-proof.md), [cycle-frames-proof.md](thesis/cycle-frames-proof.md), [sparse-frames-proof.md](thesis/sparse-frames-proof.md), [host-frames-proof.md](thesis/host-frames-proof.md), [critical-frames-proof.md](thesis/critical-frames-proof.md). For a first look, read `cycle-frames-proof.md` and `sparse-frames-proof.md`: they are short and self-contained, and they contain the strongest results.

## References

- V. Goranko and B. Kapron, *The modal logic of the countable random frame*, Archive for Mathematical Logic 42 (2003), 221–243.
- J.-M. Le Bars, *The 0-1 law fails for frame satisfiability of propositional modal logic*, Proceedings of LICS 2002, 225–234.
- V. Goranko, *The modal logic of almost sure frame validities in the finite*, Advances in Modal Logic 13 (2020), 249–268. <http://www.aiml.net/volumes/volume13/Goranko.pdf>
- W. Fernandez de la Vega, *Kernels in random graphs*, Discrete Mathematics 82 (1990), 213–217.
- R. Schamm, *Zero-one laws and almost sure validities on finite structures*, MSc dissertation, Rand Afrikaans University, 2002. [PDF](thesis/original/zeroone_from_uj.pdf)
