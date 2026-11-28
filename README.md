# Almost sure frame validities: the 2002 thesis, revisited

This repository contains

- the MSc dissertation *Zero-One Laws and Almost Sure Validities on Finite Structures* (R. Schamm, Rand Afrikaans University, 2002), with its Java experiments, and
- follow-up work done in November 2026 on the question the thesis left open: **which finite frames with a central point give almost surely valid formulae $\chi_{\mathcal F}$?**

The follow-up work was done in conversation with Claude Code (Anthropic's AI assistant). The proofs were drafted by the AI, checked against exact computations wherever that was possible, and read by me. **None of it has been reviewed by a logician or probabilist.** This README says what is claimed, how far each claim has been checked, and what is open.

## 1. The question

Notation follows the thesis and Goranko (2020). A *random frame* has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $p$; $q=1-p$. $ML^{r}$ is the logic of the countable random frame and $ML^{as}$ the logic of the formulae that are almost surely valid in the finite.

- For a finite frame $\mathcal F$, the formula $\chi_{\mathcal F}$ fails in a frame $\mathcal G$ exactly when $\mathcal F$ is a p-morphic image of $\mathcal G$, that is, when $\mathcal G$ has an *$\mathcal F$-partition* (kernel partition).
- $\chi_{\mathcal F}\notin ML^{r}$ exactly when $\mathcal F$ has a *central point* (a point with arrows to and from every point, itself included).
- So the candidates for axioms of $ML^{as}$ beyond $ML^{r}$ are the $\chi_{\mathcal F}$ for frames $\mathcal F$ with a central point whose partitions almost surely do **not** exist. We call such a frame **absent**, and a frame whose partitions almost surely exist **present**.

Goranko (2020) conjectures that $ML^{r}$ together with these formulae axiomatises $ML^{as}$ (Conjecture 4.5), shows that they capture $ML^{as}$ semantically over finite frames (Proposition 4.6), and asks how to identify them. Only the *minimal* absent frames matter: those with no smaller absent p-morphic image.

The 2002 thesis computed the expected number of partitions for the sixteen 3-point frames and labelled them by growth rate. It proved one case ($K_4$). What "growth" means for the existence of a partition was left open.

## 2. Where things stand

Frames are counted up to relabelling of the non-central points.

| Frames with a central point and … | 2 other points | 3 other points | 4 other points |
|---|---|---|---|
| number of frames | 10 | 104 | 3044 |
| **proved absent** | 7 | 92 | 2964 |
| **proved present** | 3 | 12 | 71 |
| almost absent (see below) | 0 | 0 | 4 |
| open | 0 | 0 | 5 |
| minimal absent frames (independent axioms) | 2 | 22 | 406 |

- **Three points: complete.** Besides the known kernel frame $K_2$, the minimal axioms are $\chi_{K_5}$ and $\chi_{K_9}$.
- **Four points: complete** (for $p=\tfrac12$). The last frame, 215, needed a second-moment proof.
- **Five points: 99.7% classified.** Four more frames are *almost absent*: the probability of a partition tends to $0$ along a set of sizes of density $1$, and they may have no limiting probability even at $p=\tfrac12$. Five are open.
- **Three categories, not two.** A frame is *absent*, *present* or *oscillating* (no limiting probability). Oscillating frames are proved to exist for some $p\ne\tfrac12$; [classification.md](thesis/classification.md) has the definitions and the ranges of $p$.
- **Every size:** an infinite family of independent axioms (odd prime cycles), and general theorems for absence and for presence.

"Proved" means there is a written proof in this repository, unreviewed. The table is for $p=\tfrac12$. Two of the twelve four-point present frames are proved for a restricted range of $p$: frame 221 for $p<0.9313$, and frame 215 for $p<0.7485$. Both restrictions are real: for larger $p$ these frames have no limiting probability, and frame 215 is probably absent for $p>0.951$ (see below).

### The pictures

![The sixteen 3-point frames](thesis/three-point-frames.svg)

![The 104 four-point frames](thesis/four-point-frames.svg)

The five-point figure has 3044 small diagrams and is a 3.4 MB file: [thesis/five-point-frames.svg](thesis/five-point-frames.svg). The colours and what they show are explained in [thesis/classification.md](thesis/classification.md).

### Patterns visible in the classification

From [classification.md](thesis/classification.md), with $m$ the number of non-central points and $f$ the number of missing arrows among them:

- **Many missing arrows force absence.** Every frame with $f\ge3,5,8$ (for $m=2,3,4$) is proved absent.
- **Present frames have fewer, but there is no sharp bound.** The largest $f$ of a present frame is $2,4,7$; the pattern $2m-2$ that the first results suggested is false.
- **Hosts are the dividing line.** A *host* is a non-central point with every arrow except one that leads out of it. Of the 2778 five-point frames in which no point has a host, 2768 are absent. Almost all present and open frames have one.
- **Loops.** With three or more points without a loop ($m=4$), every frame is absent.

These are observations on small frames, not theorems.

## 3. The results

### Already known (found in the literature check, section 5)

| Result | Source |
|---|---|
| Double kernels are almost surely absent ($\chi_{K_3}\in ML^{as}\setminus ML^{r}$) | Goranko and Kapron (2003) |
| Kernels are almost surely absent in random frames ($\chi_{K_2}\in ML^{as}$); the zero-one law fails for frame validity | Le Bars (2002) |
| $\mathcal G\twoheadrightarrow\mathcal F$ iff $\chi_{\mathcal F}\models\chi_{\mathcal G}$; only minimal frames are needed | Goranko (2020), Propositions 4.2 and 4.4 |

### Absence: frames whose formula is almost surely valid

| Result | Statement in brief | Where |
|---|---|---|
| Kernels | A random frame has a kernel with probability $O(1/\sqrt{\log n})$; so every frame with a kernel is absent. Re-proves Le Bars's theorem, with a rate, for all $p$. | [kernel-proof.md](thesis/kernel-proof.md) |
| $K_5$, $K_6$, $K_9$ | First-moment proofs with rates $(\log n)^3/n$, $1/\log n$, $1/\log n$. $K_5$ and $K_9$ have no kernel. | [one-loop-frame-proof.md](thesis/one-loop-frame-proof.md), [pattern-6-frame-proof.md](thesis/pattern-6-frame-proof.md), [pattern-9-frame-proof.md](thesis/pattern-9-frame-proof.md) |
| Transfer | If $\mathcal F$ maps onto an absent frame, $\mathcal F$ is absent and its formula is redundant. | [four-point-frames.md](thesis/four-point-frames.md) |
| **Sparse-frame theorem** | If some set of points without hosts has more missing arrows among them than points, the frame is absent, with probability at most $e^{-c(\log n)^2}$. The most general absence result: it settles 18 four-point and 370 five-point frames. | [sparse-frames-proof.md](thesis/sparse-frames-proof.md) |
| Hosts merged into the centre | Frames 93 and 107. The second needs a "nested kernel" count of order $1/\sqrt{\log n}$. | [host-frames-proof.md](thesis/host-frames-proof.md) |
| Critical cycles | Frames 311 and 371, with probability $O((\log n)^{-3/2})$. | [critical-frames-proof.md](thesis/critical-frames-proof.md) |
| **Cycle frames** | A central point plus a directed cycle of length $m\ge3$ is absent. Its images are determined exactly, so for odd primes $p$ the formulae $\chi_{C_p}$ are **infinitely many axioms, none of which follows from the others**. | [cycle-frames-proof.md](thesis/cycle-frames-proof.md) |
| Frame 20 | The first four-point axiom that was proved (now a case of the sparse-frame theorem). | [frame-20-proof.md](thesis/frame-20-proof.md) |
| **Cut-off classes (Theorems L1 to L3)** | A point without a loop gives an independent cluster $S$, and $Z(S)\setminus S$ is the union of the clusters that miss it. The frame is absent if a piece of that class is cut off from the rest of it (L1), if the class is cut off from a large cluster that also receives nothing from $S$ (L2), or if two such seeds share one class (L3). Each proof bounds the expected number of a small sub-configuration, with no assumption on cluster sizes. Settles 11 five-point frames, all minimal. L1, L2 for $p=\tfrac12$. | [absent-frames.md](thesis/absent-frames.md) |
| **Isolated pairs and cut-off chains (Theorems M, N)** | M: two clusters with loops and no arrows between them that share a twice cut-off exception; probability $O(n^{-0.8})$, every $p$. N: a chain $S$, $C=Z(S)\setminus S$, $Y=Z(C)$ in which $Y$ is cut off from $S$ or $C$; probability at most $3/\log_2n$, $p=\tfrac12$. Ten five-point frames. | [remaining-frames.md](thesis/remaining-frames.md) |
| **Absent at almost all sizes (Theorem O)** | For four five-point frames the probability of a partition tends to $0$ along a set of sizes of density $1$, while at the other sizes the expected number of configurations grows like $\sqrt{\log n}$. These frames have the status *almost absent* and are not counted as absent. | [remaining-frames.md](thesis/remaining-frames.md) |

### Presence: frames whose formula is almost surely not valid

| Result | Statement in brief | Where |
|---|---|---|
| Three points | Patterns 5, 10, 11, 13, 15 are present, by an explicit partition. | [existence-proof.md](thesis/existence-proof.md) |
| Anchor construction | A sufficient condition: some points are realised by single "anchor" points and the others sorted by their arrows to the anchors. | [four-point-frames.md](thesis/four-point-frames.md), Lemma 2 |
| Frames 319 and 221 | Present. In 319 all clusters have about $\log n$ points; these are the first present frames outside the anchor construction. | [open-frames.md](thesis/open-frames.md) |
| **Frame 215** | Present, for $p=\tfrac12$. A partition is determined by one independent set of nearly maximal size; the proof is a second-moment argument over such sets. In simulation only 2–10% of frames with $n\le2048$ have a partition; the probability passes $\tfrac12$ near $n=2^{18}$. | [frame-215.md](thesis/frame-215.md) |
| **Second-moment theorem (Theorem E)** | Frame 215 with any number of further points that have all arrows, for every $p$. The exponent $\Psi(n)$ of the expected number of configurations is explicit and depends on $p$ and on the arithmetic position of $n$. **Present** for $p<0.7485$; **no limiting probability** for $0.7486<p<0.9509$ (the probability of a partition comes arbitrarily close to both $0$ and $1$); probably absent for larger $p$. Settles the five-point frame 30207 at $p=\tfrac12$. **Theorem F** does the same for frame 221: present for $p<0.9313$ (the earlier proof needed $p<1-1/e\approx0.632$), no limiting probability beyond. **Theorem A′** extends this to all frames of Theorem A with that condition (at five points: 30651 and 30655). | [second-moment-theorem.md](thesis/second-moment-theorem.md) |
| **Anchored out-seeds (Theorem G)** | If a point has a host and the rest of the frame is an out-seed frame (Theorem B), the frame is present, for every $p$ and whatever the other arrows of that point are. The hosted point becomes a single-point cluster and the out-seed is built on the prescribed side of it. Settles 26 five-point frames, among them one with seven missing arrows. | [anchored-frames.md](thesis/anchored-frames.md) |
| **Three chains (Theorem H)** | Frames 16253, 30203, 30653 are present for $p=\tfrac12$: a seed without a loop whose class has a prescribed size, after which everything is typical. | [anchored-frames.md](thesis/anchored-frames.md) |
| **Theorems I, J, K** | Eight more five-point frames. J: frame 40703, the out-seed construction applied twice, every $p$. K: frames 30639 and 16239, a second moment as for frame 215. I: five frames with a single-point anchor and a seed without a loop, a second moment over pairs (anchor, seed). K and I for $p=\tfrac12$. | [eight-frames.md](thesis/eight-frames.md) |
| **Theorem H, fifth frame** | Frame 15831 is present ($p=\tfrac12$), with a forced independent cluster of about $2\log_2\log_2n$ points. | [remaining-frames.md](thesis/remaining-frames.md) |
| **Theorem H, fourth frame** | Frame 30139 is present ($p=\tfrac12$). It had been expected to be absent; it is realised with a cluster of about $0.45\log_2n$ points, a possibility the earlier sorting had not examined. | [absent-frames.md](thesis/absent-frames.md) |
| **Seed theorems A to D** | General sufficient conditions built on *seed* clusters of about $\log n$ points, chosen so that every set they force has its typical size. D handles one forced set of precise size by trying many disjoint seeds. | [seed-lemma.md](thesis/seed-lemma.md) |

A useful reformulation from [seed-lemma.md](thesis/seed-lemma.md): for a set $S$ of points let $Z(S)$ be the points that send no arrow into $S$, and for a point $t$ of the frame let $N_t$ be the points with no arrow to $t$. Then clusters $(P_t)$ form a partition exactly when

$$
Z(P_t)=\bigcup_{c\in N_t}P_c\qquad\text{for every }t .
$$

Since $|Z(S)|$ is typically $n\,q^{|S|}$, this ties the cluster sizes together. A frame is easy to realise when these equations can be solved with every set at its typical size.

### Computed or conjectured, not proved

| Claim | Evidence | Where |
|---|---|---|
| Frame 15799 (five points) is absent. | The expected number of partitions, computed exactly up to $n=2^{263}$, is about $0.1/(\log_2n)^2$. | [five-point-open.md](thesis/five-point-open.md) |
| Rates and sharpness | Tables comparing every bound with exact sums. | in each note |

### Software

[java/](java/) is a Maven project (JDK 21, `./mvnw verify`, 82 tests). It contains the 2001 programs and the new ones:

- `CentralFrames`: the classifier for any number of points. Every theorem above is a rule in it, and the tests check that no "absent" rule and "present" rule ever apply to the same frame.
- `FullSum`, `TruncatedSum`, `HybridSum`: first-moment sums up to $n=10^{100}$.
- `Frame215Search`, `OpenFrameSearch`: exact searches for partitions in a given frame, and simulation.

See [java/README.md](java/README.md).

## 4. What we learned

- **The answer can depend on $p$, and need not exist.** For frame 215 the proof at $p=\tfrac12$ generalises to every $p$ only as a statement about an exponent, and that exponent changes sign: present for $p<0.7485$, absent (probably) for $p>0.951$, and in between $\chi_{215}$ is valid in almost all frames of some sizes and almost none of others. The cause is that three cluster sizes must be integers near $\log_{1/q}n$ that hit targets within a bounded factor. Nothing changes at $p=\tfrac12$, but "the" logic $ML^{as}$ is a different object for different $p$.
- **Counting partitions misleads in both directions.** Four 3-point frames have a growing expected number of partitions and are absent (they have a kernel; in the rare frames with one there are exponentially many partitions). Frame 215 has a growing count, a probability of a few percent at every size one can simulate, and is present. The useful quantity is the number of configurations after everything forced has been removed.
- **Cluster sizes come in three kinds**, each with its own rule. A *small* cluster needs a host. Clusters of about $\log n$ points pay for every missing arrow between them. *Large* clusters must have loops and all arrows among themselves.
- **Absence is the rule.** In most frames no point has a host, and then a handful of missing arrows is already too many.
- **The first-moment method often needs help.** The proofs that worked removed forced structure first (kernels, merged hosts, typical sizes), and several do not count partitions at all.

## 5. Relation to the literature

We compared our notes with Goranko and Kapron (2003), Le Bars (2002) and Goranko (2020) only after the first results were written. The outcome:

1. **The kernel theorem is Le Bars's.** Goranko (2020) states that $\chi_{K_2}\in ML^{as}$ was proved by Le Bars (2002). Our proof was found independently and gives an explicit rate for all $p$, but the result is not new. We have not seen Le Bars's proof.
2. **The redundancy criterion is in Goranko (2020)**: Proposition 4.4 and the remark on minimal frames after Proposition 4.6.
3. **A possible problem with Proposition 4.7 of Goranko (2020).** It gives frames $F_n$ (a central point $0$ and a path $1\to2\to\dots\to n$) and states that the formulae $\chi_{F_n}$ are independent because the $F_n$ have no proper images. Unless we misread the definition, every $F_n$ has the kernel $\{n,n-2,n-4,\dots\}$, so it maps onto $K_2=F_1$, and $\chi_{F_1}\models\chi_{F_n}$ for all $n$. (Checked by brute force for $n\le7$ with `thesis/scripts/pmorphic_images.py`.) The supporting step also seems to fail: $\forall x\exists y(Rxy\wedge\neg Ryy)$ is not preserved under bounded morphic images. **The cycle frames $C_p$ give a family for which the statement does hold.**
4. **The question "are these all the missing axioms?"** in section 4.2 of that paper seems to have the answer no. $K_5$, $K_9$, the 22 four-point frames and the cycle frames are not detected by a first-order sentence preserved under bounded morphisms; they need the probabilistic argument, as the paper anticipates.
5. **Not every frame need be present or absent.** Le Bars's formula has no asymptotic probability. We have not found a frame whose partition probability has no limit. One candidate (frame 15799) was checked and its count tends to $0$.

## 6. What is open

1. **The 4 almost absent and 5 open five-point frames** ([remaining-frames.md](thesis/remaining-frames.md)). *Four* (13111, 14139, 15159, 30077) are almost absent; whether the probability of a partition stays away from $0$ at the remaining sizes is the most interesting open question here, since a yes would mean that $\chi_{\mathcal F}$ has no asymptotic probability in the uniform case. *Two* (15799, 29951) are expected absent with a slow decay and need sharp first-moment bounds. *Two* (40699, 46973) are expected present and need a second moment for pairs of mutually isolated sets. *One* (30191) is too close to call.
2. **Frame 15799** should be provable absent by the $K_9$ method with one more factor.
3. **The other open five-point frames** ([five-point-open.md](thesis/five-point-open.md)): eight more with a cycle of missing arrows, five where a forced set would have to be independent, one chain.
4. **A general rule.** The conjecture that fits everything so far: a frame is present exactly when the equations $Z(P_t)=\bigcup_{c\in N_t}P_c$ can be solved in typical sizes (allowing a set of precise size to be found by trying many seeds), and absent otherwise, unless its probability has no limit.
5. **Does $f\ge2m-1$ missing arrows force absence?** True for $m=2,3$; for $m=4$ it depends on six open frames.
6. **Is there a frame with no limiting probability?**
7. **The logic side is untouched**: derivability, Kripke completeness, recursive axiomatisability of $ML^{as}$.
8. **Effective bounds and all $p$.** Several closed-form bounds only take effect for astronomically large $n$; The condition $p<1-1/e$ in Theorem A of the seed theorems has been relaxed to $p<0.9313$ (Theorems F and A′), and beyond that value the frames concerned have no limiting probability. The last step for frame 215 at $p>0.951$ (absence at one arithmetic position of $n$) is computed, not proved.
9. **Review.** Everything here should be read by someone else. Pages 34 and 35 of the thesis are missing from the LaTeX source and the Markdown conversion (they are in the PDF).

Questions for a reader who knows the area:

- Are $\chi_{K_5}$ and $\chi_{K_9}$ known?
- Is our reading of Proposition 4.7 correct?
- Does the independent family $\{\chi_{C_p}\}$ help with Conjecture 4.8? It does not exclude a finite axiomatisation by formulae of another shape.
- Is the description of partitions by the equations $Z(P_t)=\bigcup_{c\in N_t}P_c$ known in this form?

## 7. How to read this repository

| Path | Contents |
|---|---|
| [thesis/original/](thesis/original/) | The 2002 files: LaTeX source, PostScript figures, the PDF of the thesis |
| [thesis/zeroone.md](thesis/zeroone.md), [thesis/Summary.md](thesis/Summary.md) | Markdown conversions of the thesis and its abstract |
| [thesis/classification.md](thesis/classification.md) | The figures, the numbers and the patterns |
| `thesis/*-proof.md` and the notes named above | The 2026 notes |
| [thesis/scripts/](thesis/scripts/) | Python scripts (standard library only): figures, brute-force checks, exact expectations |
| [java/](java/) | The experiments, the classifier and the evaluators |
| [HISTORY.md](HISTORY.md) | How the work developed: the steps in order, the wrong turns, the checks |

**A short route** through the main results:

1. [classification.md](thesis/classification.md) for the overall picture.
2. [sparse-frames-proof.md](thesis/sparse-frames-proof.md): the main absence theorem, two pages, self-contained.
3. [cycle-frames-proof.md](thesis/cycle-frames-proof.md): the infinite independent family.
4. [seed-lemma.md](thesis/seed-lemma.md): the set equations and the existence theorems.
5. [frame-215.md](thesis/frame-215.md): the hardest case, and the one frame whose behaviour no computation at accessible sizes reveals; then [second-moment-theorem.md](thesis/second-moment-theorem.md) for what happens at other $p$.

**In the order they were written** (each builds on the earlier ones): [kernel-proof.md](thesis/kernel-proof.md), [one-loop-frame-proof.md](thesis/one-loop-frame-proof.md), [pattern-6-frame-proof.md](thesis/pattern-6-frame-proof.md), [pattern-9-frame-proof.md](thesis/pattern-9-frame-proof.md), [existence-proof.md](thesis/existence-proof.md), [four-point-frames.md](thesis/four-point-frames.md), [frame-20-proof.md](thesis/frame-20-proof.md), [cycle-frames-proof.md](thesis/cycle-frames-proof.md), [sparse-frames-proof.md](thesis/sparse-frames-proof.md), [host-frames-proof.md](thesis/host-frames-proof.md), [critical-frames-proof.md](thesis/critical-frames-proof.md), [frame-215.md](thesis/frame-215.md), [second-moment-theorem.md](thesis/second-moment-theorem.md), [anchored-frames.md](thesis/anchored-frames.md), [eight-frames.md](thesis/eight-frames.md), [absent-frames.md](thesis/absent-frames.md), [remaining-frames.md](thesis/remaining-frames.md), [open-frames.md](thesis/open-frames.md), [seed-lemma.md](thesis/seed-lemma.md), [five-point-open.md](thesis/five-point-open.md). The earlier notes contain remarks that later notes supersede. In most places the earlier note points to the later one; where the two differ, the later note and this README are right.

## References

- V. Goranko and B. Kapron, *The modal logic of the countable random frame*, Archive for Mathematical Logic 42 (2003), 221–243.
- J.-M. Le Bars, *The 0-1 law fails for frame satisfiability of propositional modal logic*, Proceedings of LICS 2002, 225–234.
- V. Goranko, *The modal logic of almost sure frame validities in the finite*, Advances in Modal Logic 13 (2020), 249–268. <http://www.aiml.net/volumes/volume13/Goranko.pdf>
- W. Fernandez de la Vega, *Kernels in random graphs*, Discrete Mathematics 82 (1990), 213–217.
- R. Schamm, *Zero-one laws and almost sure validities on finite structures*, MSc dissertation, Rand Afrikaans University, 2002. [PDF](thesis/original/zeroone_from_uj.pdf)
