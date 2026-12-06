# Almost sure frame validities: the 2002 thesis, revisited

This repository contains

- the MSc dissertation *Zero-One Laws and Almost Sure Validities on Finite Structures* (R. Schamm, Rand Afrikaans University, 2002), with its Java experiments, and
- follow-up work done in November 2026 on the question the thesis left open: **which finite frames with a central point give almost surely valid formulae $\chi_{\mathcal F}$?**

The follow-up work was done in conversation with Claude Code (Anthropic's AI assistant). The proofs were drafted by the AI, checked against exact computations wherever that was possible, and read by me. **None of it has been reviewed by a logician or probabilist** ([REVIEW.md](REVIEW.md) says what to check first). This README says what is claimed, how far each claim has been checked, and what is open.

## 1. The question

Notation follows the thesis and Goranko (2020). A *random frame* has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $p$; $q=1-p$. $ML^{r}$ is the logic of the countable random frame and $ML^{as}$ the logic of the formulae that are almost surely valid in the finite.

- For a finite frame $\mathcal F$, the formula $\chi_{\mathcal F}$ fails in a frame $\mathcal G$ exactly when $\mathcal F$ is a p-morphic image of $\mathcal G$, that is, when $\mathcal G$ has an *$\mathcal F$-partition* (kernel partition).
- $\chi_{\mathcal F}\notin ML^{r}$ exactly when $\mathcal F$ has a *central point* (a point with arrows to and from every point, itself included).
- So the candidates for axioms of $ML^{as}$ beyond $ML^{r}$ are the $\chi_{\mathcal F}$ for frames $\mathcal F$ with a central point whose partitions almost surely do **not** exist. We call such a frame **absent**, and a frame whose partitions almost surely exist **present**.

Goranko (2020) conjectures that $ML^{r}$ together with these formulae axiomatises $ML^{as}$ (Conjecture 4.5), shows that they capture $ML^{as}$ semantically over finite frames (Proposition 4.6), and asks how to identify them. Only the *minimal* absent frames matter: those with no smaller absent p-morphic image.

The 2002 thesis computed the expected number of partitions for the sixteen 3-point frames and labelled them by growth rate. It proved one case ($K_4$). What "growth" means for the existence of a partition was left open.

## 2. Where things stand

Frames are counted up to relabelling of the non-central points.

| Frames with a central point and … | 2 other points | 3 other points | 4 other points | 5 other points | 6 other points (closed, not complete) |
|---|---|---|---|---|---|
| number of frames | 10 | 104 | 3044 | 291,968 | 96,928,992 |
| **proved absent** | 7 | 92 | 2966 | 291,290 | 96,919,897 |
| **proved present** | 3 | 12 | 74 | 648 | 3,964 |
| **oscillating** (no limiting probability, see below) | 0 | 0 | 4 | 30 | 54 |
| only "absent at almost all sizes" | 0 | 0 | 0 | 0 | 254 |
| open | 0 | 0 | 0 | 0 | 4,823 |
| minimal absent frames (independent axioms) | 2 | 22 | 408 | 31,403 | 11,370,175 to 11,375,252 (not listed) |

- **Three points: complete.** Besides the known kernel frame $K_2$, the minimal axioms are $\chi_{K_5}$ and $\chi_{K_9}$.
- **Four points: complete** (for $p=\tfrac12$). The last frame, 215, needed a second-moment proof.
- **Five points: complete on paper** (for $p=\tfrac12$): every one of the 3044 frames is absent, present or oscillating. The last proofs (statements 73 to 80) were written in a few days and checked only by a second AI session.
- **Six points: complete on paper** (for $p=\tfrac12$): every one of the 291,968 classes is absent (291,290), present (648) or oscillating (30). The newest proofs (statements 112 to 158) were drafted by AI sessions and each checked by a further AI session; none has been checked by a person.
- **Seven points: closed, not complete.** All 96,928,992 classes were run through the classifier by two AI sessions with independent enumerators (checked against Burnside's count; the lists agree exactly). 4,823 are open (100 more were settled by Theorems 184 to 186) and 254 only absent at almost all sizes, all with 5 to 14 missing arrows ([classification.md](thesis/classification.md), [seven-point-unsettled.txt](thesis/seven-point-unsettled.txt)). No seven-point statements are planned: most open classes sit at the boundary of the anchor construction, which at six points needed a theorem for every one or few classes, and seven points has 25 times as many ([HISTORY.md](HISTORY.md), steps 100 and 101). They are listed by shape for anyone who wants to continue.
- **Three categories, not two, even for $p=\tfrac12$.** A frame is *absent*, *present* or *oscillating* (no limiting probability). Four five-point frames are oscillating at $p=\tfrac12$: the probability of a partition tends to $0$ along a set of sizes of density $1$ and to $1$ along the remaining sizes ([Corollary 74](thesis/statements/074-oscillating-at-half.md)). So their formulae have no asymptotic probability on uniformly distributed finite frames. This is the newest result here and the one with the smallest margin. Frames 215 and 221 oscillate for some $p\ne\tfrac12$; [classification.md](thesis/classification.md) has the definitions and the ranges of $p$.
- **Goranko\'s Conjecture 4.8 holds: $ML^{as}$ is not finitely axiomatisable** over $ML^{r}$, for every $p$, without his Conjecture 4.5 ([Theorem 171](thesis/statements/171-not-finitely-axiomatisable-unconditionally.md), December 2026; checked by three AI sessions, two on another model, not reviewed by a person). Over $K$ this is elementary and apparently known; the statement over $ML^{r}$ is the new one. A formula of $ML^{as}$ with $n$ variables and depth $d$ cannot tell $Z_k$ apart from $Z_k$ with one more arrow once $k>d\cdot2^n$, and that frame is present; so every such formula is valid on $Z_k$, while $\chi_{Z_k}$ is in $ML^{as}$ and refuted on $Z_k$. It rests on the presence of path-shaped out-forests ([Theorem 85](thesis/statements/085-out-forests.md)(a), re-checked for paths by a separate AI session) and on the absence of $Z_k$ ([Theorem 173](thesis/statements/173-zk-absent-direct.md), a direct first moment). If it holds up, it is the main result of the new work; a reader who knows the area should check that it is new.
- **Every size:** an independent axiom at every size, for every $p$ (the frames with all arrows but a cycle of absent arrows, [Theorem 168](thesis/statements/168-cycle-of-absent-arrows.md); and the odd prime cycles), and general theorems for absence and for presence. The independent axioms found so far are listed in [thesis/axioms.md](thesis/axioms.md): 1, 2, 22, 408 and 31,403 with 1 to 5 non-central points. Patterns among them are in [thesis/axiom-patterns.md](thesis/axiom-patterns.md); the main one is a theorem: **every frame that is not absent has a *sink***, a non-central point that every non-central point (itself included) has an arrow to ([Theorem 99](thesis/statements/099-frames-without-a-sink.md)). A second pattern, that joins of present frames are present, is proved for joins whose parts have partitions with clusters of about $\log n$ points ([Lemma 100](thesis/statements/100-join-lemma.md)), which settles three more six-point classes. In the other direction, **almost no frame is an axiom frame** ([Theorem 172](thesis/statements/172-almost-no-frame-is-an-axiom-frame.md), for every $p$: a random frame almost surely has an absent proper image without a sink), though this shows only for astronomically large frames; the number of independent axioms with $k$ non-central points is at least $2^k/k$ ($Z_k$ with any loops removed, [Theorem 174](thesis/statements/174-cycle-frames-with-loops-removed.md), for every $p$; checked by a second AI session, not reviewed by a person), and in fact at least $2^{k^2/2-k\log_2k+O(k)}$ (simple frames built by one-point extensions, [Theorem 175](thesis/statements/175-one-point-extensions.md), for every $p$; checked by a second AI session, not reviewed by a person); and in fact $2^{k^2-O(k\log k)}$: a small simple frame of about $24\log_2k$ points together with $k-24\log_2k$ points whose arrows are random and which the small frame does not see is simple with probability at least $1-5/k$ ([Theorem 181](thesis/statements/181-a-gadget-and-a-random-block.md), for every $p$; checked by a second AI session, not reviewed by a person); with Theorem 172, the base-2 logarithm of the number is $k^2-\Theta(k\log k)$, between $k^2-25k\log_2k$ and $k^2-k\log_2k+O(k)$. Not every axiom frame has an axiom one-point extension: frames 29951, 16241663 and 18841591 have none at $p=\tfrac12$ ([Proposition 177](thesis/statements/177-frame-29951-has-no-axiom-extension.md), computer-assisted, with the presence of their open extensions by [Theorems 178](thesis/statements/178-two-leaves-with-a-hosted-leaf.md) and [179](thesis/statements/179-chain-with-a-hosted-middle-point.md)), and every other axiom frame with at most five non-central points has one; but all three have simple two-point extensions, hence axiom extensions by two points for every $p$ ([Proposition 183](thesis/statements/183-two-point-extensions-of-the-exceptions.md)), and in general every frame is an induced subframe of simple frames of every size from $k+O(\log k)$ on ([Theorem 182](thesis/statements/182-every-frame-inside-a-simple-frame.md)); while every axiom frame whose images with a lone central point are complete has one ([Theorem 176](thesis/statements/176-extensions-of-axiom-frames.md)); both checked by a second AI session, not reviewed by a person.

"Proved" means there is a written proof in this repository, unreviewed. The table is for $p=\tfrac12$. Two of the twelve four-point present frames are proved for a restricted range of $p$: frame 221 for $p<0.9313$, and frame 215 for $p<0.7485$. Both restrictions are real: for larger $p$ these frames have no limiting probability, and frame 215 is probably absent for $p>0.951$ (see below).

### The pictures

![The sixteen 3-point frames](thesis/three-point-frames.svg)

![The 104 four-point frames](thesis/four-point-frames.svg)

The five-point figure has 3044 small diagrams and is a 3.4 MB file: [thesis/five-point-frames.svg](thesis/five-point-frames.svg). The colours and what they show are explained in [thesis/classification.md](thesis/classification.md).

### Patterns visible in the classification

From [classification.md](thesis/classification.md), with $m$ the number of non-central points and $f$ the number of missing arrows among them:

- **Many missing arrows force absence.** Every frame with $f\ge3,5,8$ (for $m=2,3,4$) is proved absent.
- **Present frames have fewer, but there is no sharp bound.** The largest $f$ of a present frame is $2,4,7$; the pattern $2m-2$ that the first results suggested is false.
- **Hosts are the dividing line.** A *host* is a non-central point with every arrow except one that leads out of it. Of the 2778 five-point frames in which no point has a host, 2769 are absent. Almost all present frames have one (65 of 74).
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
| Kernels | A random frame has a kernel with probability $O(1/\sqrt{\log n})$; so every frame with a kernel is absent. Re-proves Le Bars's theorem, with a rate, for all $p$. | [Theorem 1](thesis/statements/001-no-kernels.md), [Theorem 3](thesis/statements/003-frames-with-kernel.md) |
| $K_5$, $K_6$, $K_9$ | First-moment proofs with rates $(\log n)^3/n$, $1/\log n$, $1/\log n$. $K_5$ and $K_9$ have no kernel. | [Theorem 5](thesis/statements/005-k5-absent.md), [Theorem 6](thesis/statements/006-pattern-6-absent.md), [Theorem 7](thesis/statements/007-k9-absent.md) |
| Transfer | If $\mathcal F$ maps onto an absent frame, $\mathcal F$ is absent and its formula is redundant. | [Lemma 9](thesis/statements/009-transfer-down.md) |
| **Sparse-frame theorem** | If some set of points without hosts has more missing arrows among them than points, the frame is absent, with probability at most $e^{-c(\log n)^2}$. The most general absence result: it settles 18 four-point and 370 five-point frames. | [Theorem 17](thesis/statements/017-sparse-frames.md), [Theorem 50](thesis/statements/050-sparse-subset.md) |
| Hosts merged into the centre | Frames 93 and 107. The second needs a "nested kernel" count of order $1/\sqrt{\log n}$. | [Theorem 25](thesis/statements/025-merged-hosts.md) |
| Critical cycles | Frames 311 and 371, with probability $O((\log n)^{-3/2})$. | [Theorem 27](thesis/statements/027-critical-cycles.md) |
| **Cycle frames** | A central point plus a directed cycle of length $m\ge3$ is absent. Its images are determined exactly, so for odd primes $p$ the formulae $\chi_{C_p}$ are **infinitely many axioms, none of which follows from the others**. | [Theorem 14](thesis/statements/014-cycle-frames-absent.md), [Corollary 16](thesis/statements/016-cycle-axioms.md) |
| Frame 20 | The first four-point axiom that was proved (now a case of the sparse-frame theorem). | [Theorem 13](thesis/statements/013-frame-20-absent.md) |
| **Cut-off classes** | A point without a loop gives an independent cluster $S$, and $Z(S)\setminus S$ is the union of the clusters that miss it. The frame is absent if a piece of that class is cut off from the rest of it, if the class is cut off from a large cluster that also receives nothing from $S$, or if two such seeds share one class. Each proof bounds the expected number of a small sub-configuration, with no assumption on cluster sizes. Settles 11 five-point frames, all minimal. The first two for $p=\tfrac12$. | [Theorem 66](thesis/statements/066-cut-off-piece.md), [Theorem 67](thesis/statements/067-cut-off-cluster.md), [Theorem 68](thesis/statements/068-two-seeds-one-class.md) |
| **Isolated pairs and cut-off chains** | Two clusters with loops and no arrows between them that share a twice cut-off exception: probability $O(n^{-0.8})$, every $p$. A chain $S$, $C=Z(S)\setminus S$, $Y=Z(C)$ in which $Y$ is cut off from $S$ or $C$: probability at most $3/\log_2n$, $p=\tfrac12$. Ten five-point frames. | [Theorem 69](thesis/statements/069-isolated-pair.md), [Theorem 70](thesis/statements/070-cut-off-chain.md) |
| **Absent by a power of $\log n$** | Frame 15799: two clusters without arrows between them whose common exception is cut off once, is independent and receives arrows from both; the $K_9$ sum with one more factor, every $p$. Frame 29951: the class of a seed would have to supply about $2\log_2n$ points that it does not reach, where $\log_2n$ are affordable; the exponent is $0$ and the count is of order $(\log n)^{-3/2}$; $p=\tfrac12$. | [Theorem 75](thesis/statements/075-isolated-pair-independent-exception.md), [Theorem 76](thesis/statements/076-class-feeding-two-clusters.md) |

### Oscillation: frames whose formula has no asymptotic probability

| Result | Statement in brief | Where |
|---|---|---|
| **Absent at almost all sizes** | For four five-point frames (13111, 14139, 15159, 30077) the expected number of configurations is $e^{L\psi(n)}$ up to lower-order factors, with $\psi\le0$ and $\psi=0$ at one arithmetic position of $n$ only. So the probability of a partition tends to $0$ along a set of sizes of density $1$. $p=\tfrac12$. | [Theorem 71](thesis/statements/071-almost-absent.md), [Corollary 72](thesis/statements/072-almost-absent-density.md) |
| **Present at the exceptional sizes** | At the sizes near that position the expected number grows like $\sqrt{\log n}$, and a second-moment argument shows that a partition exists with probability tending to $1$. Hence the four frames have **no limiting probability at $p=\tfrac12$**. The exceptional sizes are roughly one in $\sqrt{\log_2n}$. | [Theorem 73](thesis/statements/073-present-at-exceptional-sizes.md), [Corollary 74](thesis/statements/074-oscillating-at-half.md) |
| Frames 215, 30207 and 221, 30651, 30655 for other $p$ | Present for small $p$, oscillating for larger $p$; see the presence table. | [Corollary 54](thesis/statements/054-type-e-oscillating.md), [Corollary 56](thesis/statements/056-frame-221-ranges.md) |

### Presence: frames whose formula is almost surely not valid

| Result | Statement in brief | Where |
|---|---|---|
| Three points | Patterns 5, 10, 11, 13, 15 are present, by an explicit partition. | [Theorem 8](thesis/statements/008-three-point-present.md) |
| Anchor construction | A sufficient condition: some points are realised by single "anchor" points and the others sorted by their arrows to the anchors. | [Lemma 10](thesis/statements/010-anchor-construction.md) |
| Frames 319 and 221 | Present. In 319 all clusters have about $\log n$ points; these are the first present frames outside the anchor construction. | [Theorem 36](thesis/statements/036-frame-319-present.md), [Theorem 32](thesis/statements/032-frame-221-present.md) |
| **Frame 215** | Present, for $p=\tfrac12$. A partition is determined by one independent set of nearly maximal size; the proof is a second-moment argument over such sets. In simulation only 2–10% of frames with $n\le2048$ have a partition; the probability passes $\tfrac12$ near $n=2^{18}$. | [Theorem 45](thesis/statements/045-frame-215-present.md) |
| **Frames of type E: an exponent decides** | Frame 215 with any number of further points that have all arrows, for every $p$. The exponent $\Psi(n)$ of the expected number of configurations is explicit and depends on $p$ and on the arithmetic position of $n$. **Present** for $p<0.7485$; **oscillating** for $0.7486<p<0.9509$ (the probability of a partition comes arbitrarily close to both $0$ and $1$); probably absent for larger $p$. Settles the five-point frame 30207 at $p=\tfrac12$. | [Theorem 52](thesis/statements/052-type-e.md) |
| **Frame 221 and in-seeds for every $p$** | Present for $p<0.9313$ (the first proof needed $p<1-1/e\approx0.632$), oscillating beyond. The same for the frames of the in-seed theorem that carried that condition (at five points: 30651 and 30655). | [Theorem 55](thesis/statements/055-frame-221-every-p.md), [Theorem 57](thesis/statements/057-in-seeds-every-p.md) |
| **An anchor with an out-seed** | If a point has a host and the rest of the frame is an out-seed frame, the frame is present, for every $p$ and whatever the other arrows of that point are. The hosted point becomes a single-point cluster and the out-seed is built on the prescribed side of it. Settles 26 five-point frames, among them one with seven missing arrows. | [Theorem 58](thesis/statements/058-anchored-out-seed.md) |
| **Five chains** | Frames 16253, 30203, 30653, 30139 and 15831 are present for $p=\tfrac12$: a seed without a loop whose class has a prescribed size, after which everything is typical. 30139 had been expected to be absent; it uses a class of about $0.45\log_2n$ points. 15831 has a forced independent cluster of about $2\log_2\log_2n$ points. | [Theorem 59](thesis/statements/059-chains.md) |
| **Eight more five-point frames** | Frame 40703: the out-seed construction applied twice, every $p$. Frames 30639 and 16239: a second moment as for frame 215. Five frames with a single-point anchor and a seed without a loop: a second moment over pairs (anchor, seed). The last two for $p=\tfrac12$. | [Theorem 61](thesis/statements/061-frame-40703-present.md), [Theorem 62](thesis/statements/062-frames-30639-16239-present.md), [Theorem 64](thesis/statements/064-anchor-with-seed.md) |
| **Frame 30191** | Frame 215 with a point that only its cluster $P$ misses. $P$ is then a choice inside a set determined by the seed, and a seed can have many partitions or none. Present for $p=\tfrac12$, by a second moment over pairs (seed, $P$) with the size of that set prescribed; like frame 215, only for sizes beyond any that can be examined. | [Theorem 77](thesis/statements/077-frame-30191-present.md), [Lemma 78](thesis/statements/078-coinciding-arrows-chain.md) |
| **Frames 46973 and 40699** | Two clusters with loops and no arrows between them, as in $K_9$, with an exception set that is not cut off. Present for $p=\tfrac12$. The proof has no independent seed: one cluster determines the whole configuration, and pairs of configurations are far (their forbidden arrows rarely coincide), near, or swapped. | [Theorem 79](thesis/statements/079-mutual-pair-frames-present.md), [Lemma 80](thesis/statements/080-coinciding-arrows-mutual-pair.md) |
| **Families** | The frames of the second-moment theorems stay present when points with all arrows are added. The two theorems with a single-point anchor (five present frames, four oscillating ones) hold for frames with further points that are complete except for their arrows to and from the anchor, which may be anything. So the oscillating frames are an infinite family. | [Lemma 81](thesis/statements/081-adding-complete-points.md), [Corollary 82](thesis/statements/082-families-with-complete-points.md), [Theorem 83](thesis/statements/083-anchor-families.md) |
| **Seed theorems** | General sufficient conditions built on *seed* clusters of about $\log n$ points, chosen so that every set they force has its typical size: in-seeds, an out-seed, forests, and one forced set of precise size (found by trying many disjoint seeds). | [Theorem 39](thesis/statements/039-in-seeds.md), [Theorem 41](thesis/statements/041-out-seed.md), [Theorem 42](thesis/statements/042-forests.md), [Theorem 44](thesis/statements/044-precise-link.md) |
| **Out-forests** | A frame is present, for every $p$, if every non-central point has a loop, each is missed by at most one other, and these misses form a forest; also with one further point that has a host. Contains the theorems for frames 319 and 40703, the out-seed theorem and the anchor with an out-seed. Settles 125 six-point classes. | [Theorem 85](thesis/statements/085-out-forests.md), [Lemma 84](thesis/statements/084-covering-general-constant.md) |
| **Seeds with several class points, next to an anchor** | A frame is present, for every $p$, if a point with a host is added to a frame in which all points have loops, each misses at most one other, and missed points miss nobody. Settles 61 six-point classes. | [Theorem 86](thesis/statements/086-anchored-in-stars.md) |
| **A first-moment criterion** | A condition on the arrows of a frame, checked by a program, under which the frame is absent. For every way of calling some clusters small and the others large, either the division is impossible, or the number of ways to choose the small clusters is outweighed by the arrows that have to be absent: crudely, or with the count and the cost cancelling to leading order for clusters on cycles of absent arrows and a factor $1/n$ left from another cluster. This form does not depend on $p$; it holds for 286,025 of the 291,253 absent six-point classes, among them 101 that no other theorem settles, and for no frame known to be present. | [Theorem 88](thesis/statements/088-first-moment-criterion.md), [Lemma 87](thesis/statements/087-cycles-of-absent-arrows.md) |
| **The criterion with leaves** | The same, with clusters that hang on a cycle of absent arrows by one arrow; these cost a power of $n$, which other clusters must outweigh. The comparison depends on $p$. For $p=\tfrac12$ it settles 217 further six-point classes, among them frames built on the chain of frame 221, which is itself present: a point with a host that is tied to two or three of the chain's clusters makes them absent. | [Theorem 90](thesis/statements/090-criterion-with-leaves.md), [Lemma 89](thesis/statements/089-capped-clusters-on-cycles.md) |
| **Jointly forced clusters** | A large cluster has far more than $\log n$ points. If it sends no arrow into a small cluster, that cluster is capped below $\log_2 n$; and if no large cluster can take a point that misses two small clusters, a paid cluster among them cannot stay bounded and gains as much as needed. Two further roles in the criterion with leaves; settles five six-point classes, all new axioms. When both clusters of such a pair are capped, their sizes add up to nearly $\log_2 n$, and an absent arrow between them (or absent loops at both) costs more than any power of $n$: eleven more classes, and two more ties. A leaf with an arrow to a paid cluster absorbs only part of the forcing, and a point of a joint pair without any other role is outweighed by its absent arrows: one more class. | [Theorem 108](thesis/statements/108-jointly-forced-clusters.md), [Theorem 109](thesis/statements/109-joint-pairs.md), [Theorem 110](thesis/statements/110-pinned-leaves.md) |
| **A chain with a hosted point** | Where the criterion with leaves gives a tie (the chains of frame 221 cost $n^{2}$, the hosted point gains $n^{-2}$), the powers of $\log n$ decide: the expected number of configurations is of order $(\log n)^{-3/2}$, and the frame is absent for $p=\tfrac12$. 16 six-point classes (two of them with Theorem 109 for the other sets). The same happens for a seed without a loop that hangs on three forced clusters on cycles and must receive arrows from two of them: about $K^{-3/2}$, four more classes ([Theorem 111](thesis/statements/111-seed-on-forced-cycles.md)). In [Theorem 71](thesis/statements/071-almost-absent.md) the same kind of tie goes the other way and the frames oscillate. | [Theorem 91](thesis/statements/091-chain-with-hosted-point.md) |
| **Equality in the criterion** | In general a tie gives absence at almost all sizes: the probability of a partition tends to $0$ outside a set of sizes of density $0$, where the lattice $\{n2^{-k}\}$ has a point near $2\log_2n$. The four oscillating five-point frames (Theorem 71) are ties of this kind. At the exceptional sizes three behaviours occur: oscillation between $0$ and $1$ (Theorem 73), absence (Theorem 91), and a probability that is bounded away from $0$ while the expected number of configurations stays below $1$ (next row). | [Theorem 92](thesis/statements/092-ties-almost-absent.md) |
| **No limit, and no approach to $1$** | Six six-point frames: two clusters without arrows between them, a third hanging on one of them, and a hosted point tied to all three. The probability of a partition tends to $0$ at almost all sizes, and at infinitely many sizes it is at least a positive constant (a second moment at an expected number of order $1$). The number of partitions is asymptotically Poisson (Chen–Stein; the events of disjoint configurations are independent), with mean $\varphi(a)^2\Phi(a)$ at sizes $n\approx2^{q+1}(q+a\sqrt q)$; so the upper limit is exactly $1-e^{-0.0899}=0.0860$, and every value between $0$ and $0.0860$ is a limit point. | [Theorem 93](thesis/statements/093-mutual-pair-with-anchor.md), [Corollary 94](thesis/statements/094-no-limit-below-one.md), [Theorem 159](thesis/statements/159-upper-limit-below-one.md), [Corollary 160](thesis/statements/160-upper-limit-lower-bound.md), [Theorem 161](thesis/statements/161-poisson-limit.md) |
| **A seed without a loop whose class has a prescribed size** | The construction of frame 30139: an independent set $S$ whose class (the points that send no arrow into it) has a prescribed number of points, $0.1\log_2n$ to $0.4\log_2n$. Every further cluster is cut out of the points with given arrows to and from the class. This gives a family of present frames of any size (Theorem 112), and with one absent arrow among the further points a second family (Theorem 114): there one cluster must be missed only by points of a thin set, which is rare for a single candidate but holds for some candidate (Lemma 113, a second moment). 20 six-point classes that were open; $p=\tfrac12$. | [Theorem 112](thesis/statements/112-seed-class-and-typed-points.md), [Lemma 113](thesis/statements/113-confined-covering.md), [Theorem 114](thesis/statements/114-seed-class-and-a-pair.md) |
| **One round of 40 six-point classes** | Theorems 130 to 141, each a variant of an earlier construction: a seed whose class is split into parts by size so that only the patterns with a free point occur (130); frames 15831 and 30653 with further points cut out of pools at the third cluster (132); a three-level chain with a small fourth set (133); the mutual pair of Theorem 79 with a fourth point missed by a fifth (131) or a point missed by one cluster only (135, with Lemma 134); a path of absent arrows from two sources, where every pair of configurations shares at most four fifths of its forbidden arrows (136); triangles and 3-cycles with a cluster hit by all and its leaf (138, with Lemma 137); Theorem 107 without the arrow from the source to the anchor (139, 14 classes) an anchor that splits the class of a seed (140); a mutual pair, a seed and two hosts with sizes proportional to $L$, where the expected number is $2^{\Theta(L^{2})}$ and no close pairs need separate treatment (141). $p=\tfrac12$. | [Theorems 130 to 141](thesis/statements/130-seed-with-a-split-class.md) |
| **A second round: 54 six-point classes** | Theorems 142 to 158: an anchor with a seed whose class has two parts (142, 26 present); frame 215 with a complete point and a *thin anchor* of about $\log_2L$ points (143, 11 present); a seed chain with a source (149, 5 present); an anchor of three points inside the class of a seed (150, 3 present); merged leaves as pins in Theorem 90 (144), a tie (145), Theorem 71 with a cluster cut off from seed and anchor (146), a seed chain with a cut-off source (148), and, for frames of any size, an anchor and a seed that miss each other (151): 14 absent, all new axioms; Theorem 73 with a further cluster (147, 8 oscillating); and, after the round, a seed whose class has two parts that everybody reaches, each with a leaf (153, with Lemma 152; 16121311); and two-stage proofs for the last two classes, 20904703 (155, with Lemma 154) and 16121695 (158, with Lemmas 156 and 157). All 16 classes that had Theorem 71 only are now settled. $p=\tfrac12$. Drafted and refereed by AI sessions, not reviewed by a person. | [Theorems 142 to 158](thesis/statements/142-anchor-seed-two-parts.md) |

A useful reformulation ([Lemma 38](thesis/statements/038-set-equations.md)): for a set $S$ of points let $Z(S)$ be the points that send no arrow into $S$, and for a point $t$ of the frame let $N_t$ be the points with no arrow to $t$. Then clusters $(P_t)$ form a partition exactly when

$$
Z(P_t)=\bigcup_{c\in N_t}P_c\qquad\text{for every }t .
$$

Since $|Z(S)|$ is typically $n\,q^{|S|}$, this ties the cluster sizes together. A frame is easy to realise when these equations can be solved with every set at its typical size.

### How fully the proofs are written out

Most proofs are written out step by step. Some later ones are written as a list of changes to an earlier proof, and a reader who wants to check them has to carry the changes through. Each of these files says so itself.

| Statement | Written as changes to | What is new and written out |
|---|---|---|
| [Theorem 44](thesis/statements/044-precise-link.md) (precise link) | the construction of Theorems [42](thesis/statements/042-forests.md)/[43](thesis/statements/043-forests-construction.md) | the candidates, the chain, the bookkeeping for the arrows already used |
| [Theorem 52](thesis/statements/052-type-e.md) (a) for $p\ne\tfrac12$ | the second moment of [Theorem 45](thesis/statements/045-frame-215-present.md) | the sizes and every constant that depends on $p$; part (b) is complete |
| [Theorem 57](thesis/statements/057-in-seeds-every-p.md) (a) | [Lemma 40](thesis/statements/040-in-seeds-construction.md) and [Theorem 55](thesis/statements/055-frame-221-every-p.md) | the sizes and the changed steps; part (b) is complete |
| [Theorem 58](thesis/statements/058-anchored-out-seed.md), [Theorem 61](thesis/statements/061-frame-40703-present.md) | the stages and constants of [Theorem 36](thesis/statements/036-frame-319-present.md) | the anchor and the pools; [Lemma 60](thesis/statements/060-covering-by-subset.md) |
| [Theorem 59](thesis/statements/059-chains.md) | the second moment of [Theorem 55](thesis/statements/055-frame-221-every-p.md); for frame 15831 a complete proof is [Theorem 125](thesis/statements/125-frame-15831-second-moment.md) | sizes, first moments, and that a given seed works |
| [Theorem 112](thesis/statements/112-seed-class-and-typed-points.md), [Theorem 114](thesis/statements/114-seed-class-and-a-pair.md), [Theorem 124](thesis/statements/124-seed-class-and-a-missed-point.md) | the second moment of [Theorem 55](thesis/statements/055-frame-221-every-p.md) (a) for the seed, as in Theorem 59 | the sizes, the construction given the seed and its class, and [Lemma 113](thesis/statements/113-confined-covering.md), which is complete |
| [Theorem 121](thesis/statements/121-three-cycle-with-pendant.md), [Theorem 123](thesis/statements/123-triangle-with-pendant.md) | the far pairs of [Theorem 79](thesis/statements/079-mutual-pair-frames-present.md) | everything else: sizes, first moment, Lemmas [120](thesis/statements/120-coinciding-arrows-three-cycle.md) and [122](thesis/statements/122-coinciding-arrows-triangle.md), the close pairs, the construction |
| Theorems [131](thesis/statements/131-mutual-pair-with-a-missed-fourth-point.md) to [141](thesis/statements/141-mutual-pair-and-seed-quadratic-margin.md) (most of them) | Theorems 79, 107, 112, 118, 121, 123, 125, 64 | the sizes, the first moments, the new lemmas (134, 137 and the one in 133) and the steps that change; each file lists what it takes over |
| [Theorem 127](thesis/statements/127-seed-class-and-an-avoided-set.md), [Theorem 128](thesis/statements/128-seed-class-and-an-independent-missed-set.md), [Theorem 129](thesis/statements/129-seed-with-an-independent-set-in-its-class.md) | Theorems [125](thesis/statements/125-frame-15831-second-moment.md) and [126](thesis/statements/126-seed-class-and-a-kernel.md) | the lemma for its forbidden pairs and the close pairs |
| [Theorem 126](thesis/statements/126-seed-class-and-a-kernel.md) | [Theorem 125](thesis/statements/125-frame-15831-second-moment.md), which is complete | the configuration, the first moment, the close pairs (the kernel is not determined by the seed), the construction |
| [Theorem 119](thesis/statements/119-mutual-pair-with-a-point-missed-by-r.md) | [Theorem 118](thesis/statements/118-mutual-pair-and-typed-points.md) | the sizes, the bounds of step 2 that change, and the construction |
| [Theorem 118](thesis/statements/118-mutual-pair-and-typed-points.md) | step 2 of [Theorem 79](thesis/statements/079-mutual-pair-frames-present.md), with the fourth set removed | the sizes, the first moment, and the construction given the triple |
| [Theorem 115](thesis/statements/115-mutual-pair-doubled.md), [Theorem 117](thesis/statements/117-mutual-pair-both-types.md) | [Theorem 79](thesis/statements/079-mutual-pair-frames-present.md) (for 117 with [Lemma 116](thesis/statements/116-coinciding-arrows-five-sets.md), which is complete) | the sizes, the first moment, and each change to the second moment |
| [Theorem 62](thesis/statements/062-frames-30639-16239-present.md) | the second moment of [Theorem 45](thesis/statements/045-frame-215-present.md) | configurations, sizes, and [Lemma 63](thesis/statements/063-determined-few-common.md) |

Theorems [153](thesis/statements/153-seed-with-two-reached-parts-and-leaves.md), [155](thesis/statements/155-frame-40699-with-a-leaf.md) and [158](thesis/statements/158-seed-class-shared-leaf.md) and [Corollary 160](thesis/statements/160-upper-limit-lower-bound.md) were written as changes to Theorems 125/138, 79/115, 153 and 93 and were rewritten as self-contained proofs in December 2026, each checked by a further AI session (HISTORY step 89). [Theorem 64](thesis/statements/064-anchor-with-seed.md) was in this list and has since been written out in full, as a test of the method; the outline held, and the full proof is shorter than expected (three ranges of overlap instead of four). [Theorem 73](thesis/statements/073-present-at-exceptional-sizes.md) is written out in full except for three steps that it takes from Theorem 64. [Theorem 77](thesis/statements/077-frame-30191-present.md) is written out in full except for the single-pair bound of its first range, which it takes from [Lemma 48](thesis/statements/048-frame-215-few-common.md); the same holds for [Theorem 79](thesis/statements/079-mutual-pair-frames-present.md).

The first 72 statement files were re-read end to end on 28 November 2026 (by the AI): the frame conditions were re-derived from the arrow lists, and the constants recomputed. That is a consistency check, not a review.

### Computed or conjectured, not proved

| Claim | Evidence | Where |
|---|---|---|
| The thresholds $p=0.7485$, $0.9509$ for frames of type E. | A numerical scan of the explicit exponent $\Psi$ over all positions (`thesis/scripts/frame215_exponent.py`); the theorem itself is proved for any sequence of sizes on which the exponent keeps its sign. | [Corollary 53](thesis/statements/053-type-e-present.md), [Corollary 54](thesis/statements/054-type-e-oscillating.md) |
| Frames of type E are absent for $p>0.951$. | Proved except near one arithmetic position of $n$ (a neighbourhood shrinking like $\log L/\sqrt L$), where the exact sum was computed and decays like $1/\log n$. | [Theorem 52](thesis/statements/052-type-e.md) |
| Rates and sharpness | Tables comparing every bound with exact sums. | in the statement files, under "Remarks and checks" |

### Software

[java/](java/) is a Maven project (JDK 21, `./mvnw verify`, 87 tests). It contains the 2001 programs and the new ones:

- `CentralFrames`: the classifier for any number of points. Every theorem above is a rule in it, and the tests check that no "absent" rule and "present" rule ever apply to the same frame.
- `FullSum`, `TruncatedSum`, `HybridSum`: first-moment sums up to $n=10^{100}$.
- `FirstMoment`: a numerical evaluation of the first-moment sum of Theorem 88 for any frame (clusters are small or large; the points outside the small clusters are sorted by the arrows they send into them). A small and falling value is evidence of absence. It is also a test of the presence theorems: no frame they classify as present has a value below $1$.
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
5. **Not every frame is present or absent.** Le Bars's formula has no asymptotic probability. For frames with a central point we found the same: for some $p\ne\tfrac12$ (frames 215 and 221, see section 3), and for four five-point frames at $p=\tfrac12$ ([Corollary 74](thesis/statements/074-oscillating-at-half.md)). So already in the uniform case some of the formulae $\chi_{\mathcal F}$ are neither almost surely valid nor almost surely not valid.

## 6. What is open

1. **Checking the five-point classification.** No five-point frame is open, but statements 73 to 80 are new, long, and unreviewed; several have exponents with small margins. They are the first thing to check.
2. **A general rule.** There is none yet, but a first general presence criterion now exists: [Theorem 184](thesis/statements/184-plain-determined-schemes.md) (p = 1/2, computer-checked hypotheses) proves presence for every frame with a *plain determined scheme* (one independent seed, every other small cluster derived from the Z-set or D-set of an earlier one) whose first-moment exponent is positive at every position and whose overlap constant, certified by a linear program, is below 1. It contains Theorems 45 and 62, reproves 49 known present classes with at most six points and settles 51 open seven-point classes; [Theorem 185](thesis/statements/185-determined-schemes-with-leaf-groups.md) allows several leaves on one source (they are twins), which brings this to 75 known and 72 open classes; and [Theorem 186](thesis/statements/186-determined-schemes-with-one-choice.md) allows one cluster to be chosen inside its source set (generalising Theorem 77), which settles 28 more: 100 open seven-point classes in all, now a classifier rule (status MOMENT, `DeterminedSchemes`); see HISTORY step 113 for the exploration behind it and what it leaves. Whether a frame is present depends on the growth rate of the number of forced sub-configurations, and at rate zero on powers of $\log n$; attempts to read this off the frame failed (see [HISTORY.md](HISTORY.md)).
3. **Six points.** All 291,968 classes have been run through the theorems ([six-point-frames.md](thesis/six-point-frames.md)): every one is now settled (for $p=\tfrac12$), as absent, present or oscillating; none is open. The first-moment criterion (Theorems [88](thesis/statements/088-first-moment-criterion.md), [90](thesis/statements/090-criterion-with-leaves.md), [91](thesis/statements/091-chain-with-hosted-point.md), [108](thesis/statements/108-jointly-forced-clusters.md), [109](thesis/statements/109-joint-pairs.md), [110](thesis/statements/110-pinned-leaves.md), [111](thesis/statements/111-seed-on-forced-cycles.md)) settled 355 classes and needs checking. Six classes have no limiting probability in a new way ([Corollary 94](thesis/statements/094-no-limit-below-one.md)): the probability is at least a positive constant at infinitely many sizes, and numerically it stays near $0.08$ there; an upper bound below $1$ is not proved. Twenty classes in which a seed without a loop has a class of prescribed size are present (Theorems [112](thesis/statements/112-seed-class-and-typed-points.md) and [114](thesis/statements/114-seed-class-and-a-pair.md), with [Lemma 113](thesis/statements/113-confined-covering.md)). Three more are variants of the frames of Theorem 79, a mutual pair with a third point and further points that differ from complete points only at the third point ([Theorem 118](thesis/statements/118-mutual-pair-and-typed-points.md); two of them also by Theorems [115](thesis/statements/115-mutual-pair-doubled.md) and [117](thesis/statements/117-mutual-pair-both-types.md) with [Lemma 116](thesis/statements/116-coinciding-arrows-five-sets.md)), and a fourth with other sizes ([Theorem 119](thesis/statements/119-mutual-pair-with-a-point-missed-by-r.md)). One class with a cycle of three absent arrows is present by a new second moment ([Theorem 121](thesis/statements/121-three-cycle-with-pendant.md), with [Lemma 120](thesis/statements/120-coinciding-arrows-three-cycle.md)). Three classes with a triangle of absent arrows are present by the same method ([Theorem 123](thesis/statements/123-triangle-with-pendant.md), with [Lemma 122](thesis/statements/122-coinciding-arrows-triangle.md)). One more class of the kind of Theorem 112 is present ([Theorem 124](thesis/statements/124-seed-class-and-a-missed-point.md)). A class in which a small independent set must be a kernel among the points that miss the class is present by a second moment that includes that set ([Theorem 126](thesis/statements/126-seed-class-and-a-kernel.md), modelled on [Theorem 125](thesis/statements/125-frame-15831-second-moment.md), the proof for frame 15831 written out in full), and so is the class with the arrow between the class and the small set turned round ([Theorem 127](thesis/statements/127-seed-class-and-an-avoided-set.md)) and the class in which the seed avoids the small set ([Theorem 128](thesis/statements/128-seed-class-and-an-independent-missed-set.md)) and the class in which the small set lies inside the class of the seed ([Theorem 129](thesis/statements/129-seed-with-an-independent-set-in-its-class.md)). Forty more were settled in one round (Theorems [130](thesis/statements/130-seed-with-a-split-class.md) to [141](thesis/statements/141-mutual-pair-and-seed-quadratic-margin.md)): seeds whose class is split by size, frame 15831 with further points, a three-level chain, mutual pairs and triangles and 3-cycles with a further point or a leaf, a path of absent arrows, and two extensions of the anchor-and-seed constructions (Theorem 139 alone settles 14 classes), and a mutual pair with a seed by a second moment with sizes proportional to $L$ (141). (When this paragraph was first written 54 classes were open; all were settled in December 2026.)
4. **Seven points.** Closed without being complete: 4,823 open classes (after the 100 settled by Theorems 184 to 186), 254 only absent at almost all sizes, 54 oscillating, listed with their shapes in [seven-point-unsettled.txt](thesis/seven-point-unsettled.txt). What would settle many at once: a version of [Lemma 103](thesis/statements/103-adding-a-source.md) with its table of qualifying proofs extended to six points (up to about 780 classes), and the anchored families (Theorems [58](thesis/statements/058-anchored-out-seed.md), [85](thesis/statements/085-out-forests.md), [86](thesis/statements/086-anchored-in-stars.md)) with two hosted points; the rest looks like a long tail.
5. **The oscillating frames.** [Theorem 73](thesis/statements/073-present-at-exceptional-sizes.md) needs an independent check. Between the sizes it covers and those of [Corollary 72](thesis/statements/072-almost-absent-density.md) there is a gap (lattice point within $L^{-1/2}$ of $2$, respectively outside $L^{-1/2}\log L$). And what oscillating frames mean for $ML^{as}$ is a question for the logic side: their formulae are not axioms, but they are not refuted almost surely either.
6. **The logic side** has only its first consequences drawn ([thesis/logic.md](thesis/logic.md)): the frames of $ML^{as}$ with a central point are exactly the frames that are not absent; with oscillating frames there are several "almost sure" logics, and validity at almost all sizes gives a strictly larger one; the conjectured axiomatisation is not finite; and $ML^{as}$ itself is not finitely axiomatisable, which is Goranko's Conjecture 4.8, proved without his Conjecture 4.5 ([Theorem 171](thesis/statements/171-not-finitely-axiomatisable-unconditionally.md)). Kripke completeness, the conjecture itself and the recursive axiomatisability of $ML^{as}$ are untouched.
7. **Effective bounds and all $p$.** Several closed-form bounds only take effect for astronomically large $n$. The condition $p<1-1/e$ in [Theorem 39](thesis/statements/039-in-seeds.md) of the seed theorems has been relaxed to $p<0.9313$ (Theorems [55](thesis/statements/055-frame-221-every-p.md) and [57](thesis/statements/057-in-seeds-every-p.md)), and beyond that value the frames concerned have no limiting probability. The last step for frame 215 at $p>0.951$ (absence at one arithmetic position of $n$) is computed, not proved.
8. **Review.** Everything here should be read by someone else. Pages 34 and 35 of the thesis are missing from the LaTeX source and the Markdown conversion (they are in the PDF).

Questions for a reader who knows the area:

- Are $\chi_{K_5}$ and $\chi_{K_9}$ known?
- Is our reading of Proposition 4.7 correct?
- Is [Theorem 171](thesis/statements/171-not-finitely-axiomatisable-unconditionally.md) (Conjecture 4.8 of Goranko 2020, unconditionally) new in its form over $ML^{r}$ (over $K$ it is elementary), and is its argument (a formula of bounded size cannot see one added arrow in $Z_k$) known in another form?
- Is the description of partitions by the equations $Z(P_t)=\bigcup_{c\in N_t}P_c$ known in this form?

## 7. How to read this repository

The axioms found so far, in the order of the classification and only those that do not follow from the others, with their formulae: [thesis/axioms.md](thesis/axioms.md).

**Where things stand (p = 1/2).** The six-point frames (five non-central points), 291,968 classes:

| Absent | Present | Oscillating | Absent at almost all sizes only | Open |
|---|---|---|---|---|
| 291,290 | 648 | 30 | 0 | 0 |

All 23 open classes whose first-moment sums fell are now proved absent (Theorems 108 to 111, and 91 with the addendum of 109; [six-point-frames.md](thesis/six-point-frames.md)). No open class has a falling first-moment value any more. Seventy-three further open classes are proved present (Theorems 112 to 141); among them all 33 with an absent remainder after removing a hosted point. A second round (Theorems 142 to 151) settled 51 more open classes and the 16 with Theorem 71 only: 45 present, 14 absent, 8 oscillating. A further class, 16121311, is present by Theorem 153 (a seed whose class has two parts, each with a leaf). The last two, 16121695 and 20904703, are present by two-stage proofs (Theorems 155 and 158 with Lemmas 154, 156 and 157): first the configurations that one set determines, with a whole region of points; then a second moment over the subsets of that region given the rest. With them the six-point classification is complete.

The irredundant axioms (minimal absent frames), 31,836 for up to five non-central points:

| Non-central points | 1 | 2 | 3 | 4 | 5 | Total |
|---|---|---|---|---|---|---|
| Axioms | 1 | 2 | 22 | 408 | 31,403 | 31,836 |

Only $\chi_{K_2}$ was known before (Le Bars 2002); the cycle frames add one more for every odd prime ([Corollary 16](thesis/statements/016-cycle-axioms.md)), the frames $Z_k$ one at every size ([Theorem 168](thesis/statements/168-cycle-of-absent-arrows.md)), and no six-point class is left unsettled. The five-point axioms by the statement that proves them:

| Statement | Axioms |
|---|---|
| [Theorem 17](thesis/statements/017-sparse-frames.md) (sparse) | 29,836 |
| [Theorem 50](thesis/statements/050-sparse-subset.md) (sparse) | 851 |
| [Theorem 25](thesis/statements/025-merged-hosts.md) (merged) | 311 |
| [Theorem 90](thesis/statements/090-criterion-with-leaves.md) (leaves) | 217 |
| [Theorem 88](thesis/statements/088-first-moment-criterion.md) (criterion) | 101 |
| [Theorems 66](thesis/statements/066-cut-off-piece.md) and [67](thesis/statements/067-cut-off-cluster.md) (cutoff) | 30 |
| [Theorem 91](thesis/statements/091-chain-with-hosted-point.md) (tie) | 16 |
| [Theorem 27](thesis/statements/027-critical-cycles.md) (cycle) | 4 |
| [Theorem 108](thesis/statements/108-jointly-forced-clusters.md) (jointly forced) | 5 |
| [Theorem 109](thesis/statements/109-joint-pairs.md) (joint pairs) | 11 |
| [Theorem 110](thesis/statements/110-pinned-leaves.md) (pinned leaf, free partner) | 1 |
| [Theorem 106](thesis/statements/106-two-leaves-tie.md) (tie) | 2 |
| [Theorem 111](thesis/statements/111-seed-on-forced-cycles.md) (tie) | 4 |
| [Theorem 146](thesis/statements/146-cut-off-cluster-missed-by-the-anchor.md) (cut-off cluster missed by the anchor) | 8 |
| [Theorem 144](thesis/statements/144-merged-leaves-as-pins.md) (merged leaves as pins) | 2 |
| [Theorem 148](thesis/statements/148-seed-chain-with-cut-off-source.md) (seed chain, cut-off source) | 2 |
| [Theorem 145](thesis/statements/145-mutual-pair-two-leaves-tie.md) (tie) | 1 |
| [Theorem 151](thesis/statements/151-mutually-missed-anchor-and-seed-absent.md) (anchor and seed mutually missed) | 1 |

[Theorem 99](thesis/statements/099-frames-without-a-sink.md) (no sink, so absent) explains about 85% of them.

For what the results mean for the logic $ML^{as}$, see [thesis/logic.md](thesis/logic.md).

A reader who wants to check the new work should start with [REVIEW.md](REVIEW.md): what the claims rest on, which proofs to read first, what has been tested and what the tests do not show.

| Path | Contents |
|---|---|
| [thesis/three-point-frames.md](thesis/three-point-frames.md), [thesis/four-point-frames.md](thesis/four-point-frames.md), [thesis/five-point-frames.md](thesis/five-point-frames.md) | The new work, told in the order of the frame sizes. Each links to the statements it uses |
| [thesis/six-point-frames.md](thesis/six-point-frames.md), [thesis/six-point-open.txt](thesis/six-point-open.txt) | What the theorems say about the 291,968 six-point frames, and the list of the 233 that are not settled |
| [thesis/statements/](thesis/statements/README.md) | Every theorem, lemma, proposition and corollary in its own file, with its proof; numbered globally; with an index and the notation |
| [thesis/classification.md](thesis/classification.md) | The categories, the figures, the numbers and the patterns |
| [HISTORY.md](HISTORY.md) | How the work developed: the steps in order, the wrong turns, the checks |
| [thesis/original/](thesis/original/) | The 2002 files: LaTeX source, PostScript figures, the PDF of the thesis |
| [thesis/zeroone.md](thesis/zeroone.md), [thesis/Summary.md](thesis/Summary.md) | Markdown conversions of the thesis and its abstract |
| [thesis/scripts/](thesis/scripts/) | Python scripts (standard library only): figures, brute-force checks, exact expectations, simulations |
| [java/](java/) | The 2001 experiments, the classifier and the evaluators |

**A short route** through the main results:

1. [classification.md](thesis/classification.md) for the overall picture.
2. [Theorem 17](thesis/statements/017-sparse-frames.md): the main absence theorem, two pages, self-contained.
3. [Theorem 14](thesis/statements/014-cycle-frames-absent.md) and [Corollary 16](thesis/statements/016-cycle-axioms.md): the infinite independent family.
4. [Lemma 38](thesis/statements/038-set-equations.md): the set equations through which every later argument reads a frame.
5. [Theorem 45](thesis/statements/045-frame-215-present.md): the hardest case, and the one frame whose behaviour no computation at accessible sizes reveals; then [Theorem 52](thesis/statements/052-type-e.md) for what happens at other $p$.
6. [Theorem 71](thesis/statements/071-almost-absent.md) and [Theorem 73](thesis/statements/073-present-at-exceptional-sizes.md): the four frames that have no limiting probability in the uniform case.

## References

- V. Goranko and B. Kapron, *The modal logic of the countable random frame*, Archive for Mathematical Logic 42 (2003), 221–243.
- J.-M. Le Bars, *The 0-1 law fails for frame satisfiability of propositional modal logic*, Proceedings of LICS 2002, 225–234.
- V. Goranko, *The modal logic of almost sure frame validities in the finite*, Advances in Modal Logic 13 (2020), 249–268. <http://www.aiml.net/volumes/volume13/Goranko.pdf>
- W. Fernandez de la Vega, *Kernels in random graphs*, Discrete Mathematics 82 (1990), 213–217.
- R. Schamm, *Zero-one laws and almost sure validities on finite structures*, MSc dissertation, Rand Afrikaans University, 2002. [PDF](thesis/original/zeroone_from_uj.pdf)
