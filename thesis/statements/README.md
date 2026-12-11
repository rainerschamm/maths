# Statements

*Every theorem, lemma, proposition and corollary of the new work, one per file, with its proof. They were written in November and December 2026 as follow-ups to the 2002 thesis, with the help of AI sessions (Claude). Each was checked by at least one independent AI session acting as referee; the column "AI checks" gives the number of such checks, and the end of each file says what was checked. None has been reviewed by a person.*

The statements are numbered **globally**, in the order in which they were first needed. The kind (Theorem, Lemma, Proposition, Corollary) is part of the name, but the number alone identifies a statement: there is one Theorem 45 and no Lemma 45 (the exceptions are eight files that hold a statement and its immediate consequence under one number: 101 and 103, a lemma with its theorem, and 105 to 108, 110 and 111, a theorem with its corollary; the index lists their kind as, for example, "Lemma and Theorem"). The index below groups the statements by topic, so the numbers within a section need not be consecutive; each section says which numbers it contains. The documents [three-point-frames.md](../three-point-frames.md), [four-point-frames.md](../four-point-frames.md), [five-point-frames.md](../five-point-frames.md), [six-point-frames.md](../six-point-frames.md), [axiom-patterns.md](../axiom-patterns.md), [logic.md](../logic.md) and [depth-three-types.md](../depth-three-types.md) tell the story and link here.

Each file has the statement, its proof, and where there are any, remarks, numerical checks and simulations that belong to that statement. The first line of a file gives the name the statement had before the renumbering (statements from 73 on were added after it), the range of $p$ for which it is proved, and the document in which it is first used.

References such as "Theorem 3.30" or "Definition 3.31", with a dot, are to the 2002 thesis (`thesis/original/zeroone.md`).

## Start here

A short path through the main results.

- **Presence and absence:** [Lemma 10](010-anchor-construction.md) (anchor frames are present); [Theorem 17](017-sparse-frames.md) (sparse frames are absent); [Theorem 45](045-frame-215-present.md) (frame 215, the hardest four-point frame); [Theorem 88](088-first-moment-criterion.md) and [Theorem 90](090-criterion-with-leaves.md) (first-moment criteria for any frame); [Corollary 74](074-oscillating-at-half.md) (frames without a limiting probability).
- **The classification:** [classification.md](../classification.md) has the counts for three to seven points and the figures; [six-point-frames.md](../six-point-frames.md) the six-point story.
- **Axiom frames:** [Corollary 12](012-minimal-absent-frames.md) (minimal absent frames are the independent axioms); [Theorem 172](172-almost-no-frame-is-an-axiom-frame.md) (almost no frame is an axiom frame); [Theorem 199](199-the-share-of-the-simple-frames.md) (the simple frames: $\log_2N_k\ge k^2-k\log_2k-0.143k-o(k)$ axiom classes, the current lower bound; [Theorem 181](181-a-gadget-and-a-random-block.md) was the first, $2^{k^2-O(k\log k)}$); [Theorem 196](196-the-share-of-axiom-frames-is-nearly-exponentially-small.md) (their share is at most $\exp(-k^{1-\delta})$).
- **The logic:** [Theorem 171](171-not-finitely-axiomatisable-unconditionally.md) (Goranko's Conjecture 4.8: $ML^{as}$ is not finitely axiomatisable); [Proposition 203](203-between-two-logics.md) ($L\subseteq ML^{as}\subseteq\Lambda$); [Proposition 205](205-depth-two.md) (depth 2 adds nothing to $ML^r$); [Theorem 216](216-conjecture-4-5-fails.md) and [Theorem 217](217-a-robust-witness.md) (Goranko's Conjecture 4.5 fails at $p=\frac12$), [Theorem 237](237-conjecture-4-5-fails-for-every-p.md) (and its analogue at every $p$); [Proposition 218](218-the-finite-frame-property-type-by-type.md) (the finite frame property, type by type); [Theorem 220](220-a-general-first-moment-criterion.md) (a general first-moment criterion for 3-types); [Theorems 223](223-a-realisation-criterion.md) and [224](224-frames-for-the-realisation-criterion.md) (12,227 types realised by random frames and by frames that are not absent); [Theorem 226](226-a-realisation-criterion-with-a-near-dominating-set.md) (32,816 types, by a near-dominating set of colour 1); [Theorem 225](225-l-at-depth-three-with-one-variable.md) (at depth 3 with one variable $L$ is $ML^r\oplus\kappa$); [Theorem 236](236-three-large-blocks-for-colour-0.md) (three large blocks: 8,192 types never realised); [Theorem 213](213-the-critical-type-at-the-critical-sizes.md) (a formula of depth 3 without a limiting probability); [Theorem 238](238-frames-for-the-last-three-types-without-g1.md) (with Theorems 228 to 235, every type without $g_1$ classified). The current table of the depth-3 types is in [logic.md](../logic.md), section 7.

## Notation

| Symbol | Meaning |
|---|---|
| random frame $\mathcal G$ | $n$ points; each of the $n^{2}$ possible arrows (loops included) is present independently with probability $p$ |
| $q$, $L$ | $q=1-p$ and $L=\log_{1/q}n$, so $q^{L}=1/n$ |
| $\mathcal F$ | a finite frame with a *central point* $x$ (arrows to and from every point, and a loop) and non-central points $y_1,\dots,y_m$ |
| $\mathcal F$-partition | the preimages of an onto p-morphism $\mathcal G\to\mathcal F$ (Definition 3.31 of the thesis); its parts are the *clusters* $A=P_x$ and $P_y$ |
| absent, present | $\mathcal F$ is *absent* if the probability that $\mathcal G$ has an $\mathcal F$-partition tends to $0$, and *present* if it tends to $1$; see [classification.md](../classification.md) for the other categories |
| $\chi_{\mathcal F}$ | the formula of the thesis that is valid in a frame exactly when the frame has no $\mathcal F$-partition; it is almost surely valid iff $\mathcal F$ is absent |
| pattern, code | a frame is named by an integer: bit $(i-1)m+(j-1)$ is the arrow $y_i\to y_j$. For $m=2$ this is the *pattern*; "13 22" lists arrows $y_1\to y_3$, $y_2\to y_2$ |
| $K_2$ | the kernel frame: the central point $x$ and one non-central point without a loop; called $F_2$ in the early statements (1 to 12). (The $\mathcal F_2$ of [Theorem 214](214-an-oscillating-frame-for-the-critical-type.md) is a different frame, with 16 points.) |
| independent set | a set with no arrows inside it, loops included |
| kernel | a non-empty independent set into which every other point sends an arrow |
| $Z(X)$ | the set of points that send **no** arrow into the set $X$ |
| $N_t$ | the set of non-central points of $\mathcal F$ that have no arrow to the point $t$; $t\in N_t$ iff $t$ has no loop |
| host | a non-central point $c$ is a host for $y$ if $c\ne y$, $c$ has no arrow to $y$, and every other arrow between $c$ and the non-central points is present |
| $k_0$, $\lambda$ | $\lambda=\frac{2m+1}{2m+2}$ and $k_0=\lceil\lambda L\rceil$: the size below which a cluster needs a host ([Lemma 18](018-no-small-clusters.md)) |
| $a_k$, $U_k$, $\mu_c$ | $a_k=\binom nkq^{k^{2}}$ is the expected number of independent $k$-sets; $U_k=nq^{k}$ and $\mu_c=nq^{c}$ are the expected sizes of $Z(X)$ for sets of $k$ and $c$ points |
| $\Lambda_n$, position | $\Lambda_n=\{nq^{i}/L:i\in\mathbb Z\}$, the possible values of $U_k/L$; the *position* of $n$ is the fractional part of $\log_{1/q}(n/L)$ |
| $\Phi_1$, $\Phi_2$ | $\Phi_1(\gamma)=2+2\ln\gamma-\gamma$ and $\Phi_2(\beta)=1+\ln\beta-2\beta$, the two exponents of [Theorem 52](052-type-e.md) |
| seed, class | a cluster whose size is chosen, and the set $Z(S)\setminus S$ that it forces |

## Index

### Three-point frames ([three-point-frames.md](../three-point-frames.md))

*Statements 1 to 8.*

| No. | Kind | Statement | Range of $p$ | AI checks | Earlier name |
|---|---|---|---|---|---|
| 1 | Theorem | [Random frames almost surely have no kernel](001-no-kernels.md) | every p | 2 | Theorem 1 of kernel-proof.md |
| 2 | Lemma | [A sum of Poisson probabilities](002-poisson-sum.md) | every p | 2 | Lemma of kernel-proof.md and of pattern-6-frame-proof.md |
| 3 | Theorem | [A frame with a kernel is absent](003-frames-with-kernel.md) | every p | 2 | Theorem 2 of kernel-proof.md |
| 4 | Corollary | [Frames with a kernel give almost surely valid formulae](004-kernel-axioms.md) | every p | 1 | Corollary of kernel-proof.md |
| 5 | Theorem | [The frame K5 (patterns 1 and 8) is absent](005-k5-absent.md) | every p | 1 | Theorem of one-loop-frame-proof.md |
| 6 | Theorem | [The frame K6 (pattern 6) is absent](006-pattern-6-absent.md) | every p | 1 | Theorem of pattern-6-frame-proof.md |
| 7 | Theorem | [The frame K9 (pattern 9) is absent](007-k9-absent.md) | every p | 2 | Theorem of pattern-9-frame-proof.md |
| 8 | Theorem | [Patterns 5, 10, 11, 13 and 15 are present](008-three-point-present.md) | every p | 1 | Theorem of existence-proof.md |

### Four-point frames ([four-point-frames.md](../four-point-frames.md))

*Statements 9 to 49.*

| No. | Kind | Statement | Range of $p$ | AI checks | Earlier name |
|---|---|---|---|---|---|
| 9 | Lemma | [Transfer down: a frame that maps onto an absent frame is absent](009-transfer-down.md) | every p | 1 | Lemma 1 of four-point-frames.md |
| 10 | Lemma | [The anchor construction](010-anchor-construction.md) | every p | 1 | Lemma 2 of four-point-frames.md |
| 11 | Theorem | [A frame's formula does not follow from the formulae of its non-images](011-independence-of-axioms.md) | not about p | 1 | Theorem 1 of frame-20-proof.md (Goranko 2020, Proposition 4.4) |
| 12 | Corollary | [Minimal absent frames are the independent axioms](012-minimal-absent-frames.md) | not about p | 1 | Corollary 2 of frame-20-proof.md |
| 13 | Theorem | [Frame 20 is absent](013-frame-20-absent.md) | every p | 1 | Theorem 3 of frame-20-proof.md |
| 14 | Theorem | [Cycle frames are absent](014-cycle-frames-absent.md) | every p | 1 | Theorem 1 of cycle-frames-proof.md |
| 15 | Theorem | [The p-morphic images of a cycle frame](015-cycle-frame-images.md) | not about p | 1 | Theorem 2 of cycle-frames-proof.md |
| 16 | Corollary | [Odd prime cycles give infinitely many independent axioms](016-cycle-axioms.md) | every p | 1 | Corollary 3 of cycle-frames-proof.md |
| 17 | Theorem | [The sparse-frame theorem](017-sparse-frames.md) | every p | 1 | Theorem of sparse-frames-proof.md |
| 18 | Lemma | [A cluster of a point without a host is not small](018-no-small-clusters.md) | every p | 2 | Lemma A of sparse-frames-proof.md; Lemma A (per point) of critical-frames-proof.md |
| 19 | Lemma | [Not all clusters can be large](019-not-all-large.md) | every p | 1 | Lemma B of sparse-frames-proof.md |
| 20 | Corollary | [Eighteen independent axioms from four points](020-eighteen-axioms.md) | every p | 1 | Corollary of sparse-frames-proof.md |
| 21 | Lemma | [Merging clusters](021-merging-clusters.md) | not about p | 1 | Lemma 1 of host-frames-proof.md |
| 22 | Proposition | [Three kinds of pairs of sets that almost surely do not exist](022-pairs-of-sets.md) | every p | 1 | Proposition 2 of host-frames-proof.md |
| 23 | Theorem | [Nested kernels almost surely do not exist](023-nested-kernels.md) | every p | 1 | Theorem 3 of host-frames-proof.md |
| 24 | Lemma | [A bound for the inner sum of the nested-kernel count](024-inner-sum.md) | every p | 1 | Lemma 4 of host-frames-proof.md |
| 25 | Theorem | [Frames with a merged host are absent](025-merged-hosts.md) | every p | 1 | Theorem 5 of host-frames-proof.md |
| 26 | Corollary | [Frames 93 and 107 are minimal absent frames](026-frames-93-107.md) | every p | 1 | Corollary 6 of host-frames-proof.md |
| 27 | Theorem | [Critical cycles are absent](027-critical-cycles.md) | every p | 2 | Theorem 1 of critical-frames-proof.md |
| 28 | Corollary | [Frames 311 and 371 are absent](028-frames-311-371.md) | every p | 1 | Corollary 2 of critical-frames-proof.md |
| 29 | Lemma | [A 215-partition is determined by one independent set](029-frame-215-determined.md) | not about p | 1 | Lemma 1 of frame-215.md |
| 30 | Proposition | [The expected number of suitable sets for frame 215](030-frame-215-expectation.md) | every p | 1 | Proposition 2 of frame-215.md |
| 31 | Lemma | [What a 221-partition is](031-frame-221-partitions.md) | not about p | 1 | Lemma 1 of open-frames.md |
| 32 | Theorem | [Frame 221 is present for p < 1 - 1/e](032-frame-221-present.md) | p < 1 - 1/e | 1 | Theorem 5 of open-frames.md |
| 33 | Lemma | [Independent sets of a suitable size exist](033-independent-sets-exist.md) | every p (given the lower bound on eU/k) | 2 | Lemma 6 of open-frames.md |
| 34 | Lemma | [A given independent set gives a 221-partition](034-frame-221-given-set.md) | p < 1 - 1/e | 1 | Lemma 7 of open-frames.md |
| 35 | Lemma | [What a 319-partition is](035-frame-319-partitions.md) | not about p | 1 | Lemma 2 of open-frames.md |
| 36 | Theorem | [Frame 319 is present](036-frame-319-present.md) | every p | 1 | Theorem 3 of open-frames.md |
| 37 | Lemma | [Covering a small set by a few chosen points](037-covering.md) | every p | 1 | Lemma 4 of open-frames.md |
| 38 | Lemma | [A partition is a solution of a system of set equations](038-set-equations.md) | not about p | 1 | Lemma 1 of seed-lemma.md |
| 39 | Theorem | [In-seeds](039-in-seeds.md) | every p, or q > 1/e if the seed without a loop is missed by a bulk point (relaxed in Theorem 57) | 1 | Theorem A of seed-lemma.md |
| 40 | Lemma | [The construction for given in-seeds](040-in-seeds-construction.md) | as Theorem 39 | 1 | Lemma 2 of seed-lemma.md |
| 41 | Theorem | [An out-seed](041-out-seed.md) | every p | 1 | Theorem B of seed-lemma.md |
| 42 | Theorem | [Forests](042-forests.md) | every p | 1 | Theorem C of seed-lemma.md |
| 43 | Lemma | [The construction for forests](043-forests-construction.md) | every p | 1 | Lemma 3 of seed-lemma.md |
| 44 | Theorem | [One link of precise size](044-precise-link.md) | every p | 1 | Theorem D of seed-lemma.md |
| 45 | Theorem | [Frame 215 is present](045-frame-215-present.md) | p = 1/2 (all p < 0.7485 by Theorem 52) | 1 | Theorem 3 of frame-215.md |
| 46 | Lemma | [The expected number of good sets tends to infinity](046-frame-215-first-moment.md) | p = 1/2 | 1 | Lemma 4 of frame-215.md |
| 47 | Lemma | [Pairs of independent sets by the size of their intersection](047-pairs-of-independent-sets.md) | every p | 1 | Lemma 5 of frame-215.md |
| 48 | Lemma | [Two good sets that share few points](048-frame-215-few-common.md) | p = 1/2 | 1 | Lemma 6 of frame-215.md |
| 49 | Lemma | [Two good sets that share many points](049-frame-215-many-common.md) | p = 1/2 | 1 | Lemma 7 of frame-215.md |

### Five-point frames ([five-point-frames.md](../five-point-frames.md))

*Statements 50 to 80.*

| No. | Kind | Statement | Range of $p$ | AI checks | Earlier name |
|---|---|---|---|---|---|
| 50 | Theorem | [The sparse-frame theorem for a subset of the points](050-sparse-subset.md) | every p | 1 | Theorem 2 of sparse-frames-proof.md |
| 51 | Lemma | [Partitions of frames of type E give suitable sets](051-type-e-suitable.md) | not about p | 1 | Lemma 1 of second-moment-theorem.md |
| 52 | Theorem | [Frames of type E: an exponent decides](052-type-e.md) | every p (the conclusion depends on p) | 1 | Theorem E of second-moment-theorem.md |
| 53 | Corollary | [Frames of type E are present for q > 0.2515](053-type-e-present.md) | p < 0.7485 | 2 | Corollary 1 of second-moment-theorem.md |
| 54 | Corollary | [Frames of type E oscillate for 0.0491 < q < 0.2514](054-type-e-oscillating.md) | 0.7486 < p < 0.9509 | 1 | Corollary 2 of second-moment-theorem.md |
| 55 | Theorem | [Frame 221 for every p](055-frame-221-every-p.md) | every p (the conclusion depends on p) | 1 | Theorem F of second-moment-theorem.md |
| 56 | Corollary | [Frame 221 is present for q > 0.0687 and oscillates below](056-frame-221-ranges.md) | all p | 2 | Corollary 3 of second-moment-theorem.md |
| 57 | Theorem | [In-seeds without the condition q > 1/e](057-in-seeds-every-p.md) | every p (the conclusion depends on p) | 1 | Theorem A' of second-moment-theorem.md |
| 58 | Theorem | [An anchor with an out-seed](058-anchored-out-seed.md) | every p | 1 | Theorem G of anchored-frames.md |
| 59 | Theorem | [Five chains from a seed without a loop](059-chains.md) | p = 1/2 | 1 | Theorem H of anchored-frames.md, with its fourth frame (absent-frames.md) and fifth frame (remaining-frames.md) |
| 60 | Lemma | [Covering by a subset of a small set](060-covering-by-subset.md) | every p | 1 | Lemma J1 of eight-frames.md |
| 61 | Theorem | [Frame 40703 is present](061-frame-40703-present.md) | every p | 1 | Theorem J of eight-frames.md |
| 62 | Theorem | [Frames 30639 and 16239 are present](062-frames-30639-16239-present.md) | p = 1/2 | 1 | Theorem K of eight-frames.md |
| 63 | Lemma | [Two good sets that share few points, for determined configurations](063-determined-few-common.md) | p = 1/2 | 1 | Lemma K1 of eight-frames.md |
| 64 | Theorem | [An anchor with a seed without a loop](064-anchor-with-seed.md) | p = 1/2 | 1 | Theorem I of eight-frames.md |
| 65 | Lemma | [Weighted sums over independent sets](065-weighted-independent-sets.md) | every p | 1 | Lemma P of absent-frames.md |
| 66 | Theorem | [A piece of the class is cut off](066-cut-off-piece.md) | p = 1/2 | 1 | Theorem L1 of absent-frames.md |
| 67 | Theorem | [The class is cut off from a large cluster](067-cut-off-cluster.md) | p = 1/2 | 1 | Theorem L2 of absent-frames.md |
| 68 | Theorem | [Two seeds without loops and one class](068-two-seeds-one-class.md) | every p | 1 | Theorem L3 of absent-frames.md |
| 69 | Theorem | [Two isolated clusters with a common exception](069-isolated-pair.md) | every p | 1 | Theorem M of remaining-frames.md |
| 70 | Theorem | [A chain whose last cluster is cut off](070-cut-off-chain.md) | p = 1/2 | 1 | Theorem N of remaining-frames.md |
| 71 | Theorem | [Absent at almost all sizes](071-almost-absent.md) | p = 1/2 | 1 | Theorem O of remaining-frames.md |
| 72 | Corollary | [The exceptional sizes have density zero](072-almost-absent-density.md) | p = 1/2 | 1 | Corollary of remaining-frames.md (to Theorem O) |
| 73 | Theorem | [Present at the exceptional sizes](073-present-at-exceptional-sizes.md) | p = 1/2 | 2 | – |
| 74 | Corollary | [Four frames without a limiting probability at p = 1/2](074-oscillating-at-half.md) | p = 1/2 | 1 | – |
| 75 | Theorem | [An isolated pair with an independent exception](075-isolated-pair-independent-exception.md) | every p | 1 | – |
| 76 | Theorem | [A class that would have to feed two clusters](076-class-feeding-two-clusters.md) | p = 1/2 | 1 | – |
| 77 | Theorem | [Frame 30191 is present](077-frame-30191-present.md) | p = 1/2 | 1 | – |
| 78 | Lemma | [Coinciding absent arrows of two chain configurations](078-coinciding-arrows-chain.md) | not about p | 1 | – |
| 79 | Theorem | [Frames 46973 and 40699 are present](079-mutual-pair-frames-present.md) | p = 1/2 | 1 | – |
| 80 | Lemma | [Coinciding forbidden arrows of two mutual-pair configurations](080-coinciding-arrows-mutual-pair.md) | not about p | 1 | – |

### Frames of any size

*Statements 81 to 94.*

| No. | Kind | Statement | Range of $p$ | AI checks |
|---|---|---|---|---|
| 81 | Lemma | [Adding points that have all arrows](081-adding-complete-points.md) | every p | 1 |
| 82 | Corollary | [The second-moment frames with further complete points](082-families-with-complete-points.md) | as for the frame in question | 1 |
| 83 | Theorem | [The anchor theorems for frames with further points](083-anchor-families.md) | p = 1/2 | 1 |
| 84 | Lemma | [Covering by a subset of a small set, with any constant](084-covering-general-constant.md) | every p | 1 |
| 85 | Theorem | [Out-forests, with or without an anchor](085-out-forests.md) | every p | 1 |
| 86 | Theorem | [Seeds with loops and several class points, next to an anchor](086-anchored-in-stars.md) | every p | 1 |
| 87 | Lemma | [Clusters on a cycle of absent arrows](087-cycles-of-absent-arrows.md) | every p | 2 |
| 88 | Theorem | [A first-moment criterion for any frame](088-first-moment-criterion.md) | every p | 2 |
| 89 | Lemma | [A cycle of absent arrows with forced clusters hanging on it](089-capped-clusters-on-cycles.md) | every p | 2 |
| 90 | Theorem | [The first-moment criterion with leaves](090-criterion-with-leaves.md) | every p (hypothesis depends on p) | 2 |
| 91 | Theorem | [A chain with a hosted point, at the margin of the criterion](091-chain-with-hosted-point.md) | p = 1/2 | 2 |
| 92 | Theorem | [Equality in the criterion: absent at almost all sizes](092-ties-almost-absent.md) | every p (hypothesis depends on p) | 2 |
| 93 | Theorem | [A mutual pair with a hosted point: not absent](093-mutual-pair-with-anchor.md) | p = 1/2 | 2 |
| 94 | Corollary | [Six frames without a limiting probability, of a different kind](094-no-limit-below-one.md) | p = 1/2 | 2 |

### Six-point frames ([six-point-frames.md](../six-point-frames.md))

*Statements 103 to 166. The presence and absence theorems that complete the six-point classification, the exact upper limits of the oscillating frames of Corollary 94 (159 to 161), and frames with further complete points (162 to 166).*

| No. | Kind | Statement | Range of $p$ | AI checks |
|---|---|---|---|---|
| 103 | Lemma and Theorem | [Adding a source](103-adding-a-source.md) | every p; p = 1/2 | 2 |
| 104 | Theorem | [Frame 16119775 is present](104-frame-16119775-present.md) | p = 1/2 | 2 |
| 105 | Theorem and Corollary | [Tree frames (at six points contained in Theorems 184 to 187)](105-tree-frames.md) | p = 1/2 | 2 |
| 106 | Theorem and Corollary | [Two leaves in one region, at the margin of the criterion](106-two-leaves-tie.md) | p = 1/2 | 2 |
| 107 | Theorem and Corollary | [An anchor with a seed and a source (contained in Theorem 139)](107-anchor-seed-source.md) | p = 1/2 | 2 |
| 108 | Theorem and Corollary | [The criterion with jointly forced clusters](108-jointly-forced-clusters.md) | every p (with a hypothesis that depends on p); p = 1/2 | 2 |
| 109 | Theorem, Addendum and Corollary | [The criterion with joint pairs](109-joint-pairs.md) | every p (with a hypothesis that depends on p); p = 1/2 | 2 |
| 110 | Theorem and Corollary | [Pinned leaves and free partners](110-pinned-leaves.md) | every p (with a hypothesis that depends on p); p = 1/2 | 2 |
| 111 | Theorem and Corollary | [A seed pinned to forced cycles, at the margin of the criterion](111-seed-on-forced-cycles.md) | p = 1/2 | 2 |
| 112 | Theorem | [A seed without a loop, its class, and points that differ only at the class](112-seed-class-and-typed-points.md) | p = 1/2 | 2 |
| 113 | Lemma | [A covering set whose missing points all lie in a thin set](113-confined-covering.md) | every p | 2 |
| 114 | Theorem | [A seed without a loop, its class, and one absent arrow among the other points](114-seed-class-and-a-pair.md) | p = 1/2 | 2 |
| 115 | Theorem | [Frame 46973 with its last point doubled (class 24625019) (contained in Theorem 118)](115-mutual-pair-doubled.md) | p = 1/2 | 2 |
| 116 | Lemma | [Coinciding forbidden arrows of two mutual-pair configurations with five sets](116-coinciding-arrows-five-sets.md) | not about p | 2 |
| 117 | Theorem | [A mutual pair with both fourth points (class 20905711) (contained in Theorem 118)](117-mutual-pair-both-types.md) | p = 1/2 | 2 |
| 118 | Theorem | [A mutual pair, a third point, and points that differ only at the third point](118-mutual-pair-and-typed-points.md) | p = 1/2 | 2 |
| 119 | Theorem | [Frame 46973 with a point that only r misses (class 20446973)](119-mutual-pair-with-a-point-missed-by-r.md) | p = 1/2 | 2 |
| 120 | Lemma | [Coinciding forbidden arrows of two three-cycle configurations](120-coinciding-arrows-three-cycle.md) | not about p | 2 |
| 121 | Theorem | [A cycle of three absent arrows with a hosted point (class 25017853)](121-three-cycle-with-pendant.md) | p = 1/2 | 2 |
| 122 | Lemma | [Coinciding forbidden arrows of two triangle configurations](122-coinciding-arrows-triangle.md) | not about p | 2 |
| 123 | Theorem | [A triangle of absent arrows with a hosted point (classes 20839933, 20840189, 20840317)](123-triangle-with-pendant.md) | p = 1/2 | 2 |
| 124 | Theorem | [A seed without a loop, its class, and a point missed by the seed and by one other point (class 8371963)](124-seed-class-and-a-missed-point.md) | p = 1/2 | 2 |
| 125 | Theorem | [Frame 15831 is present, with the second moment written out](125-frame-15831-second-moment.md) | p = 1/2 | 2 |
| 126 | Theorem | [A seed without a loop, its class, and a kernel among the points that miss the class (class 8252919)](126-seed-class-and-a-kernel.md) | p = 1/2 | 2 |
| 127 | Theorem | [A seed without a loop, its class, and an independent set that the class avoids (class 16117239)](127-seed-class-and-an-avoided-set.md) | p = 1/2 | 2 |
| 128 | Theorem | [A seed without a loop, its class, and an independent set that the seed avoids (class 8109819)](128-seed-class-and-an-independent-missed-set.md) | p = 1/2 | 2 |
| 129 | Theorem | [A seed without a loop whose class contains a second independent set (class 8109821)](129-seed-with-an-independent-set-in-its-class.md) | p = 1/2 | 2 |
| 130 | Theorem | [A seed without a loop whose class is split into parts by size](130-seed-with-a-split-class.md) | p = 1/2 | 2 |
| 131 | Theorem | [A mutual pair whose fourth point is missed by a fifth point](131-mutual-pair-with-a-missed-fourth-point.md) | p = 1/2 | 2 |
| 132 | Theorem | [Frame 15831 and frame 30653 with further points that differ only at the third point](132-frame-15831-with-typed-points.md) | p = 1/2 | 2 |
| 133 | Theorem | [A seed, its class, a third level of about $L$ points and a small fourth set](133-three-level-chain.md) | p = 1/2 | 2 |
| 134 | Lemma | [Coinciding forbidden arrows of two mutual-pair configurations with a missed fifth set](134-coinciding-arrows-pendant-missed.md) | not about p | 2 |
| 135 | Theorem | [A mutual pair with a point that only one cluster misses (classes 20446943 and 20905949)](135-mutual-pair-pendant-missed.md) | p = 1/2 | 2 |
| 136 | Theorem | [Absent arrows that form a path from two sources (class 20971231)](136-bipartite-path.md) | p = 1/2 | 2 |
| 137 | Lemma | [Coinciding forbidden arrows of a triangle or a 3-cycle with a leaf](137-coinciding-arrows-core-with-leaf.md) | not about p | 2 |
| 138 | Theorem | [A triangle or a 3-cycle of absent arrows, a cluster hit by all, and its leaf (classes 20839903, 20840159, 20840287, 20905943)](138-core-with-leaf.md) | p = 1/2 | 2 |
| 139 | Theorem | [An anchor with a seed and a source that need not send an arrow to the anchor](139-anchor-seed-source-without-arrow-to-anchor.md) | p = 1/2 | 2 |
| 140 | Theorem | [An anchor with a seed whose class is split by the anchor (contained in Theorem 142)](140-anchor-seed-split-class.md) | p = 1/2 | 2 |
| 141 | Theorem | [A mutual pair, a seed without a loop and two hosts, by a second moment with a quadratic margin](141-mutual-pair-and-seed-quadratic-margin.md) | p = 1/2 | 2 |
| 142 | Theorem | [An anchor with a seed whose class has two parts](142-anchor-seed-two-parts.md) | p = 1/2 | 2 |
| 143 | Theorem | [Frame 215 with a complete point and a thin anchor that has one absent arrow to frame 215](143-thin-anchor-on-frame-215.md) | p = 1/2 | 2 |
| 144 | Theorem | [Merged leaves that send arrows to a paid cluster](144-merged-leaves-as-pins.md) | p = 1/2 | 2 |
| 145 | Theorem | [A mutual pair, a node and two leaves, at the margin of the criterion](145-mutual-pair-two-leaves-tie.md) | p = 1/2 | 2 |
| 146 | Theorem | [Theorem 71 with a cluster that neither the seed nor the anchor reaches](146-cut-off-cluster-missed-by-the-anchor.md) | p = 1/2 | 2 |
| 147 | Theorem | [Theorem 73 with a cluster that the seed does not reach](147-cut-off-cluster-reached-by-the-anchor.md) | p = 1/2 | 2 |
| 148 | Theorem | [A seed, the points that miss its class, and a source cut off from them: absent](148-seed-chain-with-cut-off-source.md) | p = 1/2 | 2 |
| 149 | Theorem | [A seed, its class, three points that miss the class, and a source](149-seed-chain-with-source.md) | p = 1/2 | 2 |
| 150 | Theorem | [An anchor of three points inside the class of a seed](150-anchor-set-in-the-class-of-a-seed.md) | p = 1/2 | 2 |
| 151 | Theorem | [A seed and a point with no arrows between them, and a cluster that both miss, is absent](151-mutually-missed-anchor-and-seed-absent.md) | p = 1/2 | 2 |
| 152 | Lemma | [Coinciding forbidden arrows for a seed with two reached parts and two leaves](152-coinciding-arrows-two-parts-two-leaves.md) | not about p | 2 |
| 153 | Theorem | [A seed without a loop whose class has two parts that everybody reaches, each with a leaf (class 16121311)](153-seed-with-two-reached-parts-and-leaves.md) | p = 1/2 | 2 |
| 154 | Lemma | [A forced subset of a given region, with its whole leaf](154-subset-of-a-region-with-a-leaf.md) | p = 1/2 | 2 |
| 155 | Theorem | [Frame 40699 with a leaf below its last cluster (class 20904703) is present](155-frame-40699-with-a-leaf.md) | p = 1/2 | 2 |
| 156 | Lemma | [Coinciding forbidden arrows of a seed, its class and the region of the class](156-coinciding-arrows-seed-class-region.md) | not about p | 2 |
| 157 | Lemma | [Completions of a core by a subset of its region](157-completions-inside-a-region.md) | p = 1/2 | 2 |
| 158 | Theorem | [A seed, its class, and a common leaf of the class and of a reached set (class 16121695)](158-seed-class-shared-leaf.md) | p = 1/2 | 2 |
| 159 | Theorem | [The six frames of Corollary 94: the upper limit is at most 0.0899](159-upper-limit-below-one.md) | p = 1/2 | 2 |
| 160 | Corollary | [The six frames of Corollary 94: the upper limit is at least 0.0825 (superseded as a result by Theorem 161)](160-upper-limit-lower-bound.md) | p = 1/2 | 2 |
| 161 | Theorem | [The six frames of Corollary 94: the number of partitions is asymptotically Poisson, and the upper limit is 1 − e^{−λ*} = 0.0860](161-poisson-limit.md) | p = 1/2 | 2 |
| 162 | Lemma | [No set of points is missed by many more points than expected](162-sizes-of-missed-sets.md) | every p | 1 |
| 163 | Lemma | [Adding complete points when the central cluster is cut out by an anchor](163-complete-points-beside-an-anchor.md) | every p | 1 |
| 164 | Lemma | [The join lemma gives partitions with small clusters](164-join-with-small-clusters.md) | as Lemma 100 (the frames: p = 1/2) | 1 |
| 165 | Corollary | [The presence theorems from 100 on, with further complete points](165-presence-theorems-with-complete-points.md) | p = 1/2 | 1 |
| 166 | Corollary | [The oscillating frames of Theorem 147 and of Corollary 94, with further complete points](166-oscillating-frames-with-complete-points.md) | p = 1/2 | 1 |

### Seven-point frames ([classification.md](../classification.md), [seven-point-classes.tsv](../seven-point-classes.tsv))

*Statements 178 to 180, 184 to 187, 190 to 192. Presence theorems for seven-point classes: two-leaf chains, determined schemes, out-forests with hosts, joins.*

| No. | Kind | Statement | Range of $p$ | AI checks |
|---|---|---|---|---|
| 178 | Theorem | [Two leaves, one of them hosted, are present (seven-point classes 33817100283 and 38621150199)](178-two-leaves-with-a-hosted-leaf.md) | p = 1/2 | 1 |
| 179 | Theorem | [The two-leaf chain with a host for its middle point is present (seven-point class 33817100271)](179-chain-with-a-hosted-middle-point.md) | p = 1/2 | 1 |
| 180 | Lemma | [Coinciding absent arrows for the chain with a hosted middle point](180-coinciding-arrows-hosted-middle.md) | not about p | 1 |
| 184 | Theorem | [Plain determined schemes (a general presence criterion)](184-plain-determined-schemes.md) | p = 1/2 | 1 |
| 185 | Theorem | [Determined schemes with leaf groups](185-determined-schemes-with-leaf-groups.md) | p = 1/2 | 1 |
| 186 | Theorem | [Determined schemes with one chosen cluster](186-determined-schemes-with-one-choice.md) | p = 1/2 | 1 |
| 187 | Theorem | [A tiny hosted point in a determined scheme](187-tiny-hosted-points.md) | p = 1/2 | 1 |
| 190 | Theorem | [Out-forests with hosts, with or without an anchor](190-out-forests-with-hosts.md) | every p | 1 |
| 191 | Theorem | [Determined schemes whose root is a mutual pair](191-determined-schemes-with-a-pair-root.md) | p = 1/2 | 1 |
| 192 | Proposition | [Joins of frames with determined schemes and of out-forests](192-joins-of-schemes-and-out-forests.md) | (a), (c) p = 1/2; (b) every p | 1 |

### Patterns among the axioms ([axiom-patterns.md](../axiom-patterns.md))

*Statements 99 to 102, 167 to 170, 202. Sinks, joins and components of the absent graph; images as quotients by congruences; minimal absent frames of every size.*

| No. | Kind | Statement | Range of $p$ | AI checks |
|---|---|---|---|---|
| 99 | Theorem | [Frames without a sink are absent](099-frames-without-a-sink.md) | every p | 2 |
| 100 | Lemma | [Joins of present frames](100-join-lemma.md) | every p | 2 |
| 101 | Lemma and Theorem | [Three joins are present](101-three-joins-present.md) | every p; p < 1 - 1/e; p = 1/2 | 2 |
| 102 | Theorem | [The initial components of the absent graph](102-initial-components.md) | every p | 2 |
| 167 | Proposition | [Images are quotients by congruences](167-congruences-and-images.md) | every p | 1 |
| 168 | Theorem | [A minimal absent frame of every size: all arrows but a cycle](168-cycle-of-absent-arrows.md) | every p | 2 |
| 169 | Proposition | [An absent frame whose proper quotients are all anchor frames is minimal](169-axioms-with-anchor-quotients.md) | every p | 1 |
| 170 | Proposition | [Minimality relative to a set of absence theorems](170-minimality-relative-to-theorems.md) | not about p | 1 |
| 202 | Proposition | [Attaching a sink that sees only itself makes every frame but the complete ones absent](202-a-sink-that-sees-only-itself.md) | every p; a missing loop p = 1/2 | 1 |

### Counting and constructing axiom frames ([axiom-patterns.md](../axiom-patterns.md), section 6)

*Statements 172, 174 to 177, 181 to 183, 188 to 189, 193 to 201. How many minimal absent frames there are with $k$ non-central points, simple frames, one-point extensions, and the share of the axiom frames.*

| No. | Kind | Statement | Range of $p$ | AI checks |
|---|---|---|---|---|
| 172 | Theorem | [Almost no frame is an axiom frame](172-almost-no-frame-is-an-axiom-frame.md) | every p | 1 |
| 174 | Theorem | [All arrows but a cycle, with any loops removed: exponentially many axiom frames](174-cycle-frames-with-loops-removed.md) | every p | 1 |
| 175 | Theorem | [One-point extensions, and $2^{k^2/2-O(k\log k)}$ axiom classes](175-one-point-extensions.md) | every p | 1 |
| 176 | Theorem | [An axiom frame whose images with a lone central point are complete has an axiom one-point extension](176-extensions-of-axiom-frames.md) | every p | 1 |
| 177 | Proposition | [Frame 29951 has no one-point extension that is an axiom frame](177-frame-29951-has-no-axiom-extension.md) | p = 1/2 | 1 |
| 181 | Theorem | [A small simple frame and a random block that it does not see; $2^{k^2-O(k\log k)}$ axiom classes](181-a-gadget-and-a-random-block.md) | every p | 1 |
| 182 | Theorem | [Every frame is an induced subframe of a simple frame, of every size from $k+O(\log k)$ on](182-every-frame-inside-a-simple-frame.md) | every p | 1 |
| 183 | Proposition | [The three frames without an axiom one-point extension have simple two-point extensions](183-two-point-extensions-of-the-exceptions.md) | every p (counts: p = 1/2) | 1 |
| 188 | Proposition | [Twins need logarithmically many extra points](188-twins-need-logarithmically-many-points.md) | not about p | 1 |
| 189 | Theorem | [A gadget of $2\log_2k+33$ points suffices, one of fewer than about $\log_2k$ does not; $2^{k^2-3k\log_2k-O(k)}$ axiom classes](189-gadget-of-two-log-k-points.md) | every p | 1 |
| 193 | Theorem | [A gadget of $\log_2k+14$ points, in the frames whose random points see four gadget points; $2^{k^2-2k\log_2k-O(k)}$ axiom classes](193-gadget-of-log-k-points.md) | every p | 1 |
| 194 | Theorem | [Special points that miss a cell; $\log_2N_k=k^2-k\log_2k-O(k\log\log k)$](194-special-points-that-miss-a-cell.md) | every p | 1 |
| 195 | Theorem | [Two layers of special points; $\log_2N_k=k^2-k\log_2k-O(k)$, and the share of the axiom frames is at least $2^{-8k}$](195-two-layers-of-special-points.md) | every p | 1 |
| 196 | Theorem | [The share of the axiom frames is at most $\exp(-k^{1-\delta})$, for every $\delta>0$](196-the-share-of-axiom-frames-is-nearly-exponentially-small.md) | every p | 1 |
| 197 | Theorem | [One more arrow in a simple frame; $2^{k^2-O(k)}$ axiom frames that are not simple](197-axiom-frames-that-are-not-simple.md) | every p | 1 |
| 198 | Proposition | [At most $2^{k^2-1.415k+O(\log k)}$ simple frames; the congruences of a simple frame with one more arrow](198-an-upper-bound-for-the-simple-frames.md) | every p | 1 |
| 199 | Theorem | [The share of the simple frames is $3^{-k}$ up to $2^{o(k)}$; the share of the axiom frames is at least $3^{-k-o(k)}$](199-the-share-of-the-simple-frames.md) | every p | 1 |
| 200 | Theorem | [At least $2^{k^2-(\log_23+1)k-o(k)}$ axiom frames that are not simple](200-more-axiom-frames-that-are-not-simple.md) | every p | 1 |
| 201 | Lemma | [An explicit bound for near-kernels; Theorems 199 and 200 hold for $k\ge2^{38}$](201-an-explicit-bound-for-near-kernels.md) | every p | 1 |

### The logic ([logic.md](../logic.md))

*Statements 95 to 98, 171, 173, 203 to 205, 216, 218, 225, 237. The finite frames of $ML^{as}$, the several almost sure logics, non-finite axiomatisability, the position of $ML^{as}$ between the conjectured axiomatisation $L$ and the logic $\Lambda$ of its finite frames, the refutation of Conjecture 4.5, and the reduction of the finite frame property to types.*

| No. | Kind | Statement | Range of $p$ | AI checks |
|---|---|---|---|---|
| 95 | Proposition | [The finite frames of the almost sure logic](095-finite-frames-of-mlas.md) | every p | 1 |
| 96 | Proposition | [There is more than one almost sure logic](096-almost-sure-logics-along-sizes.md) | every p; p = 1/2 | 1 |
| 97 | Corollary | [The axiomatisation by absent frames is not finite](097-not-finitely-axiomatisable.md) | every p | 1 |
| 98 | Proposition | [Absence, axiomatisability and the arithmetical hierarchy](098-complexity.md) | every computable p | 1 |
| 171 | Theorem | [$ML^{as}$ is not finitely axiomatisable (Goranko's Conjecture 4.8)](171-not-finitely-axiomatisable-unconditionally.md) | every p | 3 |
| 173 | Theorem | [The frames $Z_k$ are absent, by a direct first moment](173-zk-absent-direct.md) | every p | 1 |
| 203 | Proposition | [$ML^{as}$ lies between the conjectured axiomatisation and the logic of its finite frames; what Conjecture 4.5 says](203-between-two-logics.md) | every p | 2 |
| 204 | Proposition | [On formulae with a first-order frame condition, $ML^{as}$ and $ML^{r}$ agree (Goranko 2020), for every $p$; three tests for not being first-order](204-elementary-formulae.md) | every p | 1 |
| 205 | Proposition | [At modal depth 2 the almost sure logic adds nothing to $ML^{r}$; at depth 3 it does](205-depth-two.md) | every p | 1 |
| 216 | Theorem | [The formula "not $\tau^*$" is not derivable from the $\chi_{\mathcal F}$; Conjecture 4.5 fails at $p=\frac12$](216-conjecture-4-5-fails.md) | (a)–(c) every p; (d) p = 1/2 | 2 |
| 218 | Proposition | [The finite frame property, type by type](218-the-finite-frame-property-type-by-type.md) | every p | 2 |
| 225 | Theorem | [At depth 3 with one variable the logic $L$ of Conjecture 4.5 is $ML^r\oplus\kappa$; every other axiom of $ML^{as}$ there lies outside $L$](225-l-at-depth-three-with-one-variable.md) | (a)–(d) every p; (e) p = 1/2 | 2 |
| 237 | Theorem | [Three large blocks for every $p$; the analogue of Conjecture 4.5 fails for every $p\in(0,1)$, with the witness $(1,\{A^e\})$ refuted on a simple frame with seven points](237-conjecture-4-5-fails-for-every-p.md) | every p | 1 |

### Types of depth 3 with one variable ([depth-three-types.md](../depth-three-types.md))

*Statements 206 to 215, 217, 219 to 224, 226 to 236, 238. The 3-types of the frame $K_5$ and others: which random frames realise, which finite frames realise them, the types that give axioms of $ML^{as}$; then the type-by-type programme: the first-moment criteria (220, 221, 236; for every $p$, Theorem 237 in the logic section), the realisation criteria with their frames (222 to 224, 226, 227), and the types with a bounded or critical first moment with their oscillating frames (228 to 235, 238), after which every type without $g_1$ is classified. The current table is in [logic.md](../logic.md), section 7.*

| No. | Kind | Statement | Range of $p$ | AI checks |
|---|---|---|---|---|
| 206 | Proposition | [One variable at depth 3: on the global formulae the kernel formula is the only new axiom; a test case for the rest](206-one-variable-depth-three.md) | every p; the test case p = 1/2 | 1 |
| 207 | Theorem | [Random frames almost surely realise the type $t$; a formula of depth 3 with one variable that is valid on every known finite frame of $ML^{as}$ and not in $ML^{as}$](207-the-type-t-in-random-frames.md) | p = 1/2 | 1 |
| 208 | Theorem | [A frame with ten non-central points that is present by an independent set with a distinguished point; five seven-point classes; the type $t$ on a present frame](208-a-frame-that-realises-t.md) | p = 1/2 | 1 |
| 209 | Theorem | [A type of depth 3 with one variable that random frames do not realise at almost all sizes; the density logic has a new axiom there](209-a-critical-type.md) | p = 1/2 | 1 |
| 210 | Theorem | [Sixteen frames with ten non-central points that are present by a set with a distinguished point; 75 more seven-point classes](210-sixteen-frames-by-an-independent-set.md) | p = 1/2 | 1 |
| 211 | Theorem | [Random frames almost surely realise the two 3-types of the central point of $K_5$](211-the-types-of-the-central-point.md) | p = 1/2 | 1 |
| 212 | Theorem | [A frame with 56 points that is not absent and realises the types $T_3$ and $T_4$](212-a-frame-for-the-types-of-the-central-point.md) | p = 1/2 | 1 |
| 213 | Theorem | [At the critical sizes random frames almost surely realise $T_2$; a formula of depth 3 with one variable without a limiting probability](213-the-critical-type-at-the-critical-sizes.md) | p = 1/2 | 1 |
| 214 | Theorem | [A frame with 16 points that realises $T_2$ and oscillates between probability 0 and 1](214-an-oscillating-frame-for-the-critical-type.md) | p = 1/2 | 1 |
| 215 | Theorem | [A 3-type with one variable that is consistent with $ML^r\oplus\kappa$ and that random frames almost surely do not realise; a second axiom of $ML^{as}$ at depth 3](215-a-type-that-random-frames-do-not-realise.md) | p = 1/2 | 2 |
| 217 | Theorem | [A second type that random frames do not realise, with a short proof; Conjecture 4.5 fails by a wider margin](217-a-robust-witness.md) | (a), (c), (d) every p; (b), (e) p = 1/2 (the type is never realised for every p: Theorem 237) | 2 |
| 219 | Proposition | [The 3-types with one variable that frames with a central point realise](219-the-three-types-with-one-variable.md) | every p; (d) p = 1/2 | 1 |
| 220 | Theorem | [A general first-moment criterion for 3-types with one variable; 3,840 types that random frames do not realise](220-a-general-first-moment-criterion.md) | p = 1/2 | 1 |
| 221 | Theorem | [Three blocks that must each be large; 1,984 more 3-types that random frames do not realise (subsumed by Theorem 236)](221-three-large-blocks.md) | p = 1/2 (every p: Theorem 237) | 2 |
| 222 | Theorem | [The smallest open 3-type is realised, by random frames and by a frame with 16 non-central points that is not absent](222-the-smallest-open-type-is-realised.md) | p = 1/2 | 1 |
| 223 | Theorem | [A realisation criterion for 3-types: an independent set, a few points of colour 1, and witnesses; 12,227 normal forms that random frames realise](223-a-realisation-criterion.md) | p = 1/2 | 1 |
| 224 | Theorem | [The types of Theorem 223 are realised by frames that are not absent: the bulk sorted by the small classes it misses](224-frames-for-the-realisation-criterion.md) | p = 1/2 | 1 |
| 226 | Theorem | [A realisation criterion with a near-dominating set: 32,816 types realised by random frames at all sizes and by frames that are not absent](226-a-realisation-criterion-with-a-near-dominating-set.md) | p = 1/2 | 1 |
| 227 | Theorem | [Colouring the points that the independent set does not hit: 12,849 types realised, among them the smallest type then open](227-colouring-the-points-that-the-independent-set-misses.md) | p = 1/2 | 2 |
| 228 | Theorem | [Three 3-types whose first moment stays bounded: not realised outside a set of sizes of density 0, so their formulae are in $ML^d$](228-three-types-with-a-bounded-first-moment.md) | p = 1/2 | 1 |
| 229 | Theorem | [Inside the window the type $\tau_2$ of Theorem 228 is realised with probability at least $0.0725$: $\neg\hat\tau_2\in ML^d\setminus ML^{as}$, and its probability of validity stays below $0.93$ along a sequence of sizes](229-the-bounded-type-is-realised-with-positive-probability.md) | p = 1/2 | 1 |
| 230 | Theorem | [Frames that realise $\tau_2$ and are not absent: 1,026 points, the bulk sorted by the classes it misses; $\tau_2$ is not a counterexample to the finite frame property](230-frames-that-realise-the-bounded-type.md) | p = 1/2 | 1 |
| 231 | Theorem | [The two siblings of $\tau_2$: realised with probability at least $0.0725$ inside the window, and by frames that are not absent (a second level of sorting)](231-the-siblings-of-the-bounded-type.md) | p = 1/2 | 1 |
| 232 | Theorem | [Three more types without $g_1$: $\upsilon_1$ is never realised (a new axiom of $ML^{as}$ outside $L$), $\upsilon_2,\upsilon_3$ are not realised at almost all sizes](232-three-more-types-without-g1.md) | p = 1/2 | 1 |
| 233 | Theorem | [Two more types without $g_1$, $\psi_1$ and $\psi_2$, are realised by random frames with probability tending to 1 at all sizes (a second moment with an exponentially large first moment); frames: Theorem 234](233-two-types-without-g1-realised-at-all-sizes.md) | p = 1/2 | 1 |
| 234 | Theorem | [Frames that realise $\psi_1$ and $\psi_2$ and are not absent (13,814 and 372 points; $|E|$ near $\frac98k$, so no union of classes has about $\log n$ points and no sign patterns are needed)](234-frames-for-the-two-types-realised-at-all-sizes.md) | p = 1/2 | 1 |
| 235 | Theorem | [The last three types without $g_1$, $\upsilon_2,\upsilon_3,\psi_3$, are realised along $\lceil2k2^k\rceil$ (with probability tending to 1, at least $0.0143$, tending to 1), and $\psi_3$ is not realised outside a set of sizes of density 0; their formulae are in $ML^d\setminus ML^{as}$; frames for them in Theorem 238](235-the-last-three-types-without-g1-are-realised.md) | p = 1/2 | 1 |
| 236 | Theorem | [Three large blocks with the exclusions for colour 0 only: Theorem 221's lemma with one more point of type $d_1$; 8,192 normal forms never realised, 5,248 new (pattern (C) of the scoping of the types with $g_1$); new axioms of $ML^{as}$ outside $L$](236-three-large-blocks-for-colour-0.md) | p = 1/2 (every p: Theorem 237) | 1 |
| 238 | Theorem | [Frames for $\upsilon_2,\upsilon_3,\psi_3$ that are not absent (1,047 to 2,535 points; partitions with probability at least $0.0213$, $0.00060$ along $\lceil2k2^k\rceil$); every type without $g_1$ is classified](238-frames-for-the-last-three-types-without-g1.md) | p = 1/2 | 1 |
