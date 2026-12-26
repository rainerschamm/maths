# Theorem 110: Pinned leaves and free partners

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p, with a hypothesis that depends on $p$ as in Theorem 90; the classifier uses $p=\tfrac12$. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Two more roles for the criterion of Theorems [88](088-first-moment-criterion.md), [90](090-criterion-with-leaves.md), [108](108-jointly-forced-clusters.md) and [109](109-joint-pairs.md); the definitions and the notation of those theorems are used.

A *pinned leaf* is a leaf $\ell$ of a core point $t$ that has an arrow to a paid point $u$. Theorem 90 uses such an arrow only when $\ell$ is forced, and only for $K_1$ of its points (a *pin*). But every point of $P_\ell$ must send an arrow into $P_u$; for a leaf that means that only the fraction $1-q^{|P_u|}$ of the points that miss $P_t$ can be in $P_\ell$, so the forcing of $P_t$ is cancelled only up to the weight $q^{|P_u|}$. The cost of $t$ is then at most $n^{|P_u|}$: one unit for each point of $P_u$, which $u$ pays by counting one absent arrow fewer.

A *free partner* is a point $u$ of a joint pair (Theorem 109) that has no role at all: it need not have absent arrows to forced points, but it has no arrows between it and its partner and none inside it. Its count is outweighed by those absent arrows alone, by more than any power of $n$. This role was described, and not used, in a remark of Theorem 109.

## Definitions

Let $S\subsetneq V$ be a set that is not excluded.

$S$ is *sharply bounded with pinned leaves* (for the given $p$) if the choices of Theorems 90, 108 and 109 (core, roles, given pairs, the changes of 108 and 109) can be made with these further changes:

1. **Pinned leaves.** Some core points $t$ may be *coupled*, each to one paid point $u(t)$, if: $t$ has no loop and exactly one leaf $\ell$, and $\ell\to u(t)$ is an arrow of $\mathcal F$. A coupled core point has cost $0$. A paid point $u$ to which $c_u$ core points are coupled is counted with $e_u-c_u$ in place of $e_u$, which must be at least $2$, and its pins are counted without the leaves of those core points. The core must have one decomposition into cycles of absent arrows in which every coupled core point (and every core point with the cost of change 1 of Theorem 109) is a cycle by itself.
2. **A free partner.** A small point $u$ outside the core may have no role (it is *free*) if it forms a joint pair with a point $t$ that is not free, and $t\not\to u$, $u\not\to t$, $u\not\to u$. The pairs $(t,u)$, $(u,t)$, $(u,u)$ are given to nobody and are not used for a gain of Theorem 109. If some point is free, condition (S) is replaced by the requirement that every core point with a leaf has a cost (or is coupled) and every paid point has $e_u\ge2$ (with change 1: $e_u-c_u\ge2$).

## Statement

**Theorem 110.** Let $0<p<1$ and let $\mathcal F$ be a frame with a central point. Suppose that every $S\subsetneq V$ is excluded, crudely bounded, or sharply bounded in the sense of Theorem 90, 108, 109 or this theorem, for this $p$. Then there are constants $\varepsilon>0$ and $C$, depending on $\mathcal F$ and $p$, with

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le n^{-\varepsilon}(\log n)^{C}
$$

for all large $n$. In particular $\mathcal F$ is absent for this $p$. The addendum of Theorem 109 (Theorems 91, 92 and 106 may use such sets for the sets other than their own) holds with these sets as well.

`CentralFrames.criterion(e, true)` checks the hypothesis for $p=\tfrac12$ (classifier status LEAVES; the switch `pinnedAllowed` turns both changes off).

## Proof

We use the thresholds of Theorem 109, the constant $J$ chosen as there (larger than the sum of the costs of every set that uses a gain without bound, now including change 2 here), and its thin configurations; for a free point $u$ with partner $t$, the pair $t,u$ is a joint pair and is subject to the thin conditions (a) and (c) of Theorem 109. So in a configuration that is good and not thin, (3) and (4) of Theorem 109 hold for it: $k_t+k_u>L-\log_{1/q}D$ and $\min(k_t,k_u)\ge m_0=3\log_{1/q}D+6J$.

**Change 1: a pinned leaf.** Let $t$ be coupled to $u$, with leaf $\ell$. One more necessary condition is used:

- (N4) for the arrow $\ell\to u$: every point of $P_\ell$ has an arrow into $P_u$. Probability $(1-x_u)^{k_\ell}$.

These arrows (from $P_\ell$ to $P_u$) are used by no other factor: the pins of $u$ are counted without $\ell$, so their arrows come from other clusters; (N1) concerns pairs that are not arrows of $\mathcal F$; (N2), (N3) and (N5) concern outside points.

Fix the sizes of all paid points. The factors that contain $k_\ell$ are now $\binom n{k_\ell}x_t^{k_\ell}(1-x_u)^{k_\ell}$ and at most $q^{d_\ell k_\ell}\le1$ (pairs given to $\ell$); its other uses (its own pendants, pairs given to paid points if $\ell$ is forced, pins of other paid points, pairs given to other leaves with other end $\ell$, a reserved gain of Theorem 109 if $\ell$ is in a joint pair, the sum over a free point whose partner is $\ell$) are bounded before this sum, uniformly in $k_\ell$ or without it, as in Theorems 90, 109 and change 2 below, and do not contain $k_\ell$ afterwards. So, with $y=nx_t$,

$$
\sum_{k_\ell\ge1}\binom n{k_\ell}\big(x_t(1-x_u)\big)^{k_\ell}\le e^{(1-x_u)y}.
$$

The cycle $\{t\}$ (it is a cycle by itself in the chosen decomposition) contributes, with the factor $e^{-y}$ of (3) of Theorem 88 and the pair $(t,t)$, and since $n^{k_t}q^{k_t^{2}}=y^{k_t}$,

$$
\sum_{k_t\ge K_1}\frac{y^{k_t}}{k_t!}\,e^{-y}e^{(1-x_u)y}=\sum_{k_t\ge K_1}e^{-x_uy}\frac{y^{k_t}}{k_t!},\qquad y=nq^{k_t}.
$$

For $\rho>0$ and $k\ge1$, $\max_{y>0}e^{-\rho y}y^{k}=(k/(e\rho))^{k}$ and $k!\ge(k/e)^{k}$, so $e^{-\rho y}y^{k}/k!\le\rho^{-k}$. If $y\ge1$ then $k_t\le L$, and the term is at most $x_u^{-L}=q^{-k_uL}=n^{k_u}$; there are at most $L$ such terms. If $y<1$ the term is at most $1/k_t!$, and these add up to at most $1$. So the cycle contributes at most $Ln^{k_u}+1\le2Ln^{k_u}$, uniformly in $k_u$; no lemma with a fixed weight is needed.

Now the sum over $k_u$. Its factors are those of Theorem 90, $\binom n{k_u}q^{e_uK_1k_u}(1-q^{k_u})^{i'_uK_1}$ with $i'_u$ the pins without the coupled leaves, times $(2Ln^{k_u})^{c_u}$ from the $c_u$ coupled core points. As $nq^{eK_1}\le\tau^{e}/n^{e-1}$ and $(1-q^{k})^{iK_1}\le\tau^{i\lambda_1}n^{-i\lambda_k}$ (Theorem 90),

$$
\sum_{k\ge1}\binom nkq^{e_uK_1k}(1-q^{k})^{i'_uK_1}(2Ln^{k})^{c_u}\le(2L)^{c_u}\tau^{C}\sum_{k\ge1}\tau^{e_uk}\,n^{-\left(k(e_u-c_u-1)+i'_u\lambda_k\right)}\le L^{C}n^{-\gamma'_u},
$$

where $\gamma'_u=\min_{k\ge1}\big(k(e_u-c_u-1)+i'_u\lambda_k\big)$ is the gain of Theorem 90 for $e_u-c_u$ arrows and $i'_u$ pins: the exponents are at least $k$ because $e_u-c_u\ge2$, so the later terms decrease geometrically, as in Theorem 90. (If $u$ is jointly forced in the sense of Theorem 108, the sum runs over $k\ge J+1$ and is at most $L^{C}n^{-(J+1)}$.)

**Change 2: a free partner.** Let $u$ be free with partner $t$. The factors that contain $k_u$ are $\binom n{k_u}$, the reserved pairs $q^{2k_tk_u+k_u^{2}}$, and pairs given to leaves with other end $u$, bounded using only $k_u\ge1$; $u$ is not forced, so it is no pin, no point $\alpha(w)$ and no other end of a pair given to a paid point. Fix $k_t$ (the sum over $k_u$ comes first). With (3) and (4) of Theorem 109,

$$
n^{k_u}q^{2k_tk_u+k_u^{2}}=q^{k_u(2k_t+k_u-L)},\qquad 2k_t+k_u-L=k_t+(k_t+k_u-L)>k_t-\log_{1/q}D\ge k_t/2,
$$

so the term is at most $q^{k_tk_u/2}/k_u!$, and $k_tk_u\ge m_0L/3$ as in (G1) of Theorem 109. So the sum over $k_u$ is at most $e\,n^{-m_0/6}\le e\,n^{-J-1}$ for large $n$ (as $m_0/6=J+\tfrac12\log_{1/q}D$), and $u$ disappears from the rest of the computation.

**Together.** If change 2 is used, the set contributes at most $L^{C}n^{\Delta_S-J-1}\le L^{C}n^{-1}$, where $\Delta_S$ is the sum of the costs (coupled core points cost $0$, and the coupled paid points gain at least $0$). If only change 1 is used, the exponent is $\sum\delta_t-\sum\gamma_u$ with $\gamma'_u$ for the paid points that carry couplings, negative by (S). The rest is as in Theorems 88, 90, 108 and 109. **Q.E.D.**

## Corollary

**Corollary.** The six-point class 7728631 is absent for $p=\tfrac12$.

*Proof.* `CentralFrames.criterion(e, true)` holds for it and fails with the switch `pinnedAllowed` off (the classifier test `pinnedLeafAndFreePartner`). Two of its sets need this theorem:

- $S=\{y_2,y_3,y_4,y_5\}$ (absent arrows 14 25 33 43 45 54 55; large points: the central point and $y_1$, both in $G^{*}$, patterns $\{y_2,y_3,y_4,y_5\}$ and $\{y_2,y_3,y_5\}$). The forced points are $y_2,y_3,y_5$. The core is $\{y_3\}\cup\{y_5\}$ (no loops). $y_2$ is a leaf of $y_5$ (absent arrow 25) and nothing else, so in Theorem 90 it would cancel the forcing of $y_5$ completely. $y_4$ is paid with the pairs 43, 45, 54 ($e=3$) and has the pins $y_2,y_3$. Change 1: $y_2\to y_4$ is an arrow, so $y_5$ is coupled to $y_4$; it costs $0$, and $y_4$ counts with $e=2$ and the pin $y_3$ only: $\gamma'=\min_k(k+\log_2\frac1{1-2^{-k}})=2$. So the bound is $n^{-2}$ up to powers of $\log n$.
- $S=\{y_3,y_4,y_5\}$ (large points: the central point, $y_1$, $y_2$, with patterns $\{y_3,y_4,y_5\}$, $\{y_3,y_5\}$, $\{y_3,y_4\}$). Only $y_3$ is forced; it is the core. $y_4$ is a leaf of $y_3$ (43), capped by the large point $y_1$ ($y_1\not\to y_4$): cost $2$ (Theorem 108). $y_4$ and $y_5$ form a joint pair (capped by $y_1$ and $y_2$; no pattern misses both). $y_5$ has no absent arrow to or from $y_3$, so it cannot be paid, a leaf or a pendant; but $y_4\not\to y_5$, $y_5\not\to y_4$ and $y_5\not\to y_5$, so it is a free partner (change 2). **Q.E.D.**

## Remarks

- **Other classes.** Over all six-point classes the changes bring 16 classes into the criterion: 7728631, and 15 classes that are absent anyway (11 with a kernel, 4 by a map onto a smaller absent frame). Class 3600239, the example of a capped leaf in Theorem 90, gets a second proof by change 1: its leaf $y_2$ has an arrow to the paid point $y_5$.
- **Why the cost is exactly one unit per point of $P_u$.** Without the arrow $\ell\to u$, a leaf with no further absent arrows absorbs all points that miss $P_t$, and $P_t$ can be small ($y=nq^{|P_t|}$ large) at no cost; that is why Theorem 90 needs a cap or a tie. With the arrow, a point that misses $P_t$ and misses $P_u$ (probability $q^{|P_u|}$) has nowhere to go, so $e^{-q^{|P_u|}y}$ remains, and a cluster with forcing weight $\rho$ costs $\rho^{-L}$.
- **The 23 classes with a falling first-moment value.** With this theorem 19 of them are proved absent (Theorems 108, 109, 110, and Theorem 91 with the addendum of 109). The other four are the ties of group D (8189935, 8255215, 8257011, 8371927).
- **New axiom.** 7728631 has no kernel and no smaller absent p-morphic image, so it is an irredundant axiom ([axioms.md](../axioms.md)).
- **Consistency.** The criterion with these changes holds for no frame with at most six points that another theorem shows to be present or oscillating (the test in `CentralFramesTest`), nor, in the checking session's sample, for any of the 406 seven-point frames (among 2,000,000 random ones with 4 to 15 absent arrows) and 55 eight-point frames (among 300,000) that this theorem newly brings into the criterion.
- *Checked by a second AI session, not reviewed by a person.* The check recomputed both changes (the disjointness of the new (N4) factor from all others, the order of summation, the bound $e^{-\rho y}y^{k}/k!\le\rho^{-k}$ and its uniformity in $|P_u|$, the need for $e_u-c_u\ge2$, the free bound with (3) and (4) of Theorem 109), compared them with the classifier, verified the corollary by hand for both sets and by program for all 63, confirmed the 16 classes newly in the criterion, and ran its own random sample of seven- and eight-point frames. No mathematical error was found. Fixed after the check: an inequality in the conclusion that needed $J\ge\Delta_S+1$ (now the free gain $n^{-J-1}$ is used); the list of the other uses of a pinned leaf; that reserved pairs of a free point are not used for a gain of Theorem 109; the wording of the introduction; and the consistency sample (an earlier figure counted a run that did not switch this theorem off).

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the bound $e^{-\rho y}y^k/k!\le\rho^{-k}$, uniform in $k_u$, and the reserved pairs of the free partner; both sets of 7728631 were recomputed.
- *Lean: verified, with a rate n^{-ε} (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S108`, `S108_absent`, `S108_chi` (`Maths/Statements/S108.lean`, `Maths/Random/S108*.lean`): the refined criterion (Theorems 88, 90, 108–110, 144 together, `s108Criterion`) implies absence for every 0 < p < 1; it matches `criterion(e, true)` with ties off (by reading). Like the classifier, merged leaves are not combined with 108–110. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claims of the corollaries, minimality half only (26 December 2026)* (`Maths/Statements/S108AxData.lean`, `S108Ax.lean`; theorems `S108Ax_minimal`, `S108Ax_axiom_of_absent`): for the 19 classes of the corollaries of Theorems 108, 109, 110 and 144, no proper image is absent at p = 1/2, so each is an axiom frame once absent. Not verified: their absence (the criterion of the theorem has not been checked in Lean for these classes). By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the corollary verified (26 December 2026)* (`Maths/Statements/S108Cls*.lean`; theorems `S108Cls_absent`, `S108Cls_axiom` and `S108Cls_jointly_forced`, `S108Cls_joint_pairs`, `S108Cls_pinned_leaves`, `S108Cls_pinning_families`): its classes satisfy the criterion and are absent at p = 1/2, are axiom frames, and have independent χ. Not verified: absence for other p. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
