# Theorem 109: The criterion with joint pairs

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p, with a hypothesis that depends on $p$ as in Theorem 90; the classifier uses $p=\tfrac12$. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

[Theorem 108](108-jointly-forced-clusters.md) used a large cluster that sends no arrow into a small cluster $P_\ell$ in two ways: $P_\ell$ has fewer than $L-\log_{1/q}B'$ points, and a paid cluster that no large cluster can miss together with $P_\ell$ cannot stay bounded. Here both clusters of such a pair are capped in this way. Their sizes then add up to nearly $L$, each is below $L$, and so each is at least a large multiple of $\log\log n$; an absent arrow between them, or absent loops at both, costs more than any fixed power of $n$. On the side of the costs, a core point with several leaves that are all capped is bounded by a multinomial count. The definitions and the notation of Theorems [88](088-first-moment-criterion.md), [90](090-criterion-with-leaves.md) and 108 are used.

## Definitions

Let $S\subsetneq V$ be a set that is not excluded.

- Two small points $t\ne u$ form a *joint pair* if both are capped by a large point (Theorem 108: some $a\in G$ has $a\not\to t$, some $a'\in G$ has $a'\not\to u$) and every pattern in $\Pi^{*}_S$ contains $t$ or $u$. (Neither point is forced, by (E3).)

$S$ is *sharply bounded with joint pairs* (for the given $p$) if the choices of Theorem 90 (core, roles, given pairs), with the changes of Theorem 108, can be made with these further changes:

1. **Several capped leaves.** If a core point $t$ has no loop and $m\ge2$ leaves, all capped by large points, then $\delta_t=(m+1)\log_{1/q}(m+1)$ is one more line of the definition of the cost, provided that the core has one decomposition into cycles of absent arrows in which every core point that takes its cost from this line is a cycle by itself.
2. **A joint pair gains.** If there is a joint pair $t,u$ such that (G1) $t\not\to u$ or $u\not\to t$, and this ordered pair is given to nobody (it is never an own pair: $t$ and $u$ are not forced and not in the core, so neither is $\alpha$ of the other); or (G2) neither $t$ nor $u$ has a loop, and the pairs $(t,t)$, $(u,u)$ are given to nobody: then condition (S) is replaced by the requirement that every core point with a leaf has a cost (one of the lines applies) and every paid point has $e_u\ge2$.

## Statement

**Theorem 109.** Let $0<p<1$ and let $\mathcal F$ be a frame with a central point. Suppose that every $S\subsetneq V$ is excluded, crudely bounded, sharply bounded with leaves for this $p$, sharply bounded with joint forcing for this $p$ (Theorem 108), or sharply bounded with joint pairs for this $p$. Then there are constants $\varepsilon>0$ and $C$, depending on $\mathcal F$ and $p$, with

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le n^{-\varepsilon}(\log n)^{C}
$$

for all large $n$. In particular $\mathcal F$ is absent for this $p$.

**Addendum.** In hypothesis 4 of [Theorem 91](091-chain-with-hosted-point.md), in the corresponding hypothesis of [Theorem 106](106-two-leaves-tie.md) ("every other set $S$ is excluded, crudely bounded, or sharply bounded with leaves"), and for the sets other than those with equality in [Theorem 92](092-ties-almost-absent.md), the sets may also be sharply bounded with joint forcing or with joint pairs; the conclusions stay the same.

`CentralFrames.criterion(e, true)` checks the hypothesis for $p=\tfrac12$ (classifier status LEAVES; the switch `jointAllowed` turns off Theorems 108 and 109 together).

## Proof

**The constant $J$ and the gap.** For each set $S$ that uses change 2 of Theorem 108 or change 2 here, fix the choices and let $\Delta_S=\sum_{t\in R_0}\delta_t$, a finite number. Let $J\ge1$ be an integer larger than every $\Delta_S$. Put

$$
D=4Mb\,\omega L\,p^{-M}\qquad(\text{it depends on }j\text{ through }b=B_j),
$$

and define the thresholds of Theorem 88 by $B_0=\lceil3L\rceil$ and

$$
B_{j+1}=\Big\lceil c_3L^{4}B_j^{4}\Big\rceil,\qquad c_3=\max\big(c_1q^{-J},\ e^{2}(4M\omega p^{-M})^{4}q^{-6J-1}\big).
$$

All $B_j$ ($j\le M+1$) are still at most a fixed power of $L$, and $B'=B_{j+1}\ge c_1q^{-J}Lb$, so the proofs of Theorems 88, 90 and 108 hold unchanged (they use the thresholds only through $B'\ge c_1Lb$, inequality (1') of Theorem 108, and the polylogarithmic size; this was checked for Theorem 108). In addition

$$
B'\ \ge\ e^{2}D^{4}q^{-6J-1}. \tag{2}
$$

**Thin configurations.** Fix $j$ and a set $S$ with its choices. Besides the thin configurations of Theorem 108, call a configuration thin if

- (a) $nx_\ell<B'/e^{2}$ for a point $\ell$ of a joint pair used in change 2, or for a leaf of a core point that takes its cost from change 1, or
- (c) (a) fails and $nx_tx_u\ge D$ for a joint pair $t,u$ used in change 2.

Case (a) is bounded by (N3) exactly as case (a) of Theorem 108, by $n^{-2Mb}$. In case (c), (N5) of Theorem 108 (with this pair: no pattern of $\Pi^{*}_S$ omits both) gives

$$
P(\mathcal E)\le\exp(-p^{M}Nx_tx_u)\le\exp\!\big(-\tfrac12p^{M}D\big)=\exp(-2Mb\,\omega L)=n^{-2Mb}.
$$

The thin configurations together contribute at most $n^{-Mb}$.

**Sizes of a joint pair.** In a configuration that is not thin, $q^{k_t+k_u}=x_tx_u<D/n$, so

$$
k_t+k_u>L-\log_{1/q}D, \tag{3}
$$

and $nq^{k_t}\ge B'/e^{2}$, so $k_t\le L-\log_{1/q}(B'/e^{2})$, and the same for $u$. With (3) and (2),

$$
\min(k_t,k_u)\ >\ \log_{1/q}\frac{B'}{e^{2}D}\ \ge\ 3\log_{1/q}D+6J=:m_0 . \tag{4}
$$

**The gains.** Take a configuration that is good and not thin.

- (G1) Say $t\not\to u$. The pair $(t,u)$ is not used otherwise, so (N1) gives the factor $q^{k_tk_u}$, independent of the other factors used. With $s=k_t+k_u$ and both sizes at least $m_0$, $k_tk_u\ge m_0(s-m_0)$; as $s-m_0\ge s/2\ge(L-\log_{1/q}D)/2\ge L/3$ for large $n$, $k_tk_u\ge m_0L/3$ and $q^{k_tk_u}\le n^{-m_0/3}\le n^{-2J}$.
- (G2) The pairs $(t,t)$ and $(u,u)$ give $q^{k_t^{2}+k_u^{2}}\le q^{s^{2}/2}\le q^{L^{2}/3}=n^{-L/3}$ for large $n$.

In both cases we bound this factor by $n^{-2J}$ in every term and leave it out of the rest of the computation. The rest is the computation of Theorem 90 with the changes of Theorem 108, in which the paid points have $e_u\ge2$ and so gain at least $0$ (their sums are at most $L^{C}$), and the core points have the costs $\delta_t$, with change 1 bounded below. So the good configurations that are not thin contribute at most $L^{C}n^{\Delta_S-2J}\le L^{C}n^{-J}$.

**Change 1: several capped leaves.** Let $t$ be a core point without a loop that forms a cycle by itself, with leaves $\ell_1,\dots,\ell_m$, all capped by large points. In a configuration that is not thin, $k_{\ell_i}\le k_c<L$ (Theorem 108). The leaves are not forced, so (as in Theorem 108) the only factors that contain $k_{\ell_i}$ are $\binom n{k_{\ell_i}}x_t^{k_{\ell_i}}$ and pairs given to $\ell_i$, at most $1$. The cycle $\{t\}$ contributes, with $u=nx_t=nq^{k_t}$ and the factor $e^{-u}$ of (3) of Theorem 88 and the pair $(t,t)$,

$$
\sum_{k_t\ge K_1}\frac{n^{k_t}}{k_t!}q^{k_t^{2}}e^{-u}\prod_{i=1}^{m}\ \sum_{1\le a_i\le k_c}\frac{u^{a_i}}{a_i!}.
$$

Here $n^{k_t}q^{k_t^{2}}=u^{k_t}$, so a term with sizes $k_t,a_1,\dots,a_m$ is $e^{-u}u^{N}/(k_t!\,a_1!\cdots a_m!)$ with $N=k_t+\sum a_i$. The multinomial coefficient $N!/(k_t!\prod a_i!)$ is at most $(m+1)^{N}$, and $e^{-u}u^{N}/N!\le1$. So the term is at most $(m+1)^{N}$. If $u\ge1$, then $k_t\le L$ and $N\le(m+1)L$, so the term is at most $(m+1)^{(m+1)L}=n^{(m+1)\log_{1/q}(m+1)}=n^{\delta_t}$; there are at most $L^{m+1}$ such terms. If $u<1$, the term is at most $1/k_t!$, and these terms add up to at most $L^{m}\sum_{k>L}1/k!\le1$. So the cycle contributes at most $L^{C}n^{\delta_t}$, in place of the bound of Lemma 87 or 89 for this cycle; the other cycles of the chosen decomposition are bounded as before. (The decomposition is the one of the definition, in which all core points with this cost are cycles by themselves.)

**Together.** If only change 1 is used for $S$ (no joint pair gains), the bound is $L^{C}n^{\sum\delta_t-\sum\gamma_u}$ with a negative exponent by (S). With change 2 it is $L^{C}n^{-J}$. The other sets are treated as in Theorems 88, 90 and 108. **Q.E.D.**

*Proof of the addendum.* The proof of Theorem 91 bounds the sets $S\ne S_0$ only through "at most $L^{C}n^{-\varepsilon}$ by the proofs of Theorems 88 and 90", and treats $S_0$ with the thresholds only through $A=K-K_1\le c_0\log_2L$ and $K\ge40(A+2)$ for large $n$, which hold for any polylogarithmic thresholds; its constant $C_1$ is absolute. Theorem 106 has the same structure; it also uses a union over $n^{3b}$ choices and $A=o(K)$, which hold for polylogarithmic thresholds. Theorem 92 bounds the sets without equality through Theorems 88 and 90 by $L^{C}n^{-\varepsilon}$, which is all it needs of them. With the thresholds above, the other sets contribute at most $L^{C}n^{-\varepsilon}$ by Theorems 108 and 109. **Q.E.D.**

## Corollary

**Corollary.** The eleven six-point classes 3534327, 3796471, 3923451, 7712247, 7978747, 8101371, 8109757, 8232699, 8240891, 16097019 and 16105211 are absent for $p=\tfrac12$. With the addendum, so are 8101627 and 8363771 (Theorem 91).

*Proof.* `CentralFrames.criterion(e, true)` holds for the eleven and fails for them with the switch `jointAllowed` off (the classifier test `jointlyForcedPaidPoints`); for 8101627 and 8363771 the criterion fails only for one set, which satisfies the hypotheses of Theorem 91 (`chainTie`), and the other sets need Theorem 109. **Q.E.D.**

## Remarks

- **The shape.** In each of the eleven classes exactly one set $S$ needs this theorem, and in each the forced points are a single point $c$ without a loop (the core), and the two other small points $t,u$ form a joint pair; both are leaves of $c$, capped by large points, so change 1 gives $\delta_c=3\log_23=4.75$. The gain is (G1) in ten classes and (G2) in 8109757 (both $y_2$ and $y_5$ have no loop, and there is no absent arrow between them).
- **Example: class 8240891** (absent arrows 13 24 35 43 54 55), $S=\{y_3,y_4,y_5\}$. The large points are the central point, $y_1$ and $y_2$, all in $G^{*}$, with patterns $\{y_3,y_4,y_5\}$, $\{y_4,y_5\}$ ($y_1\not\to y_3$) and $\{y_3,y_5\}$ ($y_2\not\to y_4$). So $y_5$ is forced and is the core (no loop). $y_3$ is a leaf of $y_5$ (35), capped by $y_1$; $y_4$ is a leaf of $y_5$ (54), capped by $y_2$. No pattern misses both $y_3$ and $y_4$, so they form a joint pair, and the absent arrow 43 between them gives (G1). In words: the cluster of $y_1$ has more than $B'$ points, none with an arrow into $P_3$, and each must send an arrow into $P_4$; likewise for $y_2$ and $P_3$; so both clusters have between $m_0$ and $L$ points and sizes adding up to nearly $L$, and no arrow from $P_4$ to $P_3$ is then improbable beyond any power of $n$.
- **What the numbers said.** The first-moment sums of `FirstMoment` restricted to this set fall like $n^{-1.0}$ to $n^{-2.35}$ for ten of the classes and faster than any power for 3796471 and 8109757 ([six-point-frames.md](../six-point-frames.md)). That program has a single threshold of about $1.3L$ and does not see the effect of the gap; in the proof the joint pair is what decides.
- **What it does not settle.** Of the 23 classes with a falling first-moment value, 18 are settled by Theorems 108, 109 and 91 with the addendum. 7728631 is not (it is settled by [Theorem 110](110-pinned-leaves.md)): in its remaining set $\{y_2,y_3,y_4,y_5\}$ there is no joint pair; the forced leaf $y_2$ of the core point $y_5$ must send an arrow into every point of the paid cluster $P_4$, which thins the leaf by a factor that depends on $|P_4|$, a cost coupled to a gain that Theorem 90 does not provide for. The other four are the ties of group D (8189935, 8255215, 8257011, 8371927).
- **A further role that was not needed.** A partner $u$ of a joint pair with $t\not\to u$, $u\not\to t$ and no loop needs no role at all: $n^{k_u}q^{2k_tk_u+k_u^{2}}\le q^{k_u(k_t-\log_{1/q}D)}\le n^{-m_0/6}$ by (3) and (4). It settles no further six-point class by itself, so it is not in this statement; together with a pinned leaf it settles 7728631 ([Theorem 110](110-pinned-leaves.md), change 2).
- **New axioms.** None of the thirteen classes has a kernel or a smaller absent p-morphic image, so all thirteen are irredundant axioms ([axioms.md](../axioms.md)).
- **Consistency.** The criterion with these changes holds for no frame with at most six points that another theorem shows to be present or oscillating (the test in `CentralFramesTest`), nor for any of 30 seven-point frames, among 3,000,000 random ones, and 1 eight-point frame, among 2,000,000, that the changes of Theorems 108 and 109 newly bring into the criterion.
- *Checked by a second AI session, not reviewed by a person.* The check recomputed the thresholds and (2), the thin configurations, (3) and (4), the gains and the disjointness of the reserved pairs from every other factor, the multinomial bound, the addendum against the proofs of Theorems 91 and 106, and the classifier code, and verified the corollary by hand for 8240891, 8109757 and 8101627 (Theorem 91 with $s=y_5$, $c=y_3$, $b=y_1$, $y=y_4$) and by program for all thirteen. No error in the estimates was found. Fixed after the check: the leaves of change 1 had not been declared subject to the thin condition (a); several core points with the cost of change 1 need one common cycle decomposition (the classifier now checks them together; the difference needs at least eight points); Theorem 92 was added to the addendum (the classifier already used the extended criterion there; at six points this changes no ALMOST_ABSENT or OSCILLATING status); a redundant clause in (G1).

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the threshold arithmetic ((2), (3), (4)), the multinomial bound, and the reserved pairs (G1), (G2), each used once; the example 8240891 was recomputed (cost $3\log_23=4.75$). The addendum (on Theorems 91, 92 and 106) was not gone through line by line in this check; the referee of the tie theorems found its argument sound for Theorem 91.
- *Lean: verified, with a rate n^{-ε} (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S108`, `S108_absent`, `S108_chi` (`Maths/Statements/S108.lean`, `Maths/Random/S108*.lean`): the refined criterion (Theorems 88, 90, 108–110, 144 together, `s108Criterion`) implies absence for every 0 < p < 1; it matches `criterion(e, true)` with ties off (by reading). Like the classifier, merged leaves are not combined with 108–110. No error found. **Not verified:** the addendum (needed for classes 8101627, 8363771 of Theorem 91). Only the standard axioms; the Lean statement was read by the author.
- *Lean: the addendum (14 December 2026)* (end of §5.3 of the monograph), in the Lean project [`lean/`](../../lean), `Modal.Random.S091AHyp`, `S091A`, `S106A`, `S145A`, `S111A` (`Maths/Statements/S091Add.lean`, `Maths/Random/S091Add*.lean`), at p = 1/2: the analysis of S₀ works for any polylogarithmic thresholds, as the addendum says; the hypothesis allows Theorems 110 and 144 too. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claims of the corollaries, minimality half only (26 December 2026)* (`Maths/Statements/S108AxData.lean`, `S108Ax.lean`; theorems `S108Ax_minimal`, `S108Ax_axiom_of_absent`): for the 19 classes of the corollaries of Theorems 108, 109, 110 and 144, no proper image is absent at p = 1/2, so each is an axiom frame once absent. Not verified: their absence (the criterion of the theorem has not been checked in Lean for these classes). By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the corollary verified (26 December 2026)* (`Maths/Statements/S108Cls*.lean`; theorems `S108Cls_absent`, `S108Cls_axiom` and `S108Cls_jointly_forced`, `S108Cls_joint_pairs`, `S108Cls_pinned_leaves`, `S108Cls_pinning_families`): its classes satisfy the criterion and are absent at p = 1/2, are axiom frames, and have independent χ. Not verified: absence for other p. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
