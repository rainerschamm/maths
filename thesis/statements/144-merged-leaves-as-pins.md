# Theorem 144: Merged leaves that send arrows to a paid cluster

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p, with a hypothesis that depends on $p$ as in Theorem 90; the classifier uses $p=\tfrac12$. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

A small change to the merged leaves of [Theorem 90](090-criterion-with-leaves.md). There, the $m\ge2$ forced leaves $\ell_1,\dots,\ell_m$ of a core point $t$ are counted through their union $Z^{*}$, and the definition says that "the points $\ell_i$ are not counted among the pins of any paid point". But if every $\ell_i$ has an arrow to a paid point $u$, then every point of $Z^{*}$ must send an arrow into $P_u$, which costs a factor $1-q^{|P_u|}$ per point of $Z^{*}$, just as for the pins of $u$. This factor enters the sum over $Z^{*}$ in the same way as the families given to $u$ do, and it comes out of Lemma 89 as exactly the bound of $m$ further pins of $u$. With it, the class 16236157 (one of the open classes on frame 30591) becomes absent, and so does 4126639.

## Definition

In the definition of *merged leaves* in Theorem 90, replace the sentence "the points $\ell_i$ are not counted among the pins of any paid point" by:

- *Pinning families.* If $u$ is a paid point and $\ell_i\to u$ for all $i=1,\dots,m$, the $m$ points $\ell_i$ count as $m$ pins of $u$ (a *pinning family* of $u$). Otherwise they are not counted among the pins of $u$.

Everything else (core, roles, given pairs, families, the costs $\delta_t$, the gains $\gamma_u$ with $i_u$ now including the pinning families, and condition (S)) is as in Theorem 90. Call $S$ *sharply bounded with pinning families* if it satisfies the definition of Theorem 90 with this change.

## Statement

**Theorem 144.** Let $0<p<1$ and let $\mathcal F$ be a frame with a central point. Suppose that every $S\subsetneq V$ is excluded, crudely bounded, sharply bounded with leaves, or sharply bounded with pinning families, for this $p$. Then there are constants $\varepsilon>0$ and $C$, depending on $\mathcal F$ and $p$, with

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le n^{-\varepsilon}(\log n)^{C}
$$

for all large $n$. In particular $\mathcal F$ is absent for this $p$.

**Corollary 144.** The six-point classes 16236157 (absent arrows 12 23 24 35 45 55) and 4126639 (absent arrows 15 22 32 42 53 54 55), which were open, are absent for $p=\tfrac12$. Neither has a kernel or a smaller absent image (they were open), so each is a minimal absent frame and gives a new irredundant axiom ([Corollary 12](012-minimal-absent-frames.md)).

## Proof

The proof of Theorem 90 is used unchanged, except in the paragraph "*Merged leaves come first as well*" and in the gains of the paid points. Let $t$ be a core point whose $m\ge2$ leaves $\ell_1,\dots,\ell_m$ are merged, $Z^{*}=P_{\ell_1}\cup\dots\cup P_{\ell_m}$, and let $\Pi_t$ be the set of paid points $u$ with $\ell_i\to u$ for all $i$ for which the pinning family is used.

*One more implied event.* Fix the other small clusters and $Z^{*}$. Besides the three conditions listed in Theorem 90 ($|Z^{*}|\ge mK_1$; the own pairs: no point of $Z^{*}$ has an arrow into $P_t$, or none receives one from $P_t$; the families given to paid points), the event "there is a partition with these clusters and $P_{\ell_1}\cup\dots\cup P_{\ell_m}=Z^{*}$" implies:

- for every $u\in\Pi_t$: every point of $Z^{*}$ has an arrow into $P_u$. Indeed every point of $P_{\ell_i}$ has one, by (N4) for the pair $(\ell_i,u)$ (an arrow of $\mathcal F$). Probability $(1-q^{k_u})^{|Z^{*}|}$.

These arrows lead from $Z^{*}$ into $P_u$. They are different from the arrows of the own pairs (which lie between $Z^{*}$ and $P_t$, and $t\ne u$ since $t$ is a core point and $u$ is paid); from the arrows of a family given to $u$ (a family of the kind $\ell_i\not\to u$ for all $i$ is impossible for $u\in\Pi_t$, and a family $u\not\to\ell_i$ concerns arrows from $P_u$ into $Z^{*}$); from the arrows of families given to other paid points (they end or start in other clusters); from the arrows used by (N1) for the cycles, the own pairs of other leaves and pendants and the given pairs (none of them is a pair $(\ell_i,u)$, which is an arrow of $\mathcal F$); from the arrows used by (N4) for the other pins (they start in clusters other than the $P_{\ell_i}$, since merged leaves are counted as pins only here); and from those of (N2) and of (3) of Theorem 88 (which have an outside point at one end). The conditions on different $u\in\Pi_t$ concern different clusters $P_u$. So all factors multiply, and no condition used elsewhere mentions the individual sets $P_{\ell_i}$.

*The sum over $Z^{*}$.* With the sizes of the paid points fixed put

$$
\theta=q^{\sum_uj_uk_u}\prod_{u\in\Pi_t}(1-q^{k_u})\ \le\ q^{\,j}\ \le\ \tfrac12,
$$

where $j_u$ is the number of families given to $u$ and $j=\sum_uj_u\ge1$ (the product is at most $1$). As in Theorem 90, the sum over the sets $Z^{*}$ with $z\ge mK_1$ points is at most $\sum_{z\ge mK_1}(\theta y)^{z}/z!=h_{\theta,m}(y)$ with $y=nx_t$, so $t$ is a tied index of multiplicity $m$ of [Lemma 89](089-capped-clusters-on-cycles.md), and (the lemma being uniform in $\theta$) its cycle gets the factor $\kappa_m^{K}\theta^{mK_1}$ for $t$. Now

$$
\theta^{mK_1}=\prod_uq^{\,mj_uK_1k_u}\ \prod_{u\in\Pi_t}(1-q^{k_u})^{mK_1}.
$$

The first product is, as in Theorem 90, the bound $q^{K_1k_u}$ of the list for each of the $mj_u$ pairs of the families given to $u$. The second is, for each $u\in\Pi_t$, the bound $(1-q^{k_u})^{K_1}$ of the list for each of $m$ pins of $u$. So the paid points have exactly the factors that the list of Theorem 90 gives them with $i_u$ counting the pinning families, and $t$ has contributed at most $L^{C}\kappa_m^{K}\le L^{C}n^{\delta_t}$.

*The paid points.* The paragraph "*The paid points*" of Theorem 90 sums $\binom nk q^{eK_1k}(1-q^{k})^{iK_1}$ over the size $k$ of $P_u$ and obtains $L^{C}n^{-\gamma_u}$; it applies with $i=i_u$ including the pinning families. The rest of the proof (the other leaves, the cycles, the conclusion) is unchanged: the exponent of $n$ is $\sum_t\delta_t-\sum_u\gamma_u<0$ by (S). **Q.E.D.**

### Proof of the corollary

**16236157.** Absent arrows 12 23 24 35 45 55. Write $h=y_1$, $y=y_2$, $a=y_3$, $b=y_4$, $s=y_5$: $h$ is a host for $y$; $s$ has no loop; $a\not\to s$, $b\not\to s$; $y\not\to a$, $y\not\to b$; all other arrows among $y,a,b,s$ are present (in particular $a\to y$, $b\to y$, $s\to y$, $y\to s$, the loop at $y$). The classifier finds that Theorems 88 and 90 cover every set $S\subsetneq V$ except $S_0=\{y,a,b,s\}$ (the central point and $h$ large), with $a,b,s$ forced (`CentralFrames.criterionRule(e, mask)` is $0$ only for this mask). For $S_0$:

- core $R_0=\{s\}$ (no loop); $a$ and $b$ are leaves of $s$ with the own pairs $a\not\to s$, $b\not\to s$ (same direction), both forced, without pendants;
- $y$ is paid; the family $(y,a),(y,b)$ ($y\not\to a$, $y\not\to b$) is given to $y$, so $e_y=2$, $j=1$, $q^{j}=\frac12$; the leaves $a,b$ are merged, $\delta_s=\log_2\frac{3^{3}}{2^{2}}=\log_2\frac{27}4=2.755$;
- the pins of $y$: $s\to y$, and the pinning family $a\to y$, $b\to y$; so $i_y=3$ and $\gamma_y=\min_k\big(k+3\log_2\frac1{1-2^{-k}}\big)=2+3\log_2\frac43=3.245$ (at $k=2$; $k=1$ gives $4$, $k=3$ gives $3.578$).

So $\delta_s=2.755<3.245=\gamma_y$: (S) holds. Without the pinning family, $i_y=1$ and $\gamma_y=2$, and (S) fails; that is why the class was open.

**4126639.** Absent arrows 15 22 32 42 53 54 55: with $h=y_1$, $s=y_2$, $a=y_3$, $b=y_4$, $y=y_5$ it is 16236157 without the loop at $y$. The uncovered set is again $\{y,a,b,s\}$ with $a,b,s$ forced; $y$ is not forced, so the absent loop at $y$ is given to nobody, and the computation is the same.

For both classes the classifier with the change (below) confirms the hypothesis of the theorem, and without the change of Theorems 108 to 110 (flags `jointAllowed`, `pinnedAllowed` off) as well. **Q.E.D.**

## Remarks and checks

- **The classifier.** The change is now part of `CentralFrames.java`, in `sharpMerged` under the flag `pinFamilyAllowed`; when the theorem was added it was tested in a scratch copy (`crit/CentralFramesE2.java`, not kept), with one change: for a paid point $u$, each core point $t$ with merged leaves all of which have an arrow to $u$ adds the number of its leaves to the pins of $u$. With it, among all classes with at most six points exactly two change status: 16236157 and 4126639, from OPEN to LEAVES (`crit/compare-output.txt`, a scratch file, not kept). The criterion with the change holds for none of the present or oscillating classes with four, five or six points. Of the six-point classes that newly satisfy the criterion, the other six were already absent (four with a kernel, two by transfer). In 340,000 random seven-point frames (17 numbers of absent arrows, 20,000 each, `crit/Sample7.java`) no frame newly satisfies the criterion, so that test is empty.
- **Why the change is natural.** In the merged sum the factor per point of $Z^{*}$ is $\theta$, the probability that a point of the region missed by $P_t$ can serve as a point of a leaf. Theorem 90 already counts in $\theta$ the absent arrows between the leaves and a paid cluster; the present arrows from the leaves into a paid cluster are a further condition on the same points, and they are of the kind that the gains of paid points already count for single forced clusters (pins).
- **How far from sharp.** For 16236157 the criterion now gives $n^{-0.49}$ for the set $S_0$. A direct count with a single anchor point $v$ (`scripts/thm144_count.py`: an independent $k$-set $S$, every point of its class sending an arrow to $v$ and receiving none, and at least $2(L-2\log_2L)$ class points, since $P_a$ and $P_b$ must each have about $L$ points) falls like $n^{-1.25}$ asymptotically ($\ln$ of the bound $-9.3$ to $-6.2$ at $L\approx20$, $-65$ to $-53$ at $L\approx80$, $-309$ to $-255$ at $L\approx320$). This is evidence only; the proof is the criterion. The difference to Theorem 90 without the change is exactly the factor $2^{-|Z^{*}|}\approx n^{-2}$ for the arrows $Z^{*}\to v$, of which the pin bound keeps $n^{-1.245}$ (at $k_y=2$).
- **Relation to the other classes on frame 30591.** 16236157 is the frame of [Theorem 142](142-anchor-seed-two-parts.md) (and of a second, refereed construction for ten of its classes, kept as a draft; see HISTORY step 85) in a case that it excludes: both class clusters send arrows to $y$ ($a_c=a_z=1$) and $y$ has arrows to neither, so the anchor cannot tell them apart, and in addition each must avoid the arrows of the anchor.
- **Precisions from the check.** (i) The gain of $m$ pins comes from $|Z^{*}|\ge mK_1$ through Lemma 89, which is uniform in $\theta$; the bound uses a single factor $(1-q^{k_u})^{|Z^{*}|}$ for the union of the merged leaves, not $m$ separate clusters. (ii) The change holds also together with Theorems 108 to 110 (the pinning family enters only the sum over $Z^{*}$, which those theorems do not touch); for the two classes of the corollary they are not needed. (iii) The exponent $-1.245=\log_2(27/4)-4$ of the direct count for 16236157 is the limit that Lemma 89 predicts for that model; the computed slopes are $-0.46$, $-0.77$, $-0.96$, $-1.08$, $-1.15$ at $L=20$ to $320$. (iv) The random seven-point frames tested did not exercise the rule (none newly satisfies it), so they are no evidence either way.
- Checked by a second AI session, not reviewed by a person. It found no mathematical error: it went through the merged-leaves part of Theorem 90's proof and found the new arrows disjoint from every other factor, checked the use of Lemma 89, recomputed cost ($2.755$) and gain ($3.245$) for both classes, and scanned all six-point classes with the changed criterion: it newly holds for the two classes and for six that are already absent (four by a kernel, two by a map onto a smaller absent frame), and for none that is present, oscillating or absent at almost all sizes.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: every point of $Z^*$ must send an arrow into $P_u$, so the factor is $(1-q^{k_u})^{|Z^*|}$ with $|Z^*|\ge mK_1$, exactly $m$ pins' worth, on arrows disjoint from a family $u\not\to\ell_i$. Both classes were recomputed by hand: cost $\log_2\frac{27}4=2.755$, gain $2+3\log_2\frac43=3.245$ at $k=2$. **The remark "How far from sharp" is misleading:** the direct count with a single anchor point ($n^{-1.25}$) is only the term $|P_y|=1$; the term $|P_y|=2$ dominates and falls like $n^{-0.49}$, exactly the exponent of the criterion, so the criterion is sharp for the first moment of this set. A first-moment model summed over $|P_y|\le8$ falls at every position tested from about $L\approx45$ on ($\log_nE$: $+0.72$, $+0.11$, $-0.15$, $-0.29$, $-0.38$, $-0.42$ at $L=20,\dots,640$); without the pinning family the terms $|P_y|=1,2$ would grow, so this theorem is essential for the two classes. **Compatibility:** the hypothesis may also allow sets that are sharply bounded in the sense of Theorems 108 to 110 (the pinning family enters only $\theta$ of the sum over $Z^*$; Theorems 108 to 110 change thresholds and restrict the sizes of non-forced points only; merged leaves are forced; the coupling of Theorem 110 needs exactly one leaf); the two classes of the corollary do not need this.
- *Lean: verified, with a rate n^{-ε} (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S108`, `S108_absent`, `S108_chi` (`Maths/Statements/S108.lean`, `Maths/Random/S108*.lean`): the refined criterion (Theorems 88, 90, 108–110, 144 together, `s108Criterion`) implies absence for every 0 < p < 1; it matches `criterion(e, true)` with ties off (by reading). Like the classifier, merged leaves are not combined with 108–110. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claims of the corollaries, minimality half only (26 December 2026)* (`Maths/Statements/S108AxData.lean`, `S108Ax.lean`; theorems `S108Ax_minimal`, `S108Ax_axiom_of_absent`): for the 19 classes of the corollaries of Theorems 108, 109, 110 and 144, no proper image is absent at p = 1/2, so each is an axiom frame once absent. Not verified: their absence (the criterion of the theorem has not been checked in Lean for these classes). By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the corollary verified (26 December 2026)* (`Maths/Statements/S108Cls*.lean`; theorems `S108Cls_absent`, `S108Cls_axiom` and `S108Cls_jointly_forced`, `S108Cls_joint_pairs`, `S108Cls_pinned_leaves`, `S108Cls_pinning_families`): its classes satisfy the criterion and are absent at p = 1/2, are axiom frames, and have independent χ. Not verified: absence for other p. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
