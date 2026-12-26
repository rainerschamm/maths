# Theorem 108: The criterion with jointly forced clusters

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p, with a hypothesis that depends on $p$ as in Theorem 90; the classifier uses $p=\tfrac12$. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This extends [Theorem 90](090-criterion-with-leaves.md) by two uses of the large clusters that Theorems 88 and 90 do not make. A large cluster has more than $B'$ points, where $B'$ is far above $L$. If a large point $a$ has no arrow to a small point $\ell$, then all those points send no arrow into $P_\ell$, so $P_\ell$ has clearly fewer than $L$ points: it is *capped*, as the leaf of a chain is in Theorem 90. And if, in addition, no large cluster can take a point that misses both $P_\ell$ and $P_u$, then the points that miss $P_\ell$, more than $B'$ of them, must all hit $P_u$; so $P_u$ cannot have a bounded number of points, and a paid cluster $P_u$ gains as much as needed. The definitions and the notation of [Theorem 88](088-first-moment-criterion.md) and Theorem 90 are used: $S$, $G$, $G^{*}$, $\Pi^{*}_S$, excluded, forced points $R_S$, crudely bounded, the core, leaves, pendants, paid points, given pairs, the costs $\delta_t$, the gains $\gamma_u$, condition (S).

## Definitions

Let $S\subsetneq V$ be a set that is not excluded.

- A small point $\ell$ is *capped by a large point* if some $a\in G$ has $a\not\to\ell$. (Such a point is not forced: for a forced point (E3) would exclude $S$.)
- A small point $u$ is *jointly forced* if there is a small point $t\ne u$ that is capped by a large point, and every pattern in $\Pi^{*}_S$ contains $t$ or $u$. The point $t$ is a *partner* of $u$.

$S$ is *sharply bounded with joint forcing* (for the given $p$) if the choices of Theorem 90 (core, roles, given pairs) can be made with these two changes:

1. **A capped leaf.** If a core point $t$ has exactly one leaf $\ell$, and $\ell$ is capped by a large point, then $\delta_t=\log_{1/q}4$ is one more line of the definition of the cost (the smallest of the lines that apply is taken, as before).
2. **A jointly forced paid point.** If some paid point $u$ (with $e_u\ge2$, as always) is jointly forced, condition (S) is replaced by: every core point with a leaf has a cost (one of the lines applies). Otherwise (S) is required as in Theorem 90.

## Statement

**Theorem 108.** Let $0<p<1$ and let $\mathcal F$ be a frame with a central point. Suppose that every $S\subsetneq V$ is excluded, crudely bounded, sharply bounded with leaves for this $p$, or sharply bounded with joint forcing for this $p$. Then there are constants $\varepsilon>0$ and $C$, depending on $\mathcal F$ and $p$, with

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le n^{-\varepsilon}(\log n)^{C}
$$

for all large $n$. In particular $\mathcal F$ is absent for this $p$.

`CentralFrames.criterion(e, true)` checks the hypothesis for $p=\tfrac12$ (classifier status LEAVES; the switch `jointAllowed` turns the two changes off).

## Proof

**The constant $J$.** For each set $S$ that is sharply bounded with joint forcing by means of change 2, fix such choices and let $\Delta_S=\sum_{t\in R_0}\delta_t$, a finite number. Let $J\ge1$ be an integer larger than every $\Delta_S$; it depends only on $\mathcal F$ and $p$.

**The gap.** We follow the proof of Theorem 88 with the constant $c_1=4e^{2}M\omega p^{-2M}$ replaced by $c_1'=c_1q^{-J}$, so $B_{j+1}=\lceil c_1'LB_j\rceil$. That proof, and that of Theorem 90, use $c_1$ only through $B'\ge c_1Lb=e^{2}\tau$ and through the fact that all $B_j$ are at most a fixed power of $L$; both remain true. So sections 1 to 5 of Theorem 88 and the proof of Theorem 90 hold unchanged, and

$$
B'\ \ge\ c_1'Lb\ =\ 4e^{2}Mb\,\omega L\,p^{-2M}q^{-J}. \tag{1'}
$$

**One more necessary condition.** Let $u$ be jointly forced with the partner $t$. If $\sigma(z)=S$ for an outside point $z$, then $z$ lies in a cluster $P_b$ with $b\in G^{*}$ and $\pi(z)=\pi_b\in\Pi^{*}_S$ (condition (N2) of Theorem 88), so $\pi(z)$ contains $t$ or $u$. Hence:

- (N5) No outside point $z$ has $\sigma(z)=S$ and $\pi(z)\cap\{t,u\}=\emptyset$. For one outside point, $P(\sigma(z)=S)\ge p^{M}$ (Theorem 88, (N2)), $P(\pi(z)\cap\{t,u\}=\emptyset)=x_tx_u$, the two events are independent, and different outside points are independent. So

$$
P(\text{N5})\le(1-p^{M}x_tx_u)^{N}\le\exp\!\big(-p^{M}Nx_tx_u\big).
$$

**Thin configurations.** Fix $j$ and a set $S$ that is sharply bounded with joint forcing, with the chosen core and roles. Call a point $\ell$ *used* if it is a leaf whose core point takes its cost from change 1, or a partner $t$ of a jointly forced paid point $u$ (one partner fixed for each such $u$). A configuration is *thin* if

- (a) $nx_\ell<B'/e^{2}$ for some used point $\ell$, or
- (b) (a) fails, and $k_u\le J$ for some jointly forced paid point $u$.

Whether a configuration is thin depends only on its sizes. The used points are not forced, and a jointly forced point that is used is paid; so none of them is a merged leaf of Theorem 90; the restriction to configurations that are not thin is therefore also a restriction on the sizes of individual clusters where Theorem 90 sums over the union of merged leaves.

In case (a), let $a\in G$ with $a\not\to\ell$. By (N3) of Theorem 88, more than $B'$ outside points send no arrow into $P_\ell$, each with probability $x_\ell$, independently. So, exactly as for (E3) in Theorem 88,

$$
P(\mathcal E)\le\binom n{B'+1}x_\ell^{B'+1}\le\Big(\frac{enx_\ell}{B'+1}\Big)^{B'+1}\le e^{-B'}\le n^{-2Mb},
$$

using $B'\ge2Mb\omega L$. In case (b), let $t$ be the partner of $u$; as (a) fails, $nx_t\ge B'/e^{2}$, and $x_u=q^{k_u}\ge q^{J}$. With $N\ge n/2$, (N5) and (1') give

$$
P(\mathcal E)\le\exp\!\Big(-\frac{p^{M}q^{J}B'}{2e^{2}}\Big)\le\exp(-2Mb\,\omega L)=n^{-2Mb}.
$$

There are at most $n^{Mb}$ configurations, so the thin ones contribute at most $n^{-Mb}$ in all.

**The other configurations.** For the good configurations that are not thin we follow the proof of Theorem 90 for the chosen core and roles, with two changes. The sums over sizes there run over sets of sizes that contain the ones we need; we keep two restrictions, which only remove non-negative terms.

*A capped leaf (change 1).* Let $t$ be a core point whose only leaf $\ell$ is capped by a large point. As (a) fails, $nq^{k_\ell}\ge B'/e^{2}$, that is $k_\ell\le k_c:=\lfloor L-\log_{1/q}(B'/e^{2})\rfloor$. Since $B'/e^{2}>L/q^{2}$ for large $n$, $k_c<K<K+1=:k^{*}$, where $K=\lfloor L-\log_{1/q}L\rfloor$ as in [Lemma 87](087-cycles-of-absent-arrows.md). The point $\ell$ is not forced, so it is no pin, no point $\alpha(w)$ of a pendant, and no other end of a pair given to a paid point; the factors that contain $k_\ell$ are $\binom n{k_\ell}x_t^{k_\ell}$ (its own pair) and at most $q^{d_\ell k_\ell}\le1$ (the pairs given to it). With $y=nx_t$ the sum over $k_\ell$ is at most

$$
h(y)=\sum_{1\le k\le k_c}\frac{y^{k}}{k!}\ \le\ \sum_{0\le k\le k^{*}}\frac{y^{k}}{k!}.
$$

So $h(y)\le e^{y}$, and for $y\ge k^{*}$ the terms increase up to $k=k^{*}$, so $h(y)\le(k^{*}+1)y^{k^{*}}/k^{*}!\le(k^{*}+1)(ey/k^{*})^{k^{*}}$. This is condition (1) of [Lemma 89](089-capped-clusters-on-cycles.md) with $c_2=1$: $t$ is a capped index there, and its cycle gets the factor $4^{K}\le n^{\log_{1/q}4}=n^{\delta_t}$ for $t$, as for a capped leaf in Theorem 90.

*A jointly forced paid point (change 2).* Let $u$ be paid and jointly forced. As (b) fails, $k_u\ge J+1$. In the proof of Theorem 90 the factors of $u$ are $\binom n{k_u}q^{e_uK_1k_u}(1-q^{k_u})^{i_uK_1}$ once the sizes of the other paid points are fixed, and $nq^{eK_1}\le\tau^{e}/n^{e-1}\le\tau^{e}/n$. So

$$
\sum_{k\ge J+1}\binom nkq^{e_uK_1k}(1-q^{k})^{i_uK_1}\le\sum_{k\ge J+1}\Big(\frac{\tau^{e_u}}n\Big)^{k}\le2\Big(\frac{\tau^{e_u}}n\Big)^{J+1}\le L^{C}n^{-(J+1)}.
$$

That is, $u$ gains $J+1$ in place of $\gamma_u$.

*Together.* If change 2 is used for $S$, the sum over the good configurations that are not thin is at most $L^{C}n^{\Delta_S-(J+1)}\le L^{C}n^{-1}$ (the other paid points gain at least $0$). If only change 1 is used, it is at most $L^{C}n^{\sum\delta_t-\sum\gamma_u}$ with a negative exponent by (S). The bad configurations, the excluded and the crudely bounded sets, and the sets that are sharply bounded with leaves are treated as in Theorems 88 and 90. **Q.E.D.**

## Corollary

**Corollary.** The five six-point classes 7577083, 7716603, 7839483, 7843579 and 7847675 are absent for $p=\tfrac12$ (in fact for every $p$ for which the other sets $S$ of these frames satisfy Theorem 90).

*Proof.* `CentralFrames.criterion(e, true)` holds for them and fails with the switch `jointAllowed` off; the classifier test `jointlyForcedPaidPoints` checks this. In each, exactly one set $S$ needs Theorem 108, and it has the same shape (below). **Q.E.D.**

## Remarks

- **Example: class 7847675** (absent arrows 13 24 35 45 54 55), $S=\{y_3,y_4,y_5\}$, large points the central point, $y_1$, $y_2$. All three large points are in $G^{*}$, with patterns $\{y_3,y_4,y_5\}$, $\{y_4,y_5\}$ ($y_1\not\to y_3$) and $\{y_3,y_5\}$ ($y_2\not\to y_4$). So $y_5$ is forced and $y_3,y_4$ are not. The core is $y_5$ (no loop). $y_3$ is a leaf of $y_5$ (absent arrow 35), capped by the large point $y_1$: change 1 gives $\delta_{y_5}=2$. $y_4$ is paid with the two pairs 45, 54. Its gain in Theorem 90 is only $\gamma=1$, and as a leaf the cancellation $\Theta=1$ is complete, so Theorem 90 fails. But $y_4$ is jointly forced with the partner $y_3$: no pattern misses both $y_3$ and $y_4$. In words: the cluster of $y_1$ has more than $B'$ points, none with an arrow into $P_3$; every one of them must send an arrow into $P_4$; and a cluster $P_4$ of at most $J$ points misses a fixed fraction $2^{-J}$ of them.
- **The other four** have the same shape: a forced core point $c$ without a loop, a leaf $\ell$ of $c$ capped by a large point, and a paid point $u$ with the pairs $u\to c$, $c\to u$ absent and jointly forced with $\ell$. In 7577083 the roles are $c=y_4$, $\ell=y_3$, $u=y_5$; in the other three $c=y_5$, $\ell=y_3$, $u=y_4$.
- **What the numbers said.** The first-moment sum of `FirstMoment` restricted to this set $S$ falls like $n^{-1.0}$ (7847675), $n^{-1.4}$ (7577083, 7839483) and $n^{-2.35}$ (7716603), and faster than any power (7843579), at every position of $n$ ([six-point-frames.md](../six-point-frames.md)). That program uses one threshold of about $1.3L$ between small and large clusters, so large clusters there may have only about $L$ points and $P_4$ may be small; with the gap of Theorem 88 they have more than $B'$ points, and the paid cluster has more than $J$ points. The largest terms of the numerical sum have $|P_4|=2$ and $|P_3|\approx|P_5|\approx L-\log_2L$.
- **Why the gain may be taken as large as needed.** The constant $c_1'$ grows with $J$, and $J$ with the costs; but the costs are fixed numbers ($\log_{1/q}4$ and the costs of Theorem 90), so the choice is not circular.
- **What it does not settle.** Twelve open six-point classes whose first-moment sums also fall like a power of $n$ have the same jointly forced pair, but there the jointly forced point is not paid in the sense of Theorem 90 (it has fewer than two absent pairs with forced points), or both points of the pair are leaves of the same core point. For them one would use that both clusters of the pair are capped and jointly forced, so their sizes lie between about $\log_{1/q}(B'/\tau)$ and $L-\log_{1/q}B'$ and add up to nearly $L$; an absent arrow between them then costs about $q^{L\log_{1/q}(B'/\tau)}$. This is done in [Theorem 109](109-joint-pairs.md), which settles eleven of them (and, with Theorem 91, two more classes); 7728631 remains. (*Added 11 December 2026:* 7728631 is absent by [Theorem 110](110-pinned-leaves.md).)
- **Not used for ties.** [Theorem 92](092-ties-almost-absent.md) accepts equality in (S) when a cost comes from a capped or tied leaf of Theorem 90. The classifier does not extend this to a leaf capped by a large point (it would very probably hold, since the proof of Lemma 89 for a capped index uses only its condition (1)); at six points this makes no difference.
- **New axioms.** None of the five classes has a kernel or a smaller absent p-morphic image, so all five are irredundant axioms ([axioms.md](../axioms.md)).
- **Consistency.** The criterion with these changes holds for no frame with at most six points that another theorem shows to be present or oscillating (the test in `CentralFramesTest`), nor for any of 29 seven-point frames, among 3,000,000 random ones, that the changes newly bring into the criterion (none among 1,000,000 random eight-point frames).
- *Checked by a second AI session, not reviewed by a person.* The check recomputed the proof (gap constant, (N5), thin configurations, the capped leaf against Lemma 89, the gain of the jointly forced point and its interaction with tied and merged leaves, the choice of $J$), compared the definitions with the classifier, and verified the corollary by hand for 7847675 and 7577083 and by program for all five (exactly one set $S$ needs this theorem in each). No mathematical error was found. Fixed after the check: the classifier had let a cost from a leaf capped by a large point count for the equality of Theorem 92, which is not stated anywhere (no effect at six points); a clash of equation labels; a sentence on merged leaves. Over all six-point classes the changes bring 16 classes into the criterion; eleven of them are absent by a kernel or a map onto a smaller absent frame anyway, and the other five are those of the corollary.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct. One sentence was false and is corrected above: a forced point is trivially jointly forced whenever some small point is capped by a large one, so "jointly forced points are not forced" is wrong; what is used is only that these points are not merged leaves, which holds because a jointly forced point that is used is paid. The example 7847675 was recomputed.
- *Lean: verified, with a rate n^{-ε} (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S108`, `S108_absent`, `S108_chi` (`Maths/Statements/S108.lean`, `Maths/Random/S108*.lean`): the refined criterion (Theorems 88, 90, 108–110, 144 together, `s108Criterion`) implies absence for every 0 < p < 1; it matches `criterion(e, true)` with ties off (by reading). Like the classifier, merged leaves are not combined with 108–110. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claims of the corollaries, minimality half only (26 December 2026)* (`Maths/Statements/S108AxData.lean`, `S108Ax.lean`; theorems `S108Ax_minimal`, `S108Ax_axiom_of_absent`): for the 19 classes of the corollaries of Theorems 108, 109, 110 and 144, no proper image is absent at p = 1/2, so each is an axiom frame once absent. Not verified: their absence (the criterion of the theorem has not been checked in Lean for these classes). By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the corollary verified (26 December 2026)* (`Maths/Statements/S108Cls*.lean`; theorems `S108Cls_absent`, `S108Cls_axiom` and `S108Cls_jointly_forced`, `S108Cls_joint_pairs`, `S108Cls_pinned_leaves`, `S108Cls_pinning_families`): its classes satisfy the criterion and are absent at p = 1/2, are axiom frames, and have independent χ. Not verified: absence for other p. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
