# Corollary 166: The oscillating frames of Theorem 147 and of Corollary 94, with further complete points

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for frames with seven and more points. [Index and notation](README.md).*

For an oscillating frame two things have to be carried over to $\mathcal F^{+r}$: that the probability is small at most sizes, and that it is not small at the good sizes. The first is free, because an $\mathcal F^{+r}$-partition gives an $\mathcal F$-partition. The second needs the partition found at the good sizes to be divisible; in Theorems 93 and 147 it has an anchor and a host, so this is Lemma 163 and not [Lemma 81](081-adding-complete-points.md). The frames of [Theorem 83](083-anchor-families.md) (b) (Theorems 71 and 73) are not treated here: that theorem already allows further points.

## Statement

$\mathcal F^{+r}$ is $\mathcal F$ with $r\ge1$ further complete points. Write $P_n(\mathcal H)$ for the probability that a random frame with $n$ points has an $\mathcal H$-partition.

**Corollary 166.** Let $p=\tfrac12$ and $r\ge1$.

- **(a)** Let $\mathcal F$ be one of the eight frames of [Theorem 147](147-cut-off-cluster-reached-by-the-anchor.md). Then $\liminf_nP_n(\mathcal F^{+r})=0$ and $\limsup_nP_n(\mathcal F^{+r})=1$. More precisely, $P_n(\mathcal F^{+r})\to0$ along a set of sizes of density $1$, and along every sequence of sizes as in (1) of Theorem 147 with constant $K\ge3$ the lower limit is at least $(1-4/K^{2})^{2}$.
- **(b)** Let $\mathcal F$ satisfy (P1) to (P3) of [Theorem 93](093-mutual-pair-with-anchor.md). Then the conclusion of Theorem 93 holds for $\mathcal F^{+r}$ with the same constant $c_*$ (and a $q_0$ that may depend on $r$), and so does part 4 of [Theorem 161](161-poisson-limit.md): at the sizes $n_q=\lceil2^{q+1}(q+a\sqrt q)\rceil$ the lower limit of $P_n(\mathcal F^{+r})$ is at least $1-e^{-\lambda(a)}$, for every real $a$.
- **(c)** Let $\mathcal F$ be one of the six frames of [Corollary 94](094-no-limit-below-one.md) (the hypotheses of [Theorem 159](159-upper-limit-below-one.md)). Then $P_n(\mathcal F^{+r})-P_n(\mathcal F)\to0$. Hence the statements of Theorem 161 about the *probability* of a partition hold for $\mathcal F^{+r}$: it tends to $1-e^{-\lambda(a)}$ along the sequences of part 1, it is at most $1-e^{-\lambda(a_n)}+o(1)$ uniformly, $\liminf=0$, $\limsup=1-e^{-\lambda^{*}}=0.0860$, and the limit points fill $[0,1-e^{-\lambda^{*}}]$. So $\mathcal F^{+r}$ is oscillating.

(The statement of Theorem 161 about the *number* of partitions does not carry over: one $\mathcal F$-partition gives many $\mathcal F^{+r}$-partitions.)

## Proof

*The upper side.* Sending the new points to the central point is an onto p-morphism $\mathcal F^{+r}\to\mathcal F$. So every frame with an $\mathcal F^{+r}$-partition has an $\mathcal F$-partition ([Lemma 9](009-transfer-down.md), [Lemma 81](081-adding-complete-points.md)), and

$$
P_n(\mathcal F^{+r})\le P_n(\mathcal F)\qquad\text{for every }n. \tag{1}
$$

*The lower side.* Fix blocks $W_0,\dots,W_r$ and let $E_{r,1}$ be the event of Lemma 163 with $a=1$; $\kappa n=n/(8(r+1))$.

(a) By (1) and Theorem 147 (its first step, which is Theorem 71 with Corollary 72), $P_n(\mathcal F^{+r})\to0$ along a set of sizes of density $1$. Along a sequence as in (1) of Theorem 147: on $E_*^{10}\wedge H_\omega\wedge G_\omega$ the partition of Theorem 147 has the central cluster

$$
A=\mathrm{Pre}(v)\setminus(T\cup B_\omega),\qquad|T\cup B_\omega|<7L .
$$

So (1) of Lemma 163 holds with $V=\{v\}$ and $X=T\cup B_\omega$, and on $E_{r,1}$ the frame has an $\mathcal F^{+r}$-partition. Hence $P_n(\mathcal F^{+r})\ge P(W_b>0)-P(\neg E_*^{10})-P(\neg E_{r,1})$, and the lower limit is at least $(1-4/K^{2})^{2}$ as in Theorem 147. Sequences exist for every $K$, so the upper limit is $1$.

(b) In Theorem 93, on $E_*\wedge H_\omega$ the partition has the central cluster $A=\mathrm{Pre}(v)\setminus\mathcal U$ with $|\mathcal U|\le3M<5L$ ("A configuration gives a partition"). So on $E_{r,1}$ the frame has an $\mathcal F^{+r}$-partition, and

$$
P_n(\mathcal F^{+r})\ge P(W>0)-P(\neg E_*)-P(\neg E_{r,1}) .
$$

Theorem 93 proves $P(W>0)\ge(1-o(1))\,c_1/(1+c_1)$ for $n\in\mathcal N_q$ and takes $c_*=c_1/(2+2c_1)$, half of that; so the same $c_*$ serves here for $q\ge q_0(r)$. For part 4 of Theorem 161 the same inequality is used with $W_{q,A}$ in place of $W$ (the configurations of the window also have $|\mathcal U|<5L$; Claim 4 of Theorem 161): $P_n(\mathcal F^{+r})\ge P(W_{q,A}>0)-o(1)=1-e^{-E[W_{q,A}]}-o(1)$ by Claim 2 there, and $\liminf E[W_{q,A}]\ge\lambda_A(a)$; then let $A\to\infty$ (this $A$ is the window constant of Corollary 160, not the central cluster).

(c) By Claim 4 of Theorem 161 and the bound that follows it, along a sequence as in part 1,

$$
P(X_n\ne W_{q,A})\le P(\neg E_*)+P(\mathcal K)+E[W_{\rm box}-W_{q,A}],
$$

whose upper limit is at most $\frac1{2\pi(A-a)^{2}}$ (Claim 3 (ii)); $X_n$ is the number of $\mathcal F$-partitions. So

$$
P_n(\mathcal F)=P(X_n>0)\le P(W_{q,A}>0)+\frac1{2\pi(A-a)^{2}}+o(1)\le P_n(\mathcal F^{+r})+\frac1{2\pi(A-a)^{2}}+o(1),
$$

the last step by (b). With (1) and $A\to\infty$: $P_n(\mathcal F^{+r})-P_n(\mathcal F)\to0$ along every sequence with $(n2^{-k_n-1}-k_n)/\sqrt{k_n}\to a\in\mathbb R$. Along a sequence with $|a_n|\to\infty$ both probabilities tend to $0$, by part 2 of Theorem 161 and (1). Every sequence of sizes has a subsequence of one of these two kinds, so $P_n(\mathcal F^{+r})-P_n(\mathcal F)\to0$. The statements about the probability then follow from parts 1 to 3 of Theorem 161. **Q.E.D.**

## Remarks and checks

- **In the classifier.** The rules are `cutOffReachedByAnchor` (Theorem 147) and `anchoredMutualPair && criterionWithTies` (Corollary 94); both test for exactly six points. In the clause proposed in Corollary 165 (*added 11 December 2026:* now in `CentralFrames.status`) they are applied to the frame without its complete points. For Corollary 94 both tests are applied to the six-point frame: the smallness at most sizes is inherited through (1) and need not be proved again for the larger frame.
- **In the sample of unsettled seven-point frames**, three frames are of this kind, all from Corollary 94; none from Theorem 147. (*Added 11 December 2026:* the sample was replaced by the full enumeration. Of the 54 OSCILLATING seven-point classes ([seven-point-unsettled.txt](../seven-point-unsettled.txt)), 14 are settled by this corollary, through a complete point: 6 from Corollary 94 and 8 from Theorem 147. The other 40 are oscillating by the rules for the frame itself.)
- **Part (c) uses more of Theorem 161 than its statement:** Claims 2, 3 and 4 of its proof. If only the statement is granted, (b) still gives the lower limit $1-e^{-\lambda(a)}$ at the sizes $n_q$ and (1) gives the upper bounds, which is the same conclusion for the probability at those sizes; the uniform statement $P_n(\mathcal F^{+r})-P_n(\mathcal F)\to0$ is the part that needs the claims.
- Not reviewed by a person. Written by an AI session in December 2026; to be checked by a separate session before it is numbered. Rests on Theorems 93, 147, 159 and 161 and Corollary 160, which have been checked by a second AI session only.

- Checked by a second AI session, not reviewed by a person. Correct, including (c), which needs Claims 3 (ii) and 4 of Theorem 161 (not Claim 2): they are proved there for exactly these six frames along any sequence with $a'_n\to a$, and the inequality used is deterministic on the events of probability tending to $1$. Eight seven-point frames (the classes of Theorem 147 with one complete point) satisfy Theorem 71 themselves and are oscillating by (a), which is consistent.
- *Corrected 12 December 2026, from the referee of chapter 7 of the monograph (an AI session):* for $a=1$ at $p=\frac12$, $\kappa n=n/(8(r+1))$, not $n/(4(r+1))$ (which is the threshold $pn/(2(r+1))$ of Lemma 81). Only $\kappa n>40L$ for large $n$ is used, so nothing changes.
- *Lean: verified in part (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S166a`, `S166a_limsup`, `S166a_oscillating`, `S166a_classes`, `S166b`, `S166b_oscillating`, `S166c_six` (`Maths/Statements/S166.lean`, `Maths/Random/S166*.lean`), at p = 1/2, for every r: (a) with the Lean constant of Theorem 147; the first half of (b) with the same c*; for (c) oscillation and c* ≤ lim sup ≤ λ* ≤ 0.0908. **Not verified:** the parts resting on the Poisson limit of Theorem 161. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified in full (22 December 2026, update)*, `Modal.Random.S166B_part4_liminf`, `S166B_diff`, `S166B_part1_seq`, `S166B_part3_limsup`, `S166B_six` (`Maths/Statements/S166B.lean`, `Maths/Random/S166BLow.lean`): the second half of (b) and all of (c), for every $r$ (also $r=0$), at p = 1/2; with the earlier files the whole corollary. $P_n(\mathcal F^{+r})-P_n(\mathcal F)\to0$ is derived from the sequence forms of parts 1 and 4 of Theorem 161 and the far bound of Theorem 159, without Claims 3 (ii) and 4. Numerically $0.0858\le1-e^{-\lambda^{*}}\le0.0869$ only. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
