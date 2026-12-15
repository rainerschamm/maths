# Lemma 100: Joins of present frames

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for [axiom-patterns.md](../axiom-patterns.md). [Index and notation](README.md).*

Let $\mathcal F_X$ and $\mathcal F_Y$ be frames with a central point whose sets $X$, $Y$ of non-central points are disjoint. Their **join** $\mathcal F=\mathcal F_X\bowtie\mathcal F_Y$ has one central point and the non-central points $X\cup Y$; the arrows inside $X$ and inside $Y$ are those of $\mathcal F_X$ and $\mathcal F_Y$, and **all** arrows between $X$ and $Y$ are present. A frame is a join of two non-trivial parts exactly when its absent graph (the absent arrows between distinct non-central points) is disconnected ([axiom-patterns.md](../axiom-patterns.md), section 2).

For $t\in X$ the set $N_t$ of [Lemma 38](038-set-equations.md) is the same in $\mathcal F$ as in $\mathcal F_X$, because every point of $Y$ has an arrow to $t$; likewise for $t\in Y$. So an $\mathcal F$-partition gives an $\mathcal F_X$-partition and an $\mathcal F_Y$-partition of the same frame $\mathcal G$ whose non-central clusters are disjoint; conversely two such partitions give an $\mathcal F$-partition, with the common rest $A$ as central cluster, provided $A$ is non-empty and every point sends an arrow into $A$. The lemma gives conditions under which such pairs exist.

## Statement

Write $V$ for the points of the random frame $\mathcal G$, $L=\log_{1/q}n$, $Z(\cdot)$ as in Lemma 38 (always computed in $\mathcal G$), and let $D$ be the event that every point has more than $pn/2$ successors; $P(D)\to1$ by Chernoff's bound. Let $s_n=(\log n)^{C}$ for a constant $C>1$, say $C=2$ (the configurations used below have up to a constant times $\log n$ points).

**(X) Plentiful small partitions.** There are a family $\Omega$ of *configurations* $\omega$, each consisting of disjoint non-empty sets $P_t$, $t\in X$, and possibly some further auxiliary sets, all disjoint, with union $U_\omega$ of at most $s_n$ points, and events $G_\omega$ such that

- (X1) $G_\omega$ is the intersection of an event determined by the arrows with both ends in $U_\omega$ and an event determined by the arrows with exactly one end in $U_\omega$ that is increasing in those arrows;
- (X2) on $G_\omega\cap D$, the sets $P_t$ together with the central cluster $V\setminus\bigcup_tP_t$ form an $\mathcal F_X$-partition (the auxiliary sets, as in [Theorem 77](077-frame-30191-present.md), lie in the central cluster);
- (X3) the number $W=\sum_{\omega\in\Omega}\mathbf 1[G_\omega]$ satisfies $E[W]\le M_n$ and $P(W\ge c\,M_n)\to1$ for some numbers $M_n>0$ and a constant $c>0$.

**(Y) Partitions that avoid a small set.** For a set $U$ of points let $H_U$ be the event that there are disjoint non-empty sets $Q_u\subseteq V\setminus U$, $u\in Y$, of total size at most $pn/8$, with $Z(Q_u)=\bigcup_{c\in N_u}Q_c$ for every $u\in Y$. Suppose

$$
\delta_n:=\max_{|U|\le s_n}P(\neg H_U)\to0 .
$$

**Lemma 100.** If $\mathcal F_X$ satisfies (X) and $\mathcal F_Y$ satisfies (Y), then $\mathcal F_X\bowtie\mathcal F_Y$ is present. More precisely $P(\text{no }\mathcal F\text{-partition})\le P(\neg D)+P(W<cM_n)+\delta_n/c$.

## Proof

*Step 1: compatible pieces give a partition.* Suppose $D$ holds, $G_\omega$ holds for some $\omega\in\Omega$, and $H_{U_\omega}$ holds with sets $(Q_u)_{u\in Y}$. Put $A=V\setminus(\bigcup_tP_t\cup\bigcup_uQ_u)$. The clusters $P_t$ ($t\in X$), $Q_u$ ($u\in Y$) and $A$ are disjoint and cover $V$; $A$ is non-empty. Check Lemma 38 for $\mathcal F$:

- for $t\in X$: $Z(P_t)=\bigcup_{c\in N_t}P_c$, because by (X2) the $P$'s form an $\mathcal F_X$-partition of $\mathcal G$ and $N_t$ is the same in $\mathcal F$;
- for $u\in Y$: $Z(Q_u)=\bigcup_{c\in N_u}Q_c$ by the definition of $H_{U_\omega}$;
- for the central point: $Z(A)=\emptyset$, because $|V\setminus A|\le s_n+pn/8<pn/2$ (the $Q_u$ lie outside $U_\omega$, so the sets are disjoint) and every point has more than $pn/2$ successors.

So $\mathcal G$ has an $\mathcal F$-partition.

*Step 2: a correlation inequality.* Fix $\omega\in\Omega$ and put $U=U_\omega$. We show

$$
P(G_\omega\wedge\neg H_U)\le P(G_\omega)\,P(\neg H_U). \tag{1}
$$

Split the arrows into three independent groups: those with both ends in $U$ (*inner-$U$*), those with both ends in $V\setminus U$ (*inner-out*), and those with exactly one end in $U$ (*cross*). By (X1), $G_\omega=A_\omega\cap I_\omega$ with $A_\omega$ determined by the inner-$U$ arrows and $I_\omega$ determined by the cross arrows and increasing in them.

$H_U$ is determined by the arrows that end in $V\setminus U$, that is the inner-out arrows and the cross arrows from $U$ to $V\setminus U$. For given sets $Q_u\subseteq V\setminus U$ the conditions $Z(Q_u)=\bigcup_{c\in N_u}Q_c$ say: for points of $V\setminus U$, something about inner-out arrows; for points of $U$ (which lie in no $Q_c$), that they send an arrow into every $Q_u$. So for fixed inner-out arrows, $H_U$ is a union of events that are increasing in the cross arrows, hence increasing in them; $\neg H_U$ is decreasing.

Condition on all inner-$U$ and inner-out arrows. Then $\mathbf 1[A_\omega]$ is fixed, and $I_\omega$ and $\neg H_U$ are an increasing and a decreasing event in the independent cross arrows, so by Harris's inequality

$$
P(I_\omega\wedge\neg H_U\mid\text{inner})\le P(I_\omega\mid\text{inner})\,P(\neg H_U\mid\text{inner})=P(I_\omega)\,P(\neg H_U\mid\text{inner-out}),
$$

because $I_\omega$ does not depend on inner arrows and $\neg H_U$ does not depend on inner-$U$ arrows. Multiply by $\mathbf 1[A_\omega]$, a function of the inner-$U$ arrows, and take expectations; the inner-$U$ and inner-out arrows are independent, so

$$
P(G_\omega\wedge\neg H_U)\le P(A_\omega)\,P(I_\omega)\,P(\neg H_U)=P(G_\omega)\,P(\neg H_U).
$$

*Step 3: counting.* Let $B=\sum_{\omega}\mathbf 1[G_\omega\wedge\neg H_{U_\omega}]$. By (1) and $|U_\omega|\le s_n$, $E[B]\le\delta_nE[W]\le\delta_nM_n$. If $D$ holds, $W\ge cM_n$ and $B<cM_n$, then some $\omega$ has $G_\omega$ and $H_{U_\omega}$, and step 1 gives an $\mathcal F$-partition. Hence, by Markov's inequality,

$$
P(\text{no }\mathcal F\text{-partition})\le P(\neg D)+P(W<cM_n)+P(B\ge cM_n)\le P(\neg D)+P(W<cM_n)+\frac{\delta_n}c\to0 .
$$

**Q.E.D.**

## When the hypotheses hold

**(a) Second-moment frames.** Suppose $\mathcal F$ is proved present by a second moment over configurations as in (X1), (X2), with $E[W]\to\infty$ and $E[W^{2}]\le(1+o(1))E[W]^{2}$, where $\Omega$ is invariant under permutations of $V$ and $P(G_\omega)$ depends only on the sizes of the sets of $\omega$. Then $\mathcal F$ satisfies (X), with $M_n=E[W]$ and $c=\frac12$ (Chebyshev). It also satisfies (Y): let $W^{U}$ count the configurations disjoint from $U$. By symmetry, the configurations that meet $U$ carry at most a fraction $|U|\,s_n/n$ of $E[W]$, so $E[W^{U}]\ge(1-s_n^{2}/n)E[W]$; and $E[(W^{U})^{2}]\le E[W^{2}]$. Hence

$$
P(\neg H_U)\le P(\neg D)+P(W^{U}=0)\le P(\neg D)+\frac{E[(W^{U})^{2}]}{E[W^{U}]^{2}}-1\le P(\neg D)+\frac{1+o(1)}{(1-s_n^{2}/n)^{2}}-1,
$$

uniformly in $|U|\le s_n$ (a configuration disjoint from $U$ with $G_\omega$ and $D$ gives sets as in $H_U$). This applies to frames 30191 and 30639 ([Lemma 103](103-adding-a-source.md), where this is checked), to frame 215 at $p=\tfrac12$ ([Theorem 45](045-frame-215-present.md): the configurations $(S,C,P)$ and the requirements (g1) to (g5) with "$S$ independent" have the form (X1): (g1) and independence concern arrows inside $S\cup C\cup P$; each of (g2), (g3), (g5) splits into requirements for points of $S\cup C\cup P$ (arrows inside) and for points outside, which must send arrows into $S$, $C$, $P$; and (g4) asks $C$ to send arrows to the points outside; all the cross requirements ask for arrows to be present. (X2) is the last paragraph of that proof), and to frames 46973 and 40699 ([Theorem 79](079-mutual-pair-frames-present.md)): there (f) concerns arrows inside the configuration; (d1) to (d4), for points outside it, ask for arrows into the four sets, and (d5) for arrows from $T$ to the points outside, all present; the probability of a configuration depends only on the sizes; $E[W^{2}]\le(1+o(1))E[W]^{2}+O(E[W])$ with $E[W]\to\infty$; and (X2) is the paragraph "A good configuration gives a partition" there.

**(b) Seeds that extend.** [Lemma 101](101-three-joins-present.md) checks (X) and (Y) directly for some frames whose presence proofs are of the kind "a typical seed extends to a partition": frames 5, 11 and 221.

**(c) What is not covered.** Frames that are present only through partitions with a single-point cluster and a host cluster of about $n/2$ points (the anchor construction, [Lemma 10](010-anchor-construction.md), and Theorems 58, 64, 85, 86): there the host cluster cannot be kept away from the other part's clusters, and condition (Y) fails. This is the remaining obstacle to the join conjecture of [axiom-patterns.md](../axiom-patterns.md).

## Remarks

- **Symmetry.** Either part may play either role; one needs (X), the other (Y).
- **Adding a complete point.** The complete two-point frame $C_1$ (one non-central point with a loop) satisfies both (X) and (Y), so $\mathcal F\bowtie C_1$, which is $\mathcal F$ with a point added that has all arrows, is present whenever $\mathcal F$ satisfies (X) or (Y). Proof: let $r=\lceil2L\rceil$. For (X), take as configurations all sets $Q$ of $r$ points and as $G_Q$ the event that every point sends an arrow into $Q$ (arrows from $Q$ into $Q$ are inside, the others are cross arrows, all required present); on $G_Q\cap D$, $Z(Q)=\emptyset$ is all that Lemma 38 asks of $C_1$. With $M_n=\binom nr$, $E[M_n-W]\le M_n\,nq^{r}\le M_n/n$, so $P(W<M_n/2)\le2/n$. For (Y), take any fixed set $Q$ of $r$ points outside $U$; every point sends an arrow into it with probability at least $1-nq^{r}\ge1-1/n$. This is a version of [Lemma 81](081-adding-complete-points.md) with a different hypothesis. *(Added after the check of this lemma; checked only by the author session.)*
- **Oscillating parts** are not covered: (X3) and (Y) are statements about all large $n$.
- *Checked by a second AI session, not reviewed by a person.* It found no error; the converse in the second paragraph needed the proviso on $A$, now added.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct. The direction of monotonicity in step 2 is right: for fixed clusters and fixed inner arrows the only condition on the cross arrows is that every point of $U$ sends an arrow into every $Q_u$, which is increasing, so $H_U$ is a union of increasing events and Harris's inequality applies as used. (X1) was checked requirement by requirement for frames 215, 30191, 30639 and 46973/40699: every cross requirement asks for presence.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S100_bound`, `S100` (`Maths/Statements/S100.lean`, `Maths/Random/S100Harris.lean`), with the bound here; Harris's inequality proved; (X2) only for the non-central points (a weaker hypothesis). **Not verified:** the remark on adding a complete point. No error found. Only the standard axioms; the Lean statement was read by the author.
