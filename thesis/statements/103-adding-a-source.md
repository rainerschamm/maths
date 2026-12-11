# Lemma 103 and Theorem 103: Adding a source

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: Lemma 103 every p; Theorem 103 p = 1/2. First needed for [axiom-patterns.md](../axiom-patterns.md). [Index and notation](README.md).*

A **source** of a frame with a central point is a non-central point with arrows to every point. Let $\mathcal F'$ be a frame with a central point and $t$ one of its non-central points. Let $\mathcal F=\mathcal F'+_t s$ be $\mathcal F'$ with a new point $s$ that has a loop, arrows to every point, and arrows from every point except $t$. Then $N_s=\{t\}$, and for every other point $u$ the set $N_u$ is the same in $\mathcal F$ as in $\mathcal F'$, because $s$ has an arrow to $u$. So an $\mathcal F$-partition is an $\mathcal F'$-partition together with a set $P_s$ taken from its central cluster such that $Z(P_s)=P_t$, provided the rest of the central cluster is non-empty and receives an arrow from every point.

Collapsing $s$ into the central point is an onto p-morphism $\mathcal F\to\mathcal F'$ ([Theorem 102](102-initial-components.md), remarks); so if $\mathcal F'$ is absent, so is $\mathcal F$. The lemma gives a condition for the other direction. Notation as in [Lemma 100](100-join-lemma.md): $V$, $L=\log_{1/q}n$, $s_n=(\log n)^{2}$, the event $D$ (every point has more than $pn/2$ successors), configurations and condition (X).

**Lemma 103.** Suppose $\mathcal F'$ satisfies (X), with configurations $\omega=(P_u)_u$ and events $G_\omega$, and in addition:

- (S1) for all large $n$, in every configuration the cluster $P_t$ has $k_t$ points with $(1+\delta)L\le nq^{k_t}\le s_n$, for a constant $\delta>0$;
- (S2) $G_\omega$ does not depend on the arrows from $P_t$ to points outside $U_\omega$.

Then $\mathcal F'+_t s$ is present.

*Proof.* Fix $\omega$ and write $U=U_\omega$. Let $R$ be the set of points outside $U$ that receive no arrow from $P_t$, and let $K_\omega$ be the event that $(1+\frac\delta2)L\le|R|\le2s_n$ and that every point outside $P_t$ sends an arrow into $R$.

*$K_\omega$ gives a partition.* On $G_\omega\cap K_\omega\cap D$ put $P_s=R$ and let $A$ be the set of points in no $P_u$ and not in $R$ (it contains the auxiliary sets of $\omega$). The sets $P_u$ satisfy their conditions of [Lemma 38](038-set-equations.md) because $\omega$ gives an $\mathcal F'$-partition whose central cluster contains $R$ (X2). $Z(P_s)=P_t$: the points of $P_t$ send no arrow into $R$ by its definition, and every other point sends one by $K_\omega$. $Z(A)=\emptyset$ by $D$, as $|U\cup R|<pn/2$. So this is an $\mathcal F$-partition.

*$K_\omega$ is likely given $G_\omega$.* Split the arrows into: the arrows from $P_t$ to $V\setminus U$ (group 1); the other arrows with exactly one end in $U$ (group 2); the arrows inside $U$ (group 3); and the arrows inside $V\setminus U$ (group 4). By (X1) and (S2), $G_\omega$ is the intersection of an event on group 3 and an event on group 2 that is increasing. $R$ is determined by group 1.

- Each point of $V\setminus U$ lies in $R$ independently with probability $q^{k_t}$, so $|R|$ is binomial with mean between $(1+\delta)(1-o(1))L$ and $s_n$. By Chernoff's bound the size condition fails with probability at most $e^{-c_\delta L}+e^{-s_n/3}$, independently of $G_\omega$.
- Given $R$, a point of $V\setminus(U\cup R)$ or of $R$ sends no arrow into $R$ with probability $q^{|R|}\le n^{-1-\delta/2}$, through arrows of group 4, which are independent of $G_\omega$ and of group 1. Over all such points this fails with probability at most $n^{-\delta/2}$.
- A point $z$ of $U\setminus P_t$ (in a cluster or an auxiliary set) sends no arrow into $R$: this is a decreasing event in the group-2 arrows from $z$ to $R$. Condition on groups 1, 3 and 4. Then $G_\omega$ is increasing in group 2, and by Harris's inequality the conditional probability of $G_\omega$ and "$z$ misses $R$" is at most the product; the second factor is $q^{|R|}$. Over the at most $s_n$ points of $U$ this adds at most $s_nn^{-1-\delta/2}$.

So $P(G_\omega\wedge\neg K_\omega)\le\varepsilon_n\,P(G_\omega)$ with $\varepsilon_n=e^{-c_\delta L}+e^{-s_n/3}+n^{-\delta/2}+s_nn^{-1-\delta/2}\to0$, uniformly in $\omega$.

*Counting.* Let $B=\sum_\omega\mathbf 1[G_\omega\wedge\neg K_\omega]$; then $E[B]\le\varepsilon_nM_n$. If $D$ holds, $W\ge cM_n$ and $B<cM_n$, some $\omega$ has $G_\omega\wedge K_\omega$, and $\mathcal G$ has an $\mathcal F$-partition. So $P(\text{no partition})\le P(\neg D)+P(W<cM_n)+\varepsilon_n/c\to0$. **Q.E.D.**

## Which clusters qualify

The second-moment proofs satisfy (X) by [Lemma 100](100-join-lemma.md) (a): for 215, 40699 and 46973 this is checked there; for 30191 (Theorem 77, with the auxiliary set $Q$ and with "$S$ independent" added to $G_\omega$) and 30639 (Theorem 62) all requirements that involve arrows with one end in the configuration ask for arrows to be present, and the paragraph "a good configuration gives a partition" of each proof is (X2). (S1) and (S2) then have to be read off the configurations. Below, $nq^{k_t}$ is written with the letters of the cited proofs ($U$, $\gamma L$, $\varsigma$, $\Lambda$ there are numbers, not the set $U_\omega$).

| Frame $\mathcal F'$ | Proof | Qualifying $t$ | $nq^{k_t}$ | Why (S2) holds |
|---|---|---|---|---|
| 215 | [Theorem 45](045-frame-215-present.md) | the seed $S$ ($y_3$) | $U\in(\sqrt2L,2\sqrt2L]$ | (g1) to (g5) never ask $S$ to send arrows outside |
| 30191 | [Theorem 77](077-frame-30191-present.md) | the seed $S$ ($y_4$) | $U\in(\sqrt2L,2\sqrt2L]$ | (g1) to (g6): arrows out of $C$ and $P$ only |
| 30639 | [Theorem 62](062-frames-30639-16239-present.md) | the seed $S$ (the point without a loop) | $\gamma L\in(\sqrt2L,2\sqrt2L]$ | only $B$ must send arrows to $O$ |
| 40699, 46973 | [Theorem 79](079-mutual-pair-frames-present.md) | the cluster $Q$ ($q'$) | $\varsigma\in(\sqrt2L,2\sqrt2L]$ | only $T$ must send arrows to $O$ (type B) |
| frame 5 | [Lemma 101](101-three-joins-present.md) | the seed $S$ ($y_2$) | $\Lambda\in(2L,2L/q]$ | the conditions never ask $S$ to send arrows outside |

The other clusters do not qualify: their $nq^{k}$ can be below $L$ (for example $\mu\le L$, $\lambda\le L/\sqrt2$, $\nu\le1$ in Theorem 77), or the proof requires them to send arrows to all outside points (the cluster $B$ of 30639, $P$ of 30191, $T$ of 40699, and the seed of 16239, from which every outside point must receive an arrow).

**Theorem 103.** Let $p=\tfrac12$. The six-point classes 8370143, 8372063, 20446687 and 20446717 are present.

*Proof.* Each has a source missed by exactly one point, and collapsing that source gives a qualifying frame from the table, with the misser in the qualifying role:

| Class | Absent arrows | Source, misser | Collapsed frame | Role of the misser |
|---|---|---|---|---|
| 8370143 | 21 32 35 54 55 | $y_4$, $y_5$ | 30191 | the seed $S$ |
| 8372063 | 21 23 35 54 55 | $y_4$, $y_5$ | 30639 | the seed $S$ |
| 20446687 | 21 25 45 53 54 | $y_3$, $y_5$ | 40699 | the cluster $Q$ |
| 20446717 | 12 25 45 53 54 | $y_3$, $y_5$ | 46973 | the cluster $Q$ |

(The roles are found by an explicit isomorphism with the frames of the theorems; `CentralFrames.sourceAdded`.) Lemma 103 applies. **Q.E.D.**

**Checks.** The rule also applies to two smaller frames, both already known to be present: frame 123 is frame 5 with a source missed by its seed (present by the anchor construction), and frame 16239 is frame 215 with a source missed by its seed (present by [Theorem 62](062-frames-30639-16239-present.md)). The first three six-point classes are host-free; the fourth has a host.

*Added 11 December 2026:* the four classes of the theorem also satisfy later computer-checked criteria with independent proofs: two satisfy Theorems [184](184-plain-determined-schemes.md) to [187](187-tiny-hosted-points.md) (the classifier predicate `DeterminedSchemes.present`) and two [Theorem 191](191-determined-schemes-with-a-pair-root.md) (`DeterminedSchemes.theorem191`). The rule `sourceAdded` comes before those, so they keep the status SOURCE by this theorem. Lemma 103 itself is a general tool and is not replaced.

## Remarks

- **Of the 22 host-free open six-point classes** (three are settled here), every one has a source missed by exactly one point ([axiom-patterns.md](../axiom-patterns.md), section 4). For these three the misser plays a qualifying role. For the others it plays a role whose cluster is too large (the cluster $D$, $P$, $T$, $V$ or $R$ of a second-moment proof, or a non-seed of 30639 or 16239), or the collapsed frame is present only through an anchor or a chain construction. In 15 of the 19 that remain open, every source with a single misser is missed by a sink; the cluster of a sink must be reached by every point, so it has at least $L-2\log_{1/q}L$ points and leaves at most about $L^{2}$ points that receive no arrow from it, too few for the argument when the cluster has $L$ or more points. (*Added 11 December 2026:* none of these classes is open now; the six-point classification has no open class ([six-point-frames.md](../six-point-frames.md)).)
- **Relation to joins.** If $t$ had an arrow to $s$ as well, $s$ would be a complete point and $\mathcal F'+_ts$ would be a join with $C_1$ ([Lemma 100](100-join-lemma.md), remark). Here the single missing arrow $t\not\to s$ ties the new cluster to $P_t$.
- **A second proof for frame 16239.** Frame 16239 is frame 215 with a source missed by its seed, so Lemma 103 gives an independent proof of the 16239 half of [Theorem 62](062-frames-30639-16239-present.md); the new cluster $R$ is the set $Q$ of that proof.
- *Checked by a second AI session, not reviewed by a person.* It found no error, confirmed the table against the cited proofs and the four classes by explicit isomorphisms.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the three bullets (Harris's inequality in the right direction), the partition step, (S1) and (S2) against the definitions in Theorems 45, 77, 62 and 79, and the four classes.
