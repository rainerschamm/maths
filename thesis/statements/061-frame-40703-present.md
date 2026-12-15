# Theorem 61: Frame 40703 is present

*Formerly Theorem J of eight-frames.md. Range of $p$: every p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

Frame 40703 has loops at all four non-central points; the absent arrows are $y_3\to y_1$, $y_4\to y_2$ and $y_4\to y_3$. So $N_{y_1}=\{y_3\}$, $N_{y_2}=N_{y_3}=\{y_4\}$, $N_{y_4}=\emptyset$. Writing $T,R,P_2,P_1$ for the clusters of $y_4,y_3,y_2,y_1$, a partition needs

$$
Z(T)=\emptyset,\qquad Z(R)=Z(P_2)=T,\qquad Z(P_1)=R .
$$

Without $y_1$ this is frame 319 ([Theorem 41](041-out-seed.md)): $T$ receives an arrow from everybody, and the points that receive no arrow from $T$ are divided between $R$ and $P_2$. The new requirement is that $R$, which receives an arrow from everybody outside $T$, must still leave at least $L$ points that receive no arrow from it. So $R$ has to be slightly smaller than a typical set with that property, and it has to be found inside a set of only $O(L)$ points.

**Theorem 61.** For every fixed $0<p<1$, the probability that a random frame has a 40703-partition tends to $1$.

*Proof.* Fix $K>e^{17/q}$, and fix disjoint sets $\Pi_J$, $\Pi_D$, $\Pi_1$ of $\lfloor n/4\rfloor$ points each and a set $T_0$ as in the proof of [Theorem 36](036-frame-319-present.md).

*Stages 1 to 3* of that proof give a set $T=T_0\cup J$ into which every point sends an arrow, and the set $D$ of points of $\Pi_D$ (outside a small set) that receive no arrow from $T$. With (K3) replaced by $\frac q8(1-q^{j})\,j\ln\frac1q\ge2K+4$, we get $|D|\ge(K+2)L$ outside an event of probability $n^{-c}$. Only arrows ending in $T_0$, arrows from $O(L)$ points into $\Pi_J$, and arrows leaving $T$ into $\Pi_D$ have been looked at.

*Stage 4.* Divide $D$, by the indices of its points, into $D_a$ with at least $KL$ points and $D_b$ with at least $\frac32L$. Put $P_2=D_b$. The arrows into $D$ from points outside $T$ are new. So every point outside $T$ sends an arrow into $P_2$, outside an event of probability $n^{-1/2}$; and by [Lemma 60](060-covering-by-subset.md), applied to $D_a$ and the set $M$ of all points outside $T$, there is a set $R\subseteq D_a$ of $\rho$ points into which every point outside $T$ sends an arrow.

*Stage 5.* The choice of $R$ depended only on arrows ending in $D_a$. Look at the arrows from $R$ into $\Pi_1$ and let $P_1$ be the set of points of $\Pi_1$, outside the small set of stage 1, that receive none. Its size is binomial with mean at least $\frac18nq^{\rho}\ge2L$, so $|P_1|\ge\frac32L$ outside an event of probability $n^{-c}$. The arrows into $P_1$ from points outside $R$ are new, so every point outside $R$ sends an arrow into $P_1$, outside an event of probability $n^{-1/2}$.

*Stage 6.* Let $A$ be the rest. As in stage 5 of [Theorem 36](036-frame-319-present.md), every point sends an arrow into $A$.

*It is a partition.* $Z(T)=\emptyset$ by stage 2. No point of $T$ sends an arrow into $R\cup P_2\subseteq D$, and every other point sends one into $R$ and one into $P_2$ (stage 4): $Z(R)=Z(P_2)=T$. No point of $R$ sends an arrow into $P_1$ and every other point does (stage 5): $Z(P_1)=R$. $Z(A)=\emptyset$. By [Lemma 38](038-set-equations.md) this is a 40703-partition. **Q.E.D.**

**Remarks.**

- The same proof gives any frame with loops everywhere whose absent arrows form a tree directed away from a root: each point is missed by at most one other. Stage 5 is then repeated down the tree, with [Lemma 60](060-covering-by-subset.md) at every point that itself misses others. Only the five-point case is claimed here. (*Added 11 December 2026:* this is carried out for every out-forest, with or without an anchor, in [Theorem 85](085-out-forests.md).)
- This theorem was not simulated. The construction needs $|T|$, $|R|$, $|P_1|$ and $|P_2|$ all near $\log_{1/q}n$ with $T$ and $R$ thinner than typical, and at sizes where an exhaustive search is possible such sets do not exist yet. The constants in the proof are large ($K>e^{34}$ for $p=\tfrac12$).

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$. Precisions: $\Pi_J\setminus R$ has slightly fewer than $n/4$ points, so Lemma 37 is used for $N\ge cn$; $E|D|\ge(1-o(1))(2K+4)L$, still enough; Lemma 60 needs $d\le L^2$, which holds since $|D|=O(L)$; $\rho$ denotes two things.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.s061_present`, `S061_chi` (`Maths/Random/S044F40703.lean`), for every 0 < p < 1, the limit only, by the out-forest construction of [Theorem 85](085-out-forests.md) instead of the stages of Theorem 36. No error found. Only the standard axioms; the Lean statement was read by the author.
