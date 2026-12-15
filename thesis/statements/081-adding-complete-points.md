# Lemma 81: Adding points that have all arrows

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for frames with six and more points. [Index and notation](README.md).*

Call a non-central point of a frame **complete** if it has a loop and arrows to and from every other point. A complete point looks like the central point. For a frame $\mathcal F$ let $\mathcal F^{+r}$ be $\mathcal F$ with $r$ further complete points $b_1,\dots,b_r$.

Two things are immediate. First, sending the new points to the central point is a p-morphism from $\mathcal F^{+r}$ onto $\mathcal F$. So a frame with an $\mathcal F^{+r}$-partition has an $\mathcal F$-partition, and if $\mathcal F$ is absent then so is $\mathcal F^{+r}$ ([Lemma 9](009-transfer-down.md)). Second, the converse needs an argument, because the central cluster has to be divided into $r+1$ parts each of which receives an arrow from every point. The lemma gives a condition under which that is possible.

**Lemma 81.** Fix $r\ge1$ and, before looking at any arrow, a division of the $n$ points into blocks $W_0,\dots,W_r$ of at least $\lfloor n/(r+1)\rfloor$ points. Let $D_r$ be the event that every point has more than $\frac{pn}{2(r+1)}$ successors in every block. Then $P(D_r)\to1$, and on $D_r$ the following holds: if the frame has an $\mathcal F$-partition whose non-central clusters have together at most $\frac{pn}{2(r+1)}$ points, then it has an $\mathcal F^{+r}$-partition.

*Proof.* The number of successors of a point in a block is binomial with mean at least $p\lfloor n/(r+1)\rfloor$, so by Chernoff's bound $P(\neg D_r)\le n(r+1)e^{-cn}$ for a constant $c=c(p,r)>0$.

Let $(P_y)$ be an $\mathcal F$-partition with central cluster $A$, as in the lemma. Put $A'=A\cap W_0$ and $P_{b_i}=A\cap W_i$, and keep the other clusters. Each of the sets $A\cap W_i$ is $W_i$ less at most $\frac{pn}{2(r+1)}$ points, so on $D_r$ every point sends an arrow into it; in particular it is not empty. We check [Lemma 38](038-set-equations.md) for $\mathcal F^{+r}$. For an old non-central point $t$ the set $N_t$ is the same in both frames, because the new points have arrows to $t$; and the clusters $P_c$, $c\in N_t$, are unchanged. So $Z(P_t)=\bigcup_{c\in N_t}P_c$ still holds. For the central point and for the new points $N=\emptyset$, and $Z(A')=Z(P_{b_i})=\emptyset$ by what was just said. **Q.E.D.**

## Remarks and checks

- **Why a condition on the sizes.** A partition in which the central cluster is small, or is a set that some point reaches only through one or two arrows, cannot be divided in this way. In all the second-moment proofs of this collection the non-central clusters have $O(\log n)$ points, or at most $n^{1-\delta}$, so the condition holds. The anchor construction ([Lemma 10](010-anchor-construction.md)) and the seed theorems produce partitions with several large clusters; their hypotheses already allow complete points, which simply become further large clusters.
- **Oscillating frames.** If $\mathcal F$ is oscillating and its partitions at the good sizes satisfy the condition, then $\mathcal F^{+r}$ is oscillating: at the other sizes it has no partition because $\mathcal F$ has none.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S081`, `S081_of_littleO`, `s081_mapsOnto_plus` (`Maths/Statements/S081.lean`, `Maths/Random/S081Tail.lean`), for every 0 < p ≤ 1; exponential-moment tails instead of Chernoff (other constants). No error found. Only the standard axioms; the Lean statement was read by the author.
