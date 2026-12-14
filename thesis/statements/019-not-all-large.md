# Lemma 19: Not all clusters can be large

*Formerly Lemma B of sparse-frames-proof.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

The setting is that of [Theorem 17](017-sparse-frames.md): $\lambda=\frac{2m+1}{2m+2}$, $k_0=\lceil\lambda L\rceil$, and (S1) says that at least $m+1$ arrows among the $m$ non-central points are absent.

**Lemma 19.** Assume (S1). Let $E_B$ be the event that there are disjoint sets $S_1,\dots,S_m$, each of exactly $k_0$ points, with no arrow from $S_i$ to $S_j$ whenever $y_i\not\to y_j$ (including $i=j$). Then $P(E_B)\le n^{-k_0/2}$.

*Proof.* There are at most $n^{mk_0}$ such tuples. Let $f\ge m+1$ be the number of absent arrows among the non-central points. For a fixed tuple, each absent arrow $y_i\not\to y_j$ forbids $k_0^{2}$ arrows of $\mathcal G$, and these sets of arrows are disjoint for different $(i,j)$. So the tuple is as required with probability $q^{fk_0^{2}}$, and

$$
P(E_B)\le n^{mk_0}q^{fk_0^{2}}=q^{\,k_0(fk_0-mL)}.
$$

Now $fk_0\ge(m+1)\lambda L=\frac{2m+1}{2}L=mL+\frac L2$. Hence $P(E_B)\le q^{k_0L/2}=n^{-k_0/2}$. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for every $p$ and for all $n$, not only large $n$.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S019` (`Maths/Statements/S017.lean`), in a general form (any m' ≤ m index points with at least m'+1 forbidden pairs, as Theorem 50 needs), bound n^{-k_0/2}. No error found. Only the standard axioms; the Lean statement was read by the author.
