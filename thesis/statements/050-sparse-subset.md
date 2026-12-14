# Theorem 50: The sparse-frame theorem for a subset of the points

*Formerly Theorem 2 of sparse-frames-proof.md. Range of $p$: every p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

The proof of [Theorem 17](017-sparse-frames.md) uses its hypothesis (S2) only for one point at a time, and (S1) only for the clusters it is applied to. So it gives more.

**Theorem 50.** Let $\mathcal F$ be a frame with a central point and $m$ non-central points, and let $Y'$ be a non-empty set of $m'$ non-central points such that

- **(S1')** more than $m'$ of the possible arrows among the points of $Y'$ (loops included) are absent, and
- **(S2')** no point of $Y'$ has a host.

Then $\mathcal F$-partitions almost surely do not exist, with the same bound as in [Theorem 17](017-sparse-frames.md); $\lambda$, $k_0$ and the event $E_A$ are as there.

*Proof.* The second part of the proof of [Lemma 18](018-no-small-clusters.md) takes a cluster $P_j$ with fewer than $k_0$ points and produces a host for $y_j$; nothing else about $\mathcal F$ is used. So outside $E_A$, every cluster $P_y$ with $y\in Y'$ has at least $k_0$ points. Choose $S_y\subseteq P_y$ with exactly $k_0$ points for $y\in Y'$. As in [Lemma 19](019-not-all-large.md), the probability that there are $m'$ disjoint sets of $k_0$ points with no arrow from $S_y$ to $S_{y'}$ whenever $y\not\to y'$ is at most

$$
n^{m'k_0}q^{fk_0^{2}}=q^{\,k_0(fk_0-m'L)},
$$

where $f\ge m'+1$ is the number of absent arrows among the points of $Y'$. Now $fk_0\ge(m'+1)\frac{2m+1}{2m+2}L\ge m'L+\frac L2$, because $(m'+1)(2m+1)\ge(2m'+1)(m+1)$ is the same as $m\ge m'$. So the probability is at most $n^{-k_0/2}$. **Q.E.D.**

[Theorem 17](017-sparse-frames.md) is the case $Y'=$ all non-central points. The subset version allows the frame to have hosts, as long as some set of points without hosts is already too sparse. It adds nothing at three and four points, and settles 9 further five-point frames ([five-point-frames.md](../five-point-frames.md)).

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for every fixed $p$. "No point of $Y'$ has a host" is read with hosts anywhere in the frame, relative to all $m$ non-central points, as the proof and `CentralFrames.sparseSubset` do; the rule tests exactly (S1′) and (S2′).
- *Lean: verified, with the explicit bound (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S050_bound`, `S050` (`Maths/Statements/S017.lean`). No error found; "non-empty Y'" follows from (S1'). Only the standard axioms; the Lean statement was read by the author.
