# Lemma 51: Partitions of frames of type E give suitable sets

*Formerly Lemma 1 of second-moment-theorem.md. Range of $p$: not about p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Definition.** A frame with a central point is of **type E** if its non-central points are $c$, $s$, $t$ and $r\ge0$ further points $b_1,\dots,b_r$, and the only absent arrows among the non-central points are

$$
c\to s,\qquad c\to t,\qquad s\to s .
$$

So $c$ and $t$ have loops, $s$ has none, and the points $b_i$ have all arrows. Frame 215 is the case $r=0$ (with $c=y_2$, $s=y_3$, $t=y_1$). The five-point frame 30207 is the case $r=1$.

In the language of [Lemma 38](038-set-equations.md): $N_s=\{c,s\}$, $N_t=\{c\}$, and $N_y=\emptyset$ for every other point. A partition is therefore a cover with

$$
P_s\text{ independent},\qquad Z(P_s)=P_c\cup P_s,\qquad Z(P_t)=P_c,\qquad Z(P_y)=\emptyset\ \text{ for all other }y .
$$

As in [Lemma 29](029-frame-215-determined.md), call an independent set $S$ **suitable** if, with $C=Z(S)\setminus S$ and $P$ the set of points outside $S\cup C$ that receive no arrow from $C$: $C$ is non-empty, every point sends an arrow into $C$, and every point outside $C$ sends an arrow into $P$. Let $Y_n$ be the number of suitable sets.

**Lemma 51.** If a frame has a partition for a frame of type E, then $P_s$ is suitable, with $C=P_c$ and $P_t\subseteq P$.

*Proof.* As [Lemma 29](029-frame-215-determined.md) (1). The points of the clusters $A$, $P_t$ and $P_{b_i}$ send an arrow into $P_s$, those of $P_c$ and $P_s$ do not; every point sends an arrow into $P_c$; no point of $P_c$ sends an arrow into $P_t$; and every point outside $P_c$ sends one into $P_t$. **Q.E.D.**

So $P(\text{partition})\le E[Y_n]$ for every frame of type E, with $E[Y_n]$ given by [Proposition 30](030-frame-215-expectation.md) (whose proof does not use $q=\tfrac12$).

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S052.S051`, `S051_prob` (`Maths/Statements/S052.lean`). No error found. Only the standard axioms; the Lean statement was read by the author.
