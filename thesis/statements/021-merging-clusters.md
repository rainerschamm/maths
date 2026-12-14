# Lemma 21: Merging clusters

*Formerly Lemma 1 of host-frames-proof.md. Range of $p$: not about p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Lemma 21.** Let $(A,P_1,\dots,P_m)$ be an $\mathcal F$-partition of $\mathcal G$, and let $S,T$ be sets of points of $\mathcal F$.

1. If $\mathcal F$ has no arrow from a point of $S$ to a point of $T$, then $\mathcal G$ has no arrow from $P_S$ to $P_T$.
2. If every point of $S$ has an arrow in $\mathcal F$ to some point of $T$, then every point of $P_S$ has a successor in $P_T$.

*Proof.* Both are immediate from the definition of an $\mathcal F$-partition: an absent arrow $s\not\to t$ forbids all arrows from the cluster of $s$ to the cluster of $t$, and a present arrow $s\to t$ gives every point of the cluster of $s$ a successor in the cluster of $t$. **Q.E.D.**

So unions of clusters inherit some conditions. If the conditions inherited by two unions $P_S$, $P_T$ almost surely cannot be met by any two sets of points, then $\mathcal F$ is absent. This is weaker than a p-morphism onto a smaller frame ([Lemma 9](009-transfer-down.md)), because only some of the conditions have to carry over.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S021_one`, `S021_two` (`Maths/Statements/S021.lean`); surjectivity is not needed. No error found. Only the standard axioms; the Lean statement was read by the author.
