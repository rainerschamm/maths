# Lemma 9: Transfer down: a frame that maps onto an absent frame is absent

*Formerly Lemma 1 of four-point-frames.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Lemma 9.** *If $\mathcal F$ maps p-morphically onto $\mathcal F'$, and $\mathcal F'$-partitions almost surely do not exist, then $\mathcal F$-partitions almost surely do not exist. Moreover $\chi_{\mathcal F'}\models\chi_{\mathcal F}$.*

*Proof.* If $g:\mathcal G\to\mathcal F$ and $h:\mathcal F\to\mathcal F'$ are onto p-morphisms, so is $h\circ g$. So every frame with an $\mathcal F$-partition also has an $\mathcal F'$-partition, and $P(\mathcal F\text{-partition})\le P(\mathcal F'\text{-partition})\to 0$. The second claim is Theorem 3.34. **Q.E.D.**

Two facts make this easy to use.

- **Images stay central.** If $x$ is central in $\mathcal F$ and $h$ is onto, then $h(x)$ is central in $\mathcal F'$ by the forth condition. So only smaller frames *with a central point* need to be checked.
- **The kernel result is a special case.** A frame with a central point has a kernel exactly when it maps onto the 2-point frame $F_2$ (the remarks to [Theorem 3](003-frames-with-kernel.md)).

The second half of the lemma matters for the axiomatisation programme. **A frame settled by transfer gives no new axiom**, because its $\chi_{\mathcal F}$ already follows from a smaller frame's formula. Conversely, an absent frame with no smaller absent image gives an axiom that is independent of all the others ([Corollary 12](012-minimal-absent-frames.md)).
