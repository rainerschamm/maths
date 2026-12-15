# Proposition 167: Images are quotients by congruences

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. From the inspection of the axiom frames ([axiom-patterns.md](../axiom-patterns.md)). [Index and notation](README.md).*

Throughout, $\mathcal F$ is a finite frame with a central point $x$ and non-central points $y_1,\dots,y_k$. An **axiom frame** is a minimal absent frame: absent, and with no smaller absent p-morphic image ([Corollary 12](012-minimal-absent-frames.md)). The **absent graph** has the arcs $y_i\not\to y_j$, $i\ne j$.

A **congruence** of $\mathcal F$ is a division of its points into blocks $A\ni x$, $B_1,\dots,B_r$ such that for any two blocks $B,C$ (equal or not) either every point of $B$ has an arrow into $C$ or none has. The **quotient** $\mathcal F/\theta$ has the blocks as points and an arrow $B\to C$ in the first case. A congruence is *proper* if it has at least two blocks and fewer blocks than $\mathcal F$ has points.

**Proposition 167.** (a) The onto p-morphic images of $\mathcal F$ are, up to isomorphism, the quotients by its congruences; the block $A$ is the central point of the quotient.

(b) A division into blocks $A\ni x$, $B_1,\dots,B_r$ is a congruence iff (i) every point of $A$ has an arrow into every $B_j$, and (ii) for all $i,j$ either every point of $B_i$ has an arrow into $B_j$ or none has.

(c) For a non-central block $C$ let $M(C)$ be the set of points that have no arrow into $C$. In a congruence, $M(C)$ is a union of non-central blocks.

(d) $\mathcal F$ is an axiom frame iff it is absent and no quotient by a proper congruence is absent.

*Proof.* (a) Given an onto p-morphism $h$, take its fibres as blocks. If $u$ has an arrow into the fibre of $c$, then $h(u)\to c$ by forth, and then every $u'$ with $h(u')=h(u)$ has an arrow into the fibre of $c$ by back. So the fibres form a congruence and $h$ induces an isomorphism from the quotient. Conversely the quotient map of a congruence satisfies forth by the definition of the arrows of the quotient and back by the "every point" clause. The block of $x$ has arrows to and from every block and a loop.

(b) Every point has an arrow to $x$, hence into $A$, so the condition is automatic for the target $A$. For the source $A$ and a target $B_j$: $x$ has an arrow into $B_j$, so the alternative "none" is excluded, which is (i). The remaining pairs are (ii).

(c) By the definition, a block lies inside $M(C)$ or is disjoint from it, and $A$ is disjoint from it by (b)(i).

(d) is Corollary 12 with (a); the quotient with one block is the single reflexive point, which is present (Lemma 10 with $S=\emptyset$), hence not absent. **Q.E.D.**

This is what `CentralFrames.absentQuotient` enumerates. Two special cases are used in the repository already: collapsing a set $T$ into $x$ is a congruence iff no arc of the absent graph leaves $T$ (the proof of [Theorem 102](102-initial-components.md) is the case where the complement of $T$ is an initial component); a division into $A$ and one block $C$ is a congruence iff every point of $A$ has an arrow into $C$ and either every point of $C$ has an arrow into $C$ (the quotient is the complete two-point frame) or $C$ has no arrows inside ($C$ is a kernel and the quotient is $K_2$).

**Corollary (necessary conditions, proved).** In an axiom frame with $k\ge2$:

1. there is no kernel;
2. for every non-empty proper set $U$ of non-central points that no arc of the absent graph enters from outside, the frame $\mathcal F_U$ (the central point with $U$) is not absent; in particular it has a sink (Theorem 99) and every initial component of its absent graph is a single sink (Theorem 102);
3. if two non-central points $y,y'$ have the same arrows to every third non-central point, and $y$ has an arrow into $\{y,y'\}$ iff $y'$ has, then the frame in which $y$ and $y'$ are merged is not absent.

These are necessary, not sufficient: see Proposition 170 for how far they are from sufficient.

## Remarks

- Checked by a second AI session, not reviewed by a person. Correct: (a) to (d), the two special cases, and the three necessary conditions of the corollary.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S167a_image`, `S167a_quotient`, `S167b`, `S167c`, `S167d`, `S167d_axiom`, `S167_collapse`, `S167_twoBlocks`, `S167_cor1`–`S167_cor3` (`Maths/Statements/S167.lean`). The second special case (A and one block C) needs C non-empty, left implicit here. **Not formalised:** the clause about initial components ([Theorem 102](102-initial-components.md)). No error found. Only the standard axioms; the Lean statement was read by the author.
