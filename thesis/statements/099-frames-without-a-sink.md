# Theorem 99: Frames without a sink are absent

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for [axiom-patterns.md](../axiom-patterns.md). [Index and notation](README.md).*

Call a non-central point $s$ of a frame with a central point a **sink** if every non-central point, $s$ itself included, has an arrow to $s$. (So a sink has a loop, and nothing among the non-central points misses it. The central point always has arrows to $s$.)

**Theorem 99.** Let $\mathcal F$ be a finite frame with a central point and at least one non-central point. If $\mathcal F$ has no sink, then $\mathcal F$ is absent, for every fixed $0<p<1$. Equivalently: every such frame that is not absent has a sink.

**Corollary.** If $\mathcal F$ is an irredundant axiom frame (absent, with no smaller absent p-morphic image) with at least two non-central points and no sink, then its absent graph (the absent arrows $y_i\not\to y_j$, $i\ne j$) is strongly connected.

*Proof.* Let $y_1,\dots,y_k$ be the non-central points, $k\ge1$. Call $y$ a *receiver* if every non-central point other than $y$ has an arrow to $y$. A sink is a receiver with a loop.

*Case A: there is a receiver $y$.* It is not a sink, so $y$ has no loop. Then the map that sends $y$ to the non-central point of the kernel frame $K_2$ and every other point to its central point is an onto p-morphism. Forth: an arrow into $y$ goes to an arrow into the point of $K_2$ from the central point; $y$ has no loop; every other arrow goes to an arrow that ends at the central point, which receives arrows from both points of $K_2$. Back: a point other than $y$ has an arrow to $y$ (if it is non-central, because $y$ is a receiver; the central point has all arrows) and an arrow to the central point; $y$ has an arrow to the central point. So $\mathcal F$ maps onto $K_2$, which is absent for every $p$ ([Theorem 3](003-frames-with-kernel.md)), and $\mathcal F$ is absent by [Lemma 9](009-transfer-down.md). (In other words, $\{y\}$ is a kernel, so Theorem 3 applies directly; this also covers $k=1$.)

*Case B: there is no receiver.* Then $k\ge2$, and every $y_i$ has an absent arrow $z\to y_i$ from some non-central $z\ne y_i$. These are $k$ different absent arrows (their heads differ).

- *No host.* A host $c$ for some point has all arrows from the non-central points to $c$ present, so it would be a receiver.
- *If at least $k+1$ arrows among the non-central points are absent* (loops included), the sparse-frame theorem ([Theorem 17](017-sparse-frames.md)) applies: (S1) holds, and (S2) is the previous point.
- *Otherwise* exactly $k$ arrows are absent: no loop is absent, and every $y_i$ has exactly one absent incoming arrow, from a point $\alpha(y_i)\ne y_i$. Following $\alpha$ backwards from any point must return, so there is a cycle $z_1,\dots,z_\ell$, $\ell\ge2$, with $z_i\not\to z_{i+1}$ (indices mod $\ell$), and every point other than $z_i$'s predecessor has an arrow to $z_i$.
  - If $\ell\ge3$, the critical-cycle theorem ([Theorem 27](027-critical-cycles.md)) applies to $z_1,\dots,z_\ell$: (C1) no $z_i$ has a host; (C2) every other point has an arrow to every $z_i$; (C3) $z_i\not\to z_{i+1}$.
  - If $\ell=2$, then $z_1\not\to z_2$, $z_2\not\to z_1$, both have loops, and every other point has arrows to both. Sending $z_1,z_2$ to the two non-central points of $K_9$ (loops, no arrows between them) and every other point to the central point is an onto p-morphism (the same checks as in case A). So $\mathcal F$ maps onto $K_9$, which is absent for every $p$ ([Theorem 7](007-k9-absent.md)), and $\mathcal F$ is absent by Lemma 9.

**Q.E.D.**

*Proof of the corollary.* Let $k\ge2$. A receiver without a loop would make $\mathcal F$ map onto the smaller absent frame $K_2$ (case A), so there is no receiver: every point of the absent graph $D$ has an incoming arc. Suppose $D$ is not strongly connected, and let $C$ be a strong component of $D$ without incoming arcs from outside $C$ (one exists in every digraph); $C$ is a proper subset. Let $\mathcal F_C$ be the frame with the central point and the points of $C$. Sending every point outside $C$ to the central point is an onto p-morphism $\mathcal F\to\mathcal F_C$: forth is clear, since the central point receives arrows from and sends arrows to everything; back holds because a point $w\notin C$ has arrows to every point of $C$ (no arc of $D$ enters $C$ from outside) and to the central point. If $|C|=1$, $C=\{c\}$ has no incoming arc at all, contradicting the first sentence. If $|C|\ge2$, $\mathcal F_C$ has no receiver ($C$ is strongly connected), hence no sink, so it is absent by the theorem, and it is smaller than $\mathcal F$; so $\mathcal F$ is not irredundant. **Q.E.D.**

## Remarks

- **How much it covers** ($p=\tfrac12$, classes of frames with a central point):

| Non-central points | Frames without a sink | Of all classes | Irredundant axiom frames without a sink |
|---|---|---|---|
| 1 | 1 | 1 of 2 | 1 of 1 |
| 2 | 6 | 6 of 10 | 2 of 2 |
| 3 | 70 | 70 of 104 | 12 of 22 |
| 4 | 2,340 | 2,340 of 3,044 | 284 of 408 |
| 5 | 248,436 | 248,436 of 291,968 | 26,761 of 31,403 |

  All of these were already classified absent by the rules of the classifier (by a kernel, by transfer, by the sparse-frame theorem, by critical cycles, or as $K_5$, $K_9$); the theorem gives one uniform reason. Among labelled frames the share without a sink tends to $1$ as the number of points grows, since a given point is a sink only if all $k$ arrows into it among the non-central points are present; for classes the same holds because almost all frames have no symmetry.
- **Which step of the proof applies,** checked by machine for every class without a sink: with $k=1,\dots,5$ non-central points, case A in 1, 3, 26, 576 and 38,186 classes; the sparse-frame theorem in 0, 2, 42, 1,758 and 210,237; a critical cycle in 0, 0, 1, 2 and 6 (in 6 of these the cycle does not contain all points); $K_9$ in 0, 1, 1, 4 and 7.
- **A stronger form.** [Theorem 102](102-initial-components.md): it is enough that one initial strong component of the absent graph is not a single sink.
- **The asymmetry.** The mirror condition fails: there are present frames in which every non-central point misses some other non-central point (for example the anchor frames 91 and 347 with three non-central points). That is because p-morphisms look forwards: a cluster that every point must reach is costly, while a cluster from which some arrows are missing is cheap.
- **Special cases.** Frames with at least two non-central points whose absent graph is strongly connected have no receiver, so they are covered. This contains the cycle frames $C_r$, $K_9$, and the critical cycles whose absent graph is strongly connected (not all critical cycles: a fourth point with all arrows is a sink).
- **Where the axioms are.** Irredundant axiom frames without a sink and with at least two non-central points have a strongly connected absent graph (the corollary); for five non-central points that is 26,761 frames, exactly the axiom frames with a strongly connected absent graph. The remaining axiom frames, 4,642 of the 31,403 with five non-central points, all have one or more sinks. [axiom-patterns.md](../axiom-patterns.md) has more.
- *Checked against the classification:* every class with at most five non-central points that has no sink is classified absent (a unit test in `CentralFramesTest`). *Proof checked by a second AI session (by hand and by checking the step used for every class), not reviewed by a person.* The corollary was added afterwards.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: both cases and the corollary.
- *Lean: verified, limit only (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S099` (`Maths/Statements/S099.lean`, analysis in `Maths/Random/S099Sum.lean`), for every 0 < p < 1. The three critical sub-cases of the proof (a receiver without a loop, K_9, critical cycles) are all "the frame maps onto some Z_ℓ", so the Lean proof rests on Theorem 173 and the sparse-frame argument (proved inside) and not on Theorems 3, 7, 27. **Not verified:** rates; the corollary on axiom frames. Only the standard axioms; the Lean statement was read by the author. No error found.
- *Lean: the counts for one to three points (26 December 2026)* (`Maths/Statements/S020Table.lean`; theorem `S099_counts`): 1, 6 and 70 classes without a sink. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
