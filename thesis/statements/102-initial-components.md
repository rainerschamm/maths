# Theorem 102: The initial components of the absent graph

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for [axiom-patterns.md](../axiom-patterns.md). [Index and notation](README.md).*

Let $\mathcal F$ be a frame with a central point $x$ and non-central points $y_1,\dots,y_k$, $k\ge1$. Its **absent graph** $D$ is the digraph on $y_1,\dots,y_k$ whose arcs are the absent arrows $y_i\not\to y_j$, $i\ne j$. A strong component $C$ of $D$ is **initial** if no arc of $D$ enters $C$ from outside, and **terminal** if no arc leaves it. A **sink** is a non-central point to which every non-central point, itself included, has an arrow; a **source** is a non-central point that has an arrow to every non-central point, itself included.

**Theorem 102.** If some initial strong component of the absent graph of $\mathcal F$ is not a single sink, then $\mathcal F$ is absent, for every $0<p<1$. Equivalently: in a frame that is not absent, every initial strong component of the absent graph is a single sink.

*Proof.* Let $C$ be an initial component that is not a single sink, and let $\mathcal F_C$ be the frame with the central point and the points of $C$. Sending every non-central point outside $C$ to the central point is an onto p-morphism $\mathcal F\to\mathcal F_C$. Forth: arrows within $C$ are kept, and every other arrow goes to an arrow from or to the central point, which has all arrows. Back: a point $w\notin C$ (central or not) has an arrow to every point of $C$, because no arc of $D$ enters $C$ from outside, and an arrow to $x$; a point of $C$ has its arrows within $C$ and an arrow to $x$.

If $|C|\ge2$, every point of $C$ has an absent arrow from another point of $C$ ($C$ is strongly connected), so no non-central point of $\mathcal F_C$ receives arrows from all non-central points: $\mathcal F_C$ has no sink and is absent by [Theorem 99](099-frames-without-a-sink.md). If $C=\{c\}$, then $c$ has no absent arrow from any other non-central point; as $c$ is not a sink, it has no loop, and $\mathcal F_C$ is the kernel frame $K_2$, which is absent ([Theorem 3](003-frames-with-kernel.md)). In both cases $\mathcal F$ is absent by [Lemma 9](009-transfer-down.md). **Q.E.D.**

Every digraph has an initial strong component; if $\mathcal F$ has no sink, none of them is a single sink. So Theorem 102 contains the statement of Theorem 99 (its proof uses Theorem 99, so it strengthens it rather than reproving it).

**Corollary (converses).** The *converse* $\mathcal F^{-1}$ reverses all arrows. Its absent graph is $D$ reversed, so its initial components are the terminal components of $D$, and its sinks are the sources of $\mathcal F$. Hence: if some terminal strong component of $D$ is not a single source (in particular, if $\mathcal F$ has no source), then $\mathcal F^{-1}$ is absent.

## Remarks

- **How much more it covers** than Theorem 99 (classes with a central point, $p=\tfrac12$):

| Non-central points | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| covered by Theorem 102 | 1 | 7 | 81 | 2,535 | 256,865 |
| covered by Theorem 99 (no sink) | 1 | 6 | 70 | 2,340 | 248,436 |

  All of them were classified absent before, by other rules.
- **The converse observation** of [axiom-patterns.md](../axiom-patterns.md): the converse of every axiom frame with at most five non-central points is absent. The corollary explains this for 1, 2, 20, 394 and 31,136 of the 1, 2, 22, 408 and 31,403 axiom frames (final counts of December 2026). Most of these (31,071 with five non-central points) have no source at all. For the remaining 2, 14 and 267 the converse is absent by other theorems (kernel, transfer, sparse frames, critical cycles, one by Theorem 91), case by case; no common reason was found. All of them have one or two sources.
- **A source can be collapsed.** If $s$ is a source, sending $s$ to the central point is an onto p-morphism $\mathcal F\to\mathcal F\setminus s$: forth is clear, and back from $s$ uses the arrows *out of* $s$ to every other point (its loop is not needed, so any non-central point with arrows to all other non-central points can be collapsed). So if $\mathcal F\setminus s$ is absent, so is $\mathcal F$; and an axiom frame with a source has $\mathcal F\setminus s$ not absent (present or oscillating, in all cases found). Sinks cannot be collapsed in this way, which is the asymmetry behind Theorem 99.
- *Checked by a second AI session, not reviewed by a person.* It found no error and reproduced every number; it also confirmed that in the remaining 2, 14 and 259 cases (the counts at the time of that check; 267 with the final six-point counts above) every terminal component is a single source and the converse is classified absent.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: forth and back, both cases, and the converse corollary.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S102`, `S102_chi`, `S102_equiv`, `cor_converses` (`Maths/Statements/S102.lean`), for 0 < p < 1; both cases via Theorem 99; Theorem 99 also re-derived from it (`S099_of_S102`). No error found. **Not verified:** the counts of the remark. Only the standard axioms; the Lean statement was read by the author.
