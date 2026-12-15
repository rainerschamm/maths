# Proposition 170: Minimality relative to a set of absence theorems

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: the proposition does not depend on p; the counts are for p = 1/2. From the inspection of the axiom frames ([axiom-patterns.md](../axiom-patterns.md)). [Index and notation](README.md).*

Throughout, $\mathcal F$ is a finite frame with a central point $x$ and non-central points $y_1,\dots,y_k$. An **axiom frame** is a minimal absent frame: absent, and with no smaller absent p-morphic image ([Corollary 12](012-minimal-absent-frames.md)). The **absent graph** has the arcs $y_i\not\to y_j$, $i\ne j$. Congruences and quotients are as in [Proposition 167](167-congruences-and-images.md).

Let $\mathcal R$ be a set of frames with a central point, closed under isomorphism, all absent (for instance the frames that satisfy the hypotheses of one of a list of absence theorems). Call $\mathcal F$ **$\mathcal R$-minimal** if $\mathcal F\in\mathcal R$ and no quotient by a proper congruence is in $\mathcal R$.

**Proposition 170.** (a) Every axiom frame in $\mathcal R$ is $\mathcal R$-minimal. (b) If every absent frame with a central point and fewer points than $\mathcal F$ has a quotient in $\mathcal R$ (possibly itself), then: $\mathcal F\in\mathcal R$ is an axiom frame iff it is $\mathcal R$-minimal.

*Proof.* (a) No proper quotient of an axiom frame is absent. (b) If $\mathcal F$ is $\mathcal R$-minimal and had an absent proper quotient $\mathcal G$, then $\mathcal G$ would have a quotient in $\mathcal R$, which is a quotient of $\mathcal F$ by a proper congruence (a composition of onto p-morphisms; it has at least two points because members of $\mathcal R$ are absent and the one-point frame is present, as in [Proposition 167](167-congruences-and-images.md)(d)). **Q.E.D.**

So the false members of the list of $\mathcal R$-minimal frames are exactly the $\mathcal R$-minimal frames that have an absent proper quotient (none of whose quotients is then in $\mathcal R$). Counts for the frames **without a sink** (all absent by Theorem 99), with a growing list of theorems for the quotients; $\mathcal F$ itself is required to have no kernel:

| Quotients tested for | $k=2$ | $k=3$ | $k=4$ | $k=5$ |
|---|---|---|---|---|
| frames without a sink | 6 | 70 | 2,340 | 248,436 |
| … with a strongly connected absent graph | 3 | 30 | 1,168 | 155,510 |
| … and no kernel | 2 | 23 | 864 | 112,142 |
| no quotient with the hypothesis of Theorem 102 or a kernel | 2 | 12 | 350 | 40,588 |
| … or of Theorem 17 | 2 | 12 | 315 | 31,713 |
| … or of Theorem 25 | 2 | 12 | 290 | 28,414 |
| … or of Theorem 27, or $K_5$, $K_9$ | 2 | 12 | 284 | 27,933 |
| … or of Theorem 50 | 2 | 12 | 284 | 27,548 |
| … or of Theorems 66 to 70, 75, 76 | 2 | 12 | 284 | 26,761 |
| **axiom frames without a sink** | 2 | 12 | 284 | 26,761 |

and for the frames with **(S1), (S2)** (Theorem 17), again without a kernel:

| Quotients tested for | $k=2$ | $k=3$ | $k=4$ | $k=5$ |
|---|---|---|---|---|
| frames with (S1), (S2) | 3 | 71 | 2,705 | 280,410 |
| … without a kernel | 1 | 38 | 1,599 | 176,436 |
| no quotient with the hypothesis of Theorem 102 or a kernel | 1 | 18 | 628 | 62,478 |
| … or of Theorem 17 | 1 | 18 | 438 | 37,478 |
| … or of Theorem 25 | 1 | 18 | 388 | 32,871 |
| … or of Theorem 27, or $K_5$, $K_9$ | 1 | 18 | 361 | 32,036 |
| … or of Theorem 50 | 1 | 18 | 361 | 31,275 |
| … or of Theorems 66 to 70, 75, 76 | 1 | 18 | 361 | 29,836 |
| **axiom frames with (S1), (S2)** | 1 | 18 | 361 | 29,836 |

Reading: the last test line equals the axiom count because the listed theorems settle every absent frame with at most four non-central points (hypothesis (b)). Every earlier line is strictly larger at $k=5$, and already at $k=4$ for the first three: each family of theorems is needed. So the tests by Theorems 102, 3, 17, 25, 27 and 50 on the quotients are not exact: Theorems 66 to 70, 75 and 76 are needed as well (for 787 frames without a sink and 1,439 frames with (S1), (S2) at $k=5$); some frames fail to be minimal only through quotients that have a sink and a host and are absent by a first-moment theorem for a single shape. Minimality is recursive in this sense: at each size the theorems needed for the absent frames one size down enter (at six non-central points the list above no longer suffices; see [axiom-patterns.md](../axiom-patterns.md)).

The simplest candidate, "no sink, strongly connected absent graph, no kernel", is satisfied by 2, 23, 864 and 112,142 frames, of which 2, 12, 284 and 26,761 are axiom frames. The others all map onto a smaller absent frame; at $k=5$, 71,554 of the 85,381 map onto one without a sink, and 13,827 only onto frames with a sink.

## Remarks

- Checked by a second AI session, not reviewed by a person. The proposition is correct, and both tables agree in every cell. Three sentences of the commentary were reworded on the referee's advice (see the text): the frames wrongly listed are the $\mathcal R$-minimal frames that have an absent proper quotient; what the data show is that the tests by Theorems 102, 3, 17, 25, 27 and 50 on the quotients are not exact and Theorems 66 to 76 are needed (for 787 and 1,439 frames), not that no test in terms of the arrows exists, since those theorems are conditions on the arrows too; and "some frames fail to be minimal only through quotients that have a sink and a host". At five non-central points 371 absent classes are reached by none of the listed theorems, which is why the last line no longer closes the gap at six.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S170a`, `S170b` (`Maths/Statements/S170.lean`), with proper quotients read as images on Fin k, 2 ≤ k < n; closure of ℛ under isomorphism is not needed. No error found. Only the standard axioms; the Lean statement was read by the author.
