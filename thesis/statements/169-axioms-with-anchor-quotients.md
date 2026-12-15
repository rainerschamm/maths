# Proposition 169: An absent frame whose proper quotients are all anchor frames is minimal

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. From the inspection of the axiom frames ([axiom-patterns.md](../axiom-patterns.md)). [Index and notation](README.md).*

Throughout, $\mathcal F$ is a finite frame with a central point $x$ and non-central points $y_1,\dots,y_k$. An **axiom frame** is a minimal absent frame: absent, and with no smaller absent p-morphic image ([Corollary 12](012-minimal-absent-frames.md)). The **absent graph** has the arcs $y_i\not\to y_j$, $i\ne j$. Congruences and quotients are as in [Proposition 167](167-congruences-and-images.md).

**Proposition 169.** Let $\mathcal F$ be a frame that satisfies the hypotheses of an absence theorem (for example (S1), (S2) of [Theorem 17](017-sparse-frames.md), or "no sink", Theorem 99), and suppose every quotient of $\mathcal F$ by a proper congruence satisfies (A1), (A2) of Lemma 10 for some set $S$ (an *anchor frame*; complete frames are the case $S=\emptyset$). Then $\mathcal F$ is an axiom frame, for every $p$ for which the absence theorem holds (every $p$ for Theorems 17 and 99).

*Proof.* $\mathcal F$ is absent; its proper quotients are present by Lemma 10, hence not absent; [Proposition 167](167-congruences-and-images.md)(d). **Q.E.D.**

Both hypotheses are conditions on the arrows of $\mathcal F$ alone (a finite check over the divisions into blocks); no classification of smaller frames is consulted. How much it covers (classes, $p=\tfrac12$; "anchor frame" read as status ANCHOR of the classifier, which is `anchors(e) >= 0` for a frame that is not absent):

| Non-central points | 2 | 3 | 4 | 5 |
|---|---|---|---|---|
| axiom frames | 2 | 22 | 408 | 31,403 |
| no proper congruence at all | 1 | 4 | 64 | 4,296 |
| all proper quotients complete (and at least one) | 1 | 4 | 46 | 2,328 |
| all proper quotients anchor frames, not all complete | 0 | 14 | 236 | 19,797 |
| **covered by [Proposition 169](169-axioms-with-anchor-quotients.md)** | 2 | 22 | 346 | 26,421 (84.1%) |
| of these, absent by Theorem 17 | 1 | 18 | 311 | 25,775 |
| some proper quotient is present but not an anchor frame | 0 | 0 | 62 | 4,982 |

The axiom frames with no proper congruence or only complete quotients all have no sink. The quotients that are present without being anchor frames have the statuses SEED, MOMENT, ANCHORED, CHAIN and OSCILLATING; for these the minimality of $\mathcal F$ rests on the presence theorems (and partly on $p=\tfrac12$).

## Remarks

- Checked by a second AI session, not reviewed by a person. Correct; a kernel needs no separate clause (with $k\ge2$ a kernel gives the proper quotient $K_2$, which is not an anchor frame). The table was recomputed and agrees in every cell: the proposition covers 2 of 2, 22 of 22, 346 of 408 and 26,421 of 31,403 axiom frames.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S169`, `S169_noSink`, `S169_sparse` (`Maths/Statements/S169.lean`), for 0 < p < 1. No error found. Only the standard axioms; the Lean statement was read by the author.
