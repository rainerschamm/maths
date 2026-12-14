# Corollary 16: Odd prime cycles give infinitely many independent axioms

*Formerly Corollary 3 of cycle-frames-proof.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

Recall that a frame with a central point is *absent* if its partitions almost surely do not exist, and *present* if they almost surely exist.

**Corollary 16.**

1. For every odd prime $p$, $C_p$ is a **minimal** absent frame: it is absent, and its only smaller p-morphic images, the reflexive point and $C_1$, are present.
2. Let $\Phi=\{\chi_{C_p}:p\text{ an odd prime}\}$. Then $\Phi\subseteq ML^{as}\setminus ML^{r}$, and for every odd prime $p$

$$
ML^{r}\cup\big(\Phi\setminus\{\chi_{C_p}\}\big)\not\models\chi_{C_p}.
$$

   The same holds with $\chi_{K_2}$, $\chi_{K_5}$, $\chi_{K_9}$ and $\chi_{20}$ added on the left.
3. For the other $m\ge2$ the formula $\chi_{C_m}$ is almost surely valid but redundant: for even $m$ it follows from $\chi_{K_2}$, and for odd composite $m$ it follows from $\chi_{C_p}$ for any prime $p$ dividing $m$.

*Proof.* (1) $C_p$ is absent by [Theorem 14](014-cycle-frames-absent.md). By [Theorem 15](015-cycle-frame-images.md) its images are the reflexive point, $C_1$ and $C_p$. Both smaller ones are present. A frame maps onto the reflexive point exactly when every point has a successor, which fails with probability at most $nq^{n}$. For $C_1$, split the points into two halves; the halves form a $C_1$-partition when every point has a successor in each half, which fails with probability at most $2n\,q^{\lfloor n/2\rfloor}$. (This is [Lemma 10](010-anchor-construction.md) with no anchors.)

(2) $\chi_{C_p}\in ML^{as}$ by [Theorem 14](014-cycle-frames-absent.md) and Lemma 3.26 of the thesis, and $\chi_{C_p}\notin ML^{r}$ because $C_p$ has a central point (Theorem 3.30). For the independence, the frame $C_p$ is a counter-model, exactly as in [Theorem 11](011-independence-of-axioms.md):

- $C_p\models ML^{r}$, since $C_p$ is a p-morphic image of $\mathcal F^{r}$.
- $C_p\models\chi_{C_{p'}}$ for every odd prime $p'\ne p$, since by [Theorem 15](015-cycle-frame-images.md) $C_{p'}$ is not an image of $C_p$. For the same reason $C_p$ validates $\chi_{K_2}$, $\chi_{K_5}$, $\chi_{K_9}$ and $\chi_{20}$.
- $C_p\not\models\chi_{C_p}$.

(3) By [Theorem 15](015-cycle-frame-images.md), $C_m$ maps onto $K_2$ for even $m$ and onto $C_p$ for $p\mid m$. Apply Theorem 3.34 of the thesis. **Q.E.D.**

## Remarks and checks

- **A correct infinite independent family in $\Xi^{as}$.** In the notation of Goranko (2020), $\Phi$ is an infinite subset of $\Xi^{as}_U$ none of whose members follows from the others over $ML^{r}_U$, in the sense of $\models^{fr}_{fin}$. This is what Proposition 4.7 there asserts. It supports Conjecture 4.8 (that $ML^{as}$ is not finitely axiomatisable over $ML^{r}$) to the same extent that Proposition 4.7 was meant to; it does not prove the conjecture, because a finite axiomatisation need not consist of formulae of the form $\chi_{\mathcal F}$. (*Added 11 December 2026:* the conjecture is proved by other means in [Theorem 171](171-not-finitely-axiomatisable-unconditionally.md), with the frames $Z_k$.)
- **A second proved axiom from four points.** $C_3$ is frame 98 of `four-point-frames.md`, so that frame is now proved absent and, being minimal, gives an independent axiom next to frame 20. (*Added 11 December 2026:* frame 98 is one of the 18 sparse four-point axioms of [Corollary 20](020-eighteen-axioms.md), and all 22 four-point axioms are now proved ([Corollary 28](028-frames-311-371.md)).)
- **The minimal absent frames are not bounded in size.** There is one with $p+1$ points for every odd prime $p$.

**What the proofs rest on.** [Theorem 14](014-cycle-frames-absent.md) is self-contained apart from the formula for $\Phi_{\mathcal F}$. [Theorem 15](015-cycle-frame-images.md) is elementary. Corollary 16 uses the thesis's Theorem 3.30, Lemma 3.26 and Theorem 3.34 (Proposition 3.5, Lemma 2.3 and Proposition 4.4 in Goranko 2020). Richardson's theorem is used only in a remark.

- Checked by a second AI session in December 2026 (the last statements without a recorded check), not reviewed by a person. Correct for every $p$: (1), (2), (3) and the reason for odd primes (for even $m$, $C_m$ has a kernel; for odd composite $m$ it maps onto the absent $C_d$). In (2), $C_r\vDash\chi_{C_{r'}}$ uses Lemma 3.26 in its form for 2-step complete frames. (The letter $p$ denotes both the prime and the probability of an arrow, and $\Phi$ both the family of formulae and the probability of a partition.) The claims about Goranko's Proposition 4.7 were not checked.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S016a`, `S016b`, `S016c`, `S016_valid_chi` (`Maths/Statements/S014.lean`). **Not formalised:** the members χ_{K_5}, χ_{K_9}, χ_{20} of the family (frame 20 not defined); "redundant" read as derivability via Lemma 9. Only the standard axioms; the Lean statement was read by the author. No error found.
