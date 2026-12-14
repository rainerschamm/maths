# Lemma 9: Transfer down: a frame that maps onto an absent frame is absent

*Formerly Lemma 1 of four-point-frames.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Lemma 9.** *If $\mathcal F$ maps p-morphically onto $\mathcal F'$, and $\mathcal F'$-partitions almost surely do not exist, then $\mathcal F$-partitions almost surely do not exist. Moreover $\chi_{\mathcal F'}\models\chi_{\mathcal F}$.*

*Proof.* If $g:\mathcal G\to\mathcal F$ and $h:\mathcal F\to\mathcal F'$ are onto p-morphisms, so is $h\circ g$. So every frame with an $\mathcal F$-partition also has an $\mathcal F'$-partition, and $P(\mathcal F\text{-partition})\le P(\mathcal F'\text{-partition})\to 0$. The second claim is Theorem 3.34. (The thesis proves it through its Lemma 3.26, which needs a hypothesis on the frame; a direct argument avoids this. Let $h:\mathcal F\to\mathcal F'$ be an onto p-morphism and substitute $p'_k:=\bigvee_{h(s_i)=s'_k}p_i$. Then the body of $\neg\chi_{\mathcal F}$ implies the substituted body of $\neg\chi_{\mathcal F'}$ in K: onto gives the conjuncts $\mathbf Ep'_k$, the back condition the conjuncts with $\Diamond$, the forth condition those with $\neg\Diamond$. So $\chi_{\mathcal F'}\vdash_K\chi_{\mathcal F}$ by substitution and necessitation.) **Q.E.D.**

Two facts make this easy to use.

- **Images stay central.** If $x$ is central in $\mathcal F$ and $h$ is onto, then $h(x)$ is central in $\mathcal F'$ by the forth condition. So only smaller frames *with a central point* need to be checked.
- **The kernel result is a special case.** A frame with a central point has a kernel exactly when it maps onto the 2-point frame $F_2$ (the remarks to [Theorem 3](003-frames-with-kernel.md)).

The second half of the lemma matters for the axiomatisation programme. **A frame settled by transfer gives no new axiom**, because its $\chi_{\mathcal F}$ already follows from a smaller frame's formula. Conversely, an absent frame with no smaller absent image gives an axiom that is independent of all the others ([Corollary 12](012-minimal-absent-frames.md)).

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. The first claim is correct for every $p$; the direct argument for the second claim was added on its suggestion. The transfer rule of the classifier (`absentQuotient`) enumerates exactly the onto p-morphic images, which are again central; an independent enumeration by maps agreed for all classes with up to five points, and an independent enumeration of the 203 set partitions of six points (forth and back conditions, image status by canonical code) agreed with the transfer and kernel rules on all 291,968 six-point classes (259,887 with an absent image; no mismatch). A frame settled by transfer inherits the range of $p$ of the theorem that settles its image.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, commit `28fba5d`, file `Maths/Statements/S009.lean`, theorems `Modal.S009` (the syntactic form: χ_F derived in K from the substitution instance χ_{F'}[p'_k := ⋁_{h(i)=k} p_i]) and `Modal.S009_partitions` (composition of surjective p-morphisms). Only the standard axioms; the Lean statement was read by the author. No error found.
