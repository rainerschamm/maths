# Corollary 4: Frames with a kernel give almost surely valid formulae

*Formerly Corollary of kernel-proof.md. Range of $p$: every p. First needed for the three-point frames ([three-point-frames.md](../three-point-frames.md)). [Index and notation](README.md).*

**Corollary 4.** If $\mathcal{F}$ is a finite frame with a central point and a kernel, then $\chi_{\mathcal{F}}\in ML^{as}\setminus ML^{r}$.

*Proof.* $\chi_{\mathcal{F}}\notin ML^{r}$ by Theorem 3.30, exactly as for $K_3$ in the thesis. By [Theorem 3](003-frames-with-kernel.md), $\mathcal{F}$ is almost surely not a p-morphic image of a random finite frame, and almost every finite frame is 2-step complete (the probability that it is not is at most $n^2(1-p^2)^{n-2}$; the thesis says "diameter 2", which is too weak, see [logic.md](../logic.md), section 0), so by the lemma relating p-morphic images to $\chi_{\mathcal{F}}$ (Lemma 3.26 in the numbering of `zeroone.md`) $\chi_{\mathcal{F}}$ is almost surely valid. **Q.E.D.**

- Checked by a second AI session in December 2026 (the last statements without a recorded check), not reviewed by a person. Correct for every $p$, with the hypothesis of the thesis's lemma read as corrected in [logic.md](../logic.md), section 0 (2-step completeness, not diameter 2).
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S004` (`Maths/Statements/S102.lean`), from Theorem 3 and Corollary 2.4. No error found. Only the standard axioms; the Lean statement was read by the author.
