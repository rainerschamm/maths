# Corollary 20: Eighteen independent axioms from four points

*Formerly Corollary of sparse-frames-proof.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

`CentralFrames` in `java/` checks (S1) and (S2) (method `sparse`). Among the frames up to relabelling:

| Points | Classes | (S1) and (S2) hold | of these, not already absent by kernel or transfer |
|---|---|---|---|
| 3 | 10 | 3: patterns 0 ($K_3$), 1 ($K_5$), 2 ($K_4$) | 1: $K_5$ |
| 4 | 104 | 71 | **18** |
| 5 | 3044 | 2705 | 361 |

(*Added 11 December 2026:* with the subset form, [Theorem 50](050-sparse-subset.md), the classifier's status SPARSE covers 370 five-point classes, the figure in [five-point-frames.md](../five-point-frames.md).)

**The 18 four-point frames** are exactly the "fast decayers" of `four-point-frames.md`, found there numerically:

20, 21, 28, 29, 73, 82, 83, 89, 98, 99, 105, 113, 115, 121, 211, 214, 285, 309.

Earlier results that are special cases:

- $K_5$ ([Theorem 5](005-k5-absent.md)), with a better rate than the $O((\log n)^3/n)$ proved there.
- Frame 20 ([Theorem 13](013-frame-20-absent.md)) and frame 98 $=C_3$.
- [Theorem 14](014-cycle-frames-absent.md): a loopless oriented graph on $m\ge3$ points has at least $m+\binom m2\ge m+1$ absent arrows, and no host, because a host has a loop.

**Corollary 20.** None of the 18 frames has a kernel or maps onto $K_5$ or $K_9$. Since the 3-point classification is complete, none of them has a smaller absent image, so all 18 are minimal absent frames. By [Corollary 12](012-minimal-absent-frames.md) (Proposition 4.4 of Goranko 2020), each $\chi_{\mathcal F}$ is in $ML^{as}\setminus ML^{r}$ and does not follow from $ML^{r}$ together with the formulae of all other frames that are not images of $\mathcal F$.

- Checked by a second AI session in December 2026 (the last statements without a recorded check), not reviewed by a person. Correct: the counts agree with the classifier (four points: 104 classes, 71 sparse, 18 new, the list of 18 as stated; none of the 22 minimal absent frames has a kernel, and their three-point images are only present patterns).
- *Lean: verified in part (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S020_hyp`, `S020` (`Maths/Statements/S017.lean`): the eighteen frames (by their codes) satisfy (S1) and (S2), are absent and have χ in ML^as \ ML^r. **Not verified:** that they are axiom frames; the counts. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claim verified (26 December 2026)* (`Maths/Statements/S020Ax.lean`; theorems `S020_axiom`, `S020_images`, `S020_independent`): the eighteen frames are axiom frames for every 0 < p < 1, every proper image being an image of a complete frame or of frame 5 or 11, and their χ are independent. Not verified: the table of counts. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the table for two and three points (26 December 2026)* (`Maths/Statements/S020Table.lean`; theorems `S020_table_two`, `S020_table_three`): 10 and 104 classes, 71 with (S1) and (S2), the eighteen codes canonical. Not verified: the four-point row. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
