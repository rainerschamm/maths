# Corollary 12: Minimal absent frames are the independent axioms

*Formerly Corollary 2 of frame-20-proof.md. Range of $p$: not about p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

Call a frame $\mathcal F$ with a central point **absent** if $\mathcal F$-partitions almost surely do not exist, so that $\chi_{\mathcal F}\in ML^{as}\setminus ML^{r}$.

**Corollary 12.** Let $\mathcal A$ be the set of formulae $\chi_{\mathcal F}$ with $\mathcal F$ absent. For an absent frame $\mathcal F$, the following are equivalent:

- (a) $\chi_{\mathcal F}$ follows from $ML^{r}$ together with the other members of $\mathcal A$ (the formulae of absent frames not isomorphic to $\mathcal F$);
- (b) $\mathcal F$ maps p-morphically onto a smaller absent frame.

*Proof.* (b)⇒(a) is Theorem 3.34. For (a)⇒(b), suppose $\mathcal F$ has no smaller absent image. Its only other images are isomorphic to $\mathcal F$, and they give the same formula up to renaming the variables. So no other member of $\mathcal A$ comes from an image of $\mathcal F$, and [Theorem 11](011-independence-of-axioms.md) shows that $\chi_{\mathcal F}$ does not follow from them. **Q.E.D.**

So the **irredundant candidate axioms** are exactly the absent frames with no smaller absent image. Moreover, each of them is independent of all the others *simultaneously*, not just of any finite subset.

| Points | Irredundant absent frames | Status |
|---|---|---|
| 2 | $F_2$ ($y$ without loop) | proved ([Theorem 3](003-frames-with-kernel.md), with [Theorem 1](001-no-kernels.md)) |
| 3 | pattern 1 ($K_5$), pattern 9 ($K_9$) | proved ([Theorem 5](005-k5-absent.md), [Theorem 7](007-k9-absent.md)) |
| 4 | the 18 "fast decayers" of [four-point-frames.md](../four-point-frames.md), and frames 93, 107, 311 and 371: 22 in all | the 18 by [Theorem 17](017-sparse-frames.md) (frame 20 also by [Theorem 13](013-frame-20-absent.md)), 93 and 107 by [Theorem 25](025-merged-hosts.md), 311 and 371 by [Theorem 27](027-critical-cycles.md) |
| 5 | 408 frames (for $p=\tfrac12$) | the frames with status SPARSE, MERGED, CYCLE or CUTOFF in [five-point-frames.md](../five-point-frames.md) |
| $p+1$, $p$ an odd prime | the cycle frame $C_p$ | proved ([Theorem 14](014-cycle-frames-absent.md)) |

(*Added 11 December 2026:* with six points (five non-central) there are 31,403 for $p=\tfrac12$, all of them, since every six-point class is settled ([axioms.md](../axioms.md), [six-point-frames.md](../six-point-frames.md)); and the frames $Z_k$ of [Theorem 168](168-cycle-of-absent-arrows.md) give one of every size, for every $p$.)

The 3-point frames $K_3$, $K_4$ and $K_6$ (patterns 0, 2, 6) are redundant, since they all map onto $F_2$. The 23 TRANSFER frames at 4 points are redundant as well.

This is the general form of the remarks on independence in [Theorem 5](005-k5-absent.md) and [Theorem 7](007-k9-absent.md): $\chi_{K_5}$ and $\chi_{K_9}$ do **not** follow from $\chi_{K_3}$, $\chi_{K_4}$, or any other $\chi_{\mathcal F_1}$ that is not an image.

## Remarks and checks

**What the proof rests on.** [Theorem 11](011-independence-of-axioms.md) and Corollary 12 rest on the thesis's Theorem 3.30, Lemma 3.26 and Theorem 3.34, and on the standard fact that onto p-morphisms preserve validity in the language with $\mathbf A$. They do not depend on any of the new numerics. [Theorem 13](013-frame-20-absent.md) is self-contained.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. The equivalence is correct (it does not depend on $p$; the set $\mathcal A$ and the table do). It recounted the minimal absent frames: 22 at four points and 408 at five, as in the table.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S012`, `S012_axiom`, `S012_axiom_iff` (`Maths/Statements/S012.lean`), with "follows from" read as derivability over ML^r; (b) ⇒ (a) by the Jankov lemma ([Proposition 203](203-between-two-logics.md)(a)); "F absent" is not needed. **Not formalised:** the table of counts. No error found. Only the standard axioms; the Lean statement was read by the author.
