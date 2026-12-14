# Theorem 11: A frame's formula does not follow from the formulae of its non-images

*Formerly Theorem 1 of frame-20-proof.md (Goranko 2020, Proposition 4.4). Range of $p$: not about p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Prior work.** The content of this part is in Goranko (2020): Proposition 4.4 there states that $\mathcal G\twoheadrightarrow\mathcal F$ iff $\chi_{\mathcal F}\models^{fr}_{fin}\chi_{\mathcal G}$, and the remark after Proposition 4.6 reduces the search to minimal frames. It is kept here because other statements refer to it. One caution: the independent family of Proposition 4.7 of that paper does not seem to be independent, since its frames all have kernels (see the README, section 5).

Theorem 3.34 gives one direction: if $\mathcal F$ maps p-morphically onto $\mathcal F_1$, then $\chi_{\mathcal F_1}\models\chi_{\mathcal F}$. Here $\models$ is frame consequence, as in the thesis: every frame that validates the left side validates the right side. The converse also holds, in a strong form.

**Theorem 11.** Let $\mathcal F$ be a finite frame with a central point. Let $\Gamma$ consist of $ML^{r}$ together with the formulae $\chi_{\mathcal F_1}$ for **all** finite frames $\mathcal F_1$ that are not p-morphic images of $\mathcal F$. Then $\Gamma\not\models\chi_{\mathcal F}$.

*Proof.* The frame $\mathcal F$ itself is a counter-model.

- $\mathcal F\models ML^{r}$. By Theorem 3.30, $\mathcal F$ is a p-morphic image of $\mathcal F^{r}$. Validity of modal formulae, including those with the universal modality $\mathbf A$, is preserved under onto p-morphisms. So every formula valid in $\mathcal F^{r}$ is valid in $\mathcal F$.
- $\mathcal F\models\chi_{\mathcal F_1}$ for every $\mathcal F_1$ in $\Gamma$. $\mathcal F$ is 2-step complete: $s\to x\to t$ for all points $s,t$, including $s=t$ (this, and not the thesis's "diameter 2", is what Lemma 3.26 needs when $\mathbf A$ is read as $\Box\Box$; see [Proposition 95](095-finite-frames-of-mlas.md)). So Lemma 3.26 applies: $\mathcal F\nvDash\chi_{\mathcal F_1}$ would mean $\mathcal F_1$ is a p-morphic image of $\mathcal F$, which is excluded.
- $\mathcal F\nvDash\chi_{\mathcal F}$. Again by Lemma 3.26, since the identity is an onto p-morphism. **Q.E.D.**

Two facts about p-morphic images of $\mathcal F$ are useful here.

- **They are smaller or isomorphic.** An onto p-morphism between frames of the same size is a bijection, and a bijective p-morphism is an isomorphism (the back condition gives $sRt$ whenever $f(s)Rf(t)$).
- **They have a central point.** See the remark after [Lemma 9](009-transfer-down.md).

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. The statement is correct; the hypothesis of Lemma 3.26 was restated (2-step completeness) on its suggestion.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, file `Maths/Statements/S011.lean`, theorems `Modal.S011` (semantic) and `Modal.S011_not_derives` (by soundness), with Theorem 2.3 and Corollary 2.4 of the monograph in `Maths/Modal/RandomFrame.lean`. Formulae over ℕ, finite frames on `Fin k`; ML^r defined as the formulae valid on every countable frame with the extension property (the uniqueness of the countable random frame is not formalised). Only the standard axioms; the Lean statement was read by the author. No error found.
