# Proposition 95: The finite frames of the almost sure logic

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for [logic.md](../logic.md). [Index and notation](README.md).*

Fix $p$. Write $P_n(\varphi)$ for the probability that a random frame with $n$ points validates the modal formula $\varphi$, and $ML^{as}=\{\varphi:P_n(\varphi)\to1\}$.

*The language.* The formula $\chi_{\mathcal F}$ of the thesis (Definition 3.24) uses the modalities $\mathbf A$, $\mathbf E$. We read it in the basic modal language, with $\mathbf A=\Box\Box$ and $\mathbf E=\Diamond\Diamond$, as the thesis does (Lemma 3.23). Then the hypothesis that the thesis calls "diameter $2$" has to be read as follows: call a frame **2-step complete** if for all points $x,y$, *equal or not*, there is a point $z$ with $x\to z\to y$. (The literal Definition 3.22, "every point can be reached from any other in at most $2$ steps", is not enough: on the frame of two points $a\leftrightarrow b$ without loops, $\Box\Box$ is not the universal modality, and this frame validates its own $\chi$.) If the language contains the universal modality $\mathbf A$ itself, the facts below hold without any hypothesis on $\mathcal G$, and the proposition holds for all finite frames.

Three facts are used:

- (i) almost every finite frame is 2-step complete (the probability that some pair $x,y$ has no $z$ is at most $n^{2}(1-p^{2})^{n-2}$; "2-step complete" means $R\circ R$ is the full relation); and for a 2-step complete frame $\mathcal G$ and a finite frame $\mathcal F$: $\mathcal G\not\models\chi_{\mathcal F}$ iff $\mathcal F$ is a p-morphic image of $\mathcal G$ (Lemma 3.26 of the thesis, whose proof uses exactly this);
- (ii) onto p-morphic images preserve validity;
- (iii) a frame with a central point $c$ is 2-step complete, via $x\to c\to y$.

**Proposition 95.** Let $\mathcal F$ be a finite frame with a central point. Then

$$
\mathcal F\models ML^{as}\quad\Longleftrightarrow\quad\mathcal F\text{ is not absent},
$$

where *not absent* means that the probability that a random frame has an $\mathcal F$-partition does not tend to $0$. In particular the present and the oscillating frames validate $ML^{as}$.

*Proof.* Let $\mathcal F$ be not absent: there are $\varepsilon>0$ and infinitely many $n$ with $P(\mathcal G_n\twoheadrightarrow\mathcal F)\ge\varepsilon$. Let $\varphi\in ML^{as}$. For one of these $n$, $P_n(\varphi)>1-\varepsilon$, so some frame $\mathcal G$ validates $\varphi$ and has $\mathcal F$ as a p-morphic image. By (ii), $\mathcal F\models\varphi$.

Let $\mathcal F$ be absent. By (i), $P_n(\chi_{\mathcal F})\ge1-P(\mathcal G_n\twoheadrightarrow\mathcal F)-P(\mathcal G_n\text{ is not 2-step complete})\to1$, so $\chi_{\mathcal F}\in ML^{as}$. And $\mathcal F\not\models\chi_{\mathcal F}$ by (i) and (iii), because $\mathcal F$ is a p-morphic image of itself. **Q.E.D.**

**Remarks.**

- **Prior work.** This is, in substance, the statement that the formulae $\chi_{\mathcal F}$ of the absent frames capture $ML^{as}$ over finite frames (Goranko 2020, Proposition 4.6, which we have not compared line by line). It is restated here because the classification now contains frames that are neither absent nor present, and it matters on which side they fall: on the side of the frames of $ML^{as}$.
- **Frames without a central point.** The first half of the proof does not use the central point: every finite frame that is not absent validates $ML^{as}$. The converse needs more. For a frame $\mathcal F$ without a central point, $\chi_{\mathcal F}\in ML^{r}\subseteq ML^{as}$ (Theorem 3.30 and Lemma 3.26 of the thesis, applied to the countable random frame), and if $\mathcal F$ is 2-step complete then $\mathcal F\not\models\chi_{\mathcal F}$, so $\mathcal F\not\models ML^{as}$. But in the basic language the converse fails for frames that are not 2-step complete: the disjoint union of two reflexive points is absent (a 2-step complete frame cannot map onto it) and still validates $ML^{as}$, because disjoint unions preserve validity and the reflexive point is present. With $\mathbf A$ in the language it does not validate $ML^{as}$. So which finite frames validate $ML^{as}$ depends on the language; for frames with a central point it does not.
- **What is known, by size** ($p=\tfrac12$; classes of frames with a central point):

| Non-central points | Validate $ML^{as}$ | Do not | Not decided |
|---|---|---|---|
| 2 | 3 | 7 | 0 |
| 3 | 12 | 92 | 0 |
| 4 | 78 (74 present, 4 oscillating) | 2,966 | 0 |
| 5 | 678 (648 present, 30 oscillating) | 291,290 | 0 |

- *Elementary; checked by a second AI session, not reviewed by a person.* That session pointed out the need for 2-step completeness in place of the thesis's "diameter 2".
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S095` (`Maths/Statements/S095.lean`): a finite frame with a central point validates ML^as iff it is not absent (0 < p ≤ 1). Only the standard axioms; the Lean statement was read by the author. No error found.
