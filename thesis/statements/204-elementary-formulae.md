# Proposition 204: On formulae with a first-order frame condition, $ML^{as}$ and $ML^{r}$ agree (Goranko 2020), for every $p$; three tests for not being first-order

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. For [logic.md](../logic.md): where the difference between $ML^{as}$ and $ML^{r}$ lies. [Index and notation](README.md).*

Fix $0<p<1$. $P_n(\varphi)$ is the probability that a random frame with $n$ points (each arrow, loops included, present independently with probability $p$) validates the modal formula $\varphi$; $\mathcal F^r$ is the countable random frame and $ML^r$ its logic. A first-order sentence is a sentence in the language of one binary relation.

Two classical facts are used. (F1) The extension axioms hold almost surely in random frames, for every fixed $p$ (the proof of Theorem 2.19 of the thesis, with $\min(p,1-p)$ in place of $\frac12$), and they axiomatise the complete theory of $\mathcal F^r$ (thesis, Theorem 2.17 and Corollary 2.18). So for every first-order sentence $\alpha$ the probability $P_n(\alpha)$ that a random frame satisfies $\alpha$ tends to $1$ if $\mathcal F^r\models\alpha$ and to $0$ otherwise (Fagin 1976; thesis, Corollary 2.20 and Theorem 2.21). In particular the limit does not depend on $p$. (F2) A Sahlqvist formula has a first-order correspondent that is equivalent to it on every frame (Sahlqvist 1975).

**Proposition 204.** Let $\varphi$ be a modal formula and $\alpha$ a first-order sentence.

(a) If $\mathcal F\models\varphi\Leftrightarrow\mathcal F\models\alpha$ for every finite frame $\mathcal F$, then $P_n(\varphi)$ tends to $0$ or to $1$, and the limit is the same for every $p$.

(b) If moreover $\mathcal F^r\models\varphi\Leftrightarrow\mathcal F^r\models\alpha$, then $P_n(\varphi)\to1$ iff $\varphi\in ML^r$. So $\varphi\in ML^{as}$ iff $\varphi\in ML^r$, and the same holds for $ML^d$ and for every $ML^{as}_A$ ([Proposition 96](096-almost-sure-logics-along-sizes.md)).

(c) In particular (b) holds for every Sahlqvist formula, and for every formula that defines a first-order condition on all frames.

(d) Consequently:

- no formula of $ML^{as}\setminus ML^r$ has a first-order frame condition on the finite frames together with $\mathcal F^r$; in particular $\chi_{\mathcal F}$ has none for an absent frame $\mathcal F$ with a central point;
- a formula without a limiting probability has no first-order frame condition even on the finite frames alone; in particular $\chi_{\mathcal F}$ for an oscillating frame $\mathcal F$ (at $p=\frac12$: the four frames of [Corollary 74](074-oscillating-at-half.md), and those of Corollary 94 and Theorem 147);
- a formula whose limiting probability exists for one $p$ and is different, or does not exist, for another $p$ has no first-order frame condition on the finite frames; in particular $\chi_{\mathcal F}$ for frame 215 (and likewise frame 221, [Theorem 55](055-frame-221-every-p.md)), which is present for $p<0.7485$ and oscillating for $0.7486<p<0.9509$ ([Theorem 52](052-type-e.md); the table of ranges in [classification.md](../classification.md)).

In words: a zero-one law, and the transfer theorem "almost surely valid iff valid in the countable random frame", hold for the first-order definable part of modal frame validity, for every $p$. What $ML^{as}$ adds to $ML^r$, and all failures of the zero-one law, lie in the part that is not first-order definable; the formulae $\chi_{\mathcal F}$ of the absent frames are of this kind.

## Proof

*(a)* $P_n(\varphi)=P_n(\alpha)$ for every $n$, and (F1).

*(b)* By (F1), $P_n(\varphi)=P_n(\alpha)\to1$ iff $\mathcal F^r\models\alpha$, iff $\mathcal F^r\models\varphi$, iff $\varphi\in ML^r$. If $\varphi\notin ML^r$, then $P_n(\varphi)\to0$, so $\varphi$ belongs to none of $ML^{as}$, $ML^d$, $ML^{as}_A$; if $\varphi\in ML^r$, it belongs to all of them, as $ML^r\subseteq ML^{as}\subseteq ML^{as}_A$ and $ML^{as}\subseteq ML^d$.

*(c)* (F2), and the definition.

*(d)* First item: by (b), a formula with such a condition is in $ML^{as}$ only if it is in $ML^r$. For an absent $\mathcal F$ with a central point, $\chi_{\mathcal F}\in ML^{as}\setminus ML^r$ ([Proposition 95](095-finite-frames-of-mlas.md); $\mathcal F$ is a p-morphic image of $\mathcal F^r$, thesis, Theorem 3.30). Second and third items: by (a). For an oscillating frame $P_n(\chi_{\mathcal F})$ has no limit ([logic.md](../logic.md), section 0: $|P_n(\chi_{\mathcal F})-P_n(\text{no }\mathcal F\text{-partition})|\to0$). **Q.E.D.**

## Remarks

- **Prior work.** (a) and (b) are known. Goranko (2020), Proposition 4.1(i): "Every first-order definable modal formula which is in $ML^{as}$ is also in $ML^r$", with the comment that the missing axioms are not first-order definable; and his section 2.2: by the zero-one law for first-order logic every first-order definable modal formula is almost surely valid or almost surely not valid in the finite, also when it defines a first-order property on the finite frames only (his example is the Gödel-Löb formula). Those statements are for the uniform measure. What is added here is small: the statement for every fixed $p$ with a limit that does not depend on $p$; the logics $ML^d$ and $ML^{as}_A$; and (d), which turns the classification into examples: the oscillating frames, and the frames whose status changes with $p$, give formulae $\chi_{\mathcal F}$ that are not first-order definable even on the finite frames.
- **The condition at $\mathcal F^r$ in (b) cannot be dropped as it stands.** If $\varphi$ has a first-order condition $\alpha$ on the finite frames only and $P_n(\varphi)\to1$, then $\mathcal F^r\models\alpha$, but nothing says that $\mathcal F^r\models\varphi$. Whether some $\chi_{\mathcal F}$ with $\mathcal F$ absent for every $p$ (for example $\chi_{K_2}$: "there is no kernel") is first-order definable on the finite frames is not settled by this proposition; for $K_2$ one expects not: on 2-step complete frames $\chi_{K_2}$ says that there is no kernel; the existence of a kernel in a finite directed graph is NP-complete (Chvátal 1973), also for 2-step complete ones (add a point with a loop and all arrows to and from it; the kernels are the same); and first-order properties are decidable in logarithmic space. So it is not first-order definable on the finite frames unless NP is contained in logarithmic space.
- **A test by varying $p$.** By the third item of (d), any frame whose status at two values of $p$ differs gives a formula that is not first-order definable on finite frames. The classification is for $p=\frac12$; the ranges of $p$ in [classification.md](../classification.md) list the frames for which a change is known.

## Check

- Checked by a second AI session, not reviewed by a person. Verdict: correct; wording only (made). The referee checked (F1) for every fixed $p$ against the proof of Theorem 2.19 of the thesis (the extension axioms include the loop of the new point; a witness has probability at least $\min(p,1-p)^{2m+1}$), and that the examples of (d) are as cited. Not verified by the referee: the attribution to Goranko (2020), read by a separate session, and Chvátal (1973).
- *Lean: verified (a), (b), (d) (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S204a`, `S204b`, `S204d_chi`, `S204d_four` (`Maths/Statements/S204.lean`), for 0 < p < 1, with the first-order zero-one law proved (an Ehrenfeucht–Fraïssé induction). **Not formalised:** (c), the Sahlqvist case, and the examples of (d) beyond Corollary 74. No error found. Only the standard axioms; the Lean statement was read by the author.
