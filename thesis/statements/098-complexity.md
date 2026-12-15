# Proposition 98: Absence, axiomatisability and the arithmetical hierarchy

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: (a), (b), (d) every computable p; (c) every p. First needed for [logic.md](../logic.md). [Index and notation](README.md).*

Notation as in [Proposition 95](095-finite-frames-of-mlas.md). Let $\mathfrak A$ be the set of finite frames with a central point that are absent (for the given $p$), up to isomorphism, and $ML^{as}$ the almost sure logic in the basic modal language. "Recursively enumerable" (r.e.) and the arithmetical classes refer to the natural codings of formulae and finite frames. $AXIOM_r$ is the recursive axiomatisation of $ML^{r}$ by Goranko and Kapron (2003); so $ML^{r}$ is r.e.

**Proposition 98.** Let $0<p<1$ be computable.

- (a) $ML^{as}$ and $\mathfrak A$ are $\Pi^0_3$ sets.
- (b) $\mathfrak A$ is many-one reducible to $ML^{as}$, by $\mathcal F\mapsto\chi_{\mathcal F}$ for frames with a central point and $\mathcal F\mapsto\bot$ for the others. Hence: if $ML^{as}$ is r.e., so is $\mathfrak A$; if $ML^{as}$ is decidable, so is $\mathfrak A$.
- (c) If $ML^{as}$ is finitely axiomatisable over $ML^{r}$, then $\mathfrak A$ is decidable.
- (d) If Conjecture 4.5 of Goranko (2020) holds ($ML^{as}=ML^{r}\oplus\{\chi_{\mathcal F}:\mathcal F\in\mathfrak A\}$), then $ML^{as}$ is r.e. iff $\mathfrak A$ is r.e.

*Proof.* (a) For a formula $\varphi$ and $n$, $P_n(\varphi)=\sum p^{|R|}(1-p)^{n^{2}-|R|}$ over the frames $(\{1,\dots,n\},R)$ that validate $\varphi$; validity in a finite frame is decidable, so $P_n(\varphi)$ is a computable real, uniformly in $\varphi$ and $n$. Let $r_{n,k}$ be a rational with $|r_{n,k}-P_n(\varphi)|<\frac1{2k}$, computed from $\varphi,n,k$, and let $D(n,k)$ be the decidable relation $r_{n,k}\ge1-\frac1k$. Then $P_n\ge1-\frac1{2k}$ implies $D(n,k)$, which implies $P_n\ge1-\frac3{2k}$. Hence $\varphi\in ML^{as}$ iff $\forall k\,\exists N\,\forall n\ge N\ D(n,k)$, which is $\Pi^0_3$. (For rational $p$ one can use $P_n$ itself.) The same for $\mathfrak A$, with the probability that a random frame maps onto $\mathcal F$, which is computable in the same way.

(b) For a finite frame $\mathcal F$ with a central point: $\mathcal F\in\mathfrak A$ iff $\chi_{\mathcal F}\in ML^{as}$. If $\mathcal F$ is absent, $\chi_{\mathcal F}\in ML^{as}$ by the second half of the proof of Proposition 95. If $\chi_{\mathcal F}\in ML^{as}$, then $\mathcal F\not\models ML^{as}$ (as $\mathcal F\not\models\chi_{\mathcal F}$), so $\mathcal F$ is absent by the first half. Whether a finite frame has a central point is decidable, and $\bot\notin ML^{as}$ ($P_n(\bot)=0$). (Without this, the map would not be a reduction: a frame without a central point, such as the disjoint union of two reflexive points, can have $\chi_{\mathcal F}\in ML^{as}$.)

(c) If $ML^{as}=ML^{r}\oplus\psi$, then for a finite frame $\mathcal F$ with a central point: $\mathcal F\models ML^{r}$ (Theorem 3.30 of the thesis: $\mathcal F$ is a p-morphic image of the countable random frame), so $\mathcal F\models ML^{as}$ iff $\mathcal F\models\psi$, and by Proposition 95, $\mathcal F\in\mathfrak A$ iff $\mathcal F\not\models\psi$, which is decidable.

(d) "Only if" is (b). If $\mathfrak A$ is r.e., then so is the set of axioms $AXIOM_r\cup\{\chi_{\mathcal F}:\mathcal F\in\mathfrak A\}$, and the theorems of a normal logic with an r.e. set of axioms form an r.e. set. **Q.E.D.**

## Remarks

- **The hypothesis of (d) is false** at $p=\frac12$ ([Theorem 216](216-conjecture-4-5-fails.md)) and for every $p\in(0,1)$ ([Theorem 237](237-conjecture-4-5-fails-for-every-p.md)), so (d) is now a statement about the logic $L$ only: $L$ is r.e. iff $\mathfrak A$ is.
- **What (c) says.** A proof that absence is undecidable would show that $ML^{as}$ is not finitely axiomatisable, without the conjecture. Conversely, the classification in this repository, which needed a dozen different arguments and at the margins depends on powers of $\log n$ ([Theorems 91](091-chain-with-hosted-point.md) and [71](071-almost-absent.md) balance the same powers of $n$ and come out opposite), gives no hint of a single formula that would decide it.
- **What we do not know.** Whether $\mathfrak A$ is decidable, r.e., or properly $\Pi^0_3$. Decidable subsets are known: the frames of Theorems [14](014-cycle-frames-absent.md), [17](017-sparse-frames.md), [27](027-critical-cycles.md), [88](088-first-moment-criterion.md), and those with a kernel; together they contain most of the known absent frames.
- **The same for the other logics.** For a decidable set $A$ of sizes, (a) to (c) hold for $ML^{as}_A$ and "absent along $A$" in place of $ML^{as}$ and $\mathfrak A$; for $ML^{d}$ the same method gives $\Pi^0_3$ as well ($\varphi\in ML^{d}$ iff $\forall k\,\exists N\,\forall M\ge N$: at most $M/k$ of the sizes $n\le M$ fail $D(n,k)$), and (b) and (c) hold with "absent at almost all sizes", meaning that the probability of a partition tends to $0$ along a set of sizes of density $1$ (Proposition 96 (b)).
- *Elementary; checked by a second AI session, not reviewed by a person.*
- *Added in December 2026:* [Theorem 171](171-not-finitely-axiomatisable-unconditionally.md) proves that $ML^{as}$ is not finitely axiomatisable over $ML^{r}$, so the hypothesis of (c) is false and (c) says nothing; whether absence is decidable stays open.
- *Lean: verified in part (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S098a_MLas`, `S098a_absent`, `S098b`, `S098c`, `S098d` (`Maths/Statements/S098.lean`): every step that is not about computability. **Not formalised:** computability, recursive enumerability and decidability (no arithmetical hierarchy in Mathlib). No error found. Only the standard axioms; the Lean statement was read by the author.
