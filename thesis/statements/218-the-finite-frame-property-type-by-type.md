# Proposition 218: The finite frame property, type by type

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. Reduces the question whether $ML^{as}$ is the logic of its finite frames ([Proposition 203](203-between-two-logics.md)) to a question about finitely many types at each depth and number of variables. [Index and notation](README.md).*

Fix $p$. Notation as in Proposition 203: $\mathcal C$ is the class of the finite frames with a central point, $\mathcal C_{na}\subseteq\mathcal C$ the ones that are not absent, $\Lambda$ the logic of $\mathcal C_{na}$; $ML^{as}\subseteq\Lambda$.

**Types.** Fix $m$ propositional variables. The *0-type* of a point under a valuation is the set of the variables true at it; its *$(k+1)$-type* is the pair of its 0-type and the set of the $k$-types of its successors. For each $d$ there are finitely many $d$-types; a $d$-type determines the $k$-types of the point for $k<d$; for each $d$-type $\tau$ there is a formula $\hat\tau$ of modal depth at most $d$ in the $m$ variables that holds at a point exactly when the point has the type $\tau$ (for $\tau=(c,S)$ take $\hat c\wedge\bigwedge_{\sigma\in S}\Diamond\hat\sigma\wedge\Box\bigvee_{\sigma\in S}\hat\sigma$, which is $\hat c\wedge\Box\bot$ for $S=\emptyset$); and the truth of a formula of depth at most $d$ in these variables at a point depends only on the $d$-type of the point (all by induction on $d$). For a formula $\varphi$ of depth at most $d$ let $T_\varphi$ be the set of the $d$-types at whose points $\varphi$ is false. A frame *realises* $\tau$ if some point has the type $\tau$ under some valuation. Put $p_n(\tau)=\Pr(\mathcal G_n\text{ realises }\tau)$, and divide the $d$-types into

- $\mathcal N_{d,m}$: realised by some frame of $\mathcal C_{na}$;
- $\mathcal Z_{d,m}$: realised by no frame of $\mathcal C$;
- $\mathcal A_{d,m}$: the others, realised by frames of $\mathcal C$, all of which are absent.

**Proposition 218.** (a) For a formula $\varphi$ of depth at most $d$ in $m$ variables: $\varphi\in ML^{as}$ iff $p_n(\tau)\to0$ for every $\tau\in T_\varphi$.

(b) $p_n(\tau)\to0$ for every $\tau\in\mathcal Z_{d,m}$, and $\limsup_np_n(\tau)>0$ for every $\tau\in\mathcal N_{d,m}$.

(c) $ML^{as}$ and $\Lambda$ contain the same formulae of depth at most $d$ in $m$ variables iff $p_n(\tau)\to0$ for every $\tau\in\mathcal A_{d,m}$. Consequently $ML^{as}=\Lambda$ (the finite frame property of $ML^{as}$ with respect to its frames with a central point) iff this holds for all $d$ and $m$.

(d) For $\tau\in\mathcal A_{d,m}$ with $p_n(\tau)\to0$, the formula $\neg\hat\tau$ is in $ML^{as}$ and in $\Lambda$; it is not in $ML^r$ (some frame of $\mathcal C$ refutes it). For $\tau\in\mathcal A_{d,m}$ with $\limsup_np_n(\tau)>0$, $\neg\hat\tau\in\Lambda\setminus ML^{as}$.

## Proof

(a) A frame refutes $\varphi$ iff some point has, under some valuation, a type in $T_\varphi$. So $\Pr(\mathcal G_n\not\models\varphi)$ lies between $\max_{\tau\in T_\varphi}p_n(\tau)$ and $\sum_{\tau\in T_\varphi}p_n(\tau)$, and $T_\varphi$ is finite.

(b) Let $\tau\in\mathcal Z_{d,m}$. Then $\neg\hat\tau$ is valid on every frame of $\mathcal C$. $ML^r$ is the logic of its finite frames, and these are exactly the frames of $\mathcal C$ (Goranko and Kapron 2003, Corollary 1 and Lemma 2.4; Goranko 2020, Propositions 3.4 and 3.5; that a normal logic with the finite model property is the logic of its finite frames is Segerberg's theorem, Blackburn, de Rijke and Venema, *Modal Logic*, Theorem 3.28). Hence $\neg\hat\tau\in ML^r\subseteq ML^{as}$ (for every $p$: [logic.md](../logic.md), section 0, as in Proposition 203(b)), that is, $p_n(\tau)=\Pr(\mathcal G_n\not\models\neg\hat\tau)\to0$. Let $\tau\in\mathcal N_{d,m}$, realised by $\mathcal F\in\mathcal C_{na}$. If $\mathcal G_n$ maps onto $\mathcal F$, the valuation of $\mathcal F$ pulled back to $\mathcal G_n$ gives a point of type $\tau$ (onto p-morphisms preserve types); so $p_n(\tau)\ge\Pr(\mathcal G_n\twoheadrightarrow\mathcal F)$, whose upper limit is positive.

(c) Suppose $p_n(\tau)\to0$ for every $\tau\in\mathcal A_{d,m}$, and let $\varphi\in\Lambda$ have depth at most $d$. Every frame of $\mathcal C_{na}$ validates $\varphi$, so $T_\varphi$ contains no type of $\mathcal N_{d,m}$; hence $T_\varphi\subseteq\mathcal A_{d,m}\cup\mathcal Z_{d,m}$, and $\varphi\in ML^{as}$ by (a) and (b). With $ML^{as}\subseteq\Lambda$ the two logics agree on these formulae. Conversely, if $\tau\in\mathcal A_{d,m}$ has $p_n(\tau)\not\to0$, then $\neg\hat\tau$ is valid on every frame of $\mathcal C_{na}$, so it is in $\Lambda$, and it is not in $ML^{as}$ by (a), since $T_{\neg\hat\tau}=\{\tau\}$. The last sentence: every formula has some depth and some number of variables.

(d) As in (c), with (a); and a frame of $\mathcal C$ realises $\tau$, so it refutes $\neg\hat\tau$, while every frame of $\mathcal C$ validates $ML^r$. **Q.E.D.**

## Remarks

- **What is known.** At depth $d\le2$ the set $\mathcal A_{d,m}$ is empty: by [Proposition 205](205-depth-two.md)(a), applied to $\neg\hat\tau$, every type of depth at most 2 that a frame of $\mathcal C$ realises is realised by an anchor frame, which is present. At depth 3 with one variable, [Proposition 219](219-the-three-types-with-one-variable.md) determines the types realised by frames of $\mathcal C$: 131,520 of them. Of these, the types $\tau^*$ and $\tau^\dagger$ of [Theorem 215](215-a-type-that-random-frames-do-not-realise.md) and [Theorem 217](217-a-robust-witness.md) are in $\mathcal A_{3,1}$ with $p_n\to0$, and $t$, $T_2$, $T_3$, $T_4$ are in $\mathcal N_{3,1}$ (Theorems [208](208-a-frame-that-realises-t.md), [214](214-an-oscillating-frame-for-the-critical-type.md), [212](212-a-frame-for-the-types-of-the-central-point.md)). Since $L\subsetneq ML^{as}$ ([Theorem 216](216-conjecture-4-5-fails.md)), the finite frame property is the remaining candidate for a description of $ML^{as}$, and by (c) it holds at depth 3 with one variable iff no type of $\mathcal A_{3,1}$ is realised by random frames with probability bounded away from $0$ along infinitely many sizes.
- **The question type by type.** For each type of $\mathcal A_{d,m}$ three things can happen: $p_n(\tau)\to0$ (an axiom $\neg\hat\tau$ of $ML^{as}$, by (d)); $\tau$ is realised after all by a frame of $\mathcal C_{na}$ not yet known (then $\tau$ was in $\mathcal N$); or neither, a counterexample to the finite frame property. The types $t$ and $T_3,T_4$ were for a while candidates for the third case and turned out to be of the second.
- **$(a)$ describes $ML^{as}$ at each depth.** $ML^{as}\cap\mathrm{Fm}_{d,m}$ is determined by the set of the $d$-types with $p_n\to0$. In particular it is decidable once that set is known; whether it can be computed for all $d$ and $m$ is a form of the question whether $ML^{as}$ is decidable.

## Check

- The proof is elementary; the computation of $\mathcal A_{3,1}$ is in [Proposition 219](219-the-three-types-with-one-variable.md).
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, corrections of wording (made): the defining formula has depth at most $d$; the induction also needs that a $d$-type determines its $k$-types; the citations for the finite frame property of $ML^r$ and for $ML^r\subseteq ML^{as}$ at every $p$; the remark on depth $\le2$, which can say that $\mathcal A_{d,m}$ is empty. The referee checked both directions of (c), including types whose probability oscillates, and the citations against Goranko's paper.
