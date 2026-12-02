# Lemma 116: Coinciding forbidden arrows of two mutual-pair configurations with five sets

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: not about p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This is [Lemma 80](080-coinciding-arrows-mutual-pair.md) for configurations that have both the fourth forbidden pair of type A and that of type B. It is the combinatorial part of the proof of [Theorem 117](117-mutual-pair-both-types.md).

**Setting.** A *configuration* is a tuple $\omega=(R,Q,T,V,B)$ of disjoint sets of points. Its *forbidden pairs* are

$$
R\to Q,\qquad Q\to R,\qquad T\to Q,\qquad B\to T,\qquad T\to V,
$$

and its *forbidden arrows* are the arrows $u\to w$ with $u\in X$, $w\in Y$ for a forbidden pair $X\to Y$. Let $\omega'=(R',Q',T',V',B')$ be a second configuration. Write $x_{XY'}=|X\cap Y'|$ for the $25$ *cells*, $a$ for their sum, and $\Lambda$ for the number of arrows that are forbidden for both. Suppose all ten sets have at most $M$ points.

**Lemma 116.** If $x_{RR'}\le\frac34M$ and $x_{QR'}\le\frac34M$, then

$$
\Lambda\le\tfrac34\,M\,a\qquad\text{or}\qquad\Lambda\le M\,a-\tfrac18M^{2}.
$$

*Proof.* $\Lambda$ is the sum of the products $x_{XX'}\,x_{YY'}$ over all pairs of a forbidden pair $X\to Y$ of $\omega$ and a forbidden pair $X'\to Y'$ of $\omega'$. With the abbreviations of Lemma 80,

$$
\alpha=x_{RR'},\ \ \xi=x_{QQ'},\ \ a_1=x_{RQ'},\ \ b_1=x_{QR'},\ \ c=x_{RT'},\ \ d=x_{QT'},\ \ e=x_{TR'},\ \ f=x_{TQ'},\ \ \eta=x_{TT'},
$$

the 25 pairs of forbidden pairs give

$$
\begin{aligned}
\Lambda={}&2\alpha\xi+2a_1b_1+\xi\,(c+e+\eta)+d\,a_1+f\,b_1\\
&+d\,x_{RB'}+c\,x_{QB'}+d\,x_{TB'}+f\,x_{BR'}+e\,x_{BQ'}+f\,x_{BT'}+\eta\,x_{BB'}\\
&+d\,x_{RV'}+(c+\eta)\,x_{QV'}+f\,x_{VR'}+(e+\eta)\,x_{VQ'}+\eta\,x_{VV'}\\
&+x_{BT'}\,x_{TV'}+x_{TB'}\,x_{VT'} .
\end{aligned}
$$

The first line is $\Lambda_{\rm core}$ of Lemma 80 (nine pairs), the second is $\Lambda_{\rm A}$ with $B$ in place of $V$ (the seven pairs that involve $B\to T$ or $B'\to T'$ but not $T\to V$, $T'\to V'$), the third is $\Lambda_{\rm B}$ (the seven pairs that involve $T\to V$ or $T'\to V'$ but not $B\to T$, $B'\to T'$), and the last line comes from the two pairs $(B\to T,\ T'\to V')$ and $(T\to V,\ B'\to T')$.

Subtract from $M$ times the sum of the cells, cell by cell; each product is attached to one of its two factors:

$$
\begin{aligned}
Ma-\Lambda={}&\alpha\,(M-\xi)+\xi\,(M-\alpha)+a_1(M-b_1)+b_1(M-a_1)+(c+e+\eta)(M-\xi)+d\,(M-a_1)+f\,(M-b_1)\\
&+x_{RB'}(M-d)+x_{QB'}(M-c)+x_{TB'}(M-d)+x_{BR'}(M-f)+x_{BQ'}(M-e)+x_{BT'}(M-f)+x_{BB'}(M-\eta)\\
&+x_{RV'}(M-d)+x_{QV'}(M-c-\eta)+x_{VR'}(M-f)+x_{VQ'}(M-e-\eta)+x_{VV'}(M-\eta)\\
&+x_{TV'}(M-x_{BT'})+x_{VT'}(M-x_{TB'})+M\,(x_{BV'}+x_{VB'}).
\end{aligned}
$$

Every one of the 25 cells occurs exactly once as a factor in front of a bracket. Every bracket is non-negative: a cell has at most $M$ points, and $c+\eta\le|T'|\le M$, $e+\eta\le|T|\le M$.

*Case 1: $\xi,a_1,d,f,x_{BT'},x_{TB'}\le\frac12M$ and $c,e,\eta\le\frac14M$.* Then every bracket is at least $\frac14M$: $M-\alpha$ and $M-b_1$ by the hypothesis, the others are at least $\frac12M$. So $Ma-\Lambda\ge\frac14Ma$.

*Case 2: otherwise.* Then one term alone is at least $\frac18M^{2}$:

- if $\xi>\frac12M$: $\xi\,(M-\alpha)\ge\frac12M\cdot\frac14M$;
- if $a_1>\frac12M$: $a_1(M-b_1)\ge\frac18M^{2}$;
- if $f>\frac12M$: $f\,(M-b_1)\ge\frac18M^{2}$;
- if $d>\frac12M$ and $a_1\le\frac12M$: $d\,(M-a_1)\ge\frac14M^{2}$;
- if one of $c,e,\eta$ exceeds $\frac14M$ and $\xi\le\frac12M$: $(c+e+\eta)(M-\xi)\ge\frac18M^{2}$;
- if $x_{BT'}>\frac12M$ and $f\le\frac12M$: $x_{BT'}(M-f)\ge\frac14M^{2}$;
- if $x_{TB'}>\frac12M$ and $d\le\frac12M$: $x_{TB'}(M-d)\ge\frac14M^{2}$.

**Q.E.D.**

## Remarks and checks

- **The two new products** $x_{BT'}x_{TV'}$ and $x_{TB'}x_{VT'}$ are large when $B$ lies in $T'$ and $T$ in $V'$ (or the other way round): the configuration $\omega'$ is then $\omega$ shifted by one step along $B\to T\to V$. Then the cell $x_{BT'}$ (or $x_{TB'}$) is itself large, and its own term gives the second bound.
- **A direct test** (not kept as a script): $\Lambda$ counted arrow by arrow for 19,970 random pairs of configurations satisfying the hypothesis, with $M=8$ and $M=12$, among them configurations obtained from one another by exchanging the roles of the five sets and replacing some points. One of the two bounds held for every pair (the first for 19,439, only the second for 531).
- Checked by a second AI session, not reviewed by a person. It derived $\Lambda$ again from the 25 pairs of forbidden pairs and found no error. Its own test, arrow by arrow, covered 210,000 pairs with $M$ between 4 and 16 (random pairs, nearly identical ones, both shifts along $B\to T\to V$, exchanged roles, sets smaller than $M$): the formula for $\Lambda$, the identity and one of the two bounds held for every pair, and the largest $\Lambda/(Ma)$ seen was $0.947$. A search for a violation by hill-climbing over the cells found none.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: all 25 products, the identity and both cases were derived again; an arrow-by-arrow test on 21,274 pairs (random, near-identical, permuted, adversarial) found no violation (worst ratio $0.946$).
