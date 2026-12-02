# Lemma 134: Coinciding forbidden arrows of two mutual-pair configurations with a missed fifth set

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: not about p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This is [Lemma 80](080-coinciding-arrows-mutual-pair.md) for configurations with a fifth set $U$ that is only the target of one more forbidden pair. It is the combinatorial part of the proof of [Theorem 135](135-mutual-pair-pendant-missed.md). Compare [Lemma 116](116-coinciding-arrows-five-sets.md), where the fifth set lies on a chain $B\to T\to V$.

**Setting.** A *configuration* is a tuple $\omega=(R,Q,T,V,U)$ of disjoint sets of points. Its *forbidden pairs* are

$$
R\to Q,\qquad Q\to R,\qquad T\to Q,\qquad\text{and}\qquad\begin{cases}T\to V,\ \ R\to U&\text{(case I)}\\ V\to T,\ \ V\to U&\text{(case II),}\end{cases}
$$

and its *forbidden arrows* are the arrows $y\to z$ with $y\in X$, $z\in Y$ for a forbidden pair $X\to Y$. (In case I the first four pairs are those of type B of Lemma 80, in case II those of type A; in the proof of Theorem 135 the set $V$ of case II is called $B$.) Let $\omega'=(R',Q',T',V',U')$ be a second configuration of the same case. Write $x_{XY'}=|X\cap Y'|$ for the $25$ *cells*, $a$ for their sum, and $\Lambda$ for the number of arrows that are forbidden for both. Suppose all ten sets have at most $M$ points.

**Lemma 134.** In both cases: if $x_{RR'}\le\frac34M$ and $x_{QR'}\le\frac34M$, then

$$
\Lambda\le\tfrac34\,M\,a\qquad\text{or}\qquad\Lambda\le M\,a-\tfrac18M^{2}.
$$

*Proof.* $\Lambda$ is the sum of the products $x_{XX'}\,x_{YY'}$ over all pairs of a forbidden pair $X\to Y$ of $\omega$ and a forbidden pair $X'\to Y'$ of $\omega'$ (an arrow $y\to z$ is forbidden for both exactly if $y\in X\cap X'$ and $z\in Y\cap Y'$ for such pairs, and distinct pairs of pairs give distinct arrows, because the sets of a configuration are disjoint). With the abbreviations of Lemma 80,

$$
\alpha=x_{RR'},\ \ \xi=x_{QQ'},\ \ a_1=x_{RQ'},\ \ b_1=x_{QR'},\ \ c=x_{RT'},\ \ d=x_{QT'},\ \ e=x_{TR'},\ \ f=x_{TQ'},\ \ \eta=x_{TT'},\ \ \zeta=x_{VV'},
$$

the 16 pairs of pairs among the first four forbidden pairs give $\Lambda_{\rm core}+\Lambda_{\rm B}$ (case I) or $\Lambda_{\rm core}+\Lambda_{\rm A}$ (case II), exactly as in Lemma 80. The nine pairs of pairs that involve the fifth forbidden pair give:

*Case I* (fifth pair $R\to U$): $(R\to U,R'\to Q')$: $\alpha\,x_{UQ'}$; $(R\to U,Q'\to R')$: $a_1x_{UR'}$; $(R\to U,T'\to Q')$: $c\,x_{UQ'}$; $(R\to U,T'\to V')$: $c\,x_{UV'}$; $(R\to U,R'\to U')$: $\alpha\,x_{UU'}$; $(R\to Q,R'\to U')$: $\alpha\,x_{QU'}$; $(Q\to R,R'\to U')$: $b_1x_{RU'}$; $(T\to Q,R'\to U')$: $e\,x_{QU'}$; $(T\to V,R'\to U')$: $e\,x_{VU'}$. So

$$
\Lambda_{\rm U}^{\rm I}=(\alpha+c)\,x_{UQ'}+a_1x_{UR'}+c\,x_{UV'}+\alpha\,x_{UU'}+(\alpha+e)\,x_{QU'}+b_1x_{RU'}+e\,x_{VU'} .
$$

*Case II* (fifth pair $V\to U$): $(V\to U,R'\to Q')$: $x_{VR'}x_{UQ'}$; $(V\to U,Q'\to R')$: $x_{VQ'}x_{UR'}$; $(V\to U,T'\to Q')$: $x_{VT'}x_{UQ'}$; $(V\to U,V'\to T')$: $\zeta\,x_{UT'}$; $(V\to U,V'\to U')$: $\zeta\,x_{UU'}$; $(R\to Q,V'\to U')$: $x_{RV'}x_{QU'}$; $(Q\to R,V'\to U')$: $x_{QV'}x_{RU'}$; $(T\to Q,V'\to U')$: $x_{TV'}x_{QU'}$; $(V\to T,V'\to U')$: $\zeta\,x_{TU'}$. So

$$
\Lambda_{\rm U}^{\rm II}=(x_{VR'}+x_{VT'})\,x_{UQ'}+x_{VQ'}x_{UR'}+\zeta\,(x_{UT'}+x_{UU'}+x_{TU'})+(x_{RV'}+x_{TV'})\,x_{QU'}+x_{QV'}x_{RU'} .
$$

Subtract from $M$ times the sum of the cells, cell by cell. For the 16 cells of Lemma 80 take its identity ($\Sigma_V^{\rm B}$ in case I, $\Sigma_V^{\rm A}$ in case II); for the nine cells in the row of $U$ or the column of $U'$, attach each product above to its factor in that row or column:

$$
\begin{aligned}
\text{(I)}\quad Ma-\Lambda={}&[\text{Lemma 80, type B}]+x_{UQ'}(M-\alpha-c)+x_{UR'}(M-a_1)+x_{UV'}(M-c)+x_{UU'}(M-\alpha)\\
&+x_{QU'}(M-\alpha-e)+x_{RU'}(M-b_1)+x_{VU'}(M-e)+M\,(x_{UT'}+x_{TU'}),\\[4pt]
\text{(II)}\quad Ma-\Lambda={}&[\text{Lemma 80, type A}]+x_{UQ'}(M-x_{VR'}-x_{VT'})+x_{UR'}(M-x_{VQ'})+(x_{UT'}+x_{UU'}+x_{TU'})(M-\zeta)\\
&+x_{QU'}(M-x_{RV'}-x_{TV'})+x_{RU'}(M-x_{QV'})+M\,(x_{UV'}+x_{VU'}),
\end{aligned}
$$

where $[\text{Lemma 80, type X}]$ stands for the right-hand side of the identity there, $\alpha(M-\xi)+\dots+\Sigma_V^{\rm X}$. Every one of the 25 cells occurs exactly once as a factor in front of a bracket. Every bracket is non-negative: a cell has at most $M$ points; $\alpha+c\le|R|$, $\alpha+e\le|R'|$, $x_{VR'}+x_{VT'}\le|V|$, $x_{RV'}+x_{TV'}\le|V'|$; and the brackets of Lemma 80 are non-negative as shown there.

*Case 1.* In case I: $\xi,a_1,d,f,\alpha\le\frac12M$ and $c,e,\eta\le\frac14M$. In case II: $\xi,a_1,d,f,\zeta,x_{VQ'},x_{QV'}\le\frac12M$, $c,e,\eta\le\frac14M$, and $x_{VR'}+x_{VT'}\le\frac34M$, $x_{RV'}+x_{TV'}\le\frac34M$. Then every bracket is at least $\frac14M$: those of Lemma 80 as in its case 1; in case I, $M-\alpha-c$ and $M-\alpha-e$ are at least $M-\frac12M-\frac14M$, $M-a_1$, $M-b_1$, $M-\alpha$ are at least $\frac14M$ (for $M-b_1$ by the hypothesis) and $M-c$, $M-e\ge\frac34M$; in case II the new brackets are at least $\frac14M$ by the conditions. So $Ma-\Lambda\ge\frac14Ma$.

*Case 2: otherwise.* Then one term alone is at least $\frac18M^{2}$. If the conditions of case 1 of Lemma 80 fail, one of the terms named in its case 2 is at least $\frac18M^{2}$; these terms occur in the identities above (which are the identity of Lemma 80 plus non-negative terms). Otherwise $\xi,a_1,d,f\le\frac12M$ and $c,e,\eta\le\frac14M$, and

- (case I) $\alpha>\frac12M$: $\alpha\,(M-\xi)\ge\frac12M\cdot\frac12M$;
- (case II) $\zeta>\frac12M$: $\zeta\,(M-\eta)\ge\frac12M\cdot\frac34M$ (a term of $\Sigma_V^{\rm A}$);
- (case II) $x_{VQ'}>\frac12M$: $x_{VQ'}(M-e)\ge\frac38M^{2}$; $x_{QV'}>\frac12M$: $x_{QV'}(M-c)\ge\frac38M^{2}$;
- (case II) $x_{VR'}+x_{VT'}>\frac34M$: one of the two exceeds $\frac38M$, and both have the bracket $M-f\ge\frac12M$ in $\Sigma_V^{\rm A}$, so that term is at least $\frac3{16}M^{2}$;
- (case II) $x_{RV'}+x_{TV'}>\frac34M$: one of the two exceeds $\frac38M$, and both have the bracket $M-d\ge\frac12M$ in $\Sigma_V^{\rm A}$.

**Q.E.D.**

## Remarks and checks

- **The sizes of $U$, $U'$.** The cells of $U$ and $U'$ occur only as factors in front of brackets, never inside one. So the lemma holds for $U,U'$ of any size, as long as the other eight sets have at most $M$ points (as for $V$ in [Theorem 115](115-mutual-pair-doubled.md)). Theorem 135 does not need this.
- **What the hypothesis excludes.** As in Lemma 80: for $\omega'=\omega$ with all sets of $M$ points, $\Lambda=Ma$.
- **A direct test** (`scripts/lemma134_check.py`): $\Lambda$ counted arrow by arrow for 2000 to 3000 pairs of configurations for each case and each $M\in\{4,6,8,12,16\}$ satisfying the hypothesis (random pairs, and pairs made from one configuration by permuting the roles of the five sets, replacing points and shrinking sets). The formula for $\Lambda$, the identity and one of the two bounds held for every pair. A hill-climbing search over the $25$ cells (row and column sums at most $M$, $M=8,12,20,40$, at least $M$ points in the cells) for a pattern violating both bounds found none; the closest patterns found had $\min(\Lambda-\frac34Ma,\ \Lambda-Ma+\frac18M^2)=-\frac18M^{2}$.
- Checked by a second AI session, not reviewed by a person. It re-derived $\Lambda$ in both cases and checked the identity by hand and on 20,000 random cell matrices; arrow by arrow on 38,773 pairs and by hill-climbing over the cells it found no violation (largest $\Lambda/(Ma)=0.933$).

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the nine new products in each case, both identities (each of the 25 cells once) and both cases; tested arrow by arrow on about 21,000 pairs, no violation (largest ratio $0.947$).
