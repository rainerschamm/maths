# Lemma 137: Coinciding forbidden arrows of a triangle or a 3-cycle with a leaf

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: not about p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This is the combinatorial part of the proof of [Theorem 138](138-core-with-leaf.md). It adds a fifth set $V$ and a fifth forbidden pair $T\to V$ to [Lemma 122](122-coinciding-arrows-triangle.md) (part (a)) and to [Lemma 120](120-coinciding-arrows-three-cycle.md) (part (b)).

**Setting.** A *configuration* is a tuple of five disjoint sets of points, with a list of five *forbidden pairs*:

- (a) *triangle*: $\omega=(X,Y,W,T,V)$ with the forbidden pairs $Y\to X$, $W\to X$, $W\to Y$, $T\to J$, $T\to V$, where $J$ is one of $X$, $Y$, $W$ (the same for all configurations);
- (b) *cycle*: $\omega=(R,Q,S,T,V)$ with the forbidden pairs $Q\to R$, $S\to Q$, $R\to S$, $T\to S$, $T\to V$.

The *forbidden arrows* of $\omega$ are the arrows $u\to v$ with $u\in A$, $v\in B$ for a forbidden pair $A\to B$. Let $\omega'$ be a second configuration of the same kind, write $x_{AB'}=|A\cap B'|$ (or $x_{ik}$ with numbers for the sets) for the $25$ *cells*, $a$ for their sum, and $\Lambda$ for the number of arrows that are forbidden for both. Suppose all ten sets have at most $M$ points.

**Lemma 137.**

- (a) In the triangle case, number the sets $X,Y,W,T,V$ by $0,1,2,3,4$. If at least one of $x_{00},x_{11},x_{22}$ is at most $\frac78M$, then $\Lambda\le\frac34Ma$ or $\Lambda\le Ma-\frac1{16}M^{2}$.
- (b) In the cycle case, if $x_{RR'}$, $x_{QR'}$ and $x_{SR'}$ are all at most $\frac34M$, then $\Lambda\le\frac34Ma$ or $\Lambda\le Ma-\frac1{16}M^{2}$.

*Proof.* $\Lambda$ is the sum of the products $x_{AA'}\,x_{BB'}$ over the $25$ pairs of a forbidden pair $A\to B$ of $\omega$ and a forbidden pair $A'\to B'$ of $\omega'$. In both cases, $16$ of these pairs are those of Lemma 122, respectively Lemma 120 (the pairs that involve neither $T\to V$ nor $T'\to V'$); the other nine involve $T\to V$ or $T'\to V'$.

**(a)** Let $j\in\{0,1,2\}$ be the number of $J$. The nine new pairs give

$$
x_{13}x_{04}+x_{23}x_{04}+x_{23}x_{14}+x_{33}x_{j4}\;+\;x_{31}x_{40}+x_{32}x_{40}+x_{32}x_{41}+x_{33}x_{4j}\;+\;x_{33}x_{44}
$$

(the pairs $1\to0$, $2\to0$, $2\to1$, $3\to j$ of $\omega$ with $3\to4$ of $\omega'$; then $3\to4$ of $\omega$ with $1\to0$, $2\to0$, $2\to1$, $3\to j$ of $\omega'$; then $3\to4$ with $3\to4$). The identity of Lemma 122 expresses $Ma_{16}-\Lambda_{16}$ (sum of the $16$ cells $x_{ik}$, $i,k\le3$, and the $16$ old products) as a sum of terms (cell)$\times$(bracket). Attaching each new product to its factor with an index $4$:

$$
\begin{aligned}
Ma-\Lambda={}&\big[\text{the right side of the identity of Lemma 122}\big]\\
&+x_{04}\big(M-x_{13}-x_{23}-[j{=}0]\,x_{33}\big)+x_{14}\big(M-x_{23}-[j{=}1]\,x_{33}\big)+x_{24}\big(M-[j{=}2]\,x_{33}\big)\\
&+x_{40}\big(M-x_{31}-x_{32}-[j{=}0]\,x_{33}\big)+x_{41}\big(M-x_{32}-[j{=}1]\,x_{33}\big)+x_{42}\big(M-[j{=}2]\,x_{33}\big)\\
&+x_{44}\big(M-x_{33}\big)+M\,(x_{34}+x_{43}),
\end{aligned}
$$

where $[j{=}0]$ is $1$ if $j=0$ and $0$ otherwise. Each of the nine new cells occurs exactly once in front of a bracket. The new brackets are non-negative: the cells subtracted in a bracket of $x_{i4}$ lie in the column of $T'$, those in a bracket of $x_{4i}$ in the row of $T$, so their sum is at most $M$. The brackets of Lemma 122 are non-negative as shown there.

Suppose that the second bound fails: $Ma-\Lambda<\frac1{16}M^{2}$. Every term on the right is non-negative, so every term is smaller than $\frac1{16}M^{2}$. The proof of Lemma 122 uses only the terms of its identity; it gives, under the same hypothesis, that every cell $x_{ik}$ with $i,k\le2$ is at most $\frac12M$ if $i=k$ and at most $\frac16M$ otherwise, and that every bracket of its identity is at least $\frac13M$. In particular the brackets of $x_{13}$, $x_{23}$, $x_{31}$, $x_{32}$, $x_{33}$ in that identity, namely $M-x_{0j}$, $M-x_{0j}-x_{1j}$, $M-x_{j0}$, $M-x_{j0}-x_{j1}$, $M-x_{jj}$, are at least $\frac13M$, so

$$
x_{13},\ x_{23},\ x_{31},\ x_{32},\ x_{33}\ <\ \tfrac1{16}M^{2}\big/\tfrac13M=\tfrac3{16}M .
$$

Hence each new bracket is at least $M-3\cdot\frac3{16}M=\frac7{16}M$. So every bracket on the right is at least $\frac14M$, and $Ma-\Lambda\ge\frac14Ma$: the first bound holds.

**(b)** Use the abbreviations $\alpha_i,\beta_i,\gamma_i$ of Lemma 120 for the nine cells of $R,Q,S$ with $R',Q',S'$. The nine new pairs give

$$
x_{QT'}x_{RV'}+x_{ST'}x_{QV'}+x_{RT'}x_{SV'}+x_{TT'}x_{SV'}\;+\;x_{TQ'}x_{VR'}+x_{TS'}x_{VQ'}+x_{TR'}x_{VS'}+x_{TT'}x_{VS'}\;+\;x_{TT'}x_{VV'}
$$

(the pairs $Q\to R$, $S\to Q$, $R\to S$, $T\to S$ of $\omega$ with $T'\to V'$; then $T\to V$ with $Q'\to R'$, $S'\to Q'$, $R'\to S'$, $T'\to S'$; then $T\to V$ with $T'\to V'$). Attaching each to its factor with a $V$ or $V'$:

$$
\begin{aligned}
Ma-\Lambda={}&\big[\text{the right side of the identity of Lemma 120}\big]\\
&+x_{RV'}(M-x_{QT'})+x_{QV'}(M-x_{ST'})+x_{SV'}(M-x_{RT'}-x_{TT'})\\
&+x_{VR'}(M-x_{TQ'})+x_{VQ'}(M-x_{TS'})+x_{VS'}(M-x_{TR'}-x_{TT'})\\
&+x_{VV'}(M-x_{TT'})+M\,(x_{TV'}+x_{VT'}).
\end{aligned}
$$

The new cells occur once each, and the new brackets are non-negative (the subtracted cells lie in the column of $T'$ or in the row of $T$). The seven cells $x_{QT'},x_{ST'},x_{RT'},x_{TQ'},x_{TS'},x_{TR'},x_{TT'}$ (the *$T$-cells*) occur in the identity of Lemma 120 with the brackets $M-\beta_2$, $M-\gamma_2$, $M-\alpha_2$, $M-\gamma_0$, $M-\beta_1$, $M-\alpha_2$, $M-\alpha_2$.

*Case 1: $\alpha_1,\alpha_2,\beta_1,\beta_2,\gamma_1,\gamma_2\le\frac12M$.* With the hypothesis ($\alpha_0=x_{RR'}$, $\beta_0=x_{QR'}$, $\gamma_0=x_{SR'}\le\frac34M$), every bracket of the identity of Lemma 120 is at least $\frac14M$, as shown there. If some $T$-cell is larger than $\frac14M$, its term in that identity is at least $\frac14M\cdot\frac14M$, so $Ma-\Lambda\ge\frac1{16}M^{2}$: the second bound. Otherwise every $T$-cell is at most $\frac14M$, every new bracket is at least $M-\frac12M=\frac12M$, every bracket is at least $\frac14M$, and $\Lambda\le\frac34Ma$.

*Case 2: otherwise.* As in Lemma 120, one term of its identity alone is at least $\frac18M^{2}$, and all other terms are non-negative, so $\Lambda\le Ma-\frac18M^{2}$. **Q.E.D.**

## Remarks and checks

- **What the hypotheses exclude.** The same pairs as in Lemmas 122 and 120: $\omega'$ close to $\omega$ in all three sets of the triangle, respectively $R'$ close to one of the three sets of the cycle. A pair with $T'=T$ and $V'=V$ but the core far apart is not excluded and is covered: the two pairs $T\to J$, $T\to V$ alone give $\Lambda\le\frac23Ma$ on their three sets.
- **The constant $\frac1{16}$** (instead of $\frac18$ in Lemma 120) comes from Case 1 of (b); it changes only a constant in the far pairs of Theorem 138.
- **A direct test** (`scripts/lemma136_137_check.py`, patterns `triA`, `triB`, `triC`, `cyc`): $\Lambda$ counted arrow by arrow for 20,000 pairs of explicit configurations for each pattern and each $M=6,8,12,16$ (random pairs, nearly equal ones, ones with the five sets permuted, single and multiple replaced points, sets of sizes $M-3$ to $M$), keeping those that satisfy the hypothesis (about 80,000 for each triangle case and 62,000 for the cycle): one of the two bounds held in every pair.
- Checked by a second AI session, not reviewed by a person. It re-derived the new products and identities for the triangle (each $J$) and the cycle, and found no violation by simulated annealing over the cells ($M=16,32,64$).

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct, given Lemmas 120 and 122: (a) the nine new products for each $J$, the identity, and the step from the failure of the second bound to the new brackets being at least $\frac7{16}M$ (valid because every term of the identity is non-negative); (b) the brackets of the seven cells of $T$. Tested on about 33,000 pairs, no violation.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.s137_lemma137a`, `s137_lemma137b` (`Maths/Statements/S137.lean`), as stated. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
