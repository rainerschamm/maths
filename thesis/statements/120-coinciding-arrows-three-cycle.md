# Lemma 120: Coinciding forbidden arrows of two three-cycle configurations

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: not about p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This is the combinatorial part of the proof of [Theorem 121](121-three-cycle-with-pendant.md); compare [Lemma 80](080-coinciding-arrows-mutual-pair.md).

**Setting.** A *configuration* is a tuple $\omega=(R,Q,S,T)$ of disjoint sets of points. Its *forbidden pairs* are

$$
Q\to R,\qquad S\to Q,\qquad R\to S,\qquad T\to S,
$$

and its *forbidden arrows* are the arrows $u\to w$ with $u\in X$, $w\in Y$ for a forbidden pair $X\to Y$. Let $\omega'=(R',Q',S',T')$ be a second configuration. Write $x_{XY'}=|X\cap Y'|$ for the $16$ *cells*, $a$ for their sum, and $\Lambda$ for the number of arrows that are forbidden for both. Suppose all eight sets have at most $M$ points.

**Lemma 120.** If $x_{RR'}\le\frac34M$, $x_{QR'}\le\frac34M$ and $x_{SR'}\le\frac34M$, then

$$
\Lambda\le\tfrac34\,M\,a\qquad\text{or}\qquad\Lambda\le M\,a-\tfrac18M^{2}.
$$

*Proof.* $\Lambda$ is the sum of the products $x_{XX'}\,x_{YY'}$ over the 16 pairs of a forbidden pair $X\to Y$ of $\omega$ and a forbidden pair $X'\to Y'$ of $\omega'$. Abbreviate the nine cells of $R,Q,S$ with $R',Q',S'$ by

$$
\alpha_0=x_{RR'},\ \alpha_1=x_{QQ'},\ \alpha_2=x_{SS'};\qquad\beta_0=x_{QR'},\ \beta_1=x_{SQ'},\ \beta_2=x_{RS'};\qquad\gamma_0=x_{SR'},\ \gamma_1=x_{RQ'},\ \gamma_2=x_{QS'} .
$$

(The $\alpha$ are the cells of $\omega'=\omega$; the $\beta$ those of $\omega'$ equal to $\omega$ turned by one step, $R'=Q$, $Q'=S$, $S'=R$; the $\gamma$ those of $\omega$ turned by two steps.) The nine pairs that do not involve $T\to S$ or $T'\to S'$ give

$$
\alpha_0\alpha_1+\alpha_1\alpha_2+\alpha_2\alpha_0\;+\;\beta_0\beta_1+\beta_1\beta_2+\beta_2\beta_0\;+\;\gamma_0\gamma_1+\gamma_1\gamma_2+\gamma_2\gamma_0 .
$$

(For instance $(Q\to R,\ Q'\to R')$ gives $x_{QQ'}x_{RR'}=\alpha_1\alpha_0$; $(Q\to R,\ R'\to S')$ gives $x_{QR'}x_{RS'}=\beta_0\beta_2$; $(Q\to R,\ S'\to Q')$ gives $x_{QS'}x_{RQ'}=\gamma_2\gamma_1$; the other six are obtained by turning $\omega$.) The seven pairs that involve $T\to S$ or $T'\to S'$ give

$$
x_{QT'}\,\beta_2+x_{ST'}\,\gamma_2+x_{RT'}\,\alpha_2\;+\;x_{TQ'}\,\gamma_0+x_{TS'}\,\beta_1+x_{TR'}\,\alpha_2\;+\;x_{TT'}\,\alpha_2 .
$$

(In order: $(Q\to R,T'\to S')$, $(S\to Q,T'\to S')$, $(R\to S,T'\to S')$, $(T\to S,Q'\to R')$, $(T\to S,S'\to Q')$, $(T\to S,R'\to S')$, $(T\to S,T'\to S')$.) $\Lambda$ is the sum of the two displays.

Subtract from $M$ times the sum of the cells, cell by cell, attaching each product to one of its factors:

$$
\begin{aligned}
Ma-\Lambda={}&\alpha_0(M-\alpha_1)+\alpha_1(M-\alpha_2)+\alpha_2(M-\alpha_0)\\
&+\beta_0(M-\beta_2)+\beta_1(M-\beta_0)+\beta_2(M-\beta_1)\\
&+\gamma_0(M-\gamma_2)+\gamma_2(M-\gamma_1)+\gamma_1(M-\gamma_0)\\
&+x_{QT'}(M-\beta_2)+x_{ST'}(M-\gamma_2)+x_{RT'}(M-\alpha_2)+x_{TQ'}(M-\gamma_0)+x_{TS'}(M-\beta_1)+(x_{TR'}+x_{TT'})(M-\alpha_2).
\end{aligned}
$$

Each of the 16 cells occurs exactly once as a factor in front of a bracket, and every bracket is non-negative.

*Case 1: $\alpha_1,\alpha_2,\beta_1,\beta_2,\gamma_1,\gamma_2\le\frac12M$.* With the hypothesis ($\alpha_0,\beta_0,\gamma_0\le\frac34M$) every bracket is at least $\frac14M$. So $Ma-\Lambda\ge\frac14Ma$.

*Case 2: otherwise.* Then one term alone is at least $\frac18M^{2}$:

- if $\alpha_2>\frac12M$: $\alpha_2(M-\alpha_0)\ge\frac12M\cdot\frac14M$;
- if $\alpha_1>\frac12M$ and $\alpha_2\le\frac12M$: $\alpha_1(M-\alpha_2)\ge\frac14M^{2}$;
- if $\beta_1>\frac12M$: $\beta_1(M-\beta_0)\ge\frac18M^{2}$;
- if $\beta_2>\frac12M$ and $\beta_1\le\frac12M$: $\beta_2(M-\beta_1)\ge\frac14M^{2}$;
- if $\gamma_1>\frac12M$: $\gamma_1(M-\gamma_0)\ge\frac18M^{2}$;
- if $\gamma_2>\frac12M$ and $\gamma_1\le\frac12M$: $\gamma_2(M-\gamma_1)\ge\frac14M^{2}$.

**Q.E.D.**

## Remarks and checks

- **What the hypothesis excludes.** Three kinds of pairs: $\omega'$ close to $\omega$, to $\omega$ turned by one step, or to $\omega$ turned by two steps. For each, every forbidden arrow of the three pairs $Q'\to R'$, $S'\to Q'$, $R'\to S'$ can coincide with one of $\omega$, and $\Lambda=Ma$ is possible. In the proof of Theorem 121 these pairs are treated in another way.
- **A direct test** (not kept as a script): $\Lambda$ counted arrow by arrow for 98,062 random pairs of configurations satisfying the hypothesis, with $M=6,8,12$ and sets of different sizes, among them turned and nearly equal configurations. One of the two bounds held for every pair (the first for 96,773, only the second for 1,289).
- Checked by a second AI session, not reviewed by a person. It derived $\Lambda$ again from the 16 pairs and found no error. Its own test, arrow by arrow, covered 199,996 pairs with $M=4,6,8,12$ (random, nearly equal, both turns, all exchanges of roles, sets smaller than $M$): the formula for $\Lambda$ and one of the two bounds held for every pair, and the largest $\Lambda/(Ma)$ seen was $0.935$.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: all 16 products, the identity and both cases; tested on 20,226 pairs, no violation (worst ratio $0.933$).
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.s120_lemma120` (`Maths/Statements/S120.lean`), at the level of sets; only $|R|,|Q|,|S|\le M$ are needed. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
