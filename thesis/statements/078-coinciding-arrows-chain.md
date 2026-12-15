# Lemma 78: Coinciding absent arrows of two chain configurations

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: not about p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

This is the combinatorial part of the proof of [Theorem 77](077-frame-30191-present.md). It plays the role that the bound for $\Lambda$ plays in [Lemma 48](048-frame-215-few-common.md) and [Lemma 63](063-determined-few-common.md).

**Setting.** A *configuration* is a tuple $\omega=(S,C,P,Q,D)$ of disjoint sets of points. Its *forbidden pairs* are the pairs of classes

$$
C\to S,\qquad C\to P,\qquad C\to Q,\qquad P\to D,\qquad S\to S ,
$$

and its *forbidden arrows* are the arrows $u\to w$ with $u\in X$, $w\in Y$ for a forbidden pair $X\to Y$. Let $\omega'=(S',C',P',Q',D')$ be a second configuration. For classes $X$ of $\omega$ and $Y'$ of $\omega'$ write $x_{XY'}=|X\cap Y'|$, and call $X\cap Y'$ a *cell*. Let

- $i=x_{SS'}$;
- $a$ = the sum of the $x_{XY'}$ over all $24$ cells other than $S\cap S'$;
- $\Lambda$ = the number of arrows that are forbidden for both configurations.

Suppose $|S|,|C|,|P|,|D|\le M$ and $|S|+|P|+|Q|\le2.41\,M$, and the same for $\omega'$.

**Lemma 78.** $\Lambda\le i^{2}+i\,a+0.92\,M\,a$.

*Proof.* An arrow $u\to w$ is forbidden for both iff $u\in X\cap X'$ and $w\in Y\cap Y'$ for forbidden pairs $X\to Y$ of $\omega$ and $X'\to Y'$ of $\omega'$. So $\Lambda$ is the sum of the products $x_{XX'}\,x_{YY'}$ over all pairs of forbidden pairs. The classes that occur as $X$ are $C,P,S$, and those that occur as $Y$ are $S,P,Q,D$.

*The products with a factor $i$.* The product for $(S\to S,\ S'\to S')$ is $i^{2}$. The other products in which $Y\cap Y'=S\cap S'$ are $i\,(x_{CC'}+x_{CS'}+x_{SC'})\le i\,a$. No other product contains $i$, because $S\cap S'$ can be the cell $X\cap X'$ only for the pair $(S\to S,S'\to S')$.

*The remaining products.* Call their sum $\Lambda_0$. Listing them by the cell $X\cap X'$ (the *source*), with the cells $Y\cap Y'$ that go with it (its *targets*):

| | source | targets | $w$ | the targets together have at most |
|---|---|---|---|---|
| 1 | $C\cap C'$ | $S\cap P'$, $S\cap Q'$, $P\cap S'$, $P\cap P'$, $P\cap Q'$, $Q\cap S'$, $Q\cap P'$, $Q\cap Q'$ | $0.38$ | $|S|+|P|+|Q|\le2.41M$ points |
| 2 | $C\cap P'$ | $S\cap D'$, $P\cap D'$, $Q\cap D'$ | $0.30$ | $|D'|\le M$ |
| 3 | $C\cap S'$ | $P\cap S'$, $Q\cap S'$ | $0.38$ | $|S'|\le M$ |
| 4 | $P\cap C'$ | $D\cap S'$, $D\cap P'$, $D\cap Q'$ | $0.30$ | $|D|\le M$ |
| 5 | $P\cap P'$ | $D\cap D'$ | $0.28$ | $M$ |
| 6 | $P\cap S'$ | $D\cap S'$ | $0.28$ | $M$ |
| 7 | $S\cap C'$ | $S\cap P'$, $S\cap Q'$ | $0.38$ | $|S|\le M$ |
| 8 | $S\cap P'$ | $S\cap D'$ | $0.28$ | $M$ |

(For instance, row 3: $X=C$, $X'=S'$, so $Y\in\{S,P,Q\}$ and $Y'=S'$; the cell $S\cap S'$ is left out because it was counted above.) So

$$
\Lambda_0=\sum_{\text{rows}}x_{\text{source}}\cdot\big(\text{sum of the }x\text{ of its targets}\big).
$$

Split each row with its weight $w$: write the product as $w$ times itself plus $(1-w)$ times itself, bound the first part by $w\cdot x_{\text{source}}\cdot(\text{last column})$, and leave the second part as $(1-w)\,x_{\text{source}}\,x_{\text{target}}$ for each target. Then $\Lambda_0\le\sum_{\text{cells}}\kappa_{\text{cell}}\,x_{\text{cell}}$, where $\kappa$ of a cell is $w$ times the last column for the row in which it is the source, plus $(1-w)\,x_{\text{source}}$ for every row in which it is a target. Going through the cells, in units of $M$:

| cell | as source | as target | $\kappa/M$ at most |
|---|---|---|---|
| $C\cap C'$ | $0.38\cdot2.41$ | | $0.916$ |
| $C\cap P'$, $P\cap C'$ | $0.30$ | | $0.30$ |
| $C\cap S'$, $S\cap C'$ | $0.38$ | | $0.38$ |
| $P\cap P'$ | $0.28$ | $0.62\,x_{CC'}/M$ | $0.90$ |
| $P\cap S'$ | $0.28$ | $0.62\,(x_{CC'}+x_{CS'})/M$ | $0.90$ |
| $S\cap P'$ | $0.28$ | $0.62\,(x_{CC'}+x_{SC'})/M$ | $0.90$ |
| $S\cap Q'$ | | $0.62\,(x_{CC'}+x_{SC'})/M$ | $0.62$ |
| $Q\cap S'$ | | $0.62\,(x_{CC'}+x_{CS'})/M$ | $0.62$ |
| $P\cap Q'$, $Q\cap P'$, $Q\cap Q'$ | | $0.62\,x_{CC'}/M$ | $0.62$ |
| $S\cap D'$ | | $(0.70\,x_{CP'}+0.72\,x_{SP'})/M$ | $0.72$ |
| $P\cap D'$, $Q\cap D'$ | | $0.70\,x_{CP'}/M$ | $0.70$ |
| $D\cap S'$ | | $(0.70\,x_{PC'}+0.72\,x_{PS'})/M$ | $0.72$ |
| $D\cap P'$, $D\cap Q'$ | | $0.70\,x_{PC'}/M$ | $0.70$ |
| $D\cap D'$ | | $0.72\,x_{PP'}/M$ | $0.72$ |

The bounds in the last column use that cells in the same class add up to at most the size of that class: $x_{CC'}+x_{CS'}\le|C|$, $x_{CC'}+x_{SC'}\le|C'|$, $x_{CP'}+x_{SP'}\le|P'|$, $x_{PC'}+x_{PS'}\le|P|$, all at most $M$. Every cell has $\kappa\le0.92\,M$, and the cells that do not appear have $\kappa=0$. Hence $\Lambda_0\le0.92\,M\,a$. **Q.E.D.**

## Remarks and checks

- **The constant.** A numerical search over all overlap patterns with $|S|=|C|=|P|=|D|=M$ and $|Q|=0.4M$ gives a largest value of $\Lambda_0/(Ma)$ of about $0.74$ (attained with $C=C'$, $P=P'$, $D=D'$). Under the hypotheses of the lemma alone, with $|Q|$ free, an independent search reached $0.77$. The lemma only needs a constant below $1$.
- **Why it is below $1$.** Each point of a cell other than $S\cap S'$ costs a factor of about $1/n$ in the number of pairs of configurations, and gains at most $2^{\kappa}$. A gain of $2^{M}\approx n$ per point would cancel the cost. The cell that gains most is $C\cap C'$, whose points miss three classes at once; but those classes are then overlaps too and pay for themselves. The weights distribute each product between its two cells so that no cell is charged more than $0.92M$.
- **Where the size of $Q$ enters.** Only through $|S|+|P|+|Q|\le2.41M$, in the first row of the first table. A larger set $P\cup Q$ forces a smaller weight there, and the three cells that are both sources and targets are then charged more.
- **A direct test.** `scripts/lemma78_check.py` counts $\Lambda$ arrow by arrow for random pairs of configurations on a small set of points and compares it with the bound (40000 pairs, no violation; the largest value of $\Lambda_0/(Ma)$ was $0.41$), and searches for the worst overlap pattern (the value $0.74$ above). A second, independent test of the same kind found no violation either.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct: the list of products and every $\kappa$ were derived again (largest $0.916\le0.92$), and an arrow-by-arrow test on 30,421 random pairs found no violation.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S078.s078_coinciding` (`Maths/Random/S077Lam.lean`), as stated; the bound |S'|+|P'|+|Q'| ≤ 2.41M on the second configuration is not used. No error found. Only the standard axioms; the Lean statement was read by the author.
