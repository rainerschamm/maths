# Lemma 180: Coinciding absent arrows for the chain with a hosted middle point

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: not about p. The combinatorial part of the proof of [Theorem 179](179-chain-with-a-hosted-middle-point.md); compare [Lemma 78](078-coinciding-arrows-chain.md). [Index and notation](README.md).*

**Setting.** A *configuration* is a tuple $\omega=(S,C,B,P_w,D)$ of disjoint sets of points. Its *forbidden pairs* are the pairs of classes

$$
S\to S,\qquad C\to S,\qquad B\to C,\qquad P_w\to C,\qquad B\to D,
$$

and its *forbidden arrows* are the arrows $u\to v$ with $u\in X$, $v\in Y$ for a forbidden pair $X\to Y$. Let $\omega'=(S',C',B',P_w',D')$ be a second configuration. For classes $X$ of $\omega$ and $Y'$ of $\omega'$ write $x_{XY'}=|X\cap Y'|$. Let $i=x_{SS'}$, let $a$ be the sum of the $x_{XY'}$ over the $24$ cells other than $S\cap S'$, and let $\Lambda$ be the number of arrows that are forbidden for both. Suppose $|S|,|C|,|B|,|P_w|\le M$ and $|D|\le2M$, and the same for $\omega'$.

**Lemma 180.** $\Lambda\le i^{2}+i\,a+0.92\,M\,a$.

*Proof.* $\Lambda$ is the sum of the products $x_{XX'}\,x_{YY'}$ over all pairs of a forbidden pair $X\to Y$ of $\omega$ and a forbidden pair $X'\to Y'$ of $\omega'$. The sources $X$ are $S,C,B,P_w$, with the targets $S$ (for $S$ and $C$), $C$ (for $P_w$), and $C$ and $D$ (for $B$).

*The products with a factor $i$.* $(S\to S,S'\to S')$ gives $i^2$. The other products whose target cell is $S\cap S'$ have source cells $C\cap C'$, $C\cap S'$, $S\cap C'$, and add up to $i\,(x_{CC'}+x_{CS'}+x_{SC'})\le i\,a$. The cell $S\cap S'$ occurs as a source cell only in $(S\to S,S'\to S')$.

*The others.* For a source cell $X\cap X'$ the target cells are $Y\cap Y'$ with $Y$ a target of $X$ and $Y'$ a target of $X'$, other than $S\cap S'$. The source cells $C\cap C'$, $C\cap S'$, $S\cap C'$ have no other target cell. So the remaining products are, by rows:

| | source cell(s) | target cells | weight $w$ | targets together at most |
|---|---|---|---|---|
| 1 | $B\cap B'$ | $C\cap C'$, $C\cap D'$, $D\cap C'$, $D\cap D'$ | $0.30$ | $\lvert C\rvert+\lvert D\rvert\le3M$ |
| 2 | $B\cap P_w'$ | $C\cap C'$, $D\cap C'$ | $0.92$ | $\lvert C'\rvert\le M$ |
| 3 | $P_w\cap B'$ | $C\cap C'$, $C\cap D'$ | $0.92$ | $\lvert C\rvert\le M$ |
| 4 | $P_w\cap P_w'$ | $C\cap C'$ | $0.92$ | $M$ |
| 5 | $B\cap C'$, $B\cap S'$ | $C\cap S'$, $D\cap S'$ | $0.6$ | $\lvert S'\rvert\le M$ |
| 6 | $C\cap B'$, $S\cap B'$ | $S\cap C'$, $S\cap D'$ | $0.6$ | $\lvert S\rvert\le M$ |
| 7 | $P_w\cap C'$, $P_w\cap S'$ | $C\cap S'$ | $0.6$ | $M$ |
| 8 | $C\cap P_w'$, $S\cap P_w'$ | $S\cap C'$ | $0.6$ | $M$ |

Every source cell involves $B$, $P_w$, $B'$ or $P_w'$, and no target cell does. So no cell is both a source and a target.

As in Lemma 78, write each product as $w$ times itself plus $(1-w)$ times itself. Bound the first part by $w\cdot x_{\rm source}\cdot(\text{last column})$, and charge the second part, $(1-w)\,x_{\rm source}\,x_{\rm target}$, to the target cell. Then the remaining sum is at most $\sum\kappa_{\rm cell}\,x_{\rm cell}$, where the charges $\kappa$ are, in units of $M$:

- *source cells:* $B\cap B'$: $0.30\cdot3=0.90$; the cells of rows 2 to 4: $0.92$; the cells of rows 5 to 8: $0.6$.
- *$C\cap C'$:* $0.70\,x_{BB'}+0.08\,(x_{BP_w'}+x_{P_wB'}+x_{P_wP_w'})$. Since $x_{BB'}+x_{BP_w'}\le|B|$ and $x_{P_wB'}+x_{P_wP_w'}\le|P_w|$, this is at most $0.70\,x_{BB'}+0.08(M-x_{BB'})+0.08M=0.62\,x_{BB'}+0.16M\le0.78M$.
- *$C\cap D'$:* $0.70\,x_{BB'}+0.08\,x_{P_wB'}\le0.70\,|B'|$. *$D\cap C'$:* $0.70\,x_{BB'}+0.08\,x_{BP_w'}\le0.70\,|B|$. *$D\cap D'$:* $0.70\,x_{BB'}$. All are at most $0.70M$.
- *$C\cap S'$:* $0.4\,(x_{BC'}+x_{BS'}+x_{P_wC'}+x_{P_wS'})\le0.4\,(|C'|+|S'|)\le0.8M$. *$D\cap S'$:* $0.4\,(x_{BC'}+x_{BS'})\le0.4M$.
- *$S\cap C'$, $S\cap D'$:* symmetrically at most $0.8M$ and $0.4M$.

Every charge is at most $0.92M$, so the remaining sum is at most $0.92\,M\,a$. **Q.E.D.**

## Remarks

- `scripts/thm179_check.py` counts $\Lambda$ arrow by arrow for 3,000 random pairs of configurations, half of them correlated (the second obtained by moving points of the first). There is no violation, and the largest value of $(\Lambda-i^2-ia)/(Ma)$ is $0.75$. A random search over 200,000 cell patterns (cell sizes with row sums at most the class sizes, $M=1$, $|D|\le2$) gives a largest $\Lambda_0/(Ma)$ of $0.80$. This value is attained exactly by $\omega'=\omega$ off $S$ with all classes at full size: $C=C'$, $B=B'$, $P_w=P_w'$, $D=D'$ give $\Lambda_0=4M^2$ and $a=5M$. The lemma needs only a constant below $1$.
- The class $D$ (the two leaves together) may have $2M$ points. That is why the weight of the row with source $B\cap B'$ is small. Its target $C\cap C'$ is then charged $0.70$ per point of $B\cap B'$, which is affordable because $B\cap B'$ and the cells with $P_w$ in front of $C\cap C'$ share the points of $C$.
- Checked by a second AI session, not reviewed by a person. Correct: all 25 pairs of forbidden pairs and every charge were derived again, and an arrow-by-arrow test of 4,000 pairs, 30% of them adversarial (whole classes mapped onto classes at full size), found no violation; the largest ratio was $0.800$.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S180.s180_coinciding` (`Maths/Random/S180Lam.lean`), as stated; the bound on |D'| for the second configuration is not used. No error found. Only the standard axioms; the Lean statement was read by the author.
