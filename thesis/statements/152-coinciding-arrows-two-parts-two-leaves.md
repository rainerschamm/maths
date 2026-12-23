# Lemma 152: Coinciding forbidden arrows for a seed with two reached parts and two leaves

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: not about p. Used in [Theorem 153](153-seed-with-two-reached-parts-and-leaves.md) (class 16121311), whose notation it uses. [Index and notation](README.md).*

**Setting.** Two configurations $\omega=(S,C_1,C_2,V_1,V_2)$ and $\omega'=(S',C'_1,C'_2,V'_1,V'_2)$ of Theorem 153, each with five pairwise disjoint sets, numbered $0,\dots,4$ in this order. The *cells* are $x_{PQ}=|P\cap Q'|$; $h$ is their sum, $i=x_{00}=|S\cap S'|$, and $\Lambda$ is the number of arrows forbidden for both configurations. The forbidden pairs of a configuration are $0\to0$, $1\to0$, $2\to0$, $1\to3$, $2\to4$.

**Lemma 152.** Let all ten sets have at most $M$ points. If $i\le\frac34M$, then $\Lambda\le\frac34Mh$ or $\Lambda\le Mh-\frac1{16}M^{2}$.

*Proof.* The forbidden arrows of a configuration form the disjoint union of the products $P\times Q$ over its five forbidden pairs $P\to Q$ (the sets are disjoint). So $\Lambda$ is the sum of $x_{PP'}\,x_{QQ'}$ over the $25$ pairs of a forbidden pair $P\to Q$ of $\omega$ and a forbidden pair $P'\to Q'$ of $\omega'$. The forbidden pairs are $0\to0$, $1\to0$, $2\to0$, $1\to3$, $2\to4$. The $25$ products are:

| pairs | products | attached to |
|---|---|---|
| $P\to0$ with $P'\to0$ ($P,P'\in\{0,1,2\}$) | $i\,x_{PP'}$ (nine) | $x_{PP'}$ |
| $P\to0$ with $1\to3$, resp. $2\to4$ | $x_{P1}\,x_{03}$, resp. $x_{P2}\,x_{04}$ (six) | $x_{P1}$, resp. $x_{P2}$ |
| $1\to3$, resp. $2\to4$, with $P'\to0$ | $x_{1P'}\,x_{30}$, resp. $x_{2P'}\,x_{40}$ (six) | $x_{30}$, resp. $x_{40}$ |
| $1\to3$ with $1\to3$; $1\to3$ with $2\to4$; $2\to4$ with $1\to3$; $2\to4$ with $2\to4$ | $x_{11}x_{33}$, $x_{12}x_{34}$, $x_{21}x_{43}$, $x_{22}x_{44}$ | $x_{33}$, $x_{34}$, $x_{43}$, $x_{44}$ |

Attaching each product as shown gives the identity

$$
\begin{aligned}
Mh-\Lambda={}&\sum_{P=0}^{2}\Big[x_{P0}\,(M-i)+x_{P1}\,(M-i-x_{03})+x_{P2}\,(M-i-x_{04})\Big]\\
&+x_{30}\,(M-x_{10}-x_{11}-x_{12})+x_{40}\,(M-x_{20}-x_{21}-x_{22})\\
&+x_{33}\,(M-x_{11})+x_{34}\,(M-x_{12})+x_{43}\,(M-x_{21})+x_{44}\,(M-x_{22})+M\,\Sigma_{10},
\end{aligned}
$$

where $\Sigma_{10}$ is the sum of the ten cells $x_{03},x_{04},x_{13},x_{14},x_{23},x_{24},x_{31},x_{32},x_{41},x_{42}$. Each of the $25$ cells occurs once in front of a bracket. Every bracket is non-negative: $i+x_{03}$ and $i+x_{04}$ count points of $S$, $x_{10}+x_{11}+x_{12}$ points of $C_1$, $x_{20}+x_{21}+x_{22}$ points of $C_2$.

Suppose the second bound fails, $Mh-\Lambda<\frac1{16}M^{2}$. Then every term on the right is smaller than $\frac1{16}M^{2}$.

- The term of $x_{00}=i$ is $i(M-i)$; with $i\le\frac34M$ this forces $i<\frac{1-\sqrt3/2}2M<\frac1{14}M$.
- The terms $Mx_{03}$, $Mx_{04}$ give $x_{03},x_{04}<\frac1{16}M$.
- So the brackets of the nine cells $x_{PP'}$, $P,P'\le2$, are larger than $M-\frac M{14}-\frac M{16}>\frac67M$, and these cells are smaller than $\frac1{16}M^{2}/\frac67M<\frac1{13}M$.
- Hence $x_{10}+x_{11}+x_{12}$ and $x_{20}+x_{21}+x_{22}$ are smaller than $\frac3{13}M<\frac14M$, the brackets of $x_{30},x_{40}$ are larger than $\frac34M$, and those of $x_{33},x_{34},x_{43},x_{44}$ larger than $\frac{12}{13}M$.

So every bracket is at least $\frac34M$, $Mh-\Lambda\ge\frac34Mh$, and $\Lambda\le\frac14Mh$: the first bound holds. **Q.E.D.**

## Remarks

- The proof gives in fact $\Lambda\le\frac14Mh$ in its first case.
- `scripts/thm153_lemma_check.py` tests the lemma arrow by arrow on 36,394 random pairs; no violation.
- Checked by a second AI session, not reviewed by a person: it re-derived the 25 products and the identity, checked the chain of inequalities, and searched for counterexamples by simulated annealing over the cells ($M=8$ to $64$); none found.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: all 25 products, the identity, the non-negativity of every bracket and the case analysis were derived again by hand, and the lemma was tested arrow by arrow on about 39,000 pairs.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.s152_lemma152` (`Maths/Statements/S152.lean`); only $|S|,|C_1|,|C_2|\le M$ are needed, and the first alternative sharpens to $\Lambda\le\frac14Mh$. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
