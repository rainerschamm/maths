# Lemma 122: Coinciding forbidden arrows of two triangle configurations

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: not about p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This is the combinatorial part of the proof of [Theorem 123](123-triangle-with-pendant.md); compare [Lemma 80](080-coinciding-arrows-mutual-pair.md) and [Lemma 120](120-coinciding-arrows-three-cycle.md).

**Setting.** A *configuration* is a tuple $\omega=(X,Y,W,T)$ of disjoint sets of points. Let $J$ be one of $X$, $Y$, $W$ (the same for all configurations). The *forbidden pairs* of $\omega$ are

$$
Y\to X,\qquad W\to X,\qquad W\to Y,\qquad T\to J,
$$

and its *forbidden arrows* are the arrows $u\to v$ with $u\in A$, $v\in B$ for a forbidden pair $A\to B$. Let $\omega'=(X',Y',W',T')$ be a second configuration. Number the sets $0,1,2,3$ (for $X,Y,W,T$), let $j\in\{0,1,2\}$ be the number of $J$, and write $x_{ik}$ for the number of common points of set $i$ of $\omega$ and set $k$ of $\omega'$. These are the $16$ *cells*; $a$ is their sum, and $\Lambda$ is the number of arrows that are forbidden for both. Suppose all eight sets have at most $M$ points.

**Lemma 122.** If at least one of $x_{00},x_{11},x_{22}$ is at most $\frac78M$, then

$$
\Lambda\le\tfrac34\,M\,a\qquad\text{or}\qquad\Lambda\le M\,a-\tfrac1{16}M^{2}.
$$

*Proof.* $\Lambda$ is the sum of the products $x_{ik}\,x_{i'k'}$ over the 16 pairs of a forbidden pair $i\to i'$ of $\omega$ and a forbidden pair $k\to k'$ of $\omega'$. The nine pairs that do not involve the fourth forbidden pair give

$$
x_{11}x_{00}+x_{12}x_{00}+x_{12}x_{01}\;+\;x_{21}x_{00}+x_{22}x_{00}+x_{22}x_{01}\;+\;x_{21}x_{10}+x_{22}x_{10}+x_{22}x_{11}
$$

(the three groups are for $1\to0$, $2\to0$, $2\to1$ of $\omega$, each with $1\to0$, $2\to0$, $2\to1$ of $\omega'$). The seven others give

$$
x_{13}x_{0j}+x_{23}x_{0j}+x_{23}x_{1j}\;+\;x_{31}x_{j0}+x_{32}x_{j0}+x_{32}x_{j1}\;+\;x_{33}x_{jj}
$$

(the pairs of $\omega$ with $3\to j$ of $\omega'$; then $3\to j$ of $\omega$ with the pairs of $\omega'$; then $3\to j$ with $3\to j$).

Subtract from $M$ times the sum of the cells, cell by cell, attaching each product to one of its factors:

$$
\begin{aligned}
Ma-\Lambda={}&x_{11}(M-x_{00})+x_{12}(M-x_{00}-x_{01})+x_{21}(M-x_{00}-x_{10})\\
&+x_{00}(M-x_{22})+x_{01}(M-x_{22})+x_{10}(M-x_{22})+x_{22}(M-x_{11})\\
&+x_{13}(M-x_{0j})+x_{23}(M-x_{0j}-x_{1j})+x_{31}(M-x_{j0})+x_{32}(M-x_{j0}-x_{j1})+x_{33}(M-x_{jj})\\
&+M\,(x_{02}+x_{20}+x_{03}+x_{30}).
\end{aligned}
$$

Each of the 16 cells occurs exactly once as a factor in front of a bracket (the last four with the bracket $M$). Every bracket is non-negative: where two cells are subtracted they lie in one row ($x_{00}+x_{01}\le|X|$, $x_{j0}+x_{j1}\le|J|$) or in one column ($x_{00}+x_{10}\le|X'|$, $x_{0j}+x_{1j}\le|J'|$).

Suppose that the second bound fails: $Ma-\Lambda<\frac1{16}M^{2}$. Then every term on the right is smaller than $\frac1{16}M^{2}$. We show that every bracket is at least $\frac13M$, hence at least $\frac14M$, which gives the first bound.

*The diagonal.* The terms $x_{00}(M-x_{22})$, $x_{22}(M-x_{11})$, $x_{11}(M-x_{00})$ show: if $x_{00}>\frac12M$ then $x_{22}>\frac78M$; if $x_{22}>\frac12M$ then $x_{11}>\frac78M$; if $x_{11}>\frac12M$ then $x_{00}>\frac78M$. By hypothesis one of the three cells is at most $\frac78M$. If it is $x_{00}$, then $x_{11}\le\frac12M$, then $x_{22}\le\frac12M$, then $x_{00}\le\frac12M$; and likewise if it is $x_{11}$ or $x_{22}$. So

$$
x_{00},\ x_{11},\ x_{22}\le\tfrac12M .
$$

*The other cells.* Now $M-x_{22}\ge\frac12M$, so the terms of $x_{01}$ and $x_{10}$ give $x_{01},x_{10}\le\frac18M$. Then $M-x_{00}-x_{01}\ge\frac38M$ and $M-x_{00}-x_{10}\ge\frac38M$, so the terms of $x_{12}$ and $x_{21}$ give $x_{12},x_{21}\le\frac16M$. And the terms of $x_{02}$ and $x_{20}$ (bracket $M$) give $x_{02},x_{20}\le\frac1{16}M$.

*All brackets.* So every cell $x_{ik}$ with $i,k\in\{0,1,2\}$ is at most $\frac12M$ if $i=k$ and at most $\frac16M$ otherwise. Hence $M-x_{00}$, $M-x_{11}$, $M-x_{22}$, $M-x_{0j}$, $M-x_{j0}$, $M-x_{jj}$ are at least $\frac12M$, and each bracket with two cells subtracted is at least $M-\frac12M-\frac16M=\frac13M$ (of the two cells at most one is on the diagonal). **Q.E.D.**

## Remarks and checks

- **What the hypothesis excludes.** Only the pairs in which $\omega'$ is close to $\omega$ in all three sets of the triangle. Unlike the mutual pair of Lemma 80 and the cycle of Lemma 120, the triangle $Y\to X$, $W\to X$, $W\to Y$ cannot be turned or swapped onto itself, so there is no second kind of dangerous pair.
- **A direct test** (not kept as a script): $\Lambda$ counted arrow by arrow for about 50,000 random pairs for each of the three choices of $J$, with $M=8$ and $12$, sets of different sizes, exchanged roles and replaced points; the pairs with $x_{00},x_{11},x_{22}>\frac78M$ were left out. One of the two bounds held for every pair.
- Checked by a second AI session, not reviewed by a person. It derived $\Lambda$ again for each $J$ and found no error. Its own tests: 60,000 pairs of explicit configurations with $M=8,12,16$, arrows counted one by one (the formula, the identity and one of the two bounds held in every pair), and a search by simulated annealing over the cells with $M=16,32,64$, which found no pair violating both bounds; the worst case is $\omega'$ nearly equal to $\omega$ with one diagonal cell at $\frac78M$, where $Ma-\Lambda=\frac18M^{2}$.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: all 16 products for each $J$, the identity and the chain of implications; about 24,900 pairs tested per $J$, no violation (worst ratio $0.968$).
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.s122_lemma122` (`Maths/Statements/S122.lean`), as stated. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
