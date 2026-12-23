# Lemma 156: Coinciding forbidden arrows of a seed, its class and the region of the class

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: not about p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This is the combinatorial part of step 2 of [Theorem 158](158-seed-class-shared-leaf.md). It is the analogue of [Lemma 152](152-coinciding-arrows-two-parts-two-leaves.md) for three sets, with the difference that the third set may have more than $M$ points.

**Setting.** A *configuration* is a triple $\omega=(S,C,R)$ of pairwise disjoint sets of points, numbered $0,1,2$ in this order, with the forbidden pairs $0\to0$, $1\to0$, $1\to2$. The *forbidden arrows* of $\omega$ are the arrows $u\to v$ with $u\in P$, $v\in Q$ for a forbidden pair $P\to Q$ (loops included for $0\to0$). For a second configuration $\omega'=(S',C',R')$ the nine *cells* are $x_{PQ}=|P\cap Q'|$ ($P,Q\in\{0,1,2\}$), $h$ is their sum, $i=x_{00}=|S\cap S'|$, and $\Lambda$ is the number of arrows that are forbidden for both configurations.

**Lemma 156.** Suppose $|S|,|C|,|S'|,|C'|\le M$ ($R$ and $R'$ may have any size). Then

$$
Mh-\Lambda=(M-i)\,(x_{00}+x_{01}+x_{10}+x_{11})+x_{02}\,(M-x_{01}-x_{11})+x_{20}\,(M-x_{10}-x_{11})+x_{22}\,(M-x_{11})+M\,(x_{12}+x_{21}), \tag{1}
$$

every bracket in (1) is non-negative, so $\Lambda\le Mh$; and if $i\le\frac34M$, then $\Lambda\le\frac1{14}Mh$ or $\Lambda\le Mh-\frac1{16}M^{2}$.

*Proof.* The forbidden arrows of a configuration are the disjoint union of the products $P\times Q$ over its three forbidden pairs (the sets are disjoint). So $\Lambda$ is the sum of $|P\cap P'|\cdot|Q\cap Q'|$ over the nine pairs of a forbidden pair $P\to Q$ of $\omega$ and a forbidden pair $P'\to Q'$ of $\omega'$:

| pair of $\omega$ | with $0'\to0'$ | with $1'\to0'$ | with $1'\to2'$ |
|---|---|---|---|
| $0\to0$ | $x_{00}x_{00}$ | $x_{01}x_{00}$ | $x_{01}x_{02}$ |
| $1\to0$ | $x_{10}x_{00}$ | $x_{11}x_{00}$ | $x_{11}x_{02}$ |
| $1\to2$ | $x_{10}x_{20}$ | $x_{11}x_{20}$ | $x_{11}x_{22}$ |

So $\Lambda=i\,(x_{00}+x_{01}+x_{10}+x_{11})+x_{02}(x_{01}+x_{11})+x_{20}(x_{10}+x_{11})+x_{22}x_{11}$, and subtracting this from $Mh=M\sum x_{PQ}$ gives (1). The brackets are non-negative: $i\le|S|\le M$; $x_{01}+x_{11}$ counts points of $C'$; $x_{10}+x_{11}$ counts points of $C$; $x_{11}\le|C|$. The sizes of $R$, $R'$ enter only through the cells $x_{02},x_{20},x_{22},x_{12},x_{21}$ in front of the brackets.

Let $i\le\frac34M$ and suppose that the second bound fails, $Mh-\Lambda<\frac1{16}M^{2}$. Every term on the right of (1) is then smaller than $\frac1{16}M^{2}$.

- The term of $x_{00}$ is $i(M-i)$. On $0\le i\le\frac34M$ it is smaller than $\frac1{16}M^2$ only for $i<\frac{1-\sqrt3/2}{2}M<\frac1{14}M$ (the roots of $i(M-i)=\frac1{16}M^{2}$ are $\frac{1\mp\sqrt3/2}2M\approx0.067M,\ 0.933M$).
- Hence $M-i>\frac{13}{14}M$, and $(M-i)(x_{01}+x_{10}+x_{11})<\frac1{16}M^{2}$ gives $x_{01}+x_{10}+x_{11}<\frac{14}{13\cdot16}M<\frac1{14}M$.
- So the brackets of $x_{02}$, $x_{20}$, $x_{22}$ exceed $\frac{13}{14}M$, those of $x_{00},x_{01},x_{10},x_{11}$ equal $M-i>\frac{13}{14}M$, and those of $x_{12},x_{21}$ equal $M$.

Every cell therefore has a bracket of at least $\frac{13}{14}M$, so $Mh-\Lambda\ge\frac{13}{14}Mh$ and $\Lambda\le\frac1{14}Mh$. **Q.E.D.**

## Remarks

- Compared with [Lemma 152](152-coinciding-arrows-two-parts-two-leaves.md) the products $x_{11}x_{02}$, $x_{11}x_{20}$ and $x_{11}x_{22}$ are attached to the cells of $R$ and $R'$ (with the brackets $M-x_{01}-x_{11}$, $M-x_{10}-x_{11}$, $M-x_{11}$), not to $x_{11}$. That is why no bound on $|R|$, $|R'|$ is needed: in Theorem 158 the region $R$ has about $\frac32L$ points.
- `scripts/thm158_lemma_check.py` tests the identity (1) and the bound arrow by arrow on 30,000 random pairs of explicit configurations ($M=4$ to $20$, $|R|,|R'|\le2M$; random pairs, pairs with the points of one configuration reshuffled, and pairs with part of the points replaced): the identity held in every pair and the bound in all 29,992 pairs with $i\le\frac34M$. This is a test, not a proof.

- Checked by a second AI session, not reviewed by a person. It re-derived the nine products and the identity, checked the chain of inequalities, and tested the lemma exhaustively over the cell vectors for $M=4,6,8$ (about two million cases, with the cells of $R$ up to $2M$); no violation.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the nine products, the identity and the case analysis by hand; no bracket subtracts a cell of $R$, so its size does not matter; tested on about 39,000 pairs.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.s156_identity`, `s156_lemma156` (`Maths/Statements/S156.lean`), as stated; $|S'|\le M$ is not needed. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
