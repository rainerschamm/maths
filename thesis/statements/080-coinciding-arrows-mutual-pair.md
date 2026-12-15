# Lemma 80: Coinciding forbidden arrows of two mutual-pair configurations

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: not about p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

This is the combinatorial part of the proof of [Theorem 79](079-mutual-pair-frames-present.md); compare [Lemma 78](078-coinciding-arrows-chain.md).

**Setting.** A *configuration* is a tuple $\omega=(R,Q,T,V)$ of disjoint sets of points. Its *forbidden pairs* are

$$
R\to Q,\qquad Q\to R,\qquad T\to Q,\qquad\text{and}\qquad\begin{cases}V\to T&\text{(type A)}\\ T\to V&\text{(type B),}\end{cases}
$$

and its *forbidden arrows* are the arrows $u\to w$ with $u\in X$, $w\in Y$ for a forbidden pair $X\to Y$. Let $\omega'=(R',Q',T',V')$ be a second configuration of the same type. Write $x_{XY'}=|X\cap Y'|$ for the $16$ *cells*, $a$ for the sum of all $16$, and $\Lambda$ for the number of arrows that are forbidden for both. Suppose all eight sets have at most $M$ points.

**Lemma 80.** If $x_{RR'}\le\frac34M$ and $x_{QR'}\le\frac34M$, then

$$
\Lambda\le\tfrac34\,M\,a\qquad\text{or}\qquad\Lambda\le M\,a-\tfrac18M^{2}.
$$

*Proof.* As in Lemma 78, $\Lambda$ is the sum of the products $x_{XX'}\,x_{YY'}$ over all pairs of a forbidden pair $X\to Y$ of $\omega$ and a forbidden pair $X'\to Y'$ of $\omega'$. Abbreviate

$$
\alpha=x_{RR'},\ \ \xi=x_{QQ'},\ \ a_1=x_{RQ'},\ \ b_1=x_{QR'},\ \ c=x_{RT'},\ \ d=x_{QT'},\ \ e=x_{TR'},\ \ f=x_{TQ'},\ \ \eta=x_{TT'},\ \ \zeta=x_{VV'} .
$$

The nine pairs of forbidden pairs that involve only $R\to Q$, $Q\to R$, $T\to Q$ give, for both types,

$$
\Lambda_{\rm core}=2\alpha\xi+2a_1b_1+\xi\,(c+e+\eta)+d\,a_1+f\,b_1 .
$$

(In order: $(R\to Q,R'\to Q')$ and $(Q\to R,Q'\to R')$ give $\alpha\xi$ each; $(R\to Q,Q'\to R')$ and $(Q\to R,R'\to Q')$ give $a_1b_1$ each; $(R\to Q,T'\to Q')$ gives $c\,\xi$; $(T\to Q,R'\to Q')$ gives $e\,\xi$; $(T\to Q,T'\to Q')$ gives $\eta\,\xi$; $(Q\to R,T'\to Q')$ gives $d\,a_1$; $(T\to Q,Q'\to R')$ gives $f\,b_1$.) The seven pairs that involve the fourth forbidden pair give

$$
\Lambda_{\rm A}=d\,x_{RV'}+c\,x_{QV'}+d\,x_{TV'}+f\,x_{VR'}+e\,x_{VQ'}+f\,x_{VT'}+\eta\,\zeta,\qquad
\Lambda_{\rm B}=d\,x_{RV'}+(c+\eta)\,x_{QV'}+f\,x_{VR'}+(e+\eta)\,x_{VQ'}+\eta\,\zeta ,
$$

for type A and type B. So $\Lambda=\Lambda_{\rm core}+\Lambda_{\rm A}$, respectively $\Lambda_{\rm core}+\Lambda_{\rm B}$. Subtracting from $M$ times the sum of the cells, cell by cell:

$$
\begin{aligned}
Ma-\Lambda={}&\alpha\,(M-\xi)+\xi\,(M-\alpha)+a_1(M-b_1)+b_1(M-a_1)+(c+e+\eta)(M-\xi)+d\,(M-a_1)+f\,(M-b_1)+\Sigma_V,\\[2pt]
\Sigma_V^{\rm A}={}&x_{RV'}(M-d)+x_{QV'}(M-c)+x_{TV'}(M-d)+x_{VR'}(M-f)+x_{VQ'}(M-e)+x_{VT'}(M-f)+\zeta\,(M-\eta),\\[2pt]
\Sigma_V^{\rm B}={}&x_{RV'}(M-d)+x_{QV'}(M-c-\eta)+x_{VR'}(M-f)+x_{VQ'}(M-e-\eta)+\zeta\,(M-\eta)+M\,(x_{TV'}+x_{VT'}).
\end{aligned}
$$

Every bracket is non-negative: a cell has at most $M$ points, and $c+\eta\le|T'|\le M$, $e+\eta\le|T|\le M$.

*Case 1: $\xi,a_1,d,f\le\frac12M$ and $c,e,\eta\le\frac14M$.* Then every bracket is at least $\frac14M$ (for $M-\alpha$ and $M-b_1$ by the hypothesis; $M-c-\eta$ and $M-e-\eta$ are at least $\frac12M$). Every cell occurs once as a factor in front of a bracket. So $Ma-\Lambda\ge\frac14Ma$.

*Case 2: otherwise.* Then one term alone is at least $\frac18M^{2}$:

- if $\xi>\frac12M$: $\xi\,(M-\alpha)\ge\frac12M\cdot\frac14M$;
- if $a_1>\frac12M$: $a_1(M-b_1)\ge\frac18M^{2}$;
- if $f>\frac12M$: $f\,(M-b_1)\ge\frac18M^{2}$;
- if $d>\frac12M$ and $a_1\le\frac12M$: $d\,(M-a_1)\ge\frac14M^{2}$;
- if one of $c,e,\eta$ exceeds $\frac14M$ and $\xi\le\frac12M$: $(c+e+\eta)(M-\xi)\ge\frac18M^{2}$.

**Q.E.D.**

## Remarks and checks

- **What the hypothesis excludes.** Without it the lemma is false: for $\omega'=\omega$ every forbidden arrow coincides and $\Lambda=Ma$ exactly when all sets have $M$ points. The same happens for $R'=R$, $Q'=Q$ with $T'$ disjoint from $T$, and for $R'=Q$, $Q'=R$. In the proof of Theorem 79 the pairs with $x_{RR'}>\frac34M$ or $x_{QR'}>\frac34M$ are treated in another way, which uses that a configuration is determined by its first set.
- **A direct test.** `scripts/mutual_pair_frames.py` counts $\Lambda$ arrow by arrow for random pairs of configurations and checks that one of the two bounds holds (about 18000 pairs of each type; both cases occur).
- **The constants** are convenient, not sharp. A numerical search gives $\Lambda\le\frac{14}{15}Ma$ under the hypothesis, attained with $x_{RR'}=\frac34M$ and $Q'=Q$, $T'=T$, $V'=V$; that pattern falls under case 2.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for both types: all 16 pairs of forbidden pairs, the identity for $Ma-\Lambda$ and the two cases were derived again, and an arrow-by-arrow test on about 45,000 pairs per type, with adversarial perturbations, found no violation (worst ratio $14/15$).
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.s079_lemma80`, `s079_lemma80_sets` (`Maths/Random/S079Lam.lean`), in full generality (both types, all 16 cells). No error found. Only the standard axioms; the Lean statement was read by the author.
