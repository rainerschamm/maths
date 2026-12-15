# Lemma 60: Covering by a subset of a small set

*Formerly Lemma J1 of eight-frames.md. Range of $p$: every p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Lemma 60.** Let $K>e^{17/q}$. Let $D$ be a set of $d$ points, $KL\le d\le L^{2}$, and $M$ a set of at most $n$ points (which may contain $D$), and suppose the arrows from $M$ into $D$ are present independently with probability $p$. Let $\rho$ be the integer with $16L<nq^{\rho}\le16L/q$, and let $X$ be the number of $\rho$-subsets $R\subseteq D$ such that every point of $M$ sends an arrow into $R$. Then $P(X=0)\to0$.

*Proof.* $E[X]=\binom d\rho(1-q^{\rho})^{|M|}$. Since $\rho\ge L-\log_{1/q}(16L/q)$ and $d/\rho\ge K$, $\binom d\rho\ge K^{\rho}\ge L^{-C}e^{17L/q}$, while $(1-q^{\rho})^{|M|}\ge e^{-(16L/q)(1+o(1))}$. So $E[X]\to\infty$, and $\binom d\rho\ge e^{16.5L/q}$ for large $n$.

For two $\rho$-subsets with $i$ common points, a point sends arrows into both with probability $1-2q^{\rho}+q^{2\rho-i}$. As in [Lemma 37](037-covering.md),

$$
\frac{E[X^{2}]}{E[X]^{2}}=\sum_{i=0}^{\rho}w_i\,g_i^{|M|},\qquad g_i^{|M|}\le\exp\!\Big(\frac{n\,q^{2\rho-i}}{(1-q^{\rho})^{2}}\Big)=\exp\!\Big((1+o(1))\,\frac{(nq^{\rho})^{2}}{n}\,q^{-i}\Big),
$$

where the $w_i$ are hypergeometric probabilities. Write $m=\rho-i$, so $q^{-i}=q^{m}\,n/(nq^{\rho})$ and the exponent is $(1+o(1))\,nq^{\rho}\,q^{m}$.

- If $m\ge3\log_{1/q}L$, the exponent is at most $17L^{-2}/q$, so these terms add up to at most $1+o(1)$.
- If $1\le m<3\log_{1/q}L$, the exponent is at most $(1+o(1))\,16L$, since $nq^{\rho}q^{m}\le(16L/q)\,q$. And $w_i\le(\rho d)^{m}/\binom d\rho\le e^{O(\log^{2}L)}e^{-16.5L/q}$. These terms tend to $0$.
- If $m=0$, the term is $1/E[X]$.

So $E[X^{2}]/E[X]^{2}\to1$. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$, for large $n$.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.s060` (`Maths/Random/S044Lemma84.lean`), for every 0 < p < 1, as the case c₁ = 16 of Lemma 84. No error found. Only the standard axioms; the Lean statement was read by the author.
