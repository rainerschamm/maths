# Lemma 84: Covering by a subset of a small set, with any constant

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for frames with six and more points. [Index and notation](README.md).*

[Lemma 60](060-covering-by-subset.md) finds, inside a set $D$ of $KL$ points, a subset $R$ of about $L$ points into which every point sends an arrow, and which is so thin that about $16L$ points are expected to receive no arrow from it. For trees of forced sets more than two steps deep, $16$ has to be replaced by a larger constant. The proof is the same.

**Lemma 84.** Let $c_1>0$ and $K>e^{(c_1+1)/q}$. Let $D$ be a set of $d$ points, $KL\le d\le L^{2}$, and $M$ a set of at most $n$ points (which may contain $D$), and suppose the arrows from $M$ into $D$ are present independently with probability $p$. Let $\rho$ be the integer with $c_1L<nq^{\rho}\le c_1L/q$, and let $X$ be the number of $\rho$-subsets $R\subseteq D$ such that every point of $M$ sends an arrow into $R$. Then $P(X=0)\to0$ as $n\to\infty$, uniformly in $d$ and in $M$: there is a sequence $\varepsilon_n\to0$, depending only on $q$, $c_1$ and $K$, with $P(X=0)\le\varepsilon_n$.

*Proof.* $E[X]=\binom d\rho(1-q^{\rho})^{|M|}$. Since $\rho\ge L-\log_{1/q}(c_1L/q)$ and $d/\rho\ge K$, $\binom d\rho\ge K^{\rho}\ge L^{-C}K^{L}$, and $K^{L}=e^{L\ln K}$ with $\ln K>(c_1+1)/q$. So $\binom d\rho\ge e^{(c_1+\frac12)L/q}$ for large $n$, while $(1-q^{\rho})^{|M|}\ge e^{-(c_1L/q)(1+o(1))}$. Hence $E[X]\to\infty$.

For two $\rho$-subsets with $i$ common points, a point sends arrows into both with probability $1-2q^{\rho}+q^{2\rho-i}$. As in [Lemma 37](037-covering.md),

$$
\frac{E[X^{2}]}{E[X]^{2}}=\sum_{i=0}^{\rho}w_i\,g_i^{|M|},\qquad g_i^{|M|}\le\exp\!\Big(\frac{n\,q^{2\rho-i}}{(1-q^{\rho})^{2}}\Big),
$$

where the $w_i$ are hypergeometric probabilities. Write $m=\rho-i$; then $n\,q^{2\rho-i}=nq^{\rho}\cdot q^{m}$, so the exponent is $(1+o(1))\,nq^{\rho}q^{m}$.

- If $m\ge3\log_{1/q}L$, the exponent is at most $2c_1L^{-2}/q$, so these terms add up to at most $1+o(1)$.
- If $1\le m<3\log_{1/q}L$, the exponent is at most $(1+o(1))\,c_1L$, since $nq^{\rho}q^{m}\le(c_1L/q)\,q$. And $w_i\le(\rho d)^{m}/\binom d\rho\le e^{O(\log^{2}L)}e^{-(c_1+\frac12)L/q}$. Since $c_1<(c_1+\frac12)/q$, these terms tend to $0$.
- If $m=0$, the term is $1/E[X]$.

So $E[X^{2}]/E[X]^{2}\to1$. None of the bounds depends on $d$ or $|M|$ beyond $KL\le d\le L^{2}$ and $|M|\le n$. **Q.E.D.**

For $c_1=16$ this is Lemma 60.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$, for large $n$; the uniformity claim is right. In Theorems 85 and 86 it is applied finitely often, each time conditionally on a set fixed by other arrows.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.s084` (`Maths/Random/S044Lemma84.lean`), for every 0 < p < 1, uniformly in M, D and ρ; the cut-off 2 log L suffices. No error found. Only the standard axioms; the Lean statement was read by the author.
