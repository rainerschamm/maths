# Lemma 37: Covering a small set by a few chosen points

*Formerly Lemma 4 of open-frames.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

The integer $j$, the number $\kappa_j$ and the conditions (K1), (K2) are those of [Theorem 36](036-frame-319-present.md).

**Lemma 37.** Let $R$ be a set of $r\le\frac34\,j\kappa_jL$ points and $\Pi$ a set of $N\ge n/4$ points disjoint from $R$. Suppose the arrows from $R$ to $\Pi$ are present independently with probability $p$. Let $X$ be the number of $j$-element subsets $J\subseteq\Pi$ such that every point of $R$ sends an arrow into $J$. Then $P(X=0)\le B\,n^{-1/2}$ for a constant $B$ depending only on $q$ and $j$.

*Proof.* A fixed $J$ receives an arrow from a fixed point with probability $1-q^{j}$, so $E[X]=\binom Nj(1-q^{j})^{r}$. Since $(1-q^{j})^{r}\ge(1-q^{j})^{\frac34j\kappa_jL}=n^{-3j/4}$ and $\binom Nj\ge(n/4j)^{j}$,

$$
E[X]\ge\frac{n^{j/4}}{(4j)^{j}}.
$$

If $|J\cap J'|=i$, a fixed point of $R$ sends arrows into both with probability $1-2q^{j}+q^{2j-i}$. Hence

$$
\frac{E[X^{2}]}{E[X]^{2}}=\sum_{i=0}^{j}w_i\,g_i^{\,r},\qquad w_i=\frac{\binom ji\binom{N-j}{j-i}}{\binom Nj},\qquad g_i=\frac{1-2q^{j}+q^{2j-i}}{(1-q^{j})^{2}} .
$$

The $w_i$ are probabilities that add up to $1$, and $g_0=1$. So $E[X^{2}]/E[X]^{2}-1\le\sum_{i\ge1}w_ig_i^{\,r}$.

- For $i=j$: $w_jg_j^{\,r}=\binom Nj^{-1}(1-q^{j})^{-r}=1/E[X]$.
- For $1\le i\le j-1$: first, $w_i\le\binom ji\big(\tfrac{j}{N-j}\big)^{i}\le A\,n^{-i}$ with $A=(16j)^{j}$. Second, $g_i=1+\dfrac{q^{2j}(q^{-i}-1)}{(1-q^{j})^{2}}\le\exp\!\Big(\dfrac{q^{2j-i}}{(1-q^{j})^{2}}\Big)$, and $r\le j\kappa_jL\le j\,q^{-j}\ln(1/q)\,L$ because $\ln\frac1{1-x}\ge x$. So

$$
g_i^{\,r}\le\exp\!\Big(\frac{j\,q^{j-i}}{(1-q^{j})^{2}}\,L\ln\frac1q\Big)=n^{e_i},\qquad e_i=\frac{j\,q^{j-i}}{(1-q^{j})^{2}} .
$$

Put $m=j-i\in[1,j-1]$ and $h(m)=i-e_i=j-m-\dfrac{j\,q^{m}}{(1-q^{j})^{2}}$. The function $h$ is concave in $m$, so on $[1,j-1]$ it is at least $\min(h(1),h(j-1))$. By (K1), $h(1)\ge\frac12$; by (K2), $h(j-1)\ge\frac12$. Hence $w_ig_i^{\,r}\le A\,n^{-1/2}$.

By Chebyshev's inequality, $P(X=0)\le E[X^{2}]/E[X]^{2}-1\le(j-1)A\,n^{-1/2}+(4j)^{j}n^{-j/4}$. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$, for large $n$; it holds for $N\ge cn$ with any constant $c>0$, which Theorems 58 and 61 use.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S037.S037_cover` (`Maths/Random/S036Cover.lean`), with an explicit constant B/√n for all n ≥ 1; (K3) is not needed for the lemma (only for Theorem 36), and j ≥ 2 follows from (K1). No error found. Only the standard axioms; the Lean statement was read by the author.
