# Lemma 65: Weighted sums over independent sets

*Formerly Lemma P of absent-frames.md. Range of $p$: every p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Independent sets.** Let $a_k=\binom nkq^{k^{2}}$ be the expected number of independent $k$-sets and $U_k=nq^{k}$. Given that a $k$-set $S$ is independent, $X=|Z(S)\setminus S|$ is binomial with $n-k$ trials and success probability $q^{k}$, so with mean about $U_k$; and the set $Z(S)\setminus S$ is determined by the arrows that end in $S$. For $0\le\rho\le1$ and $r\ge0$,

$$
E[\rho^{X}]=(1-q^{k}(1-\rho))^{n-k},\qquad E[X^{r}\rho^{X}]\le C_r\,(1+U_k)^{r}\,e^{-(1-\rho)U_k}\quad(k\le L,\ n\text{ large}).
$$

**Lemma 65.** Let $\varphi$ be a function on $(0,\infty)$ with $\varphi(\gamma)\le A+B\ln^{+}\gamma-\theta\gamma$ for constants $A,B\ge0$, $\theta>0$. Then for every $r\ge0$

$$
\sum_{k\ge1}a_k\,(1+U_k)^{r}\,e^{L\varphi(U_k/L)}\le\exp\Big(L\,\sup_{\gamma>0}\big(1+\ln\gamma+\varphi(\gamma)\big)+O(\log^{2}L)\Big).
$$

In particular $\sum_ka_k(1+U_k)^{r}e^{-\theta U_k}\le\exp\big(L\ln\frac1\theta+O(\log^{2}L)\big)$ for $0<\theta\le1$; for $q=\tfrac12$ this is $n^{\log_2(1/\theta)+o(1)}$.

*Proof.* As steps 1, 2 and 5 of the proof of [Theorem 52](052-type-e.md) (b). For $k>L$, $a_k\le1/k!$ and the other factors are at most $2^{r}e^{AL}$. For $U_k>L^{3}$, $a_k\le e^{L\ln U_k}$ and the factor $e^{-\theta U_k}$ in $e^{L\varphi}$ dominates everything. For $1\le U_k\le L^{3}$, $a_k\le\exp(L(1+\ln\gamma)+O(\log^{2}L))$ with $\gamma=U_k/L$ by (3) there, and there are at most $3\log_{1/q}L+1$ such $k$. **Q.E.D.**

**Clusters without a host are not small.** By [Lemma 18](018-no-small-clusters.md) there is an event $E_A$ of probability tending to $0$ outside which, in every $\mathcal F$-partition, the cluster of every non-central point that has no host has at least $k_0=\lceil\lambda L\rceil$ points, where $\lambda=\frac{2m+1}{2m+2}$ and $m$ is the number of non-central points. For five-point frames $\lambda=\frac9{10}$. Theorems [66](066-cut-off-piece.md) to [70](070-cut-off-chain.md) use this with $q=\tfrac12$ and $\lambda=\frac9{10}$. For frames with more than four non-central points $\lambda$ is larger, and the proofs apply unchanged: a cluster with at least $\lambda L$ points then has at least $\frac9{10}L$.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct. Precisions: the statement needs $\sup(1+\ln\gamma+\varphi)>-\infty$, and the $O(\cdot)$ depends on $\varphi$ and $r$; the bound for $E[X^r\rho^X]$ holds for all $k$, not only $k\le L$; of Theorems 66 to 70 only 66 and 67 use the event $E_A$ with $q=\frac12$ and $\lambda=\frac9{10}$ (68 and 70 do not use $E_A$, and 69 holds for every $p$ and every $\lambda\ge\frac56$).
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.s065_general`, `s065_sum_le` (`Maths/Random/S065Sum.lean`), for every 0 < q < 1, with r an integer (no use needs a real r); A ≥ 0 is not needed; the special form has error O(log L). No error found. Only the standard axioms; the Lean statement was read by the author.
