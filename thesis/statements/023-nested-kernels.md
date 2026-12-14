# Theorem 23: Nested kernels almost surely do not exist

*Formerly Theorem 3 of host-frames-proof.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Theorem 23.** Let $N_n$ be the number of pairs $(U,W)$ of disjoint non-empty sets of points of a random frame of size $n$ such that

- (i) $U$ is independent,
- (ii) $W$ is independent,
- (iii) there is no arrow from $W$ to $U$,
- (iv) every point of $U$ has a successor in $W$,
- (v) every point outside $U\cup W$ has a successor in $U$.

Let $\varphi(r)=r-1-\ln r$, $\delta=\min(\varphi(q),\varphi(1/q))$ and $C_1=2+\dfrac{1}{e^{\delta}-1}$. Then for every fixed $0<p<1$

$$
E[N_n]\le\frac{2\sqrt e\,(2C_1+1)}{\sqrt{\pi L}}\,(1+o(1))=O\!\left(\frac1{\sqrt{\log n}}\right).
$$

In words: $U$ is a kernel of the frame with $W$ removed, and $W$ is a kernel of the frame induced on $U\cup W$.

### The exact expectation

For fixed disjoint $U$, $W$ with $|U|=k$ and $|W|=w$, the five conditions concern disjoint sets of arrows: the $k^{2}$ arrows inside $U$, the $w^{2}$ inside $W$, the $wk$ from $W$ to $U$, the arrows from $U$ to $W$, and the arrows from the other $n-k-w$ points to $U$. So

$$
E[N_n]=\sum_{k,w\ge1}X(k,w),\qquad X(k,w)=\binom nk\binom{n-k}{w}\,q^{k^{2}+w^{2}+wk}\,(1-q^{w})^{k}\,(1-q^{k})^{n-k-w}.
$$

Without $W$ this is the kernel sum of [Theorem 1](001-no-kernels.md). The new factors are $\binom{n-k}{w}q^{w^{2}+wk}(1-q^{w})^{k}$.

### Proof

Throughout, $\pi(k;u)=u^{k}e^{-u}/k!$ and $u_k=nq^{k}$ as in [Lemma 2](002-poisson-sum.md), and $a_w(k,u)$, $D(k,u)$ and $k_*$ are as in [Lemma 24](024-inner-sum.md). We use, as in [Theorem 1](001-no-kernels.md),

$$
\binom nk\le\frac{n^{k}}{k!}\le n^{k},\qquad n^{k}q^{k^{2}}=q^{k(k-L)}\le n^{L/4},\qquad1-z\le e^{-z}. \tag{3}
$$

Assume $n$ is large enough that $8L\le\sqrt n$ and $L/2\ge k_*$. Split the pairs $(k,w)$ into four ranges.

**Range A: $w>2L$.** By (3), $\binom nkq^{k^{2}}\le n^{L/4}$ and $\binom{n-k}{w}q^{w^{2}}\le(n\,q^{w})^{w}\le n^{-w}$. So $X(k,w)\le n^{L/4}n^{-w}$, and summing over at most $n$ values of $k$ and all $w>2L$,

$$
\sum_AX\le2\,n^{1+L/4-2L}.
$$

**Range B: $w\le2L$ and $k>2L$.** Now $\binom nkq^{k^{2}}\le q^{k(k-L)}\le n^{-k}$ and $\binom{n-k}wq^{w^{2}}\le n^{L/4}$, so

$$
\sum_BX\le2L\cdot n^{L/4}\cdot2\,n^{-2L}.
$$

**Range C: $w\le2L$ and $k\le L/2$.** Here $n-k-w\ge n/2$ and $q^{k}\ge n^{-1/2}$, so $(1-q^{k})^{n-k-w}\le e^{-\sqrt n/2}$. By (3) the other factors are at most $n^{L/4}\cdot n^{L/4}$. There are at most $L^{2}$ such pairs, so

$$
\sum_CX\le L^{2}\,n^{L/2}\,e^{-\sqrt n/2}.
$$

**Range D: $L/2<k\le2L$ and $1\le w\le2L$.** This is the range that matters. Here $q^{k}<n^{-1/2}$ and $k+w\le4L$, so $(n-k-w)\,q^{k}\ge u_k-4Ln^{-1/2}\ge u_k-\frac12$. By (3), and since $n^{k}q^{k^{2}}=u_k^{\,k}$ and $n^{w}q^{wk}=u_k^{\,w}$,

$$
X(k,w)\le\frac{u_k^{\,k}}{k!}e^{-u_k+\frac12}\cdot\frac{u_k^{\,w}q^{w^{2}}}{w!}\,(1-q^{w})^{k}\le\sqrt e\;\pi(k;u_k)\;a_w(k,u_k).
$$

Summing over $w$ gives $\sum_wX(k,w)\le\sqrt e\,D(k,u_k)$. Now sum over $k$ with [Lemma 24](024-inner-sum.md). Put $\rho_k=u_k/k$. Since $\rho_{k+1}/\rho_k<q$, at most two values of $k$ have $\rho_k$ in $(q,1/q)$. For them, (b) and $k>L/2$ give $D\le(2C_1+1)/\sqrt{\pi L}$. For all other $k$, (a) and (c) give $D\le(C_1+1)e^{-\delta k/2}$. Hence

$$
\sum_DX\le\sqrt e\left(\frac{2(2C_1+1)}{\sqrt{\pi L}}+\frac{(C_1+1)\,e^{-\delta L/4}}{1-e^{-\delta/2}}\right).
$$

**Conclusion.** The bounds for A, B and C tend to $0$ faster than any power of $1/n$, and the second term for D is $O(n^{-c})$. The first term for D dominates. **Q.E.D.**

## Remarks and checks

**The count of nested kernels is the first-moment sum of frame 107.** For $p=\tfrac12$:

| $n$ | $\log_{10}E[N_n]$ (exact sum) | $\log_{10}$ first-moment sum of frame 107 (`HybridSum`) | $\log_{10}$ of the range-D bound $\sqrt e\sum_kD(k,u_k)$ |
|---|---|---|---|
| $10^{2}$ | $-1.019$ | | $-0.645$ |
| $10^{4}$ | $-1.414$ | $-1.414$ | $-1.046$ |
| $10^{6}$ | $-1.636$ | $-1.636$ | $-1.282$ |
| $10^{8}$ | $-1.603$ | $-1.603$ | $-1.275$ |
| $10^{10}$ | $-1.865$ | $-1.865$ | $-1.555$ |
| $10^{12}$ | $-2.292$ | $-2.292$ | $-1.976$ |

The first two columns agree because, given $U$ and $W$, the rest of a 107-partition is forced: $P_1$ is the set of points with no arrow into $W$ and $A$ is the rest. So merging loses nothing here. The values oscillate like the kernel count, which is why no bound better than $1/\sqrt{\log n}$ along all $n$ can be expected.

**The closed form is asymptotic.** For $p=\tfrac12$, $\delta\approx0.193$ and $C_1\approx6.7$, so the constant $2\sqrt e(2C_1+1)/\sqrt\pi$ is about $27$, and the stated bound is below $1$ only for astronomically large $n$. The range-D bound before [Lemma 24](024-inner-sum.md) is applied is below $1$ from $n=100$ on, as the table shows. In the same computation the inner sum $\sum_wa_w$ never exceeded $0.46$ for $u\le k<400$, against the bound $C_1$.

**Why frame 107 needs two Poisson estimates.** The outer factor $\pi(k;u_k)$ is the kernel term: $U$ has about $L$ points. Given $U$, every point of $W$ must send no arrow into $U$, which has probability $q^{k}$, so there are about $u_k=nq^{k}\approx k$ candidates for $W$. Among them $W$ has to be an independent set into which every point of $U$ sends an arrow. That is a kernel problem again, at size about $\log n$ instead of $n$, and its count is the inner sum.

**Checks.**

- No frame with at most 5 points satisfies both [Theorem 25](025-merged-hosts.md) and the anchor construction, which would give opposite conclusions (unit test).
- The exact expectation was computed by direct summation and compared with the frame-107 values from `HybridSum`, which were obtained from the full partition formula by different code.
- [Lemma 24](024-inner-sum.md) (b) was checked numerically for $20\le k<400$ and $k<u<2k$ at $p=\tfrac12$: the largest value of $\sqrt k\,D(k,u)$ found was $0.16$.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for every fixed $p$, with Lemma 24.
- *Lean: verified, with the rate and constant (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S023_exact`, `S023`, `S023_as` (`Maths/Statements/S021.lean`, analysis in `Maths/Random/S021NestedSum.lean`): the exact first moment and E N_n ≤ (1+ε)·2√e(2C₁+1)/√(πL) eventually. No error found. Only the standard axioms; the Lean statement was read by the author.
