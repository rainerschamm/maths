# Theorem 1: Random frames almost surely have no kernel

*Formerly Theorem 1 of kernel-proof.md. Range of $p$: every p. First needed for the three-point frames ([three-point-frames.md](../three-point-frames.md)). [Index and notation](README.md).*

A random frame of size $n$ has each of the $n^{2}$ possible arrows (loops included) present independently with probability $p$, where $0<p<1$ is fixed. Put $q=1-p$ and $L=\log_{1/q}n$, so $q^{L}=1/n$.

**Definition.** Let $\mathcal{G}=\langle S,R\rangle$ be a frame. A non-empty set $A\subseteq S$ is a *kernel* of $\mathcal{G}$ if

- (independent) $\langle s,t\rangle\notin R$ for all $s,t\in A$, including $s=t$, and
- (dominating) every $s\notin A$ has some $t\in A$ with $\langle s,t\rangle\in R$.

**Theorem 1.** Let $Z_n$ be the number of kernels of a random frame of size $n$. Then

$$
E[Z_{n}]=\sum_{k=1}^{n}\binom{n}{k}\,q^{k^{2}}\,(1-q^{k})^{n-k}\leq \frac{2\sqrt{e}}{\sqrt{\pi L}}\,(1+o(1))=O\!\left(\frac{1}{\sqrt{\log n}}\right)
$$

Consequently the probability that a random frame of size $n$ has a kernel tends to $0$.

The formula for $E[Z_n]$ is exact: a fixed set of $k$ points is independent with probability $q^{k^{2}}$ ($k^2$ arrows must be absent), and independently of that each of the other $n-k$ points sends an arrow into it with probability $1-q^{k}$.

### Proof

Write $T_k=\binom{n}{k}q^{k^{2}}(1-q^{k})^{n-k}$, and, as in [Lemma 2](002-poisson-sum.md), $\pi(k;u)=u^{k}e^{-u}/k!$ and $u_k=n\,q^{k}$. We use

$$
\binom{n}{k}\leq \frac{n^{k}}{k!}\leq n^{k},\qquad n^{k}q^{k^{2}}=q^{k(k-L)},\qquad 1-z\leq e^{-z} \tag{2}
$$

and split the sum into three ranges of $k$. Assume $n$ is large enough that $4L\leq\sqrt{n}$.

**Small sets, $k\leq L/2$.** Here $q^{k}\geq q^{L/2}=n^{-1/2}$ and $n-k\geq n/2$, so $(1-q^{k})^{n-k}\leq e^{-\sqrt{n}/2}$. By (2), $\binom{n}{k}q^{k^{2}}\leq q^{k(k-L)}\leq q^{-L^{2}/4}=n^{L/4}$. Hence

$$
\sum_{k\leq L/2}T_{k}\leq \frac{L}{2}\,n^{L/4}\,e^{-\sqrt{n}/2} \tag{3}
$$

**Large sets, $k>2L$.** Here $k-L>L$, so by (2) $\binom{n}{k}q^{k^{2}}\leq q^{kL}=n^{-k}$. Hence

$$
\sum_{k>2L}T_{k}\leq \sum_{k>2L}n^{-k}\leq 2\,n^{-2L} \tag{4}
$$

**The middle range, $L/2<k\leq 2L$.** Here $q^{k}<n^{-1/2}$, so

$$
(n-k)\,q^{k}\geq n\,q^{k}-2L\,n^{-1/2}\geq u_{k}-\tfrac12
$$

By (2), and since $n^{k}q^{k^{2}}=u_k^{\,k}$,

$$
T_{k}\leq \frac{u_{k}^{\,k}}{k!}\,e^{-u_{k}+\frac12}=\sqrt{e}\cdot\pi(k;u_{k})
$$

and [Lemma 2](002-poisson-sum.md) gives

$$
\sum_{L/2<k\leq 2L}T_{k}\leq \sqrt{e}\left(\frac{2}{\sqrt{\pi L}}+\frac{e^{-\delta L/2}}{1-e^{-\delta}}\right) \tag{5}
$$

**Conclusion.** The bounds (3) and (4) tend to $0$ faster than any power of $1/n$, because $n^{L}=e^{O((\log n)^{2})}$. So (5) dominates, which proves the bound on $E[Z_n]$. Finally $P(Z_n\geq 1)\leq E[Z_n]$ by the first-moment method. **Q.E.D.**

## Remarks and checks

**Loops matter.** In random directed graphs without loops, Fernandez de la Vega (1990) showed that kernels almost surely exist. There an independent set of $k$ points needs $k(k-1)$ absent arrows; here it needs $k^{2}$. The extra factor $q^{k}$ is of order $(\log n)/n$ at the relevant $k$, and that is what turns existence into non-existence.

**The rate is sharp.** For $p=\tfrac12$ the computed values of $E[Z_n]$ have peaks of height about $1/\sqrt{2\pi k}$ with $k\approx\log_2 n-\log_2\log_2 n$, so $E[Z_n]$ really is of order $1/\sqrt{\log n}$ along a sequence of $n$. Between the peaks it is much smaller.

**Numerical checks** ($p=\tfrac12$). The middle column is the bound from the middle range before [Lemma 2](002-poisson-sum.md) is applied.

| $n$ | $E[Z_n]$ (computed) | $\sqrt{e}\sum_{k>L/2}\pi(k;u_k)$ | $2\sqrt{e}/\sqrt{\pi L}$ |
|---|---|---|---|
| $10^{3}$ | 0.173 | 0.285 | 0.589 |
| $10^{6}$ | 0.0996 | 0.164 | 0.417 |
| $10^{9}$ | 0.0555 | 0.0915 | 0.340 |
| $10^{12}$ | 0.0387 | 0.0636 | 0.295 |

The condition $4L\leq\sqrt n$ holds from $n=1898$ on for $p=\tfrac12$ (the first row of the table is below this; it is computed, not derived). The list of patterns with a kernel agrees with a brute-force search for p-morphisms onto $F_2$, and for $n=4$ it was checked over all $65{,}536$ frames that every frame with a partition of one of the eight types has an $F_2$-partition.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. It checked every inequality of this proof and of Lemma 2 and found no gap (every fixed $p$); it corrected two numbers in the remarks (the threshold $n=1898$, and $0.0387$ in the table).

- Checked a second time in December 2026 by an independent AI session (a referee pass on the absence of the frames $Z_k$, on which [Theorem 171](171-not-finitely-axiomatisable-unconditionally.md) depends), not reviewed by a person. Correct for every fixed $p$: the formula for the expected number of kernels is exact, the three ranges $k\le L/2$, $L/2<k\le2L$, $k>2L$ cover every $k$ up to $n$, and each constant checks.
- *Lean: verified, limit only (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, theorems `Modal.Random.prob_isKernel` (the exact probability q^{k²}(1−q^k)^{n−k} that a fixed set of k points is a kernel), `prob_has_kernel_le` (Pr(kernel) ≤ E Z_n = Σ C(n,k)q^{k²}(1−q^k)^{n−k}), `kernel_sum_tendsto_zero` (E Z_n → 0, by an ε-argument with Stirling's bound, not the three ranges above) and `S001` (`Maths/Statements/S001.lean`). **Not verified:** the rate O(1/√log n) and the constant 2√e/√(πL). Only the standard axioms; the Lean statement was read by the author. No error found.
