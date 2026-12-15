# Theorem 6: The frame K6 (pattern 6) is absent

*Formerly Theorem of pattern-6-frame-proof.md. Range of $p$: every p. First needed for the three-point frames ([three-point-frames.md](../three-point-frames.md)). [Index and notation](README.md).*

### The frame

Let

$$
K_{6}=\left\langle \left\{ x,y_{1},y_{2}\right\} ,\left\{ \left\langle x,x\right\rangle ,\left\langle x,y_{1}\right\rangle ,\left\langle x,y_{2}\right\rangle ,\left\langle y_{1},x\right\rangle ,\left\langle y_{2},x\right\rangle ,\left\langle y_{1},y_{2}\right\rangle ,\left\langle y_{2},y_{1}\right\rangle \right\} \right\rangle
$$

This is $K_3$ plus both arrows between $y_1$ and $y_2$; neither $y_1$ nor $y_2$ has a loop. It is pattern 6 of the Java programs. $K_4$ is $K_6$ with the arrow $y_2\to y_1$ removed.

As before, $X_{K_6}^{n}$ is the number of $K_6$-partitions in a random frame of size $n$ in which each of the $n^2$ possible arrows is present independently with probability $p$; $q=1-p$ and $L=\log_{1/q}n$, so $q^{L}=1/n$.

**Theorem 6.** For every fixed $0<p<1$,

$$
E[X_{K_{6}}^{n}]=O\!\left( \frac{1}{\log n}\right) ,
$$

so $\lim_{n\rightarrow\infty}E[X_{K_{6}}^{n}]=0$ and, by Theorem 3.33, the existence of a $K_6$-partition is almost surely false in the finite.

The rate cannot be improved: the computations in `java/` (`LargeN`) show that for $p=\tfrac12$ the expectation has peaks of height about $1/(2\pi\log_2 n)$.

### Proof

Throughout, $\pi(k;u)=u^{k}e^{-u}/k!$ and $u_k=n\,q^{k}$, as in [Lemma 2](002-poisson-sum.md). The equation numbers start at (2); (1) is the bound in the proof of that lemma.

**Setup.** Fix non-empty disjoint clusters $P_1$, $P_2$, $P_3$ of sizes $a$, $k_1$, $k_2$ (sent to $x$, $y_1$, $y_2$), with $a+k_1+k_2=n$. By the formula for $\Phi_{\mathcal{F}}$ in section 3.3.6,

$$
\begin{aligned}
\Phi ={}& (1-q^{a})^{a}\,(1-q^{k_1})^{a}\,(1-q^{k_2})^{a} \\
& (1-q^{a})^{k_1}\,q^{k_1^{2}}\,(1-q^{k_2})^{k_1} \\
& (1-q^{a})^{k_2}\,(1-q^{k_1})^{k_2}\,q^{k_2^{2}}
\end{aligned}
$$

Keeping four factors and using $1-z\leq e^{-z}$,

$$
\Phi\leq q^{k_1^{2}+k_2^{2}}\,e^{-a\,(q^{k_1}+q^{k_2})} \tag{2}
$$

In words: neither $P_2$ nor $P_3$ has an arrow inside it, and every point of $P_1$ sends an arrow into $P_2$ and into $P_3$.

The number of ways to choose the clusters is $M=\dfrac{n!}{a!\,k_1!\,k_2!}$, and

$$
M\leq \frac{n^{k_1}}{k_1!}\cdot\frac{n^{k_2}}{k_2!},\qquad M\leq 3^{n} \tag{3}
$$

We also use repeatedly that, for every $k\geq 0$,

$$
n^{k}q^{k^{2}}=q^{k(k-L)}\leq q^{-L^{2}/4}=n^{L/4} \tag{4}
$$

So $E[X_{K_6}^{n}]\leq\sum M\,\Phi$ over all $(k_1,k_2)$. We split the at most $n^2$ pairs into four cases. Throughout, $n$ is large enough that $2L\leq n/4$ and $4L\leq\tfrac12\sqrt n$.

**Case A: some cluster is huge, $\max(k_1,k_2)>n/4$.** By (2), $\Phi\leq q^{n^{2}/16}$, and $M\leq 3^{n}$. So

$$
\sum_{A}M\,\Phi\leq n^{2}\,3^{n}\,q^{n^{2}/16}
$$

**Case B: both at most $n/4$, and $\min(k_1,k_2)\leq L/2$.** Then $a\geq n/2$, and for the smaller cluster $q^{k}\geq q^{L/2}=n^{-1/2}$, so the exponential in (2) is at most $e^{-\sqrt n/2}$. By (3) and (4), $M\,q^{k_1^{2}+k_2^{2}}\leq n^{L/2}$. So

$$
\sum_{B}M\,\Phi\leq n^{2}\cdot n^{L/2}\cdot e^{-\sqrt{n}/2}
$$

**Case C: both in $(L/2,\,n/4]$, and $\max(k_1,k_2)>2L$.** For the larger cluster, $k-L>k/2\geq L$, so $n^{k}q^{k^{2}}=q^{k(k-L)}\leq q^{2L\cdot L}=n^{-2L}$. For the other one use (4). So

$$
\sum_{C}M\,\Phi\leq n^{2}\cdot n^{L/4}\cdot n^{-2L}
$$

**Case D: both in $(L/2,\,2L]$.** This is the case that matters. Here $a\geq n-4L$, and $q^{k_i}<n^{-1/2}$, so

$$
a\,q^{k_i}\geq n\,q^{k_i}-4L\,n^{-1/2}\geq u_{k_i}-\tfrac12
$$

With (2), (3) and $n^{k}q^{k^{2}}=u_k^{\,k}$,

$$
M\,\Phi\leq \frac{u_{k_1}^{\,k_1}}{k_1!}\,e^{-u_{k_1}+\frac12}\cdot\frac{u_{k_2}^{\,k_2}}{k_2!}\,e^{-u_{k_2}+\frac12}=e\cdot\pi(k_1;u_{k_1})\cdot\pi(k_2;u_{k_2})
$$

The bound is a product, so the double sum is at most a square, and [Lemma 2](002-poisson-sum.md) applies:

$$
\sum_{D}M\,\Phi\leq e\left(\sum_{k>L/2}\pi(k;u_k)\right)^{2}\leq e\left(\frac{2}{\sqrt{\pi L}}+\frac{e^{-\delta L/2}}{1-e^{-\delta}}\right)^{2}
$$

**Conclusion.** The bounds in cases A, B and C tend to $0$ faster than any power of $1/n$, because $n^{L}=e^{O((\log n)^2)}$. Case D gives

$$
E[X_{K_{6}}^{n}]\leq \frac{4e}{\pi L}\,(1+o(1))=O\!\left(\frac{1}{\log n}\right)
$$

**Q.E.D.**

## Remarks and checks

**What the result gives.** $K_6$ has a central point, so $\chi_{K_6}\notin ML^{r}$ by Theorem 3.30. By the theorem above and the thesis's chain of reasoning for $K_3$ and $K_4$, $\chi_{K_6}$ is almost surely valid, so $\chi_{K_6}\in ML^{as}\setminus ML^{r}$.

**The same proof covers $K_3$ and $K_4$.** Inequality (2) uses only that $y_1$ and $y_2$ have no loops and that $x$ has arrows to both. That holds for patterns 0, 2, 4 and 6, so the proof gives $O(1/\log n)$ for $K_3$ and $K_4$ as well, for every $p$. (Their true rates are far faster.) For $p=\tfrac12$ this also follows from Theorem 3.35, since $K_3$ and $K_4$ are obtained from $K_6$ by removing arrows.

**It also covers the 2-point frame, which may be the more basic result.** Let $F_2=\langle\{x,y\},\{\langle x,x\rangle,\langle x,y\rangle,\langle y,x\rangle\}\rangle$. An $F_2$-partition is essentially a kernel: a set with no arrows inside it (so no loops) into which every other point sends an arrow. The same four cases with one small cluster instead of two give

$$
E[X_{F_{2}}^{n}]\leq \sqrt{e}\sum_{k>L/2}\pi(k;u_k)+o(1)=O\!\left(\frac{1}{\sqrt{\log n}}\right)
$$

So kernels almost surely do not exist in a random frame. This differs from random directed graphs without loops, where Fernandez de la Vega showed kernels almost surely exist; the difference is the factor $q^{k}$ for the $k$ missing loops. The full proof is in [Theorem 1](001-no-kernels.md), together with the general statement that any frame with a kernel is ruled out ([Theorem 3](003-frames-with-kernel.md)).

**Consequences for the 3-point frames.** (That $\chi_{F_2}$ is almost surely valid is due to Le Bars, LICS 2002; $F_2$ is the frame $K_2$ of Goranko 2020.) Eight of the sixteen 3-point frames map p-morphically onto $F_2$:

| Map | Works when | Patterns |
|---|---|---|
| $y_1,y_2\mapsto y$ | no arrows at all among $y_1,y_2$ | 0 ($K_3$) |
| $y_1\mapsto x,\ y_2\mapsto y$ | $y_1\to y_2$ present and $y_2$ has no loop | 2 ($K_4$), 3, 6 ($K_6$), 7 |
| $y_1\mapsto y,\ y_2\mapsto x$ | $y_2\to y_1$ present and $y_1$ has no loop | 4, 6 ($K_6$), 12, 14 |

So by Theorem 3.34, $\chi_{F_2}\models\chi_{\mathcal{F}}$ for patterns 0, 2, 3, 4, 6, 7, 12 and 14. If $\chi_{F_2}$ is almost surely valid, then: (*Added 11 December 2026:* it is, by [Theorem 3](003-frames-with-kernel.md) and [Corollary 4](004-kernel-axioms.md), so these consequences hold.)

- $\chi_{K_3}$, $\chi_{K_4}$ and $\chi_{K_6}$ are all redundant: they follow from the single formula $\chi_{F_2}$.
- Patterns 3, 7, 12 and 14 also give almost surely valid formulae, although their expected number of partitions *grows* (pattern 7 is about $2\times10^{13}$ at $n=50$). There is no contradiction: a partition of these types almost never exists, but in the rare frames where one does, there are astronomically many. The first-moment method applied to the 3-point frame itself cannot see this.
- The 3-point frames that do **not** map onto $F_2$ are patterns 1 and 8 ($K_5$), 9, and the growing patterns 5, 10, 11, 13 and 15. So $K_5$ is not made redundant this way.

The list of maps was found by brute force over all maps between the frames, and for $n=4$ it was checked over all $65{,}536$ frames that every frame with a partition of one of the eight types also has an $F_2$-partition.

**Pattern 9 is not covered by this proof.** For the frame with loops at $y_1$ and $y_2$ and no arrows between them, the factor $q^{k_1^2+k_2^2}$ is replaced by $q^{2k_1k_2}$. That is larger when $k_1\neq k_2$ and is not a product, so Case D does not go through as written. [Theorem 7](007-k9-absent.md) handles it with an extra argument for the off-diagonal terms.

**How this differs from Appendix 5.1 and from the $K_5$ proof.** Those arguments had room to spare; this one does not, because the expectation really is of order $1/\log n$ at its peaks. The step that makes it work is (1) in the proof of [Lemma 2](002-poisson-sum.md): a Poisson probability $\pi(k;u)$ is at most $1/\sqrt{2\pi k}$, and it is exponentially small unless $u$ is within a constant factor of $k$, which happens for at most two values of $k$.

**Numerical checks** ($p=\tfrac12$). "Case D sum" is the exact sum of $M\,\Phi$ over case D; it equals the full sum to the digits shown.

| $n$ | $E[X_{K_6}^{n}]$ (computed) | Case D sum | $e\,(\sum\pi)^2$ |
|---|---|---|---|
| $10^{3}$ | 0.0285 | 0.0285 | 0.0815 |
| $10^{6}$ | 0.00993 | 0.00993 | 0.0270 |
| $10^{9}$ | 0.00308 | 0.00308 | 0.00836 |
| $10^{12}$ | 0.00149 | 0.00149 | 0.00405 |
| $10^{15}$ | 0.000180 | 0.000180 | 0.000489 |

[Lemma 2](002-poisson-sum.md)'s bound was also checked against $\sum\pi$ at these $n$; it holds but is loose until $n$ is very large, because $\delta\approx0.19$ makes its second term decay slowly. The conditions "$2L\le n/4$ and $4L\le\frac12\sqrt n$" hold from about $n=2\times10^{4}$ for $p=\tfrac12$.

- Checked by a second AI session in December 2026 (the last statements without a recorded check), not reviewed by a person. Correct for every $p$ and every large $n$ (Lemma 2 holds at every $n$, so there is no lattice gap); cases A to D cover all sizes, and the numerical table was recomputed. Precision: "the rate cannot be improved" rests on numerics only (a search for the peak over $2^{30}\le n\le2^{31}$ gave $0.0061$ against $1/(2\pi\cdot30)=0.0053$). The classifier settles $K_6$ by its kernel (Theorem 3); this theorem adds the bound on the expected number.
- *Lean: verified with the rate (4e/(πL))(1+o(1)) (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S006`, `S006_isBigO`, `S006_bound`, `S006_chi` (`Maths/Statements/S006.lean`, `Maths/Random/S006*.lean`), for every 0 < p < 1; also absent via its kernel (Theorem 3). Cases A–C regrouped (only the error terms change). **Not verified:** that the rate cannot be improved. No error found. Only the standard axioms; the Lean statement was read by the author.
