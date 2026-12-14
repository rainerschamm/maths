# Theorem 5: The frame K5 (patterns 1 and 8) is absent

*Formerly Theorem of one-loop-frame-proof.md. Range of $p$: every p. First needed for the three-point frames ([three-point-frames.md](../three-point-frames.md)). [Index and notation](README.md).*

### The frame

Let

$$
K_{5}=\left\langle \left\{ x,y_{1},y_{2}\right\} ,\left\{ \left\langle x,x\right\rangle ,\left\langle x,y_{1}\right\rangle ,\left\langle x,y_{2}\right\rangle ,\left\langle y_{1},x\right\rangle ,\left\langle y_{2},x\right\rangle ,\left\langle y_{1},y_{1}\right\rangle \right\} \right\rangle
$$

This is $K_3$ plus a loop at $y_1$. In the numbering of the Java programs it is pattern 1 (pattern 8 is its mirror image). The name $K_5$ just continues the thesis's $K_3$, $K_4$; it does not mean "five points".

As in the thesis, $X_{K_5}^{n}$ is the number of $K_5$-partitions in a random frame of size $n$, where each of the $n^2$ possible arrows (loops included) is present independently with probability $p$, and $q=1-p$.

**Theorem 5.** For every fixed $0<p<1$,

$$
E[X_{K_{5}}^{n}]=O\!\left( \frac{(\log n)^{3}}{n}\right) ,
$$

so $\lim_{n\rightarrow \infty }E[X_{K_{5}}^{n}]=0$ and, by Theorem 3.33, the existence of a $K_5$-partition is almost surely false in the finite.

### Proof

**Setup.** Fix three non-empty disjoint clusters covering the frame: $P_1$ of size $a$ (sent to $x$), $P_2$ of size $t$ (sent to $y_1$) and $P_3$ of size $s$ (sent to $y_2$), with $a+t+s=n$. In the notation of Appendix 5.1, $a=n-m$, $t=k$ and $s=m-k$.

By the formula for $\Phi_{\mathcal{F}}$ in section 3.3.6, the probability that these clusters form a $K_5$-partition is the product of one factor per ordered pair of clusters:

$$
\begin{aligned}
\Phi ={}& (1-q^{a})^{a}\,(1-q^{t})^{a}\,(1-q^{s})^{a} \\
& (1-q^{a})^{t}\,(1-q^{t})^{t}\,q^{ts} \\
& (1-q^{a})^{s}\,q^{st}\,q^{s^{2}}
\end{aligned}
$$

The rows are the arrows leaving $P_1$, $P_2$ and $P_3$. Every factor is at most $1$. We keep only three of them:

$$
\Phi \leq q^{s^{2}}\cdot q^{2st}\cdot (1-q^{s})^{a} \tag{1}
$$

In words: $P_3$ has no arrows inside it, there are no arrows between $P_2$ and $P_3$ in either direction, and every point of $P_1$ sends an arrow into $P_3$.

The number of ways to choose the clusters is $\binom{n}{s}\binom{n-s}{t}$. Writing $N=n-s$, so that $a=N-t$,

$$
E[X_{K_{5}}^{n}]\leq \sum_{s=1}^{n-2}\binom{n}{s}q^{s^{2}}\sum_{t=1}^{N-1}\binom{N}{t}\left( q^{2s}\right) ^{t}(1-q^{s})^{N-t} \tag{2}
$$

**Step 1: the sum over $t$ is a binomial sum.** Put $x=q^{2s}$ and $y=1-q^{s}$. Adding the (non-negative) term $t=N$ and using the binomial theorem,

$$
\sum_{t=1}^{N-1}\binom{N}{t}x^{t}y^{N-t}\leq (x+y)^{N}-y^{N}\leq Nx\,(x+y)^{N-1}
$$

The last inequality is the mean value theorem for the function $z\mapsto z^{N}$ on $[y,x+y]$. Now $x+y=1-q^{s}(1-q^{s})\leq e^{-q^{s}(1-q^{s})}$, and $N\leq n$, so (2) becomes

$$
E[X_{K_{5}}^{n}]\leq \sum_{s=1}^{n-2}T_{s},\qquad T_{s}=\binom{n}{s}\,q^{s^{2}}\cdot n\,q^{2s}\cdot e^{-(n-s-1)\,q^{s}(1-q^{s})} \tag{3}
$$

The point $t\geq 1$ matters here: it is what produces the extra factor $n\,q^{2s}$. Without it, $T_s$ would be the expected number of kernels of size $s$, which only tends to $0$ like $1/\sqrt{\log n}$.

Let $L=\log _{1/q}n$, so that $q^{L}=1/n$. We bound $T_s$ in three ranges of $s$.

**Step 2: small clusters, $s\leq L/2$.** Here $q^{s}\geq n^{-1/2}$ and $1-q^{s}\geq 1-q=p$. For $n$ large enough that $L/2+1\leq n/2$ we have $n-s-1\geq n/2$. Using $\binom{n}{s}\leq n^{s}$ and $q^{s^2}q^{2s}\leq 1$,

$$
T_{s}\leq n^{s+1}\,e^{-\frac{p}{2}\sqrt{n}}\leq n^{L/2+1}\,e^{-\frac{p}{2}\sqrt{n}}
$$

There are at most $L/2$ such values of $s$, so

$$
\sum_{s\leq L/2}T_{s}\leq \frac{L}{2}\,n^{L/2+1}\,e^{-\frac{p}{2}\sqrt{n}} \tag{4}
$$

Since $n^{L/2+1}=e^{O((\log n)^{2})}$, this tends to $0$ faster than any power of $n$.

**Step 3: larger clusters, $s>L/2$.** Put $u=n\,q^{s}$. Then $n^{s}q^{s^{2}}=u^{s}$ and $n\,q^{2s}=u^{2}/n$. For the exponent in (3),

$$
(n-s-1)\,q^{s}(1-q^{s})\geq n\,q^{s}-(s+1)\,q^{s}-n\,q^{2s}\geq u-C-1
$$

where $C=\sup_{s\geq 1}(s+1)\,q^{s}<\infty$ (for $p=\tfrac12$, $C=1$), and $n\,q^{2s}<1$ because $s>L/2$. With $\binom{n}{s}\leq n^{s}/s!$,

$$
T_{s}\leq e^{C+1}\cdot \frac{u^{s}}{s!}\cdot \frac{u^{2}}{n}\cdot e^{-u}=\frac{e^{C+1}}{n}\,(s+1)(s+2)\cdot \frac{u^{s+2}e^{-u}}{(s+2)!} \tag{5}
$$

The last fraction is a Poisson probability, so it is at most $1$.

- For $L/2<s\leq 2L$, (5) gives $T_{s}\leq e^{C+1}(s+1)(s+2)/n$. There are at most $2L$ such $s$, each with $(s+1)(s+2)\leq (2L+2)^{2}$, so

$$
\sum_{L/2<s\leq 2L}T_{s}\leq \frac{e^{C+1}\,2L\,(2L+2)^{2}}{n} \tag{6}
$$

- For $s>2L$ we have $u=n\,q^{s}<1/n$, so the middle expression in (5) gives $T_{s}\leq e^{C+1}u^{s+2}/n\leq e^{C+1}n^{-(s+3)}$, and

$$
\sum_{s>2L}T_{s}\leq e^{C+1}\sum_{s\geq 1}n^{-(s+3)}\leq \frac{2e^{C+1}}{n^{4}} \tag{7}
$$

**Conclusion.** Adding (4), (6) and (7),

$$
E[X_{K_{5}}^{n}]\leq \frac{L}{2}\,n^{L/2+1}\,e^{-\frac{p}{2}\sqrt{n}}+\frac{e^{C+1}\,2L\,(2L+2)^{2}}{n}+\frac{2e^{C+1}}{n^{4}}
$$

for all sufficiently large $n$. The middle term dominates and is $O((\log n)^{3}/n)$. **Q.E.D.**

## Remarks and checks

**What the result gives.** $K_5$ has a central point, so by Theorem 3.30 it is a p-morphic image of $\mathcal{F}^{r}$ and $\chi_{K_5}\notin ML^{r}$. By the theorem above and the same chain of reasoning the thesis uses for $K_3$ and $K_4$ (Theorem 3.33, Theorem 3.32 and the lemma relating p-morphic images to $\chi_{\mathcal{F}}$), $\chi_{K_5}$ is almost surely valid. So $\chi_{K_5}$ is a further element of $ML^{as}\setminus ML^{r}$. It does not follow from $\chi_{K_3}$ and $\chi_{K_4}$, nor from any other $\chi_{\mathcal F_1}$ with $\mathcal F_1$ not an image of $K_5$: see [Theorem 11](011-independence-of-axioms.md). $K_5$ also does not map p-morphically onto the 2-point frame $F_2$ discussed in the remarks to [Theorem 3](003-frames-with-kernel.md), so it is not made redundant by the kernel result.

**The same proof covers $K_3$.** Inequality (1) uses only three facts about the target frame: $y_2$ has no loop, there are no arrows between $y_1$ and $y_2$, and $x$ has an arrow to $y_2$. $K_3$ has all three, so the proof gives $E[X_{K_3}^{n}]=O((\log n)^{3}/n)$ word for word. It does not cover $K_4$, which has the arrow $y_1\to y_2$.

**Differences from Appendix 5.1.**

- It holds for every fixed $p$, not only $p=\tfrac12$.
- It avoids the two asymptotic steps of 5.1 (the estimate for $\binom{n}{m}$ and the $\sim$ replacement). The inequalities used are $1-z\leq e^{-z}$, $\binom{n}{s}\leq n^{s}/s!$, the binomial theorem, and the fact that a Poisson probability is at most $1$.
- It sums over $t$ exactly instead of bounding each term at $k=m/2$.

**How sharp the bound is.** Not very. Inequality (1) throws away the factor $(1-q^{t})^{a}$, which forces $P_2$ to be large as well, so the true expectation falls much faster than $(\log n)^3/n$. For $p=\tfrac12$:

| $n$ | $E[X_{K_5}^{n}]$ (exact sum, computed) | $\sum_s T_s$ from (3) |
|---|---|---|
| 50 | $6.5\times 10^{-4}$ | $0.28$ |
| 1000 | $4.5\times 10^{-14}$ | $0.011$ |
| $10^{4}$ | $1.1\times 10^{-27}$ | $0.0014$ |
| $10^{6}$ | $1.1\times 10^{-71}$ | $2.4\times 10^{-5}$ |

**Checks.** For $p=\tfrac12$ and $n=6,10,20,40$ the chain "exact expectation $\leq$ binomial bound $(x+y)^N-y^N$ $\leq$ mean-value bound $Nx(x+y)^{N-1}$" was verified in exact rational arithmetic, and the last of these was checked to be below $\sum_s T_s$ in floating point. The exact sums in the table come from `GeneralMorphismFrame` ($n\le 1000$) and `LargeN` in `java/`.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. The proof is correct for every $p$, with probability $O(L^3/n)$ at every $n$. (A bracket in the display of $K_5$ was corrected.)
- *Lean: verified, limit only (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S005` (`Maths/Statements/S005.lean`, analysis in `Maths/Random/S005Sum.lean`): K_5 is absent for 0 < p < 1, by the union bound over the cluster of y_2 and a simpler analysis than above (the kernel and three-block lemmas). **Not verified:** the rate O((log n)³/n). Only the standard axioms; the Lean statement was read by the author. No error found.
