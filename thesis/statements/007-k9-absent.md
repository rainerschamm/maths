# Theorem 7: The frame K9 (pattern 9) is absent

*Formerly Theorem of pattern-9-frame-proof.md. Range of $p$: every p. First needed for the three-point frames ([three-point-frames.md](../three-point-frames.md)). [Index and notation](README.md).*

### The frame

Let

$$
K_{9}=\left\langle \left\{ x,y_{1},y_{2}\right\} ,\left\{ \left\langle x,x\right\rangle ,\left\langle x,y_{1}\right\rangle ,\left\langle x,y_{2}\right\rangle ,\left\langle y_{1},x\right\rangle ,\left\langle y_{2},x\right\rangle ,\left\langle y_{1},y_{1}\right\rangle ,\left\langle y_{2},y_{2}\right\rangle \right\} \right\rangle
$$

This is $K_3$ plus a loop at each of $y_1$ and $y_2$; there are no arrows between $y_1$ and $y_2$. It is pattern 9 of the Java programs. Every point of $K_9$ has a loop, so $K_9$ has no kernel and [Theorem 3](003-frames-with-kernel.md) does not apply to it.

As before, a random frame of size $n$ has each of the $n^{2}$ possible arrows present independently with probability $p$; $q=1-p$, $L=\log_{1/q}n$ (so $q^{L}=1/n$), and $X_{K_9}^{n}$ is the number of $K_9$-partitions.

**Theorem 7.** For every fixed $0<p<1$,

$$
E[X_{K_{9}}^{n}]\leq \frac{2e}{\pi L}\,(1+o(1))=O\!\left(\frac{1}{\log n}\right)
$$

so $\lim_{n\to\infty}E[X_{K_9}^{n}]=0$ and, by Theorem 3.33, the existence of a $K_9$-partition is almost surely false in the finite.

### Two facts about Poisson probabilities

Write $\pi(k;u)=u^{k}e^{-u}/k!$, $u_k=n\,q^{k}$ and $\varphi(r)=r-1-\ln r$. The function $\varphi$ is non-negative, decreasing on $(0,1]$, increasing on $[1,\infty)$, and zero only at $r=1$. As in the proof of [Lemma 2](002-poisson-sum.md), for $k\geq1$ and $r>0$,

$$
\pi(k;rk)=\frac{k^{k}e^{-k}}{k!}\,e^{-k\varphi(r)}\leq \frac{e^{-k\varphi(r)}}{\sqrt{2\pi k}}\leq 1 \tag{1}
$$

**Fact 1 (diagonal).** Let $\delta=\min(\varphi(q),\varphi(1/q))>0$. Then

$$
\sum_{k>L/2}\pi(k;u_{k})^{2}\leq \frac{2}{\pi L}+\frac{e^{-\delta L}}{1-e^{-2\delta}}
$$

*Proof.* Put $r_k=u_k/k$. Since $r_{k+1}/r_k=q\,k/(k+1)<q$, at most two values of $k$ have $r_k$ in $(q,1/q)$. For those, (1) gives $\pi(k;u_k)^{2}\leq 1/(2\pi k)\leq 1/(\pi L)$. For all others $\varphi(r_k)\geq\delta$, so $\pi(k;u_k)^{2}\leq e^{-2\delta k}$, and $\sum_{k>L/2}e^{-2\delta k}\leq e^{-\delta L}/(1-e^{-2\delta})$. **Q.E.D.**

**Fact 2 (off the diagonal).** Let $\delta'=\min(\varphi(q^{1/4}),\varphi(q^{-1/4}))>0$ and suppose $L\geq 4/\ln(1/q)$. Then for all $k_1\neq k_2$ with $k_1,k_2>L/2$,

$$
\pi(k_{2};u_{k_{1}})\cdot\pi(k_{1};u_{k_{2}})\leq e^{-\delta' L/2}
$$

*Proof.* By symmetry assume $k_1<k_2$ and put $d=k_2-k_1\geq1$. Write $u_{k_1}=r'k_2$ and $u_{k_2}=r''k_1$. Then

$$
\frac{r'}{r''}=\frac{u_{k_1}}{u_{k_2}}\cdot\frac{k_1}{k_2}=\frac{q^{-d}}{1+d/k_1}\geq \left(q^{-1}e^{-2/L}\right)^{d}\geq q^{-1/2}
$$

using $1+d/k_1\leq e^{d/k_1}\leq e^{2d/L}$, and $e^{-2/L}\geq q^{1/2}$ because $L\geq4/\ln(1/q)$. So $r'$ and $r''$ cannot both lie in the interval $(q^{1/4},q^{-1/4})$: if $r''>q^{1/4}$ then $r'>q^{-1/4}$. Hence $\varphi(r')\geq\delta'$ or $\varphi(r'')\geq\delta'$. By (1), one of the two Poisson probabilities is at most $e^{-\delta' k}$ with $k>L/2$, and the other is at most $1$. **Q.E.D.**

### Proof

**Setup.** Fix non-empty disjoint clusters $P_1,P_2,P_3$ of sizes $a,k_1,k_2$ (sent to $x,y_1,y_2$), with $a+k_1+k_2=n$. By the formula for $\Phi_{\mathcal{F}}$ in section 3.3.6,

$$
\begin{aligned}
\Phi ={}& (1-q^{a})^{a}\,(1-q^{k_1})^{a}\,(1-q^{k_2})^{a} \\
& (1-q^{a})^{k_1}\,(1-q^{k_1})^{k_1}\,q^{k_1k_2} \\
& (1-q^{a})^{k_2}\,q^{k_1k_2}\,(1-q^{k_2})^{k_2}
\end{aligned}
$$

Keeping four factors,

$$
\Phi\leq q^{2k_1k_2}\,(1-q^{k_1})^{a}\,(1-q^{k_2})^{a}\leq q^{2k_1k_2}\,e^{-a\,(q^{k_1}+q^{k_2})} \tag{2}
$$

In words: there are no arrows between $P_2$ and $P_3$ in either direction, and every point of $P_1$ sends an arrow into each of them.

The number of ways to choose the clusters is $M=\dfrac{n!}{a!\,k_1!\,k_2!}=\dbinom{n}{k_1}\dbinom{n-k_1}{k_2}$, and

$$
M\leq \frac{n^{k_1+k_2}}{k_1!\,k_2!},\qquad M\leq 3^{n} \tag{3}
$$

So $E[X_{K_9}^{n}]\leq\sum M\,\Phi$ over all pairs $(k_1,k_2)$. We split the pairs into four cases. Throughout, $n$ is large enough that $2L\leq n/4$, $4L\leq\tfrac12\sqrt n$ and $L\geq4/\ln(1/q)$.

**Case B: a small cluster, $\min(k_1,k_2)\leq L/2$.** By symmetry it is enough to bound the pairs with $k_1\leq L/2$ and double the result. Fix such a $k_1$ and put $N=n-k_1$. Using only $\Phi\leq q^{2k_1k_2}(1-q^{k_1})^{a}$ and the binomial theorem,

$$
\sum_{k_2}\binom{N}{k_2}\left(q^{2k_1}\right)^{k_2}(1-q^{k_1})^{N-k_2}\leq\left(1-q^{k_1}+q^{2k_1}\right)^{N}\leq e^{-N\,q^{k_1}(1-q^{k_1})}\leq e^{-\frac{p}{2}\sqrt{n}}
$$

because $N\geq n/2$, $q^{k_1}\geq n^{-1/2}$ and $1-q^{k_1}\geq p$. With $\binom{n}{k_1}\leq n^{L/2}$,

$$
\sum_{B}M\,\Phi\leq 2\cdot\frac{L}{2}\cdot n^{L/2}\,e^{-\frac{p}{2}\sqrt{n}}
$$

In the remaining cases both clusters are larger than $L/2$, so $q^{k_i}<n^{-1/2}$ and $n\,q^{2k_i}<1$.

**Case A: both larger than $L/2$, and $\max(k_1,k_2)>n/4$.** Then $2k_1k_2>Ln/4$, so $q^{2k_1k_2}\leq q^{Ln/4}=n^{-n/4}$, and by (3)

$$
\sum_{A}M\,\Phi\leq n^{2}\,3^{n}\,n^{-n/4}
$$

**Case C: both in $(L/2,\,n/4]$, and $\max(k_1,k_2)>2L$.** Here $a\geq n/2$. Write $s$ for the smaller and $t>2L$ for the larger of the two. By (3), $M\,q^{2st}\leq n^{s+t}q^{2st}$.

- If $s\leq 3L/4$: $n^{s+t}q^{2st}=n^{s}\,(n\,q^{2s})^{t}\leq n^{3L/4}$, and $a\,q^{s}\geq\tfrac n2\,n^{-3/4}$, so each term is at most $n^{3L/4}\,e^{-n^{1/4}/2}$.
- If $s>3L/4$: $n^{s+t}q^{2st}=q^{\,2st-L(s+t)}$. The exponent $2st-L(s+t)$ increases in $s$ and in $t$ (since $2t>L$ and $2s>L$), so it is at least its value at $s=3L/4$, $t=2L$, which is $L^{2}/4$. So each term is at most $q^{L^{2}/4}=n^{-L/4}$.

There are at most $n^{2}$ pairs, so

$$
\sum_{C}M\,\Phi\leq n^{2}\left(n^{3L/4}\,e^{-n^{1/4}/2}+n^{-L/4}\right)
$$

**Case D: both in $(L/2,\,2L]$.** This is the case that matters. Here $a\geq n-4L$ and $q^{k_i}<n^{-1/2}$, so

$$
a\,q^{k_i}\geq u_{k_i}-4L\,n^{-1/2}\geq u_{k_i}-\tfrac12
$$

The counting factor splits crosswise:

$$
n^{k_1+k_2}\,q^{2k_1k_2}=\left(n\,q^{k_1}\right)^{k_2}\left(n\,q^{k_2}\right)^{k_1}=u_{k_1}^{\,k_2}\,u_{k_2}^{\,k_1}
$$

With (2) and (3),

$$
M\,\Phi\leq\frac{u_{k_1}^{\,k_2}}{k_2!}\,e^{-u_{k_1}+\frac12}\cdot\frac{u_{k_2}^{\,k_1}}{k_1!}\,e^{-u_{k_2}+\frac12}=e\cdot\pi(k_2;u_{k_1})\cdot\pi(k_1;u_{k_2}) \tag{4}
$$

Each Poisson probability pairs the size of one cluster with the parameter of the other. For $k_1=k_2$ apply Fact 1; for $k_1\neq k_2$ apply Fact 2, noting there are at most $(2L)^{2}$ such pairs:

$$
\sum_{D}M\,\Phi\leq e\left(\frac{2}{\pi L}+\frac{e^{-\delta L}}{1-e^{-2\delta}}+4L^{2}\,e^{-\delta' L/2}\right)
$$

**Conclusion.** The bounds in cases A, B and C tend to $0$ faster than any power of $1/n$, because $n^{L}=e^{O((\log n)^{2})}$. In case D the last two terms are $O(L^{2}n^{-c})$ for a constant $c>0$, since $e^{-L}=n^{-1/\ln(1/q)}$. So the first term dominates and

$$
E[X_{K_{9}}^{n}]\leq\frac{2e}{\pi L}\,(1+o(1))
$$

**Q.E.D.**

## Remarks and checks

**What the result gives.** $K_9$ has a central point, so $\chi_{K_9}\notin ML^{r}$ by Theorem 3.30. By the theorem above and the thesis's chain of reasoning for $K_3$ and $K_4$, $\chi_{K_9}$ is almost surely valid, so $\chi_{K_9}\in ML^{as}\setminus ML^{r}$. Unlike $K_3$, $K_4$ and $K_6$, it is not a consequence of the 2-point formula $\chi_{F_2}$ by Theorem 3.34, because $K_9$ does not map p-morphically onto $F_2$. It does not follow from them in any other way either: by [Theorem 11](011-independence-of-axioms.md), $\chi_{K_9}$ is not implied by $ML^r$ together with all $\chi_{\mathcal F_1}$ for frames $\mathcal F_1$ that are not images of $K_9$.

**With this, all sixteen 3-point frames are accounted for.** Partitions almost surely do not exist for patterns 0, 2, 3, 4, 6, 7, 12, 14 ([Theorem 3](003-frames-with-kernel.md)), 1 and 8 ([Theorem 5](005-k5-absent.md)) and 9 (this theorem). For patterns 5, 10, 11, 13 and 15 they almost surely do exist ([Theorem 8](008-three-point-present.md)).

**How this differs from the $K_6$ proof.** For $K_6$ the factor $q^{k_1^{2}+k_2^{2}}$ made each term a product of a function of $k_1$ and a function of $k_2$, so the double sum was a square. Here the factor is $q^{2k_1k_2}$ and the terms only split crosswise, as in (4). The diagonal $k_1=k_2$ gives the same main term as for $K_6$. Off the diagonal, the two Poisson probabilities would need $u_{k_1}\approx k_2$ and $u_{k_2}\approx k_1$ at once; but $u_{k_1}$ and $u_{k_2}$ differ by at least a factor $1/q$ while $k_1$ and $k_2$ are nearly equal, so one of the two is always exponentially small. That is Fact 2.

**The bound is asymptotic in a strong sense.** For $p=\tfrac12$, $\delta'\approx0.014$, so the off-diagonal bound $4L^{2}e^{-\delta'L/2}$ only becomes small for astronomically large $n$. The proof is still valid, but the stated constant $2e/\pi$ is not reached for any $n$ one can compute with. In practice the off-diagonal part is small much earlier, as the table shows.

**Numerical checks** ($p=\tfrac12$). "Case D sum" is the exact sum of $M\,\Phi$ over case D; it equals the full sum to the digits shown. The next two columns are the diagonal and off-diagonal parts of the right-hand side of (4), summed over case D.

| $n$ | $E[X_{K_9}^{n}]$ (computed) | Case D sum | $e\sum_{k}\pi(k;u_k)^{2}$ | $e\sum_{k_1\neq k_2}\pi\cdot\pi$ | $2e/(\pi L)$ |
|---|---|---|---|---|---|
| $10^{3}$ | 0.0405 | 0.0405 | 0.0573 | 0.0584 | 0.174 |
| $10^{6}$ | 0.0104 | 0.0104 | 0.0258 | 0.0024 | 0.0868 |
| $10^{9}$ | 0.00336 | 0.00336 | 0.00760 | 0.00153 | 0.0579 |
| $10^{12}$ | 0.00150 | 0.00150 | 0.00401 | 0.00008 | 0.0434 |
| $10^{15}$ | 0.000205 | 0.000205 | 0.000423 | 0.000133 | 0.0347 |

At these $n$ it was also checked, over all off-diagonal pairs in case D, that $r'/r''\geq q^{-1/2}$ and that the larger of $\varphi(r')$, $\varphi(r'')$ is at least $\delta'$ (the smallest value found was $0.083$). The case analysis itself was checked by hand only.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. The proof is correct for every $p$; the bound holds at every $n$.

- Checked a second time in December 2026 by an independent AI session (a referee pass on the absence of the frames $Z_k$, on which [Theorem 171](171-not-finitely-axiomatisable-unconditionally.md) depends), not reviewed by a person. Correct for every $q$, the case $k=2$ ($Z_2=K_9$). The case analysis (B: smaller cluster at most $L/2$; A: maximum above $n/4$; C: maximum in $(2L,n/4]$; D: both in $(L/2,2L]$) is complete and each case was re-derived. Its own exact evaluation of the expected number (`k9_moment.py`, $q\in\{0.3,0.5,0.7\}$, $n$ up to $10^{30}$) stays below $2e/(\pi L)$ and matches the table here at $q=\tfrac12$. The remark that the bound holds at every $n$ is not proved, but absence only needs large $n$.
- *Lean: verified via Theorem 173 only (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S007` (`Maths/Statements/S005.lean`): K_9 is literally the frame Z_2, so its absence for 0 < p < 1 follows from `Modal.S173`. **Not checked:** this file's own proof (cases A–D, Lemma `lem:K9-poisson`) and its rate. Only the standard axioms; the Lean statement was read by the author.
