# Kernels in random frames, and the frames they rule out

*Written in November 2026 as a follow-up to `zeroone.md`, `one-loop-frame-proof.md` and `pattern-6-frame-proof.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

**Prior work.** Theorem 1 is not new: according to Goranko (2020, section 3.3), Le Bars (LICS 2002) proved that kernels are almost surely absent in random frames, i.e. that $\chi_{K_2}$ is almost surely valid. The frame called $F_2$ below is Goranko's $K_2$. The proof here was found independently and gives an explicit rate for every $p$; we have not compared it with Le Bars's. See the README for the references.

This note proves that a random frame almost surely has no kernel (Theorem 1), and deduces that for every finite frame $\mathcal{F}$ that itself has a kernel, the existence of an $\mathcal{F}$-partition is almost surely false (Theorem 2). Among the sixteen 3-point frames with a central point this settles eight at once, including four whose expected number of partitions grows.

## Setting

A random frame of size $n$ has each of the $n^{2}$ possible arrows (loops included) present independently with probability $p$, where $0<p<1$ is fixed. Put $q=1-p$ and $L=\log_{1/q}n$, so $q^{L}=1/n$.

**Definition.** Let $\mathcal{G}=\langle S,R\rangle$ be a frame. A non-empty set $A\subseteq S$ is a *kernel* of $\mathcal{G}$ if

- (independent) $\langle s,t\rangle\notin R$ for all $s,t\in A$, including $s=t$, and
- (dominating) every $s\notin A$ has some $t\in A$ with $\langle s,t\rangle\in R$.

This is Definition 3.27 (iii) of the thesis. Note that independence forbids loops on the points of $A$.

## Theorem 1: no kernels

**Theorem 1.** Let $Z_n$ be the number of kernels of a random frame of size $n$. Then

$$
E[Z_{n}]=\sum_{k=1}^{n}\binom{n}{k}\,q^{k^{2}}\,(1-q^{k})^{n-k}\leq \frac{2\sqrt{e}}{\sqrt{\pi L}}\,(1+o(1))=O\!\left(\frac{1}{\sqrt{\log n}}\right)
$$

Consequently the probability that a random frame of size $n$ has a kernel tends to $0$.

The formula for $E[Z_n]$ is exact: a fixed set of $k$ points is independent with probability $q^{k^{2}}$ ($k^2$ arrows must be absent), and independently of that each of the other $n-k$ points sends an arrow into it with probability $1-q^{k}$.

### A lemma on Poisson probabilities

Write $\pi(k;u)=u^{k}e^{-u}/k!$ and $u_k=n\,q^{k}$.

**Lemma.** Let $\varphi(r)=r-1-\ln r$ and $\delta=\min(\varphi(q),\varphi(1/q))>0$. Then

$$
\sum_{k>L/2}\pi(k;u_{k})\leq \frac{2}{\sqrt{\pi L}}+\frac{e^{-\delta L/2}}{1-e^{-\delta}}
$$

*Proof.* Fix $k\geq 1$ and write $u=rk$. Then

$$
\pi(k;rk)=\frac{k^{k}e^{-k}}{k!}\,e^{-k\varphi(r)}\leq \frac{e^{-k\varphi(r)}}{\sqrt{2\pi k}} \tag{1}
$$

using $k!\geq\sqrt{2\pi k}\,(k/e)^{k}$. The function $\varphi$ is non-negative, decreasing on $(0,1]$, increasing on $[1,\infty)$, and zero only at $r=1$.

Take $r_k=u_k/k=n\,q^{k}/k$. Since $r_{k+1}/r_k=q\,k/(k+1)<q$, the sequence shrinks by more than a factor $q$ at each step, so at most two values of $k$ have $r_k$ in the interval $(q,1/q)$. For every other $k$, $\varphi(r_k)\geq\delta$.

- For the at most two exceptional $k>L/2$, (1) gives $\pi(k;u_k)\leq 1/\sqrt{2\pi k}\leq 1/\sqrt{\pi L}$.
- For all other $k>L/2$, (1) gives $\pi(k;u_k)\leq e^{-\delta k}$, and $\sum_{k>L/2}e^{-\delta k}\leq e^{-\delta L/2}/(1-e^{-\delta})$.

**Q.E.D.**

### Proof of Theorem 1

Write $T_k=\binom{n}{k}q^{k^{2}}(1-q^{k})^{n-k}$. We use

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

and the Lemma gives

$$
\sum_{L/2<k\leq 2L}T_{k}\leq \sqrt{e}\left(\frac{2}{\sqrt{\pi L}}+\frac{e^{-\delta L/2}}{1-e^{-\delta}}\right) \tag{5}
$$

**Conclusion.** The bounds (3) and (4) tend to $0$ faster than any power of $1/n$, because $n^{L}=e^{O((\log n)^{2})}$. So (5) dominates, which proves the bound on $E[Z_n]$. Finally $P(Z_n\geq 1)\leq E[Z_n]$ by the first-moment method. **Q.E.D.**

## Theorem 2: frames with a kernel

**Theorem 2.** Let $\mathcal{F}$ be a finite frame that has a kernel. Then the existence of an $\mathcal{F}$-partition is almost surely false in the finite.

*Proof.* Let $Y$ be a kernel of $\mathcal{F}$. Let $\mathcal{G}=\langle S,R\rangle$ be any frame with an $\mathcal{F}$-partition, i.e. with a surjective p-morphism $f:\mathcal{G}\rightarrow\mathcal{F}$, and put $A=f^{-1}(Y)$. We show $A$ is a kernel of $\mathcal{G}$.

- $A$ is non-empty, because $f$ is onto and $Y$ is non-empty.
- $A$ is independent. If $s,t\in A$ and $\langle s,t\rangle\in R$, then by the forth condition $f(s)$ is related to $f(t)$ in $\mathcal{F}$, with both in $Y$. This contradicts the independence of $Y$.
- $A$ is dominating. Let $s\notin A$. Then $f(s)\notin Y$, so $f(s)$ has an arrow in $\mathcal{F}$ to some $y\in Y$. By the back condition there is $t$ with $\langle s,t\rangle\in R$ and $f(t)=y$, so $t\in A$.

Hence every frame with an $\mathcal{F}$-partition has a kernel, and

$$
P(\text{a random frame of size } n \text{ has an } \mathcal{F}\text{-partition})\leq P(Z_{n}\geq 1)\leq E[Z_{n}]\rightarrow 0
$$

by Theorem 1. **Q.E.D.**

**Corollary.** If $\mathcal{F}$ is a finite frame with a central point and a kernel, then $\chi_{\mathcal{F}}\in ML^{as}\setminus ML^{r}$.

*Proof.* $\chi_{\mathcal{F}}\notin ML^{r}$ by Theorem 3.30, exactly as for $K_3$ in the thesis. By Theorem 2, $\mathcal{F}$ is almost surely not a p-morphic image of a random finite frame, and almost every finite frame has diameter $2$, so by the lemma relating p-morphic images to $\chi_{\mathcal{F}}$ (Lemma 3.26 in the numbering of `zeroone.md`) $\chi_{\mathcal{F}}$ is almost surely valid. **Q.E.D.**

## The 3-point frames

For a 3-point frame with central point $x$, the point $x$ has a loop, so a kernel must be a subset of $\{y_1,y_2\}$:

| Kernel | Condition | Patterns |
|---|---|---|
| $\{y_1,y_2\}$ | no arrows at all among $y_1,y_2$ | 0 ($K_3$) |
| $\{y_2\}$ | $y_2$ has no loop and $y_1\to y_2$ is present | 2 ($K_4$), 3, 6 ($K_6$), 7 |
| $\{y_1\}$ | $y_1$ has no loop and $y_2\to y_1$ is present | 4, 6 ($K_6$), 12, 14 |

So Theorem 2 applies to patterns 0, 2, 3, 4, 6, 7, 12 and 14.

The status of all sixteen frames is then:

| Patterns | Existence of a partition | Reason |
|---|---|---|
| 0, 2, 4, 6 | almost surely false | Theorem 2 (also: the expectation tends to $0$) |
| 3, 7, 12, 14 | almost surely false | Theorem 2 (although the expectation grows) |
| 1, 8 ($K_5$) | almost surely false | `one-loop-frame-proof.md`; $K_5$ has no kernel |
| 9 ($K_9$) | almost surely false | `pattern-9-frame-proof.md`; $K_9$ has no kernel |
| 5, 10, 11, 13, 15 | almost surely true | explicit partitions, `existence-proof.md` |

![The sixteen 3-point central frames, coloured by status](three-point-frames.svg)

The figure redraws the frames of p. 35 of the thesis, numbered by pattern and coloured by the status above. The grey label under each frame is the growth label from the thesis, based on the 2002 numerics. On p. 35 the frames are in a different order: going along a row, the second column adds a loop at $y_1$ and the third adds $y_1\to y_2$; going down, the second row adds a loop at $y_2$ and the third adds $y_2\to y_1$.

## Remarks

**All eight formulas follow from one.** Let $F_2=\langle\{x,y\},\{\langle x,x\rangle,\langle x,y\rangle,\langle y,x\rangle\}\rangle$. A frame $\mathcal{F}$ with a central point $x$ and a kernel $Y$ maps p-morphically onto $F_2$ by sending $Y$ to $y$ and everything else to $x$: the forth condition is the independence of $Y$, and the back condition holds because every point outside $Y$ has arrows to $x$ and into $Y$, and every point of $Y$ has an arrow to $x$. So by Theorem 3.34, $\chi_{F_2}\models\chi_{\mathcal{F}}$. In particular $\chi_{K_3}$, $\chi_{K_4}$ and $\chi_{K_6}$ are consequences of $\chi_{F_2}$ and are not needed as separate axioms. This is noted in Goranko (2020), where $F_2$ is called $K_2$ and $K_3\twoheadrightarrow K_2$ is the running example.

**Why the expectation can grow while the probability vanishes.** Take pattern 7. If a random frame has a kernel $A$, the remaining points can be split between the $x$-cluster and the $y_1$-cluster in about $2^{n}$ ways, and almost every split is a valid partition. So the expected number of partitions is roughly $P(\text{kernel})\cdot 2^{n}$. The first-moment method applied to the 3-point frame only sees this product. "Growth" in the experiments therefore does not show that a partition is likely.

**Loops matter.** In random directed graphs without loops, Fernandez de la Vega (1990) showed that kernels almost surely exist. There an independent set of $k$ points needs $k(k-1)$ absent arrows; here it needs $k^{2}$. The extra factor $q^{k}$ is of order $(\log n)/n$ at the relevant $k$, and that is what turns existence into non-existence.

**The rate is sharp.** For $p=\tfrac12$ the computed values of $E[Z_n]$ have peaks of height about $1/\sqrt{2\pi k}$ with $k\approx\log_2 n-\log_2\log_2 n$, so $E[Z_n]$ really is of order $1/\sqrt{\log n}$ along a sequence of $n$. Between the peaks it is much smaller.

**Numerical checks** ($p=\tfrac12$). The middle column is the bound from the middle range before the Lemma is applied.

| $n$ | $E[Z_n]$ (computed) | $\sqrt{e}\sum_{k>L/2}\pi(k;u_k)$ | $2\sqrt{e}/\sqrt{\pi L}$ |
|---|---|---|---|
| $10^{3}$ | 0.173 | 0.285 | 0.589 |
| $10^{6}$ | 0.0996 | 0.164 | 0.417 |
| $10^{9}$ | 0.0555 | 0.0915 | 0.340 |
| $10^{12}$ | 0.0386 | 0.0636 | 0.295 |

The condition $4L\leq\sqrt n$ holds from about $n=2\times10^{4}$ for $p=\tfrac12$. The list of patterns with a kernel agrees with a brute-force search for p-morphisms onto $F_2$, and for $n=4$ it was checked over all $65{,}536$ frames that every frame with a partition of one of the eight types has an $F_2$-partition.
