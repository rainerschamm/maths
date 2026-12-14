# Theorem 173: The frames $Z_k$ are absent, by a direct first moment

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. Needed for [Theorem 171](171-not-finitely-axiomatisable-unconditionally.md), so that the absence of $Z_k$ no longer goes through [Theorem 99](099-frames-without-a-sink.md), [Theorem 27](027-critical-cycles.md), [Lemma 18](018-no-small-clusters.md), [Theorem 7](007-k9-absent.md) or [Theorem 3](003-frames-with-kernel.md). [Index and notation](README.md).*

Notation as in the index: a random frame $\mathcal G$ has $n$ points $V$ and each of the $n^2$ arrows (loops included) independently with probability $p$; $q=1-p$, $L=\log_{1/q}n$, and $Z(S)$ is the set of points that send no arrow into $S$. $Z_k$ ($k\ge1$) is the frame of [Theorem 168](168-cycle-of-absent-arrows.md): a central point $x$, non-central points $y_1,\dots,y_k$, every arrow present (loops included) except $y_i\to y_{i+1}$, indices modulo $k$. Further notation for this file:

- $c=\ln(1/q)$, $\mu(t)=nq^{t}$ for real $t$ (the index's $\mu_c$), and $X_t\sim\mathrm{Bin}(n,q^{t})$.
- $K(t,s)=P(X_t=s)=\binom ns q^{ts}(1-q^{t})^{n-s}$ for integers $t,s\in\{1,\dots,n\}$. Since $\sum_{s=0}^nK(t,s)=1$, every row sum $\sum_{s=1}^{n}K(t,s)$ is at most $1$, and so is every entry of every power $K^j$, $j\ge0$ ($K^0$ is the identity).
- $t^*$ is the real number with $\mu(t^*)=t^*$ (it exists and is unique because $\mu(t)-t$ is continuous and strictly decreasing, positive at $t=0$ and negative at $t=n$). Then $\mu(t)=t^*q^{\,t-t^*}$ for all $t$.

**Theorem 173.** Let $k\ge1$ and $0<p<1$ be fixed, and put

$$
\theta=\sqrt{\tfrac73\big(\tfrac k2+1\big)\ln L},\qquad T_1=L+\tfrac k2\log_{1/q}L .
$$

There is $n_0=n_0(k,q)$ such that for all $n\ge n_0$

$$
P(\mathcal G\text{ has a }Z_k\text{-partition})\;\le\;\Big(\frac{e^{1/12}}{\sqrt{\pi(t^*-\frac12)}}\Big)^{k}\;+\;k\Big(\frac{2T_1}{L}+\frac1{1-q}\Big)L^{-k/2}. \tag{0}
$$

Since $t^*/L\to1$ and $T_1/L\to1$, this gives $\limsup_{n\to\infty}L^{k/2}\,P(\mathcal G\text{ has a }Z_k\text{-partition})\le e^{k/12}\pi^{-k/2}+k\big(2+\frac1{1-q}\big)$; in particular $P(\dots)=O((\log n)^{-k/2})$ and $Z_k$ is absent, for every $k\ge1$ and every fixed $p$.

The conditions that define $n_0$ are (N1) to (N3) in Step 6; they hold for all large $n$ (Step 7). Nothing in the proof depends on $p=\frac12$.

## Proof

### Step 1. Z_k-partitions as solutions of set equations

**Lemma 173a.** Let $A,P_1,\dots,P_k$ be disjoint sets with union $V$. They are the blocks of a $Z_k$-partition ($A$ of $x$, $P_i$ of $y_i$) if and only if

1. every $P_i$ is non-empty;
2. $P_i=Z(P_{i+1})$ for every $i$ (indices mod $k$);
3. every point of $V$ has an arrow into $A$.

*Proof.* The partition is an onto p-morphism exactly when the blocks are non-empty and, for every point $u$ in the block of $a$ and every point $b$ of $Z_k$: $u$ has an arrow into the block of $b$ iff $a\to b$ in $Z_k$.

($\Rightarrow$) (1) is non-emptiness. (3): every point of $Z_k$ has an arrow to $x$. (2): the points of $Z_k$ with no arrow to $y_{i+1}$ are exactly $y_i$; so a point of $\mathcal G$ has no arrow into $P_{i+1}$ iff it lies in $P_i$, i.e. $Z(P_{i+1})=P_i$.

($\Leftarrow$) $A\ne\emptyset$ by (3) (as $V\neq\emptyset$). Let $u\in P_i$. By (2) with index $i$, $u\in Z(P_{i+1})$: no arrow into $P_{i+1}$, matching $y_i\not\to y_{i+1}$. For $j\ne i+1$ (mod $k$), $u\notin P_{j-1}$ (as $j-1\ne i$ and the blocks are disjoint), so by (2) with index $j-1$, $u\notin Z(P_j)$: $u$ has an arrow into $P_j$, matching $y_i\to y_j$. By (3), $u$ has an arrow into $A$, matching $y_i\to x$. Let $u\in A$. Then $u\notin P_{j-1}=Z(P_j)$ for every $j$, so $u$ has an arrow into every $P_j$, and into $A$ by (3), matching that $x$ sees every point. **Q.E.D.**

(For $k=1$ the condition reads $P_1=Z(P_1)$, i.e. $P_1$ is a kernel of $\mathcal G$, as in Theorem 3. `zk_equivalence_check.py` compares the definition with (1)-(3) on 827,340 maps of random digraphs with $n\le6$ points onto $Z_1,Z_2,Z_3$: no mismatch.)

### Step 2. The first moment is at most the trace of $K^k$

Let $N_n$ be the number of $k$-tuples $(P_1,\dots,P_k)$ of pairwise disjoint non-empty sets with $P_i=Z(P_{i+1})$ for all $i$. By Lemma 173a, distinct $Z_k$-partitions give distinct tuples (the tuple determines $A=V\setminus\bigcup P_i$), so

$$
P(\mathcal G\text{ has a }Z_k\text{-partition})\le P(N_n\ge1)\le E[N_n]. \tag{1}
$$

(Condition (3) of the lemma is not used at all.)

**Lemma 173b.** $E[N_n]\le\operatorname{tr}(K^k)=\sum_{t_0,\dots,t_{k-1}\in\{1,\dots,n\}}\ \prod_{j=0}^{k-1}K(t_j,t_{j+1})$, indices mod $k$ ($t_k=t_0$).

*Proof.* Fix disjoint non-empty $P_1,\dots,P_k$ with sizes $s_1,\dots,s_k$, and let $E_i$ be the event $P_i=Z(P_{i+1})$. $E_i$ says: each of the $s_i$ points of $P_i$ sends no arrow into $P_{i+1}$, and each of the $n-s_i$ other points sends at least one arrow into $P_{i+1}$. So $E_i$ is determined by the arrows in $V\times P_{i+1}$ (all arrows whose head lies in $P_{i+1}$: from inside $P_i$, from outside $P_i$, from inside $P_{i+1}$ itself, loops at points of $P_{i+1}$ included). The sources overlap for different $i$ (every point is a source for every $i$), but the heads do not: the sets $P_{i+1}$ are disjoint, so the arrow sets $V\times P_{i+1}$, $i=1,\dots,k$, are pairwise disjoint, and $E_1,\dots,E_k$ are independent. (For $k=1$ there is a single event.) Within $E_i$ the points act independently, a point having no arrow into $P_{i+1}$ with probability $q^{s_{i+1}}$, so

$$
P(E_1\cap\dots\cap E_k)=\prod_{i=1}^{k}q^{s_is_{i+1}}\big(1-q^{s_{i+1}}\big)^{n-s_i}.
$$

The number of tuples with sizes $(s_1,\dots,s_k)$ is the multinomial coefficient $\binom{n}{s_1}\binom{n-s_1}{s_2}\cdots\binom{n-s_1-\dots-s_{k-1}}{s_k}\le\prod_i\binom n{s_i}$ (zero if $\sum s_i>n$). Hence, extending the sum to all $(s_1,\dots,s_k)\in\{1,\dots,n\}^k$ (non-negative terms),

$$
E[N_n]\le\sum_{s_1,\dots,s_k=1}^{n}\ \prod_{i=1}^{k}\binom n{s_i}q^{s_{i+1}s_i}\big(1-q^{s_{i+1}}\big)^{n-s_i}=\sum_{s_1,\dots,s_k=1}^{n}\ \prod_{i=1}^{k}K(s_{i+1},s_i).
$$

Renaming $t_j=s_{-j\bmod k}$ turns $\prod_iK(s_{i+1},s_i)$ into $\prod_jK(t_{j},t_{j+1})$, which is the trace. **Q.E.D.**

So the $\binom n{s}$ that counts the choices of a block is part of a binomial probability: the large number of tuples with a large block is paid for inside $K$, and $K$ is sub-stochastic. We call a $k$-tuple $(t_0,\dots,t_{k-1})\in\{1,\dots,n\}^k$ a *cycle*, its *weight* $w=\prod_jK(t_j,t_{j+1})$, and the pair $(t_j,t_{j+1})$ its $j$-th *step*. Then $\operatorname{tr}(K^k)=\sum_{\text{cycles}}w$.

### Step 3. Three standard facts

**(F1) Bernstein's inequality.** If $X$ is a sum of independent random variables $\xi_i$ with $|\xi_i-E\xi_i|\le1$ and $\operatorname{Var}X\le\sigma^2$, then $P(|X-EX|\ge u)\le2\exp\!\big(-u^2/(2(\sigma^2+u/3))\big)$ for $u>0$. For $X_t$ we take $\sigma^2=\mu(t)$ (the variance is $\mu(t)(1-q^t)\le\mu(t)$).

*Consequence.* For every $t$ and every $\theta>0$, with $\mu=\mu(t)$,

$$
P\big(|X_t-\mu|>\theta(\sqrt\mu+\theta)\big)\le2e^{-3\theta^2/7}. \tag{2}
$$

Indeed, with $u=\theta(\sqrt\mu+\theta)$: $u^2\ge\theta^2(\mu+\theta^2)$, and, using $\theta\sqrt\mu\le\frac12(\mu+\theta^2)$, $\mu+u/3=\mu+\frac13\theta\sqrt\mu+\frac13\theta^2\le\frac76\mu+\frac12\theta^2\le\frac76(\mu+\theta^2)$; so $u^2/(2(\mu+u/3))\ge\theta^2/(\frac73)=\frac37\theta^2$.

**(F2) A local bound from Stirling's formula with Robbins' bounds.** For $m\ge1$, $m!=\sqrt{2\pi m}\,(m/e)^me^{r_m}$ with $\frac1{12m+1}<r_m<\frac1{12m}$. Hence for $1\le s\le n-1$ and any $0<\pi_0<1$,

$$
\binom ns\pi_0^{s}(1-\pi_0)^{n-s}\le\binom ns\Big(\frac sn\Big)^{s}\Big(1-\frac sn\Big)^{n-s}\le e^{1/(12n)}\sqrt{\frac{n}{2\pi s(n-s)}}, \tag{3}
$$

the first inequality because $x\mapsto x^s(1-x)^{n-s}$ is maximal at $x=s/n$, the second because $\binom ns=\sqrt{\frac n{2\pi s(n-s)}}\,\frac{n^n}{s^s(n-s)^{n-s}}\,e^{r_n-r_s-r_{n-s}}$ and $r_n-r_s-r_{n-s}<r_n<\frac1{12n}$.

**(F3) Facts about $t^*$.** If $L\ge1$ then $L-\log_{1/q}L\le t^*\le L$: at $t=L$, $\mu(L)=1\le L$, and at $t=L-\log_{1/q}L$, $\mu(t)=L\ge t$; since $\mu(t)-t$ is decreasing, $t^*$ lies between. Moreover, two elementary inequalities for real $d$:

- (E1) if $|d|\ge1$ then $|q^{d}-1|\ge1-q$ (for $d\ge1$, $1-q^d\ge1-q$; for $d\le-1$, $q^d-1\ge q^{-1}-1\ge1-q$);
- (E2) if $|d|\le1$ then $|q^{d}-1|\ge(1-q)|d|$ (for $0\le d\le1$ by concavity of $d\mapsto1-q^d$, which is $0$ at $0$ and $1-q$ at $1$; for $-1\le d\le0$, $q^{d}-1=e^{c|d|}-1\ge c|d|\ge(1-q)|d|$, as $c=\ln\frac1q\ge1-q$).

### Step 4. Normal steps

Assume $L>1$, so that $\theta>0$. For an integer $t\in\{1,\dots,n\}$ let

$$
N(t)=\begin{cases}\{s\in\{1,\dots,n\}:\ |s-\mu(t)|\le\theta(\sqrt{\mu(t)}+\theta)\}&\text{if }t\le T_1,\\ \emptyset&\text{if }t>T_1.\end{cases}
$$

Note $t\le T_1\iff\mu(t)\ge L^{-k/2}$. A step $(t_j,t_{j+1})$ is *normal* if $t_{j+1}\in N(t_j)$. Split

$$
\operatorname{tr}(K^k)=\Sigma_{\rm bad}+\Sigma_{\rm good},
$$

where $\Sigma_{\rm bad}$ is the total weight of the cycles with at least one step that is not normal and $\Sigma_{\rm good}$ that of the cycles all of whose steps are normal.

### Step 5. Cycles with a step that is not normal

Let $\beta(t)=P\big(X_t\ge1,\ X_t\notin N(t)\big)$. Bounding the cycles with a non-normal step by the sum over the position $j$ of such a step,

$$
\Sigma_{\rm bad}\le\sum_{j=0}^{k-1}\ \sum_{t_j=1}^{n}\ \sum_{\substack{t_{j+1}\ge1\\ t_{j+1}\notin N(t_j)}}K(t_j,t_{j+1})\,K^{k-1}(t_{j+1},t_j)\le k\sum_{t=1}^{n}\beta(t),
$$

because, after fixing $t_j$ and $t_{j+1}$, the sum over the remaining $k-2$ entries of the product of the other $k-1$ factors is exactly the entry $K^{k-1}(t_{j+1},t_j)$, which is at most $1$ (see the notation above). For $k=1$ the only step is $(t_0,t_0)$ and $K^{0}(t_0,t_0)=1$; the bound is the same.

- If $t\le T_1$: by (2), $\beta(t)\le P(|X_t-\mu(t)|>\theta(\sqrt{\mu(t)}+\theta))\le2e^{-3\theta^2/7}=2L^{-k/2-1}$ by the choice of $\theta$. There are at most $T_1$ such integers $t\ge1$.
- If $t>T_1$: $\beta(t)\le P(X_t\ge1)\le E X_t=\mu(t)$. If $t_a$ is the least integer $>T_1$, then $\mu(t_a)<\mu(T_1)=L^{-k/2}$ and $\sum_{t\ge t_a}\mu(t)=\mu(t_a)/(1-q)<L^{-k/2}/(1-q)$.

Therefore

$$
\Sigma_{\rm bad}\le k\Big(\frac{2T_1}{L}+\frac1{1-q}\Big)L^{-k/2}. \tag{4}
$$

### Step 6. Cycles all of whose steps are normal

Define

$$
D^+=\big(\tfrac k2+1\big)\log_{1/q}L,\qquad C_1=\max\Big(0,\ \log_{1/q}\frac{4(T_1+2\theta^2)}{3t^*}\Big),\qquad \delta=\frac{\theta\sqrt{t^*/q}+\theta^2}{(1-q)t^*-1},
$$

and let $n_0$ be such that for all $n\ge n_0$:

- **(N1)** $L\ge e$, $t^*\ge\frac32$ and $L+1\le n/2$;
- **(N2)** $(1-q)t^*-\theta\sqrt{t^*q^{-C_1}}-\theta^2>\max(C_1,D^+)$;
- **(N3)** $(1-q)t^*>1$ and $\delta<\frac12$.

**Lemma 173c.** Let $n\ge n_0$ and let $(t_0,\dots,t_{k-1})$ be a cycle all of whose steps are normal. Then all $t_j$ are equal to one integer $\tau$ with $|\tau-t^*|\le\delta<\frac12$.

*Proof.* Write $e_j=t_{j+1}-\mu(t_j)$ and $d_j=t_j-t^*$. Normality of step $j$ gives:

(a) $N(t_j)\ne\emptyset$, so $t_j\le T_1$ for every $j$;

(b) $|e_j|\le\theta\sqrt{\mu(t_j)}+\theta^2$ for every $j$.

*Upper bound.* By (a) and (F3), $d_j\le T_1-t^*\le T_1-L+\log_{1/q}L=D^+$.

*Lower bound.* Let $m=t_j$ be the least entry and $y=\mu(m)$. By (b) and (a), $y-\theta\sqrt y-\theta^2\le t_{j+1}\le T_1$. Since $\theta\sqrt y\le\frac y4+\theta^2$, this gives $\frac34y-2\theta^2\le T_1$, i.e. $y\le\frac43(T_1+2\theta^2)$. As $y=t^*q^{\,m-t^*}$, we get $q^{\,m-t^*}\le\frac{4(T_1+2\theta^2)}{3t^*}$, so $m-t^*\ge-C_1$. Hence $d_j\ge-C_1$ for every $j$.

So $D:=\max_j|d_j|\le\max(C_1,D^+)$. Choose $i$ with $|d_i|=D$. Since $\mu(t_i)=t^*q^{d_i}$,

$$
d_{i+1}=t_{i+1}-t^*=t^*\big(q^{d_i}-1\big)+e_i,\qquad |e_i|\le\theta\sqrt{t^*q^{d_i}}+\theta^2\le\theta\sqrt{t^*q^{-C_1}}+\theta^2 .
$$

*Case $D\ge1$.* By (E1), $D\ge|d_{i+1}|\ge(1-q)t^*-\theta\sqrt{t^*q^{-C_1}}-\theta^2$, which by (N2) exceeds $\max(C_1,D^+)\ge D$: impossible.

*Case $D<1$.* Then $d_i>-1$, so $|e_i|\le\theta\sqrt{t^*/q}+\theta^2$, and by (E2), $D\ge|d_{i+1}|\ge(1-q)t^*D-\theta\sqrt{t^*/q}-\theta^2$. By (N3), $D\le\delta<\frac12$.

So every $t_j$ is an integer in $[t^*-\delta,t^*+\delta]$, an interval of length less than $1$, which contains at most one integer $\tau$. **Q.E.D.**

Hence at most one cycle has all steps normal, the constant cycle $(\tau,\dots,\tau)$ (if the integer $\tau$ exists), and $\Sigma_{\rm good}\le K(\tau,\tau)^k$. By (N1), $1\le t^*-\frac12<\tau<t^*+\frac12\le L+1\le n/2$, so $1\le\tau\le n-1$ and $n-\tau\ge n/2$, and (3) gives $K(\tau,\tau)\le e^{1/12}\sqrt{2/(2\pi\tau)}=e^{1/12}(\pi\tau)^{-1/2}<e^{1/12}\big(\pi(t^*-\frac12)\big)^{-1/2}$. Thus

$$
\Sigma_{\rm good}\le\Big(\frac{e^{1/12}}{\sqrt{\pi(t^*-\frac12)}}\Big)^{k}. \tag{5}
$$

### Step 7. Conclusion, and why $n_0$ exists

By (1), Lemma 173b, (4) and (5), inequality (0) holds for every $n\ge n_0$.

$n_0$ exists: as $n\to\infty$, $L\to\infty$; by (F3) $t^*/L\to1$; $\theta^2=O(\log L)$; $T_1/L\to1$, so $C_1\to\log_{1/q}\frac43$; $D^+=O(\log L)$. So in (N2) the left side is $(1-q)L(1+o(1))-O(\sqrt{L\log L})$ and the right side is $O(\log L)$; in (N3) $\delta=O(\sqrt{\log L/L})\to0$; (N1) is clear. Here $t^*$ (which solves $q^{t-L}=t$), $\theta$, $T_1$, $C_1$, $D^+$ and $\delta$ are functions of $L$ alone, for fixed $k$ and $q$, so each condition is a condition on $L$ whose two sides have the limits just described; each therefore holds for all $L$ beyond some $L_0$, and so for all large $n$. No monotonicity in $L$ is needed. Finally $t^*-\frac12\ge L-\log_{1/q}L-\frac12$ gives the stated $\limsup$. **Q.E.D.**

### Where $p$ enters

Only through $q=1-p$: in $L$ and $\mu$, in the factor $1-q$ of (E1), (E2) (with $c\ge1-q$), in the geometric sum $1/(1-q)$ of Step 5, in $C_1$, and in $n_0$. Bernstein's inequality, Robbins' bounds and the counting are uniform in $p$. Every step holds for each fixed $0<q<1$; the constant in the rate grows like $1/(1-q)$ as $p\to0$, and $n_0$ grows as $p\to0$ or $p\to1$.

## Remarks

**Which sizes cause trouble, and why there are none left over.** The worry that the plain first moment fails because of tuples with one very small or one very large block does not materialise. A small block $P_{i+1}$ (size $s$) forces $|P_i|=|Z(P_{i+1})|\approx nq^{s}$, huge; then $P_{i-1}=Z(P_i)$ must be non-empty although its expected size $nq^{|P_i|}$ is tiny. In the trace this is a step out of a large $t$ (here $t>T_1$, $\mu(t)<L^{-k/2}$) to a value $\ge1$, which costs at most $\mu(t)$, and these costs form a geometric series (Step 5, second case). The number of ways to choose a large block, $\binom ns$, is never counted separately: it is the binomial coefficient inside $K(t,s)$, and each row of $K$ sums to at most 1. So no a.s. statement about all sets of a given size (as in Lemma 18) is needed.

**The rate.** The good part comes from the constant cycle at the integer nearest $t^*$; when that integer is far (relative to $\delta$) from $t^*$, there is no good cycle at all, and the first moment is much smaller. This is visible in the numerics: $\operatorname{tr}(K^k)$ oscillates with the position of $t^*$ between consecutive integers, and its maximum over a period behaves like $(2\pi L)^{-k/2}$ (the heuristic value $K(t^*,t^*)^k\approx(2\pi t^*)^{-k/2}$). The theorem does not claim a lower bound; the constant in (0) is not optimised.

**$n_0$ is astronomically large,** because $\theta$, chosen to make the bad part $O(L^{-k/2})$, makes (N2) and (N3) hold only for large $L$: the value of $L$ from which (N1) to (N3) hold numerically (the last failure on a fine grid; computed by `scripts/thm173/zk_first_moment.py n0`, checked at 1,200 geometrically spaced values of $L$ up to $1.4\cdot10^5L_0$; beyond that by the asymptotics of Step 7) is

| $q$ | $k=1$ | $k=2$ | $k=3$ | $k=4$ |
|---|---|---|---|---|
| 0.3 | $L_0=769$ ($n_0\approx10^{402}$) | 1074 ($10^{562}$) | 1389 ($10^{726}$) | 1712 ($10^{895}$) |
| 0.5 | 967 ($10^{291}$) | 1346 ($10^{405}$) | 1738 ($10^{523}$) | 2141 ($10^{645}$) |
| 0.7 | 2065 ($10^{320}$) | 2861 ($10^{443}$) | 3682 ($10^{570}$) | 4522 ($10^{700}$) |

and there the right side of (0) times $L^{k/2}$ is about 4.0, 7.3, 10.5, 13.9 ($q=0.3$), 4.6, 8.4, 12.2, 16.2 ($q=0.5$), 6.0, 11.0, 16.2, 21.5 ($q=0.7$) for $k=1,\dots,4$. Absence is an asymptotic statement, so this is enough; if a usable $n_0$ is wanted, $\theta$ can be taken smaller (at the price of a slower rate for the bad part), and Lemma 173c can allow two integers near $t^*$ ($\delta<1$, at most $2^k$ good cycles).

**Comparison with Theorems 3, 7 and 27.**

- *$k=1$ (Theorem 3).* Theorem 3 reduces to Theorem 1 (random frames have no kernel), whose first moment is the expected number of kernels, $\sum_s\binom nsq^{s^2}(1-q^s)^{n-s}$; this is exactly $\operatorname{tr}K$ here (the numerics agree to all digits for $n\le160$). The present proof bounds that sum with Bernstein and Robbins instead of the Poisson estimates of Lemma 2.
- *$k=2$ (Theorem 7, $K_9$).* Theorem 7 proves $E\le\frac{2e}{\pi L}(1+o(1))$ with Poisson approximations of the probabilities and a separate analysis of pairs of sizes. Here the same order $L^{-1}$ comes out of the two-step trace, with no Poisson approximation.
- *$k\ge3$ (Theorem 27, critical cycles).* Theorem 27 covers a large family of frames, in which the clusters satisfy only one-sided conditions ((T1): no arrows in the forbidden direction; (T2): arrows from the outside), not equations. To exclude small clusters it needs [Lemma 18](018-no-small-clusters.md) (the event $E_A$ about hosts, a union bound over all small sets) and then a separate first moment over tuples of large sets. For $Z_k$ the clusters satisfy exact equations $P_i=Z(P_{i+1})$, the events concern disjoint sets of arrows, and the per-tuple probability is an exact product of binomial factors; the sub-stochastic kernel $K$ handles every range of sizes at once. The direct proof uses neither hosts, nor Lemma 18, nor Theorem 99, nor Poisson approximations; it gives the same rate $O((\log n)^{-k/2})$ as Theorem 27.

With this theorem, Theorem 171 can cite Theorem 173 for "$Z_k$ is absent for every $p$", and its dependence on Theorems 99, 27, 7, 3 and Lemma 18 disappears (its other dependencies, in particular Theorem 85(a), are unchanged).

## Numerical checks

[scripts/thm173/zk_first_moment.py](../scripts/thm173/zk_first_moment.py) (standard library only) computes $\operatorname{tr}(K^k)$ from $\ln n$ in log-space (log-binomial coefficients summed term by term, $(n-s)\ln(1-q^t)$ via `log1p`, no overflow for $n$ up to $10^{1000}$), on the rows $t$ with $e^{-50}\le\mu(t)\le4T+400$ (the omitted rows and entries change the trace by less than $10^{-15}$; see the script header). These are checks of the reduction and of the claimed order, not part of the proof.

*The bound by the trace (Lemma 173b) against the exact first moment* (multinomial count of disjoint tuples), `scripts/thm173/zk_first_moment.py exact`. The column $E$ counts tuples with $A$ non-empty (sizes summing to at most $n-1$), which are the genuine $Z_k$-partitions; for $k=1$ it differs from $\operatorname{tr}K$ only by the term $s=n$, which is negligible. Selected values:

| $q$ | $n$ | $k=1$: $E=\operatorname{tr}K$ | $k=2$: $E$ | $\operatorname{tr}K^2$ | $k=3$: $E$ | $\operatorname{tr}K^3$ |
|---|---|---|---|---|---|---|
| 0.3 | 20 | 0.3028 | 0.1859 | 0.2323 | 0.0286 | 0.0573 |
| 0.3 | 80 | 0.2166 | 0.0797 | 0.0886 | 0.0146 | 0.0202 |
| 0.5 | 20 | 0.3236 | 0.2446 | 0.3956 | 0.0249 | 0.1101 |
| 0.5 | 80 | 0.2519 | 0.1014 | 0.1294 | 0.0172 | 0.0361 |
| 0.7 | 20 | 0.3858 | 0.3123 | 0.9679 | 0.0048 | 0.2059 |
| 0.7 | 80 | 0.2856 | 0.1037 | 0.1995 | 0.0082 | 0.0616 |

*The order $L^{-k/2}$.* $\operatorname{tr}(K^k)$ at a single $n$ depends strongly on the position of $t^*$ between integers (at $n=10^{400}$, $q=0.5$, where $t^*=1318.41$ is $0.41$ from the nearest integer, the computed value is $0$, i.e. below about $10^{-24}$ given the entries dropped, for every $k$; `table.txt`). `scripts/thm173/zk_first_moment.py sweep` takes, for each $n$, 24 values spread over one period ($n\cdot q^{-j/24}$, $j=0,\dots,23$) and reports the maximum of $L^{k/2}\operatorname{tr}(K^k)$:

| $q$ | $n$ | $L$ | $k=1$ | $k=2$ | $k=3$ | $k=4$ | $\max\operatorname{tr}K$ | $\max\operatorname{tr}K^4$ |
|---|---|---|---|---|---|---|---|---|
| 0.3 | $10^{3}$ | 5.7 | 0.453 | 0.230 | 0.109 | 0.052 | 1.8e-1 | 1.3e-3 |
| 0.3 | $10^{12}$ | 22.9 | 0.421 | 0.177 | 0.074 | 0.031 | 8.7e-2 | 5.6e-5 |
| 0.3 | $10^{100}$ | 191 | 0.395 | 0.156 | 0.062 | 0.024 | 2.9e-2 | 6.6e-7 |
| 0.3 | $10^{1000}$ | 1913 | 0.371 | 0.138 | 0.051 | 0.019 | 8.5e-3 | 5.2e-9 |
| 0.5 | $10^{3}$ | 10.0 | 0.547 | 0.425 | 0.261 | 0.168 | 1.7e-1 | 1.7e-3 |
| 0.5 | $10^{12}$ | 39.9 | 0.425 | 0.181 | 0.077 | 0.033 | 6.7e-2 | 2.0e-5 |
| 0.5 | $10^{100}$ | 332 | 0.392 | 0.154 | 0.060 | 0.024 | 2.2e-2 | 2.1e-7 |
| 0.5 | $10^{1000}$ | 3322 | 0.335 | 0.112 | 0.038 | 0.013 | 5.8e-3 | 1.1e-9 |
| 0.7 | $10^{3}$ | 19.4 | 0.810 | 1.050 | 0.978 | 0.989 | 1.8e-1 | 2.6e-3 |
| 0.7 | $10^{12}$ | 77.5 | 0.442 | 0.199 | 0.089 | 0.040 | 5.0e-2 | 6.6e-6 |
| 0.7 | $10^{100}$ | 646 | 0.404 | 0.163 | 0.066 | 0.027 | 1.6e-2 | 6.4e-8 |
| 0.7 | $10^{1000}$ | 6456 | 0.368 | 0.135 | 0.050 | 0.018 | 4.6e-3 | 4.4e-10 |

The maxima of $\operatorname{tr}(K^k)$ fall to $0$ for every $k$ and $q$, and $L^{k/2}\max\operatorname{tr}(K^k)$ settles near $(2\pi)^{-k/2}=0.399,\ 0.159,\ 0.063,\ 0.025$ (a little below it, since $t^*<L$ and the grid of 24 positions can miss the peak), well under the constant of (0). Full output: `table.txt`, `sweep.txt`, `exact.txt`, `n0.txt`.

## Check

- Checked by a second AI session, not reviewed by a person. Verdict: correct, with three wording points (incorporated: what the column $E$ counts, the remark that the conditions of Step 7 depend on $L$ alone so no monotonicity is needed, and $L_0$ described as a numerical value). The referee re-derived both directions of Lemma 173a and checked it by brute force (1,718,573 maps of random digraphs with $n\le6$ onto $Z_1,\dots,Z_4$, and 20,000 planted partitions, no mismatch); checked Lemma 173b against a complete enumeration of all digraphs with $n=2,3$ ($q=\frac12,\frac13,\frac34$) and $n=4$ ($q=\frac12$) in rational arithmetic (the size formula is exact, the trace an upper bound); re-derived the Bernstein constant and checked it numerically; built the graph of normal steps at several $L$ for $q=0.3,0.5,0.7$ (no strongly connected component with more than one vertex, a self-loop only at the integer within $\delta$ of $t^*$, or none); and reproduced the table of $L_0$ on its own grid. Its scripts were written before it read the ones here.
- [scripts/thm173/zk_equivalence_check.py](../scripts/thm173/zk_equivalence_check.py): the drafting session's brute-force check of Lemma 173a (827,340 maps onto $Z_1,Z_2,Z_3$, no mismatch); a check of the lemma only, not evidence of absence.
- *Lean: verified, limit only (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`: `Modal.S173` (`Maths/Statements/S171/Absent.lean`): Z_k is absent for every k ≥ 1 and 0 < p < 1, via the trace lemma `prob_zk_le` (Pr ≤ tr(Π^k), by independence over the arrows ending in different blocks) and `trace_tendsto_zero` (`Maths/Random/TraceSum.lean`). **Not verified:** the rates O((log n)^{-1/2}) and O(1/log n). Only the standard axioms; the Lean statement was read by the author. No error found.
