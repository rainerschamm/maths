# Theorem 159: The six frames of Corollary 94: the upper limit is at most 0.0899

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

[Corollary 94](094-no-limit-below-one.md) shows that for six six-point classes the probability of a partition has lower limit $0$ and upper limit at least a constant $c_*>0$. This theorem bounds the upper limit from above by an explicit constant. The point is that [Theorem 92](092-ties-almost-absent.md) bounds the one critical set of small clusters only up to a power of $\log n$; here that set is counted exactly. Its partitions with a single-point cluster for the hosted point are determined by two clusters, so the union bound over them counts each partition once, and its value can be computed to the constant. All other partitions contribute $o(1)$.

## Statement

Write $p_\mu(k)=e^{-\mu}\mu^{k}/k!$ for the Poisson probabilities, $\varphi$ and $\Phi$ for the standard normal density and distribution function, and

$$
\lambda(a)=\varphi(a)^{2}\,\Phi(a),\qquad \lambda^{*}=\max_{a\in\mathbb R}\lambda(a)=0.08989\ldots,
$$

attained at the root $a^{*}=0.3067\ldots$ of $\varphi(a)=2a\,\Phi(a)$.

**Theorem 159.** Let $p=\tfrac12$. Let the non-central points of $\mathcal F$ be $h,y,r,q',t$ such that (P1) to (P3) of [Theorem 93](093-mutual-pair-with-anchor.md) hold ($h$ is a host for $y$; among $h,r,q',t$ the only absent arrows are $r\to q'$, $q'\to r$, $t\to q'$; $y$ has arrows to $r,q',t$), and

- **(H1)** $t\not\to y$, and $r\not\to y$ or $q'\not\to y$;
- **(H2)** every $S\subsetneq V$ other than $S_0=\{y,r,q',t\}$ is excluded or crudely bounded in the sense of [Theorem 88](088-first-moment-criterion.md).

Then:

1. $P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le\dfrac1{2\pi}+o(1)=0.1592+o(1)$;
2. $\limsup_{n\to\infty}P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le\lambda^{*}=0.0899$;
3. more precisely, let $d(n)=\min_{k\ge1}|n2^{-k-1}-k|/\sqrt k$. Along every sequence of sizes with $d(n)\to\infty$ the probability tends to $0$; along every sequence with $(n2^{-k_n-1}-k_n)/\sqrt{k_n}\to a$ for integers $k_n$, its upper limit is at most $\lambda(a)$.

The hypotheses hold for exactly the six classes of Corollary 94: 16096495, 16103279, 16113007, 20315515, 20446587, 20446843 (`CentralFrames.limsupBelowOne`; at four and five points for none). Together with Corollary 94:

$$
0\;<\;\limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})\;\le\;0.0899 .
$$

[Corollary 160](160-upper-limit-lower-bound.md) improves the lower end to $\lambda^{*}/(1+\lambda^{*})=0.08247\ldots$.

**The six classes.** In the notation $(h,y,r,q',t)$, with the arrows from $r,q',t$ to $y$ and the loop at $y$ (the only arrows left free by (P1) to (P3)):

| Class | $h,y,r,q',t$ | arrows into $y$ from $r,q',t$ | loop at $y$ | $e_y$, $i_y$ (below) |
|---|---|---|---|---|
| 16096495 | $y_1,y_5,y_3,y_4,y_2$ | none | no | 3, 0 |
| 16103279 | $y_1,y_5,y_2,y_3,y_4$ | from $r$ | no | 2, 1 |
| 16113007 | $y_1,y_5,y_4,y_3,y_2$ | from $q'$ | no | 2, 1 |
| 20315515 | $y_1,y_3,y_4,y_5,y_2$ | none | yes | 3, 0 |
| 20446587 | $y_1,y_3,y_4,y_5,y_2$ | from $r$ | yes | 2, 1 |
| 20446843 | $y_1,y_3,y_5,y_4,y_2$ | from $q'$ | yes | 2, 1 |

## Proof

Notation of Theorems 88 and 90 ($p=q=\tfrac12$ there, so $q^{k}=2^{-k}$; $L=\log_2n$, $M=6$, the thresholds $B_j$, $\tau$, $K_1$, good and bad configurations). From section 2 on, $r,q,t$ denote the sizes of the clusters of the points $r,q',t$, as in Theorem 93, and $u_k=n2^{-k}$.

### 1. Which partitions matter

**The set $S_0$.** Let $S=S_0$, so the large points are the central point and $h$. (E1) fails: $h$ has a loop and arrows to and from the central point. The patterns of the large points are $S_0$ (central point) and $\{r,q',t\}$ ($h\not\to y$, and $h$ has arrows to $r,q',t$ by (P2)); both are reached from all small points ($r,q',t\to h$ by (P2), $y\to h$ as $h$ is a host). So $\Pi^{*}_{S_0}=\{S_0,\{r,q',t\}\}$, (E2) fails, and the forced points are $r,q',t$; $y$ is not forced. (E3) fails because $h$ has arrows to and from $r,q',t$. In the sense of [Theorem 90](090-criterion-with-leaves.md) $S_0$ has these roles: the core is the cycle $\{r,q'\}$; $t$ is a leaf of $q'$ with own pair $(t,q')$; $y$ is paid, and the pairs $(x,y)$, $x\in\{r,q',t\}$, $x\not\to y$, are given to $y$. There are no other absent pairs among $r,q',t$, and $y$ has arrows to all three, so $d_t=0$, $m_t=1$ (the pair $(t,y)$, by (H1)), and $t$ is a tied leaf: $\delta_{q'}=\log_24-0=2$, $\delta_r=0$. The paid point has $e_y=|\{x:x\not\to y\}|\ge2$ by (H1) and the $i_y=3-e_y$ pins $x\to y$. Its gain at size $k$ is $k(e_y-1)+i_y\log_2\frac1{1-2^{-k}}$, which at $k=1$ is $e_y-1+i_y=2$. So costs and gains are equal, (S) fails with equality, and $S_0$ is the set of Theorem 92 (the classifier agrees: `criterionRule` returns $0$ for $S_0$ alone, and with ties allowed it returns 5). For $k\ge2$ the gain is at least

$$
\gamma'=\min_{k\ge2}\Big(k(e_y-1)+i_y\log_2\frac1{1-2^{-k}}\Big)=\begin{cases}2+\log_2\frac43=2.415&(e_y,i_y)=(2,1),\\ 4&(e_y,i_y)=(3,0).\end{cases}
$$

**The decomposition.** By section 1 of the proof of Theorem 88, every $\mathcal F$-partition has a $j\in\{0,\dots,M\}$ such that no cluster has its size in $(B_j,B_{j+1}]$; take the least, and let $S$ be the set of points whose clusters have at most $b=B_j$ points. So every partition falls in one of these cases:

- **(A)** $S\ne S_0$. By (H2) and sections 3 and 5 of the proof of Theorem 88, the sum over the configurations of each such pair $(j,S)$ is at most $n^{-Mb}+\max\big(e^{Mb\omega L-p^{2M}n/2},\,n^{-Mb},\,2b^{M}2^{-L^{2}/2}\big)$, and the sets excluded by (E1) contribute $2\cdot2^{-3L^{2}}$ in all. Together $o(1)$.
- **(B)** $S=S_0$ and the configuration is bad: at most $n^{-Mb}$ for each $j$ (section 3 of Theorem 88).
- **(C)** $S=S_0$, the configuration is good, and $|P_y|\ge2$. The computation of section 6 of the proof of Theorem 90, with the roles above, applies word for word except that the sum over the sizes of the paid point $y$ runs over $k_y\ge2$ only (as in part 1 of the proof of [Theorem 91](091-chain-with-hosted-point.md)). In the paragraph on the paid points every exponent $k(e_y-1)+i_y\lambda_k$ with $k\ge2$ is at least $\gamma'$ and at least $k$, so that sum is at most $L^{C}n^{-\gamma'}$; the tied leaf has $\theta=2^{-k_y}\le\frac12$; the cycle contributes $L^{C}n^{\delta_{q'}}=L^{C}n^{2}$. Together at most $L^{C}n^{2-\gamma'}\le L^{C}n^{-0.41}$ for each $j$.
- **(D)** $S=S_0$, the configuration is good, and $|P_y|=1$.

Let $K_*=K_1$ and $B=B_M$ for the largest threshold $j=M$. As $\tau$ increases with $j$, $K_1$ decreases with $j$, so in case (D) the three clusters $P_r,P_{q'},P_t$ have between $K_*$ and $B$ points. Note $n2^{-K_*}\le\tau_M$, and $\tau_M$ and $B$ are at most a fixed power of $L$. Let $\mathcal D$ be the event that there is an $\mathcal F$-partition with $|P_y|=1$ and $K_*\le|P_r|,|P_{q'}|,|P_t|\le B$. Then

$$
P(\text{an }\mathcal F\text{-partition exists})\le P(\mathcal D)+o(1). \tag{1}
$$

### 2. The first moment of $\mathcal D$

A *configuration* is $\omega=(v,R,Q,T)$ as in Theorem 93, now with any sizes $r=|R|$, $q=|Q|$, $t=|T|$ in $[K_*,B]$; $s=r+q+t$; $H_\omega$ is the event (f), (a), (d1) to (d3) of Theorem 93. If a partition with $P_y=\{v\}$, $P_r=R$, $P_{q'}=Q$, $P_t=T$ exists, then $H_\omega$ holds: by [Lemma 38](038-set-equations.md) $Z(R)=Q$, $Z(Q)=R\cup T$, $Z(T)=\emptyset$ (as $N_r=\{q'\}$, $N_{q'}=\{r,t\}$, $N_t=\emptyset$), which gives (f) and (d1) to (d3); and $Z(\{v\})=\bigcup_{c\in N_y}P_c$ gives (a). So $\mathcal D\subseteq\bigcup_\omega H_\omega$, and by the formula for $P(H_\omega)$ in Theorem 93 (its derivation does not use the sizes)

$$
P(\mathcal D)\le\sum_{r,q,t\in[K_*,B]}\frac{n\,(n-1)!}{r!\,q!\,t!\,(n-1-s)!}\,2^{-2rq-tq-s-1}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}(1-2^{-t})^{n}.
$$

(This union bound counts each partition once: the partition determines $\omega$. It is the exact first moment of the configurations, not a bound up to constants.) Now $\frac{n(n-1)!}{(n-1-s)!}\le n^{s+1}$ and $(1-x)^{m}\le e^{-mx}$; and $q2^{-r}$, $(r+t)2^{-q}$ are at most $2B\tau_M/n\to0$. So, with $u_k=n2^{-k}$,

$$
P(\mathcal D)\le(1+o(1))\sum_{r,q,t\in[K_*,B]}\frac{n^{s+1}2^{-2rq-tq-s-1}}{r!\,q!\,t!}\,e^{-u_r-u_q-u_t}.
$$

Exactly as in step 1 of Theorem 93 ($n^{q}2^{-rq}=u_r^{q}$, $n^{r+t}2^{-q(r+t)}=u_q^{r+t}$, $n2^{-s}=u_q2^{-(r+t)}$) the summand is

$$
\frac{u_q}2\;p_{u_r}(q)\;p_{u_q}(r+t)\binom{r+t}r2^{-(r+t)}\;e^{-u_t}.
$$

**Thinning.** For $\mu>0$, $p_{2\mu}(r+t)\binom{r+t}r2^{-(r+t)}=e^{-2\mu}\frac{(2\mu)^{r+t}}{(r+t)!}\cdot\frac{(r+t)!}{r!\,t!}2^{-(r+t)}=p_\mu(r)\,p_\mu(t)$. With $\mu_q=u_q/2=n2^{-q-1}$ the summand is $\mu_q\,p_{u_r}(q)\,p_{\mu_q}(r)\,p_{\mu_q}(t)\,e^{-u_t}$. Summing over all $t\ge1$ (the terms are non-negative):

$$
P(\mathcal D)\le(1+o(1))\sum_{q,r\in[K_*,B]}T(q,r),\qquad T(q,r)=\mu_q\,p_{u_r}(q)\,p_{\mu_q}(r)\,\Psi_q,\qquad\Psi_q=\sum_{t\ge1}p_{\mu_q}(t)\,e^{-u_t}\le1. \tag{2}
$$

(In words: $t$ is the second half of a Poisson number of points of which $r$ fall into $R$; $\Psi_q$ is the probability that $T$ is large enough to be hit by every point.)

### 3. Only one term counts

We use $k!\ge(k/e)^{k}$, which gives the Chernoff bound

$$
p_\mu(k)\le e^{-\mu\,h(k/\mu)},\qquad h(x)=x\ln x-x+1 . \tag{3}
$$

$h(x)/x=\ln x-1+1/x$ increases for $x\ge1$ and decreases on $(0,1]$, so $|k/\mu-1|\ge\frac1{10}$ implies $\mu h(k/\mu)=k\,h(x)/x\ge c_0k$ with $c_0=\min\big(h(1.1)/1.1,\,h(0.9)/0.9\big)>0.0044$.

Note $\mu_q\le n2^{-K_*}\le\tau_M$ for $q\ge K_*$, and there are at most $B^{2}$ pairs $(q,r)$.

**Terms far from the mean.** If $|q/u_r-1|\ge\frac1{10}$ or $|r/\mu_q-1|\ge\frac1{10}$, then by (3) $T(q,r)\le\tau_Me^{-c_0K_*}$, and as $K_*\ge L/2$ these pairs contribute at most $B^{2}\tau_Mn^{-0.003}=o(1)$.

**The others have $r=q+1$.** Let $|q/u_r-1|<\frac1{10}$ and $|r/\mu_q-1|<\frac1{10}$. Since $u_r/\mu_q=2^{q+1-r}$,

$$
\tfrac9{11}\,2^{q+1-r}<\frac qr<\tfrac{11}9\,2^{q+1-r}.
$$

If $r\le q$, with $d=q-r\ge0$: $q/r=1+d/r\le1+d<\frac{18}{11}2^{d}$, a contradiction. If $r\ge q+2$: $q/r<\frac{11}{18}$, so $r-q-1>0.6q-1\ge L/4$ and $q/r<2^{-L/4+1}$; but $q/r\ge K_*/B$, which is at least a negative power of $L$, a contradiction for large $n$. So $r=q+1$, and $u_r=\mu_q$.

**At most one $q$.** Such a $q$ has $|q/\mu_q-1|<\frac1{10}$. If $q<q'$ both had it, then $\mu_{q'}\le\mu_q/2$ and $q'/\mu_{q'}>2q/\mu_q>1.8$, a contradiction. Call this $q$ (if it exists) $q^{*}$. By (2),

$$
P(\mathcal D)\le(1+o(1))\,T(q^{*},q^{*}+1)+o(1),\qquad T(q,q+1)=\mu\,p_\mu(q)\,p_\mu(q+1)\,\Psi_q\quad(\mu=\mu_q), \tag{4}
$$

and $P(\mathcal D)=o(1)$ if there is no $q^{*}$.

### 4. The elementary bound: part 1

$\mu\,p_\mu(q)\,p_\mu(q+1)=\mu^{2q+2}e^{-2\mu}/(q!\,(q+1)!)$ is largest at $\mu=q+1$, where $p_{q+1}(q)=p_{q+1}(q+1)$. By Stirling's lower bound $m!\ge\sqrt{2\pi m}\,(m/e)^{m}$, $p_m(m)\le1/\sqrt{2\pi m}$. So for all $q\ge1$ and $\mu>0$

$$
\mu\,p_\mu(q)\,p_\mu(q+1)\le(q+1)\,p_{q+1}(q+1)^{2}\le\frac1{2\pi}. \tag{5}
$$

With $\Psi_q\le1$, (1) and (4) give part 1.

### 5. The sharp bound: parts 2 and 3

Let $q=q^{*}$ and $\mu=\mu_q$, so $\mu>q/1.1$. For $t\le q$, $u_t=\mu2^{q+1-t}\ge2\mu$ and $e^{-u_t}\le e^{-1.6q}$. So, with $Y$ a Poisson variable with mean $\mu$,

$$
\Psi_q\le P(Y\ge q+1)+e^{-1.6q},\qquad T(q,q+1)\le\mu\,p_\mu(q)\,p_\mu(q+1)\,P(Y\ge q)+o(1)
$$

by (5). Put $a=(\mu-q)/\sqrt\mu$.

*If $|\mu-q|>q^{0.6}$:* $h''=1/x$ gives $h(x)\ge(x-1)^{2}/(2\max(1,x))$, so by (3) $\mu h(q/\mu)\ge(q-\mu)^{2}/(2.2\mu)\ge q^{0.2}/2.5$, and, as $\mu<1.12q$, $T(q,q+1)\le1.12q\,e^{-q^{0.2}/2.5}+o(1)=o(1)$.

*If $|\mu-q|\le q^{0.6}$:* then $|a|\le1.1q^{0.1}$. By $k!\ge\sqrt{2\pi k}(k/e)^{k}$, $p_\mu(k)\le(2\pi k)^{-1/2}e^{-\mu h(k/\mu)}$. Taylor's formula with $h'''(x)=-1/x^{2}$ gives $h(1+y)\ge\frac{y^{2}}2-\frac{|y|^{3}}6$ for $y>-1$; with $y=(k-\mu)/\mu$ and $x_k=(k-\mu)/\sqrt\mu$ this is $\mu h(k/\mu)\ge\frac{x_k^{2}}2-\frac{|x_k|^{3}}{6\sqrt\mu}$. For $k=q$ and $k=q+1$, $x_k=-a$ and $-a+\mu^{-1/2}$, and $|x_k|^{3}/\sqrt\mu\le2q^{-0.2}$, $|a|/\sqrt\mu\le2q^{-0.4}$, $\mu/q\le1+2q^{-0.4}$. Hence

$$
\mu\,p_\mu(q)\,p_\mu(q+1)\le\frac{\mu}{2\pi\sqrt{q(q+1)}}\,e^{-a^{2}+|a|/\sqrt\mu+O(q^{-0.2})}=(1+o(1))\,\varphi(a)^{2},
$$

uniformly. And $P(Y\ge q)=P\big((Y-\mu)/\sqrt\mu\ge-a\big)\le1-\Phi(-a)+\varepsilon(\mu)=\Phi(a)+\varepsilon(\mu)$, where $\varepsilon(\mu)=\sup_x|P((Y-\mu)/\sqrt\mu\le x)-\Phi(x)|\le C_{\rm BE}/\sqrt\mu$ by the Berry–Esseen theorem (a Poisson variable with mean $\mu$ is a sum of $m$ independent Poisson variables with mean $\mu/m$, for every $m$; or simply the central limit theorem with Pólya's theorem, which gives $\varepsilon(\mu)\to0$). So

$$
T(q,q+1)\le(1+o(1))\,\varphi(a)^{2}\big(\Phi(a)+\varepsilon(\mu)\big)+o(1)\le\lambda(a)+o(1)\le\lambda^{*}+o(1).
$$

With (1) and (4) this proves part 2. For part 3: if $d(n)\to\infty$, then either $q^{*}$ does not exist, or $|a|\ge|\mu-q^{*}|/\sqrt{1.12q^{*}}\ge0.9\,d(n)\to\infty$ and $T\le(1+o(1))\varphi(a)^{2}+o(1)\to0$ (in the first case of this section $T=o(1)$ anyway). If $(n2^{-k_n-1}-k_n)/\sqrt{k_n}\to a$, then for large $n$ the integer $q^{*}$ exists and equals $k_n$ (note $k_n\approx L-\log_2L$ lies in $[K_*,B]$: $n2^{-k_n}\approx2k_n<\tau_M$, and $K_*$ is the least $k$ with $n2^{-k}\le\tau_M$; and $B\ge3L$), and $(\mu-q^{*})/\sqrt\mu\to a$; $\lambda$ is continuous, so the upper limit is at most $\lambda(a)$. **Q.E.D.**

## Remarks

- **Why the union bound has the right constant here.** In Theorems 88 to 92 the union bound runs over the small clusters of a set $S$ and over the thresholds $j$, and is used only up to powers of $\log n$. For $S_0$ and $|P_y|=1$ a partition is determined by its clusters $P_r$ and $P_y$ (Theorem 93: $Q=Z(R)$, $T=Z(Q)\setminus R$; and $P_h=Z(v)$ minus the other clusters in $N_y$), and the event $H_\omega$ is the exact condition on the small clusters. So the sum (2) is the expected number of configurations, and each partition is counted once. The union over the thresholds $j$ is avoided by the box $[K_*,B]$, which contains the small clusters of all $j$ at once.
- **What the number is.** $T(q,q+1)$ is the expected number of configurations at the one relevant $q$: $\mu p_\mu(q)$ is the choice of $v$ (a factor $n$) against the ties of $v$ and the chance that the about $q$ points of $Q$ fit; $p_\mu(q+1)$ is the size of $R$; $\Psi_q$ the chance that $T$ is large enough. The sizes of $Q$ and $R$ are pinned to $q$ and $q+1$, each costs a factor $1/\sqrt q$ (local limit theorem), and $\mu\approx q$ is the gain; the size of $T$ is free above $q+\log_2q$, which gives $\Phi(a)$ and not a third factor $1/\sqrt q$. In Theorem 91 the third cluster is pinned too, hence the extra $L^{-1/2}$ and absence.
- **Numbers** (`scripts/thm159_limsup_bound.py`). The right side of (2), summed over all $q,r,t$ (it agrees with the triple sum of `scripts/tie_pair_leaf_expected.py` to six digits, and with the exact first moment, falling factorials and $(1-x)^{m}$ kept, to $0.6\%$ at $L=16$ and $0.1\%$ at $L=20$), at $n=2^{q+1}(q+a\sqrt q)$, maximised over $a$:

  | $q$ | 20 | 80 | 320 | 1280 | 5120 | 40960 | $2^{20}$ | $2^{24}$ | limit |
  |---|---|---|---|---|---|---|---|---|---|
  | $\max_a$ | 0.0398 | 0.0474 | 0.0615 | 0.0724 | 0.0796 | 0.0854 | 0.0888 | 0.0896 | $\lambda^{*}=0.0899$ |
  | best $a$ | 1.03 | 0.61 | 0.49 | 0.41 | 0.36 | 0.33 | 0.31 | 0.31 | $a^{*}=0.307$ |

  The approach is slow, like $\log_2q/\sqrt q$ (the threshold for $T$ is $q+\log_2q$, not $q$). At small sizes the terms $r\ne q+1$ and a second $q$ still matter (at $L\approx20$ the largest value over a period is $0.0485$, of which the term $T(q^{*},q^{*}+1)$ is $0.020$); from $L\approx80$ on the one term is everything. The bound (5) is $(q+1)p_{q+1}(q+1)^{2}$, which is $0.1465$ at $q=1$ and increases to $1/(2\pi)$.
- **The sizes where the probability is not small.** By part 3 the probability tends to $0$ outside the windows $|n2^{-k-1}-k|\le A\sqrt k$, $A$ large; these windows have relative width of order $1/\sqrt L$, narrower than the exceptional sets of Theorem 92 (relative width $\sqrt{\ln L/L}$). Corollary 94's sizes $\mathcal N_q$ of Theorem 93 are inside them (there $a\in[0,\frac12]$ up to $O(\log q/\sqrt q)$).
- **The Poisson limit** (a conjecture when this was written; proved since as [Theorem 161](161-poisson-limit.md), by Chen–Stein: the upper limit is $1-e^{-\lambda^*}=0.0860$). If the number $W$ of configurations at the sizes with parameter $a$ is asymptotically Poisson with mean $\lambda(a)$, the probability tends to $1-e^{-\lambda(a)}$ there, and the upper limit is $1-e^{-\lambda^{*}}=0.0860$. The structure of the second moment in Theorem 93 points that way: the far pairs factorise and the near and swapped pairs contribute $O(L^{4}/n)E[W]$, so configurations do not cluster. A proof would need the analogue of (1) of Theorem 93 for $k$-tuples of configurations (factorial moments), or a Chen–Stein argument; neither is attempted. Proved: the upper limit lies in $[0.0824,\,0.0899]$ (with Corollary 160), and the conjectured value $0.0860$ lies in between.
- **The loop at $y$** enters only as one arrow at $v$ (the factor $2^{-1}$ in $P(H_\omega)$, which is the $\frac12$ in $\frac{u_q}2$); the absent pair $(y,y)$ of the first three classes is not used in case (C). So the six classes have the same constant, as the numbers of Theorem 92 suggested.
- **Rests on** Theorems 88, 90 (section 6, used for case (C)), 93 (the configurations and the formula for $P(H_\omega)$) and Lemma 38. The predicate `CentralFrames.limsupBelowOne` checks (P1) to (P3), (H1), and (H2) via `criterionRule` (values 1 to 4 for every set other than $S_0$); for the six classes every other set is excluded (40 to 44 sets by (E1), 9 to 11 by (E2), 8 to 10 by (E3)) or crudely bounded (one set), with or without the refinements of Theorems 108 to 110.
- **Precisions from the check.** At four and five points the hypotheses cannot hold (they need five non-central points), so "none at four and five points" is vacuous. In part 3, "$q^*$ exists and equals $k_n$" means: if $q^*$ exists, it equals $k_n$ (by uniqueness). The letter $q$ denotes both $1-p$ (in $q^k$) and the size of $Q$; $q'$ is the point. In the determination remark, $P_h$ is $Z(\{v\})$ minus $\mathcal U\cup\{v\}$ ($v$ lies in $Z(v)$ when $y$ has no loop). The six-digit agreement in the remark on numbers is with the script's own copy of the triple sum of `scripts/tie_pair_leaf_expected.py` (the same formula). The count "each partition once" in case (D) is true but not needed, since $P(\mathcal D)\le E[W_{\text{box}}]$.
- Checked by a second AI session, not reviewed by a person. It found no error: it checked that the cases (A) to (D) cover every partition (the bounds of Theorem 88 in case (A) do not depend on the position of $n$; in case (C) the roles of Theorem 90, the tied leaf $t$ and the gains $2.415$ and $4$; in case (D) that the box contains the small clusters of every threshold), the thinning identity, the reduction to one term, the elementary and the sharp bound (Taylor, local limit, Berry–Esseen for the Poisson law), and recomputed $a^*=0.30671$, $\lambda^*=0.0898845$. With its own implementation of (E1) to (E3) it confirmed (H2) for the six classes.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct. The roles of $S_0$ were derived again (core $\{r,q'\}$, $t$ a tied leaf of $q'$, cost $2$; gain $2$ at $k=1$ and $2+\log_2\frac43=2.415$ or $4$ for $k\ge2$; as a sanity check, the expected count with $|P_y|=2$ is about $n^{-0.415}$ times that with $|P_y|=1$). Case (A) is uniform in the position of $n$. **A sentence to add in case (C):** Lemma 89 is applied for each fixed $k_y\ge2$, with $\theta=2^{-k_y}$ constant in the summed sizes, and the sum over $k_y$ is taken outside it (this is the order of Theorem 90's paragraph on tied leaves; the variant with the fixed $\theta=\frac12$ gives the same). Sections 2 to 5 check, and the constants were recomputed: $a^*=0.306713$, $\lambda^*=0.0898845$. The expected number of configurations of kind (D), evaluated at $n=2^{q+1}(q+a\sqrt q)$, approaches $\lambda(a)$ for $a=-1,0,a^*,1,2$ (at $a^*$: $0.0590$, $0.0792$, $0.0887$, $0.0897$ at $q=320,5120,2^{20},2^{26}$).
- *Lean: verified (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S159_part1`, `S159_part2_num`, `S159_part3_window`, `S159_six` (`Maths/Statements/S159.lean`, `Maths/Random/S159*.lean`), at p = 1/2, all three parts, with λ* ≤ 0.0908 (0.0899 not reached numerically) and the forced points as a hypothesis (checked for the six classes); case (C) by a direct first moment, Berry–Esseen replaced by an integral identity for the Poisson tail. No error found. Only the standard axioms; the Lean statement was read by the author.
