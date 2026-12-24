# Theorem 150: An anchor of three points inside the class of a seed

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

In [Theorem 64](064-anchor-with-seed.md) and its extensions ([107](107-anchor-seed-source.md), [139](139-anchor-seed-source-without-arrow-to-anchor.md), [140](140-anchor-seed-split-class.md)) the cluster of the hosted point $y$ is a single point $v$, and every point of the seed $S$ and of its class must be on a prescribed side of $v$. If $y$ has no arrow to the seed point $s$, the anchor lies in $Z(S)$, which costs a further factor $2^{-k}\approx U/n$; with a single point the exponent is then at best $0$ (frame 3665403) or negative (frames 3657211, 8232443; see the remark on $y\not\to s$ in Theorem 139). Here the anchor is a set $V$ of **three** points inside the class $Z(S)\setminus S$. The requirement "no arrow from $V$ into $S$" costs $2^{-3k}$, which the $n^{3}$ choices of $V$ pay for, up to a power of $L$; the requirements "every point of $S$ and of the class sends an arrow into $V$" now have probability $\frac78$ each instead of $\frac12$; and the class is taken with about $\frac78U$ points, $U\approx15L$, so that the seed is cheap. The cluster of the fifth point $z$ has no arrows to or from $V$; if moreover $s\not\to z$, it is taken to be *all* candidates (as in Theorem 107), at a Poisson-tail size.

## Statement

**Theorem 150.** Let $p=\tfrac12$. Let $\mathcal F$ have the non-central points $y,h,s,c,z$ such that

- (K1) $h$ is a host for $y$, and $c$ is a host for $s$;
- (K2) $s$ has no loop; $y\not\to s$ and $z\to s$;
- (K3) $s\to y$ and $z\not\to y$;
- (K4) $y\not\to z$, and $z$ has a loop.

The loop at $y$ and the arrow $s\to z$ are arbitrary. Write $\sigma=1$ if $s\not\to z$ and $\sigma=0$ otherwise. By [Lemma 38](038-set-equations.md):

$$
N_s=\{s,c,y\},\qquad N_c=N_h=N_x=\emptyset,\qquad N_y=\{h,z\}\cup\{y:\ y\text{ has no loop}\},\qquad N_z=\{y\}\cup\{s:\ \sigma=1\}.
$$

(The hosts give $N_c=N_h=\emptyset$ and $h\to s$, $c\to y$, $c\to z$, $h\to z$; (K2)-(K4) give the rest.) Then $\mathcal F$ is present.

**Corollary 150.** The four six-point classes with these properties are, with the labelling found by the classifier rule `CentralFrames.anchorSetInSeedClass`:

| Class | absent arrows | $y$ | $h$ | $s$ | $c$ | $z$ | loop at $y$ | $\sigma$ | status before |
|---|---|---|---|---|---|---|---|---|---|
| **3657211** | 13 25 33 34 45 53 54 55 | $y_5$ | $y_2$ | $y_3$ | $y_1$ | $y_4$ | no | 1 | OPEN |
| **8232443** | 13 25 34 35 43 54 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | yes | 1 | OPEN |
| **3665403** | 13 25 33 45 53 54 55 | $y_5$ | $y_2$ | $y_3$ | $y_1$ | $y_4$ | no | 0 | OPEN |
| 16113143 | 14 25 34 43 45 55 | | | | | | yes | 0 | CHAIN ([Theorem 130](130-seed-with-a-split-class.md)) |

So 3657211, 8232443 and 3665403 are present at $p=\frac12$. No frame with four or five points satisfies (K1)-(K4). *Check of the labelling for 3657211:* $y_2$ misses only $y_5$ and $y_1$ only $y_3$, and both receive all arrows (hosts); $y_3$ has no loop, $y_5\not\to y_3$, $y_4\to y_3$; $y_3\to y_5$, $y_4\not\to y_5$; $y_5\not\to y_4$, $y_4$ has a loop; $y_5$ has no loop and $y_3\not\to y_4$ ($\sigma=1$). The other two are checked the same way.

## Proof

Throughout $L=\log_2n$, and $q=3$ is the size of the anchor. For a set $V$ let $\mathrm{Pre}(V)$ be the set of points outside $V$ with an arrow into $V$, and $\mathrm{Zv}(V)$ the set of points outside $V$ with none.

### Sizes and configurations

Let $k$ be the smallest integer with $U:=n2^{-k}\le20L$, let $x=\lfloor\frac78U\rfloor$ and $\ell=\lceil L\rceil+1$. So

$$
10L<U\le20L,\qquad L-\log_2L-5<k<L-\log_2L-3,\qquad 8.7L<x\le17.5L,\qquad \mu:=n2^{-\ell}\in(\tfrac14,\tfrac12].
$$

A **configuration** is a tuple $\omega=(S,V,C,Q)$ of disjoint sets of $k$, $q$, $x$ and $\ell$ points; if $\sigma=0$ there is no $Q$ (put $Q=\emptyset$, $\ell=0$ in the formulas). Write $T=S\cup V\cup C$ and $D_\omega=T\cup Q$. Let $H_\omega$ be the event that

- (h1) $S$ is independent;
- (h2) no point of $V\cup C$ sends an arrow into $S$;
- (h3) every point outside $T$ sends an arrow into $S$;
- (h4) every point of $S\cup C$ sends an arrow into $V$;
- (h5) if $y$ has no loop: $V$ is independent; if $y$ has a loop: every point of $V$ sends an arrow into $V$;
- (h6) every point sends an arrow into $C$;

and, if $\sigma=1$,

- (h7) there is no arrow between $Q$ and $V$ (in either direction), and no point of $S$ sends an arrow into $Q$;
- (h8) every point $u\notin D_\omega$ has an arrow to $V$, or receives one from $V$, or receives one from $S$;
- (h9) every point outside $S\cup V$ sends an arrow into $Q$.

**Disjointness.** (h1)-(h3) concern arrows that end in $S$; (h4) arrows from $S\cup C$ into $V$; (h5) arrows inside $V$; (h6) arrows into $C$; (h7) the arrows of $Q\times V$, $V\times Q$, $S\times Q$; (h8) for $u\notin D_\omega$ the arrows from $u$ into $V$ and from $V\cup S$ to $u$; (h9) arrows into $Q$ from outside $S\cup V$. These are disjoint sets of arrows. The prescribed arrows are

$$
F_\omega=(T\times S)\ \cup\ (V\times V\ \text{if $y$ has no loop})\ \cup\ \big((Q\times V)\cup(V\times Q)\cup(S\times Q)\big),\qquad f:=|F_\omega|=k^{2}+(q+x)k+\lambda q^{2}+(2q+k)\ell,
$$

with $\lambda=1$ if $y$ has no loop and $0$ otherwise, **all prescribed absent**. So

$$
\pi:=P(H_\omega)=2^{-f}(1-2^{-k})^{n-k-q-x}\Big(\tfrac78\Big)^{k+x}\rho_5\,(1-2^{-x})^{n}\,\big[(1-2^{-2q-k})^{n-k-q-x-\ell}(1-2^{-\ell})^{n-k-q}\big]^{\sigma},
$$

where $\rho_5=(\frac78)^{q}$ if $y$ has a loop and $\rho_5=1$ otherwise. Let $W$ be the number of configurations with $H_\omega$ and $N=\binom nk\binom{n-k}q\binom{n-k-q}x\binom{n-k-q-x}\ell$ their number; $E[W]=N\pi$.

**What $S$ determines.** If $H_\omega$ holds, then $Z(S)\setminus S=V\cup C$ by (h1)-(h3); $V$ is one of the $\binom{x+q}q$ subsets of size $q$ of this set, and $C$ is the rest; if $\sigma=1$, $Q$ is the set of points outside $T$ with no arrow to or from $V$ and none from $S$, by (h7) and (h8). So for a given $S$ at most

$$
b:=\binom{x+q}{q}\le(20L)^{3}
$$

configurations have $H_\omega$.

### A configuration gives a partition

Let $E_*$ be the event that for every set $V$ of $q$ points and every point $w$, $w$ has at least $n2^{-2q-3}$ successors in each of the sets $\{u\in\mathrm{Zv}(V):V\to u\}$ and $\mathrm{Pre}(V)$, and, if $w\notin V$, also in $\{u\in\mathrm{Zv}(V):V\not\to u\}$ (a point of $V$ has no successor there; for $w\in V$ the probabilities per $u$ of the other two events are $2^{-4}$ and $7/16$, both at least $2^{-7}$) (here "$V\to u$" means that some point of $V$ sends an arrow to $u$). For fixed $V,w$ and each $u\notin V\cup\{w\}$, the event "$w\to u$ and $u$ lies in the set" depends only on arrows between $u$ and $V\cup\{w\}$, has probability at least $2^{-2q-1}$, and these events are independent for different $u$. By Chernoff's bound and a union bound over the $n^{q+1}$ choices, $P(\neg E_*)\le n^{q+1}e^{-cn}\to0$ for a constant $c>0$.

Suppose $E_*$ and $H_\omega$ hold. Put $P_s=S$, $P_c=C$, $P_y=V$,

$$
P_z=\begin{cases}Q&\sigma=1\\ Q^{*}:=\{u\notin T:\ u\not\to V,\ V\not\to u\}&\sigma=0\end{cases},\qquad P_h=\mathrm{Zv}(V)\setminus(T\cup P_z),\qquad A=\mathrm{Pre}(V)\setminus T .
$$

These sets are disjoint and cover all points: every point outside $V$ is in $\mathrm{Zv}(V)$ or in $\mathrm{Pre}(V)$, and $P_z\subseteq\mathrm{Zv}(V)$ ((h7) if $\sigma=1$). Since $P_z$ receives no arrow from $V$ (in both cases), $P_h\supseteq\{u\in\mathrm{Zv}(V):V\to u\}\setminus T$; if $\sigma=0$, $Q^{*}=\{u\in\mathrm{Zv}(V):V\not\to u\}\setminus T$. As $|D_\omega|<40L<n2^{-2q-3}$, $E_*$ gives: every point sends an arrow into $A$, into $P_h$ and, if $\sigma=0$, into $Q^{*}$. Lemma 38:

- $Z(S)=S\cup C\cup V$ by (h1)-(h3); this is $\bigcup_{t\in N_s}P_t$.
- $Z(C)=\emptyset$ by (h6).
- $Z(V)$: the points of $V$ iff $y$ has no loop (h5); no point of $S\cup C$ (h4) or of $A$; all points of $P_z$ and $P_h$ (they lie in $\mathrm{Zv}(V)$). This is $\bigcup_{t\in N_y}P_t$.
- $Z(P_z)$: if $\sigma=1$, $V$ and $S$ send no arrow into $Q$ (h7) and every other point sends one (h9), so $Z(Q)=V\cup S$; if $\sigma=0$, $V$ sends no arrow into $Q^{*}$ by definition and every point outside $V$ sends one by $E_*$, so $Z(Q^{*})=V$. This is $\bigcup_{t\in N_z}P_t$.
- $Z(P_h)=Z(A)=\emptyset$, as said; $N_h=N_x=\emptyset$.

So it is an $\mathcal F$-partition, and it suffices to show $P(W=0)\to0$.

### The expected number

As in Theorem 64: $n^{k}2^{-k^{2}}=U^{k}$, $n^{q}2^{-qk}=U^{q}$, $n^{x}2^{-xk}=U^{x}$ and $n^{\ell}2^{-(2q+k)\ell}=(U4^{-q})^{\ell}$; the binomial coefficients are at least $\frac12n^{j}/j!$; $(1-2^{-k})^{n}\ge e^{-U-U^{2}/n}$, $(1-2^{-x})^{n}\ge\frac12$, $(1-2^{-2q-k})^{n}\ge e^{-U/64-o(1)}$, $(1-2^{-\ell})^{n}\ge e^{-1/2-o(1)}$. With $m=\frac78U$, $\frac{m^{x}}{x!}\ge\frac{e^{m}}{e\sqrt{2\pi m}}$ for $x=\lfloor m\rfloor$. Hence, for constants $c,C>0$,

$$
E[W]\ \ge\ \frac{c}{L^{C}}\ \frac{U^{k}}{k!}\Big(\frac78\Big)^{k}e^{-U/8}\ \Big[\frac{(U/64)^{\ell}}{\ell!}e^{-U/64}\Big]^{\sigma}.
$$

Write $U=\gamma L$, $\gamma\in(10,20]$. As $k<L$ and $k>L-\log_2L-5$, $(eU/k)^{k}\ge(e\gamma)^{k}\ge L^{-C}(e\gamma)^{L}$; and $\big(\frac{eU}{64\ell}\big)^{\ell}\ge e^{-C}\big(\frac{e\gamma}{64}\big)^{L}$ as $\ell=L+O(1)$. So

$$
E[W]\ \ge\ \frac{c}{L^{C}}\exp\big(L\,\Theta_\sigma(\gamma)\big),\qquad \Theta_0(\gamma)=1+\ln\gamma+\ln\tfrac78-\tfrac\gamma8,\qquad \Theta_1(\gamma)=\Theta_0(\gamma)+1+\ln\tfrac\gamma{64}-\tfrac\gamma{64}.
$$

The terms: $1+\ln\gamma$ for the seed (its class has its typical size, so it costs nothing); $\ln\frac78$ for the points of $S$ sending into $V$; $-\gamma/8$ for the points of the class sending into $V$; the $n^{3}$ choices of $V$ cancel against $V\not\to S$ up to $U^{3}$; and, if $\sigma=1$, the Poisson tail $1+\ln\lambda-\lambda$ of the $\ell\approx L$ candidates for $Q$ at mean $\lambda L=U/64$. Both functions are concave in $\gamma$. $\Theta_0(10)=1.919$, $\Theta_0(20)=1.362$; $\Theta_1(10)=0.907$, $\Theta_1(20)=0.886$. So

$$
E[W]\ \ge\ e^{0.88L}\qquad\text{for large }n. \tag{1}
$$

(The exact values are in the remarks.)

### The second moment

$E[W^{2}]=\sum P(H_\omega\wedge H_{\omega'})$ over pairs $\omega=(S,V,C,Q)$, $\omega'=(S',V',C',Q')$. Let $i=|S\cap S'|$, $m=k-i$, $\varepsilon=\frac1{100}$. Four ranges, as in [Theorem 107](107-anchor-seed-source.md).

**A tool: Harris's inequality.** All arrows prescribed by $H_\omega$ and $H_{\omega'}$ are prescribed *absent*, and all the other requirements ("sends an arrow into", (h8), (h5) with a loop) are increasing events. So for any increasing event $R$ and the event $F$ that the arrows of a set $F$ are absent, $P(F\wedge R)\le2^{-|F|}P(R)$ (Harris's inequality for product measures). In particular two configurations never prescribe contradictory states, and dropping a requirement can only increase a probability.

**Range I: $i\le\varepsilon L$.**

*One pair.* Let $D=D_\omega\cup D_{\omega'}$, $|D|\le46L$. By Harris, $P(H_\omega\wedge H_{\omega'})\le2^{-|F_\omega\cup F_{\omega'}|}P(R)$, where $R$ is the conjunction of the requirements of both configurations; drop from $R$ all requirements (h3), (h6), (h8), (h9) of the points of $D$ (each has probability $1-O(L/n)$, so this changes the bound by a factor $1+O(L^{2}/n)$ relative to $\pi^{2}$). What remains is:

- inside $D$: (h4), (h5) for $\omega$ and for $\omega'$; these are events on arrows that start in $D$ and end in $V\cup V'$; for different starting points $w$ they concern different arrows. For one $w$ with requirements "$w\to V$" and "$w\to V'$", the probability is $(\frac78)^{2}$ if $V\cap V'=\emptyset$ and at most $\frac78$ otherwise. So this part has probability at most $(\frac78)^{2(k+x)}\rho_5^{2}\cdot K$ with $K=1$ if $V\cap V'=\emptyset$ and $K\le(\frac87)^{|D_\omega\cap D_{\omega'}|+2q}$ otherwise;
- for every $u\notin D$: the event $G_u$ that $u$ meets all requirements of both configurations ((h3), (h6), (h8), (h9)); it concerns the arrows between $u$ and $D$, so the $G_u$ are independent of each other and of the first part.

For $u\notin D$ let $E_u$, $E'_u$ be the requirements of $\omega$, $\omega'$ at $u$ and $e_0=P(E_u)$. As in Theorem 64, $P(E_u\wedge E'_u)\le e_0^{2}(1+4P(\neg E_u\wedge\neg E'_u))$. $\neg E_u$ means: $u\not\to X$ for some $X\in\{S,C,Q\}$, or $u$ is a candidate for $Q$ ($u\not\to V$, $V\not\to u$, $S\not\to u$; probability $2^{-2q-k}$). A pair of failures has probability at most $2^{-|X\cup X'|}$ (two non-arrivals), at most $2^{-|X|-k}$ (a non-arrival and a candidacy: the arrows from $S'$ to $u$ differ from those from $u$ to $X$), or at most $2^{-|S\cup S'|}$ (two candidacies). So, with $\Delta=\exp\big(4n\sum_{X,X'}2^{-|X|-|X'|+|X\cap X'|}+O(U^{2}2^{i}/n)\big)$ over $X\in\{S,C,Q\}$, $X'\in\{S',C',Q'\}$: $\Delta\le e^{40U}$ always (as $n2^{-|X|}\le U$ for the three sizes), and $\Delta\le e^{C/L}$ if there is no *large overlap* ($|X\cap X'|>|X'|-2\log_2L$ for some $X,X'$). Altogether

$$
P(H_\omega\wedge H_{\omega'})\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta\,K,\qquad\Lambda=|F_\omega\cap F_{\omega'}|. \tag{2}
$$

*The number $\Lambda$.* Let $x_{XY'}=|X\cap Y'|$ for $X\in\{S,C,V,Q\}$, $Y'\in\{S',C',V',Q'\}$, let $a$ be the sum of the fifteen cells other than $S\cap S'$, and $a_V$ the sum of the seven cells that involve $V$ or $V'$ (so $a_V\le2q$ and $|D_\omega\cap D_{\omega'}|=i+a$). An arrow $(u,w)$ of $F_\omega\cap F_{\omega'}$ has $u\in D_\omega\cap D_{\omega'}$ and $w\in(S\cup V\cup Q)\cap(S'\cup V'\cup Q')$.

- $w\in S\cap S'$: then $(u,w)\in(T\times S)\cap(T'\times S')$, so $u\in T\cap T'$: at most $i(i+a)$ arrows.
- $w$ in a cell involving $V$ or $V'$: at most $a_V(i+a)$ arrows.
- $w\in Q\cap Q'$: $u\in(S\cup V)\cap(S'\cup V')$: at most $x_{QQ'}(i+a_V)$.
- $w\in S\cap Q'$: $u\in T\cap(S'\cup V')$, at most $i+x_{CS'}+a_V$ choices; similarly $w\in Q\cap S'$: at most $i+x_{SC'}+a_V$.

Hence, using $x_{SQ'}x_{CS'}+x_{QS'}x_{SC'}\le\frac M2a$ with $M=L+2$ (each product has a factor at most $\min(k,\ell)\le M$, and $xy\le M\min(x,y)\le\frac M2(x+y)$),

$$
\Lambda\le i^{2}+2ia+\tfrac M2a+3a_V(i+a). \tag{3}
$$

*Counting.* Given $\omega$ and the sixteen cells, the number of $\omega'$ is at most $(1+o(1))\,N\,(C_0L^{2}/n)^{i+a}$ with $C_0=500$: each point of $S'$, $C'$, $V'$, $Q'$ placed in a given set of $D_\omega$ (of at most $20L$ points) instead of anywhere costs a factor at most $20L\cdot20L/(n-25L)$, as in (4) of Theorem 64. There are at most $(a+1)^{15}$ patterns with a given $a$.

*Summing.* By (2), (3) and the counting, the pairs with given cells contribute, relative to $E[W]^{2}$, at most $(1+o(1))\Delta$ times

$$
K\Big(\frac{C_0L^{2}2^{i}}n\Big)^{i}\Big(\frac{C_0L^{2}2^{2i+M/2}}n\Big)^{a}2^{3a_V(i+a)} .
$$

If $a_V=0$ then $K=1$ (as $V\cap V'=\emptyset$) and this is at most $(C_0L^{2}n^{\varepsilon-1})^{i}(2C_0L^{2}n^{2\varepsilon-1/2})^{a}$, using $2^{i}\le n^{\varepsilon}$ and $2^{M/2}\le2\sqrt n$. If $a_V\ge1$, then $a\ge1$, and $K\,2^{3a_V(i+a)}\le(\frac87)^{2q}\big((\tfrac87)2^{6q}\big)^{i+a}$, which multiplies the bases by constants; the bound becomes $C(Cn^{\varepsilon-1}L^{2})^{i}(CL^{2}n^{2\varepsilon-1/2})^{a}$. Without a large overlap ($\Delta\le e^{C/L}$) the sum over all $i\le\varepsilon L$, all $a$ and all patterns is $1+O(L^{2}n^{-0.47})+O(1/L)\to1$: the term $i=a=0$ is $1$. A large overlap cannot be $S\cap S'$ (as $i\le\varepsilon L$), so it has more than $L/2$ points counted in $a$; these pairs contribute at most $e^{800L}\sum_{a>L/2}C(a+1)^{15}(CL^{2}n^{-0.47})^{a}\to0$. So range I contributes at most $(1+o(1))E[W]^{2}$.

**Range II: $\varepsilon L<i\le L/2$.** For given $S,S'$ at most $b^{2}$ pairs of configurations have $H$, and only if both sets are independent. So these pairs contribute at most $b^{2}E[I]^{2}h_i2^{i^{2}}\le b^{2}E[I]^{2}(2L^{2}/\sqrt n)^{i}$ by [Lemma 47](047-pairs-of-independent-sets.md) (a) (which uses only $k\le L$), where $I$ is the number of independent $k$-sets. Write $E[W]=E[I]\rho$; as $E[W]\ge1$, $\rho\ge1/E[I]$, and $E[I]\le U^{k}/k!\le e^{U}\le n^{29}$. Relative to $E[W]^{2}$ the contribution is at most $b^{2}(2L^{2}/\sqrt n)^{\varepsilon L}n^{58}\cdot L\to0$.

**Range III: $1\le m\le L/2$.** For a given $S'$ at most $b$ configurations $\omega'$ have $H_{\omega'}$, and only if $S'$ is independent; so these pairs contribute at most $b\sum_\omega P(H_\omega\wedge S'\text{ independent})$. By Harris, $P(H_\omega\wedge S'\text{ independent})\le\pi\,2^{-(k^{2}-|F_\omega\cap(S'\times S')|)}$. Let $a_C,a_V,a_Q$ be the numbers of points of $S'\setminus S$ in $C$, $V$, $Q$ and $a'=a_C+a_V+a_Q\le m$. An arrow of $F_\omega\cap(S'\times S')$ ends in $S\cap S'$ (and starts in $T\cap S'$: at most $i(i+a_C+a_V)$), or in $V\cap S'$ (starts in $(V\cup Q)\cap S'$: at most $a_V(a_V+a_Q)$), or in $Q\cap S'$ (starts in $(S\cup V)\cap S'$: at most $a_Q(i+a_V)$). So the exponent gained is at most $i^{2}+ia'+2q\,a'$, and $k^{2}-i^{2}=m(2k-m)$:

$$
P(H_\omega\wedge S'\text{ independent})\le\pi\,2^{-m(2k-m)}\,2^{ia'+6a'} .
$$

The number of $\omega$ with first set $S$ and given $a_C,a_V,a_Q$ is at most $(1+o(1))\frac N{\binom nk}\big(\frac{20mL}{n-25L}\big)^{a'}$. Since $2^{i}\le2^{k}=n/U\le n/(10L)$, $\frac{20mL}{n}2^{i+6}\le128m$; summing over the at most $(a'+1)^{2}$ splits and $a'\le m$ gives a factor at most $C(Cm)^{m}$. With $\binom nk\binom km\binom{n-k}m$ pairs $(S,S')$ and $n2^{-2k}=U^{2}/n$, the pairs with a given $m$ contribute at most

$$
C\,b\,E[W]\Big(\frac{C\,m\,k\,U^{2}\,2^{m}}n\Big)^{m},
$$

and relative to $E[W]^{2}$ the sum over $1\le m\le L/2$ is $O\big(b\,L^{4}/(n\,E[W])\big)+O\big(b\,L^{10}/(n\,E[W])\big)\to0$ (for $m\ge2$ use $2^{m}\le\sqrt n$; here $E[W]\ge1$ is enough).

**Range IV: $S=S'$.** Given $H_\omega$, at most $b$ configurations $\omega'$ with $S'=S$ have $H_{\omega'}$ (see "What $S$ determines"). So these pairs, including $\omega=\omega'$, contribute at most $b\,E[W]=O(L^{3})E[W]=o(E[W]^{2})$.

**Conclusion.** $E[W^{2}]\le(1+o(1))E[W]^{2}$. By Chebyshev's inequality $P(W=0)\to0$, and with $P(\neg E_*)\to0$ the theorem follows. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full, following Theorems 64 and 107. Taken over: the inequality $P(E_u\wedge E'_u)\le e_0^{2}(1+4P(\neg E_u\wedge\neg E'_u))$ and the handling of the outside points (Theorem 64, range I), the counting bound (4) of Theorem 64, Lemma 47 (a), the lower bounds for binomial coefficients and factorials.
- **What is new compared with Theorem 107.** (i) The anchor has three points, so the requirements (h4) have constant probability $\frac78$ per point; they cannot be dropped for the points of $D$ as the near-certain requirements can (that would cost $(\frac87)^{2|D|}$). They are kept, and the only correlation between the two configurations is through common starting points when $V\cap V'\ne\emptyset$, which costs at most $(\frac87)$ per common point and is paid for by the count. (ii) Because the anchor lies inside $Z(S)$, a seed has at most $b=\binom{x+3}3$ configurations instead of $n$, so ranges III and IV need only $E[W]\to\infty$. (iii) All prescriptions are absences, so Harris's inequality replaces the step "drop the requirements of the points of $S'$" of range III.
- **Why three points, and why $U\approx15L$.** With one point ($q=1$) the factors are $2^{-k}$ ($S\to v$), $2^{-|C|}$ and $2^{-k}$ ($v\not\to S$): the exponent is $\Phi_1(\gamma)-2\ln2\le0$ (frame 3665403) and negative for $\sigma=1$ ($-0.118$, the number of the remark in Theorem 139, which applies to 3657211 and 8232443 as well as to 3530231). With $q$ points the per-point requirements cost only $\ln(1-2^{-q})$ and $-\gamma2^{-q}$, while the $Q$-candidates shrink to $U4^{-q}$. The maximum of $\Theta_1$ over $\gamma$ is about $0.47$ ($q=2$), $1.02$ ($q=3$), $1.2$ ($q=4$); $q=3$ and the window $(10L,20L]$ are a convenient choice with margin $0.88$.
- **The exact expected number** (`scripts/thm150_expected.py`; minima at both sides of every step of the sizes): minimum to maximum of $\ln E[W]$ over $L_0\le L<L_0+1$:

  | $L_0$ | 40 | 80 | 160 | 320 | 640 |
  |---|---|---|---|---|---|
  | 3657211 ($\sigma=1$, no loop) | 7.6 to 17.6 | 41.7 to 56.8 | 111.1 to 136.1 | 251.3 to 296.4 | 533.3 to 620.5 |
  | 8232443 ($\sigma=1$, loop) | 13.4 to 23.4 | 47.6 to 62.6 | 116.9 to 142.0 | 257.1 to 302.2 | 539.1 to 626.3 |
  | 3665403 ($\sigma=0$) | 31.7 to 61.7 | 85.2 to 138.0 | 192.9 to 291.0 | 409.6 to 597.4 | 844.1 to 1210.8 |

  $\ln E[W]>0$ at every position from $L\approx31.3$, $23.9$, $16.4$ respectively. At $L=640$ the ratios are $0.83$ to $0.98$ ($\sigma=1$) and $1.32$ to $1.89$ ($\sigma=0$), against the bounds $0.886$ and $1.36$ of $\Theta_\sigma$ (approached from below because of the factors $L^{-C}$).
- **Each partition is counted a bounded number of times**: a partition determines $S=P_s$ and $V=P_y$, hence the configuration. So the growth of $E[W]$ is an honest count, not one inflated by the many ways of dividing a cluster (the trap of frame 215 with an anchor, [six-point-frames.md](../six-point-frames.md)).
- **Nothing was simulated**: the construction needs $L\gtrsim24$.
- **The classifier.** The classifier rule `CentralFrames.anchorSetInSeedClass` accepts exactly the four classes of the corollary among all frames with at most six points; three were OPEN and 16113143 is present (CHAIN, Theorem 130). None is absent, oscillating or almost absent.
- *Not reviewed by a person.*
- **Precisions from the check.** The event $E_*$ asks for successors in $\{u\in\mathrm{Zv}(V):V\not\to u\}$ only from points outside $V$ (as first written it asked this of the points of $V$ too and had probability $0$; the proof uses only the restricted form). In the remark "Why three points" the maximum of $\Theta_1$ for $q=2$ is about $0.65$ (at $\gamma\approx6.4$), not $0.47$. In range III the terms are $O(bL^3/(nE[W]))$ for $m=1$ and $O(bL^8/(nE[W]))$ for $m\ge2$; the stated powers are valid but loose. The lower bound for $E[W]$ drops the factors $U^q/q!\ge1$ and a constant. $U$ lies in $(10L,20L]$. The partition itself needs only (h7) and (h9); (h8) makes $Q$ determined, which is used only for the count $b$. That 3657211 has the exponent $-0.118$ of the remark is plausible (same shape) but is not stated in Theorem 139.
- Checked by a second AI session, not reviewed by a person. Apart from the event $E_*$ (fixed above) it found no error: it recomputed the frames of the hypotheses (four classes, one of them, 16113143, already present), the configuration and its count, the exact table and the thresholds, all four ranges of the second moment including the bound on $\Lambda$ cell by cell and the use of Harris's inequality, and every Lemma 38 equation for $\sigma=0,1$ with and without the loop at $y$. No absence rule of the classifier holds for the three classes.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: $W$ counts configurations, up to $b=\binom{x+3}3$ per seed, which is legitimate because the second moment is taken on $W$ itself; $b$ enters only as a deterministic bound in ranges II to IV. The choice $x=\lfloor7U/8\rfloor$ is the mode; $\Theta_0$ and $\Theta_1$ were recomputed. The event $E_*$ as now restricted has probability tending to $1$ and is used only in that form. Harris's inequality is correctly directed (all prescriptions are absences, all requirements increasing). The requirements (h4), (h5) of probability $\frac78$ are kept in the pair estimate, at a cost $(8/7)^{i+a}$. Bound (3) was derived again ($2a_V(i+a)$ suffices) and tested on 60,000 pairs. ($|D_\omega|$ is below $20L$.)
- *Lean: verified (24 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S150`, `S150_chi`, `S150_classes` (`Maths/Statements/S150.lean`, `Maths/Random/S150*.lean`, on the pattern second-moment engine): the theorem under (K1)–(K4) as stated, at p = 1/2, limit only, and the four classes of the corollary, checked by `decide`; for 16113143, which the table leaves without a labelling, the labelling h, c, z, y, s = y₁, …, y₅ works. Two ranges of pairs instead of four, |Q| = ⌈L⌉, E_* by a union bound, cruder constants; the first-moment table and the remarks not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
