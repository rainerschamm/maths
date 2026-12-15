# Theorem 211: Random frames almost surely realise the two 3-types of the central point of $K_5$

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. Continues [Theorem 207](207-the-type-t-in-random-frames.md) and [Theorem 209](209-a-critical-type.md): the last two of the 3-types of $K_5$ that no small frame realises. [Index and notation](README.md).*

Let $p=\frac12$; a random frame $\mathcal G$ has $n$ points and each of the $n^2$ arrows independently with probability $\frac12$. Logarithms are to base 2. Types are as in [Proposition 206](206-one-variable-depth-three.md), for a valuation of one variable (colour $1$ where it is true): the 1-types $g_0,g_1$ (colour $0$ or $1$, sees both colours), $d_1$ (colour $1$, sees only colour $0$) and $e_0$ (colour $0$, sees only colour $0$); 2-types (colour, set of the 1-types of the successors); 3-types (colour, set of the 2-types of the successors). Put

$$A=(0,\{g_0,g_1,d_1\}),\quad B=(1,\{g_0,g_1\}),\quad C=(1,\{g_0\}),\qquad T_3=(0,\{A,B,C\}),$$

$$A'=(0,\{g_0,g_1,e_0\}),\quad C'=(0,\{g_0\}),\qquad T_4=(0,\{A',B,C'\}).$$

$T_3$ is the 3-type of the central point $x$ of $K_5$ under the valuation true at $y_1,y_2$, and $T_4$ under the valuation true at $y_1$ ($y_1$ has a loop; $y_2$ has an arrow only to $x$). $\varphi_{T_3},\varphi_{T_4}$ are the formulae of depth 3 that hold at a point iff it does not have the type.

**Theorem 211.** The probability that $\mathcal G$ has a point $x_0$ that has the type $T_3$ under one valuation and the type $T_4$ under another tends to $1$.

**Corollary.** $P_n(\varphi_{T_3})\to0$ and $P_n(\varphi_{T_4})\to0$: neither formula is in $ML^{as}$, $ML^{d}$ or any $ML^{as}_A$. With Theorems 207 and 209: up to exchanging the colours, $K_5$ has four 3-types that no frame with at most six points that is not absent realises; random frames almost surely realise three of them ($t$, $T_3$, $T_4$), and the fourth, $T_2$, almost surely not outside a set of sizes of density $0$.

## The configuration

A *triple* $\sigma=(S,x_0,r)$ is a set $S$ of $k$ points and two different points $x_0,r\notin S$. $D_\sigma$ is the event:

- ($A_S$) no point of $S$ has an arrow to a point of $S$;
- ($R$) there is no arrow between $r$ and $S$, in either direction;
- ($X$) $x_0\to r$;
- ($B$) there is no point $v\notin S\cup\{r\}$ such that $x_0\to v$ and $v$ has no arrow into $S$ ($v=x_0$ is allowed).

Let $U$ be the set of the points outside $S$ that receive no arrow from $S$ (so $r\in U$), and

$$U'=\{r\}\cup\big(U\setminus(\{x_0\}\cup\{v:x_0\to v\})\big),\qquad T'=\text{the set of the points outside }S\cup U'.$$

$G_\sigma$ is the event: (g1) every point outside $S$ has an arrow into $U'$; (g2) every point has an arrow into $T'$; (g3) $x_0$ has an arrow into $S$.

**Lemma 1.** *On $D_\sigma\cap G_\sigma$ the point $x_0$ has the type $T_3$ under the valuation true exactly on $S\cup U'$, and the type $T_4$ under the valuation true exactly on $U'$.*

*Proof.* Under both valuations the points of $U'$ have the colour $1$ and those of $T'$ the colour $0$; $x_0\in T'$. A point of $T'$ has arrows into $T'$ (g2) and $U'$ (g1): type $g_0$. A point of $U'$ likewise: type $g_1$. A point $s\in S$ has no arrow into $S$ ($A_S$) and none into $U'\subseteq U$; so all its successors are in $T'$, and it has one (g2). So under the first valuation $s$ has the type $d_1$, under the second $e_0$, and no other point has these types.

The successors of $x_0$ are of three kinds. (i) Points of $S$; there is one (g3). All its successors are in $T'$, of type $g_0$: 2-type $C$, respectively $C'$. (ii) The point $r$ ($X$): colour $1$; it has no arrow into $S$ ($R$), and arrows into $U'$ and $T'$: 2-type $B$. (iii) Points $v\notin S\cup\{r\}$. No successor of $x_0$ other than $r$ lies in $U'$, so $v\in T'$, of colour $0$; $v$ has an arrow into $S$ ($B$), into $U'$ and into $T'$: 2-type $A$, respectively $A'$. There is one (g2). So the 2-types of the successors of $x_0$ are exactly $A,B,C$, respectively $A',B,C'$, and $x_0$ has the colour $0$. **Q.E.D.**

## Proof of the theorem

**Parameters**, as in Theorem 207: $k$ is the largest integer with $u:=n2^{-k}\ge2.6k$; $\theta=u/k\in[2.6,5.3)$ for $k\ge52$; $\beta=1-2^{-k-1}$; $M=\binom nk2^{-k^2}\ge(1-o(1))(e\theta)^k/(e\sqrt k)$. Let $Z$ be the number of triples with $D_\sigma$ and $Z^*\le Z$ the number of those with $D_\sigma\cap G_\sigma$. As there, $P(Z^*>0)\ge E[Z]^2P(G_\sigma\mid D_\sigma)^2/E[Z^2]$, so it suffices to show (1) $E[Z^2]\le(1+o(1))E[Z]^2$ and (2) $P(G_\sigma\mid D_\sigma)\to1$.

**The first moment.** $A_S$ concerns the $k^2$ arrows inside $S$, $R$ the $2k$ arrows between $r$ and $S$, $X$ one arrow, and $B$, for each of the $n-k-1$ points $v\notin S\cup\{r\}$, the arrow $x_0\to v$ and the $k$ arrows from $v$ into $S$ (violated with probability $2^{-k-1}$). These arrows are all different. So

$$P(D_\sigma)=2^{-k^2-2k-1}\beta^{n-k-1},\qquad E[Z]=M\,(n-k)(n-k-1)2^{-2k-1}\beta^{n-k-1}\ge(1-o(1))\,\tfrac12u^2\,Me^{-u/2}\to\infty$$

by the first moment of Theorem 207 ($Me^{-u/2}\ge(1-o(1))e^{0.017k}/(e\sqrt k)$).

**The second moment: a general bound.** Let $\sigma,\sigma'$ be triples, $i=|S\cap S'|$ and $W=S\cup S'\cup\{x_0,x_0',r,r'\}$, $|W|\le2k+4$. Put $c=[r=r']+[r\in S']+[r'\in S]\in\{0,1,2\}$.

- *Arrows inside $W$.* $A_S,A_{S'},R,R',X,X'$ prescribe arrows with both ends in $W$. If they do not contradict each other, the number of different arrows is at least $2k^2-i^2$ (inside $S$ or $S'$), plus $4k$ for $R,R'$ if $c=0$ and at least $4k-2ic-2$ in general (an arrow of $R$ lies inside $S'$ only if $r\in S'$, and then it joins $r$ to $S\cap S'$; an arrow of $R$ is one of $R'$ only if $r=r'$, and then it joins $r$ to $S\cap S'$, or if $r\in S'$ and $r'\in S$, the two arrows between $r$ and $r'$), plus $2$ for $X,X'$, or $1$ if $x_0=x_0'$ and $r=r'$ (the arrow $x_0\to r$ is not inside $S$ and not in $R$; if it is inside $S'$ or in $R'$ there is a contradiction). So $P(A_S\cap A_{S'}\cap R\cap R'\cap X\cap X')\le2^{-2k^2+i^2-4k-2}\cdot\lambda$ with $\lambda=1$ if $c=0$ and $\lambda\le2^{2ic+3}$ otherwise (the exact values are $2^{2i}$, or $2^{2i+1}$ if also $x_0=x_0'$, for $c=1$, and $2^{4i+2}$ for $c=2$).
- *Outside $W$.* Drop the conditions of $B$ and $B'$ for $v\in W$. For $v\notin W$ they concern the arrows $x_0\to v$, $x_0'\to v$ and those from $v$ into $S\cup S'$, which are not among the arrows above. As in Theorem 207 ($x_0,x_0'$ in the place of $w,w'$), $v$ violates neither with probability $\gamma_i=1-2^{-k}+2^{-2k+i-2}$ if $x_0\ne x_0'$ and $1-2^{-k}+2^{-2k+i-1}$ if $x_0=x_0'$; so $\beta^2\le\gamma_i\le\beta^2(1+2^{-2k+i})$.

Hence, with $\beta^{-2|W|}\le\beta^{-4k-8}=1+o(1)$:

$$\frac{P(D_\sigma\cap D_{\sigma'})}{P(D_\sigma)^2}\le\lambda\,2^{i^2}\Big(\frac{\gamma_i}{\beta^2}\Big)^n\beta^{-2|W|}\le(1+o(1))\,\lambda\,2^{i^2}\exp\big(u2^{-(k-i)}\big).\tag{$*$}$$

$E[Z^2]/E[Z]^2$ is the mean of the left side over two independent uniform triples. Put $i_0=k-\lceil2\log k\rceil$ and $\pi_i=P(|S\cap S'|=i)$ as in Theorem 207.

**$i\le i_0$.** Then $u2^{-(k-i)}\le5.3/k$. Given $S,S'$, the points $r$ and $r'$ are uniform outside $S$, respectively $S'$: $c\ge1$ has probability at most $(2k+1)/(n-k)$ and $c=2$ at most $k^2/(n-k)^2$. So the mean of $\lambda$ is at most $1+2^{2i+3}(2k+1)/(n-k)+2^{4i+3}k^2/(n-k)^2$. With $\pi_0\le1$ and $\pi_i2^{i^2}\le u^{-i}$ for $1\le i\le i_0$ (Theorem 207):

$$\sum_{i\le i_0}\pi_i2^{i^2}E[\lambda]\le1+\frac2u+\sum_{i\ge0}\Big(\frac4u\Big)^i\frac{8(2k+1)}{n-k}+\sum_{i\ge0}\Big(\frac{16}u\Big)^i\frac{8k^2}{(n-k)^2}=1+o(1)$$

(for $u>16$, that is, $k\ge7$).

**$i>i_0$.** Write $i=k-l$, $0\le l<\lceil2\log k\rceil$. Fix $\sigma$; we bound $\Sigma:=\sum_{\sigma'}P(D_\sigma\cap D_{\sigma'})/P(D_\sigma)$ over the $\sigma'$ with $|S\cap S'|>i_0$ and show $\Sigma=o(E[Z])$; then these pairs contribute $o(1)$ to $E[Z^2]/E[Z]^2$. For a given $l$ there are at most $\binom kl\binom{n-k}l\le(kn)^l/l!$ sets $S'$, and $2^{-(k^2-i^2)}=2^{-2kl+l^2}$; put $b=kn2^{-2k}\cdot2k^2=2k^3u^2/n\to0$, so that $(kn)^l2^{-2kl+l^2}\le b^l$ (as $2^l\le2k^2$).

*Case I: $x_0'=x_0$.* Drop $B'$, and the conditions of $B$ for $v\in S'\cup\{r'\}$. The remaining conditions of $B$ concern arrows that are not prescribed by $A_{S'},R',X'$. So $P(D_\sigma\cap D_{\sigma'})\le2^{-2k^2+i^2-4k-2}\lambda\,\beta^{n-2k-2}$ with $\lambda$ as in the general bound, and

$$\frac{P(D_\sigma\cap D_{\sigma'})}{P(D_\sigma)}\le\beta^{-k-1}\,2^{-(k^2-i^2)}\,2^{-2k-1}\lambda .$$

Sum $2^{-(k^2-i^2)}2^{-2k-1}\lambda$ over the pairs $(S',r')$ with a given $l$, in five groups:

| $(S',r')$ | number at most | $2^{-2k-1}\lambda$ at most | sum at most |
|---|---|---|---|
| $c=0$ | $(kn)^l\cdot n$ | $2^{-2k-1}$ | $b^l\,u^2/(2n)$ |
| $r'=r$ | $(kn)^l$ | $2^{-2k-1}2^{2i+3}=4\cdot2^{-2l}$ | $4b^l$ |
| $r\notin S'$, $r'\in S\setminus S'$ | $(kn)^l\cdot l$ | $4\cdot2^{-2l}$ | $4l\,b^l$ |
| $r\in S'$, $r'\notin S$ | $k^ln^{l-1}\cdot n$ | $4\cdot2^{-2l}$ | $4b^l$ |
| $r\in S'$, $r'\in S\setminus S'$ | $k^ln^{l-1}\cdot l$ | $2^{-2k-1}2^{4i+3}=4\cdot2^{2k-4l}$ | $4l\,b^l\,2^{2k}/n$ |

(If $r\in S'$ then $l\ge1$ and $S'$ is $r$, $k-l$ points of $S$ and $l-1$ others.) For $l=0$ only the first two groups occur, and the second is $\sigma'=\sigma$, with the exact value $1$. For $l\ge1$ the last group dominates: $b\,2^{2k}/n=2k^3$, so it gives at most $8l\,k^3b^{l-1}$. (This term is real: if $r$ has no loop, $S\setminus\{s\}\cup\{r\}$ with $r'=s$ satisfies $A$ and $R$ for every $s\in S$.) As $b\to0$, Case I contributes at most $\beta^{-k-1}(1+o(1)+8k^3(1+o(1)))\le9k^3$ for large $k$.

*Case II: $x_0'\ne x_0$.* There are at most $n$ points $x_0'$. Keep $B$ and $B'$ for $v\notin W$: $\gamma_i\le1-2^{-k}+2^{-k-2}=1-\frac342^{-k}$, so $\gamma_i^{\,n-2k-4}\le(1+o(1))e^{-3u/4}$, while $\beta^{-(n-k-1)}\le(1+o(1))e^{u/2}$. So

$$\frac{P(D_\sigma\cap D_{\sigma'})}{P(D_\sigma)}\le(1+o(1))\,e^{-u/4}\,2^{-(k^2-i^2)}\,2^{-2k-1}\lambda ,$$

and the sum over $(S',r')$ is bounded by the same table (for $l=0$, $r'=r$ by $4$): Case II contributes at most $9k^3\,n\,e^{-u/4}$ for large $k$.

So $\Sigma\le9k^3(1+ne^{-u/4})$. Now $k^3/E[Z]\to0$ (the first moment is at least $e^{0.017k}/(e\sqrt k)$ times $u^2/2$), and

$$\frac{ne^{-u/4}}{E[Z]}\le(1+o(1))\frac{2ne^{u/4}}{u^2M}\le(1+o(1))\frac{2e}{\theta\sqrt k}\exp\big(-k\,h(\theta)\big),\qquad h(\theta)=1+\ln\frac\theta2-\frac\theta4 ,$$

using $n=\theta k2^k$ and the bound for $M$. $h$ is concave with $h(2.6)>0.61$, $h(5.3)>0.64$ (*corrected 12 December 2026: it said $>0.65$; $h(5.3)\approx0.6496$; the conclusion is unchanged*). So $\Sigma=o(E[Z])$, and with the range $i\le i_0$: $E[Z^2]\le(1+o(1))E[Z]^2$, which is (1).

**The conditions $G$, given $D$.** Condition on $D_\sigma$. The arrows of $A_S$, $R$, $X$ are fixed. For each $v\notin S\cup\{r\}$ the arrow $x_0\to v$ and the $k$ arrows from $v$ into $S$ are uniform on the $2^{k+1}-1$ combinations other than "$x_0\to v$ and no arrow into $S$", independently for different $v$. All other arrows are independent fair coins: from $S$ to the points outside $S\cup\{r\}$, and from the points outside $S$ other than $x_0$ to the points outside $S$.

- *$|U'|$.* A point $v\notin S\cup\{r,x_0\}$ lies in $U'$ iff no point of $S$ has an arrow to it and $x_0\not\to v$: probability $2^{-k}\cdot\frac1{2\beta}\ge2^{-k-1}$, independently for different $v$. As in Theorem 208 (mean at least $(n-k-2)2^{-k-1}\ge1.299k$ for $k\ge10$), $|U'|\ge1.1k$ outside an event of probability $e^{-0.015k}$. $|U|-1$ is binomial with mean $(n-k-1)2^{-k}$, so $|U|\le2u$ and $|T'|\ge n/2$ outside an event of probability $e^{-u/3}(1+o(1))$.
- *(g1).* $x_0$ has the arrow to $r\in U'$. For $v\notin S$, $v\ne x_0$, the arrows from $v$ to the points of $U'$ are fair coins also given $U'$ (which depends on the arrows from $S$ and from $x_0$ only). So (g1) fails with probability at most $n2^{-1.1k}=u2^{-0.1k}$ when $|U'|\ge1.1k$.
- *(g2).* For $v\notin S$, $v\ne x_0$: no arrow into $T'$ with probability $2^{-|T'|}$ given $T'$. For $x_0$: let $T$ be the set of the points outside $S$ that receive an arrow from $S$; $T\subseteq T'$, $T$ depends on the arrows from $S$ only, and each arrow $x_0\to v$, $v\in T$, is absent with probability $\frac1{2\beta}\le0.51$, independently. A point $s\in S$ has all its arrows to the outside into $T\subseteq T'$, and they are fair coins. So (g2) fails with probability at most $n2^{-n/2}+0.51^{\,n-k-2u}+k2^{-(n-k-1)}$ when $|U|\le2u$ (then $|T|=n-k-|U|\ge n-k-2u$ and $|T'|\ge n/2$).
- *(g3).* $x_0$ has no arrow into $S$ with probability at most $2/(2^{k+1}-1)$.

So $P(\neg G_\sigma\mid D_\sigma)\to0$, which is (2). **Q.E.D.**

*Proof of the corollary.* As for Theorem 207. The count of the types is in the remarks of Theorem 209. **Q.E.D.**

## Remarks

- **Why these types are not critical although the configuration contains the one of $T_2$.** A set $S$ without arrows inside it and a point $r$ without arrows to or from it is what Theorem 209 needs too; there are about $Mu^2/n$ such pairs, a number that grows like $e^{k(1+\ln(\theta/2))}$. For $T_2$ the point $r$ itself must have all its successors see $S$, which costs $e^{-u/2}$ and leaves $e^{k\,g(\theta)}$ with $g\le0$. Here that condition falls on a third point $x_0$, which can be any of $n$ points: the expected number is $\frac12u^2Me^{-u/2}$, larger than the one for $t$ by the factor $u^2/(2k)$.
- **The second moment is not that of Theorem 207.** For a given pair $(S,r)$ the expected number of points $x_0$ is about $\frac n2e^{-u/2}$, which tends to $0$ for $\theta>2\ln2$; so the triples do not come in large families with the same $(S,r)$, but two triples with the same $(S,r)$ are still positively correlated, by the factor $e^{u/4}$ of Case II. That this is harmless is the inequality $h(\theta)>0$.
- **A finite frame.** *Added later:* a frame with 56 points that is not absent realises $T_3$ and $T_4$ ([Theorem 212](212-a-frame-for-the-types-of-the-central-point.md); it has a partition with probability bounded away from $0$ along a set of sizes; whether it is present is not known). Unlike for $t$ ([Theorem 208](208-a-frame-that-realises-t.md)) the frame is large: in the configuration the points of $S$ differ in their arrows to $x_0$, so $S$ is not one cluster, and the points outside are sorted by their arrows to and from $x_0$, $r$ and the two parts of $S$. None of the sixteen frames of [Theorem 210](210-sixteen-frames-by-an-independent-set.md) realises $T_3$ or $T_4$, and none of the 9,095 seven-point classes that are not absent by the classifier does (a scan with `CriticalTypes`).
- **Other $p$**: not worked out.

## Check

- [`scripts/thm211_check.py`](../scripts/thm211_check.py) (standard library): the types of the central point of $K_5$; Lemma 1 on all triples with $D$ and $G$ in random frames with 10, 13 and 15 points and $k=2$ (283 triples, types computed from the definition); for $n=2^{20},\dots,2^{1000}$ the values of $k$, $\theta$, $E[Z]$ and the bound for $E[Z^2]/E[Z]^2-1$ with the inequalities of the proof (for $n=2^{60}$: $k=52$, $\theta=4.92$, $E[Z]=2^{20.8}$, the parts $2^{-47.4}$ and $2^{-0.5}$; for $n=2^{100}$: $2^{-85.8}$ and $2^{-63.9}$; for $n=2^{20}$ the constants of the range $i>i_0$ are not yet below 1; the second part is weak when $\theta$ is near $5.3$, where $E[Z]$ is smallest; in general $k^3=o(E[Z])$ takes effect from $e^{0.017k}$ alone only for $k$ of several hundred, but the actual values are small from $n=2^{30}$ on). Part 3 evaluates the bounds of the proof; it is not an independent test of the second moment; the functions $f$ and $h$ on $[2.6,5.3]$ (minima $0.0177$ and $0.6124$).
- Checked by a second AI session, not reviewed by a person. Verdict: correct; corrections of wording and constants (made), no gap. The referee went through Lemma 1 in every case (a loop at $x_0$ or $r$, $x_0\in U$), recounted the prescribed arrows in every position of $r,r',x_0,x_0'$ (the exact losses are $2i$, $2i$ and $4i+2$), recomputed $\gamma_i$, all five rows of the table and the algebra with $h$, and confirmed the conditional law. Its own programs: Lemma 1 on all triples with $D$ and $G$ in random frames with 8 to 20 points and $k=1,2,3$ (342 triples, no failure); a Monte Carlo of $Z$: the mean agrees with the formula for $E[Z]$ (17.39 against 17.46 at $n=30$, $k=2$; 44.82 against 44.90 at $n=60$, $k=3$; 82.93 against 84.79 at $n=120$, $k=4$; at $n=40$ and $80$ the few runs are 8% and 28% above, read as noise), and the sample ratio $E[Z^2]/E[Z]^2$ is 1.27 at $n=120$, $k=4$, of which the term of Case II with the same $(S,r)$ explains about $0.11$. Not rechecked: the count of four types.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S211.S211_realised`, `S211_notMem_MLas`, `S211_notMem_MLd`, `S211_notMem_MLasA`, `K5_T3`, `K5_T4`, `lemma1` (`Maths/Statements/S211.lean`, `Maths/Random/S211*.lean`), at p = 1/2, the limit only; the triples restricted (x₀, r in a fixed set of 2^k points, S outside it), so the overlap cases r ∈ S' of Case I were not checked; Chebyshev instead of Chernoff. No error found. Only the standard axioms; the Lean statement was read by the author.
