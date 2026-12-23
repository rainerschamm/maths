# Theorem 228: Three 3-types whose first moment stays bounded: not realised at almost all sizes

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. The upper bound for the smallest types left unclassified after [Theorem 227](227-colouring-the-points-that-the-independent-set-misses.md); the method of [Theorem 209](209-a-critical-type.md). Not reviewed by a person. [Index and notation](README.md).*

Let $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $\frac12$. Logarithms are to base 2. Types are as in [Proposition 219](219-the-three-types-with-one-variable.md): $g_0=(0,\{0,1\})$, $g_1=(1,\{0,1\})$, $d_1=(1,\{0\})$, $e_0=(0,\{0\})$. Put $A=(0,\{g_0,d_1,e_0\})$ and

$$\tau_2=(0,\{A,(0,\{g_0\})\}),\qquad\tau_2'=(0,\{A,(1,\{g_0\})\}),\qquad\tau_2''=(1,\{A,(0,\{g_0\})\}).$$

So a point of type $\tau_2$ has the colour 0, and its successors are of two kinds, both occurring: points of colour 0 that see exactly the 1-types $g_0,d_1,e_0$, and points of colour 0 that see only points of type $g_0$. In $\tau_2'$ the second kind has the colour 1; in $\tau_2''$ the point itself has the colour 1. These three normal forms are the unclassified types with two 2-types and the fewest 1-types after Theorems 220 to 227. Theorem 220 leaves them open, with $(\Delta,\lambda)=(0,\frac38)$, $(1,\frac12)$ and $(0,\frac14)$. $\tau_2$ is $t_0$ of [Theorem 222](222-the-smallest-open-type-is-realised.md) with one more kind of successor. $\hat\tau$ is the formula of depth 3 with one variable that holds at a point iff the point has the type $\tau$. $ML^d$ and $ML^{as}_A$ are as in [Proposition 96](096-almost-sure-logics-along-sizes.md).

For a valuation let $D$ be the set of the points of colour 1, and $E$ the set of the points outside $D$ that have no arrow into $D$. Let $H$ be the event that for all points $r,c$ (equal or not) some point $v$ has $r\to v\to c$.

**Theorem 228.** (a) *(Structure.)* $P(H)\ge1-n^2(3/4)^{n-2}$. Suppose that on a frame in $H$ a point $r$ has one of the three types under some valuation. Then $D\neq\emptyset$ and no point of $D$ has an arrow to a point of $D$ (loops included). Moreover:

- for $\tau_2$: $r\in E$ and $r\not\to r$; some $y\in E\setminus\{r\}$ has $r\to y$ and no arrow into $E$; every successor of $r$ in $E$ has no arrow into $E$; every successor of $r$ outside $D\cup E$ has an arrow into $E$;
- for $\tau_2'$: $r\notin D\cup E$, $r\not\to r$, and $r$ has no arrow into $E$; some $y\in D$ has $r\to y$; every successor of $r$ in $D$ has no arrow into $E$; every successor of $r$ outside $D\cup E$ has an arrow into $E$;
- for $\tau_2''$: $r\in D$; some $y\in E$ has $r\to y$ and no arrow into $E$; every successor of $r$ in $E$ has no arrow into $E$; every successor of $r$ outside $D\cup E$ has an arrow into $E$.

(b) *(First moment.)* The probability $p_n(\tau)$ that $\mathcal G_n$ has a valuation and a point of type $\tau$ is at most $n^2(3/4)^{n-2}+\sum_{k\ge1}\sum_me^\tau_{k,m}(n)$, where, with $\beta_m=1-2^{-m-1}$:

$$e^{\tau_2}_{k,m}=\binom nk(n-k)(n-k-1)\,2^{-k^2-2k-4}\binom{n-k-2}{m-2}2^{-k(m-2)}(1-2^{-k})^{n-k-m}\Big(\frac{1+2^{-m}}4\Big)^{m-2}\beta_m^{\,n-k-m}\quad(m\ge2),$$

$$e^{\tau_2'}_{k,m}=\binom nk\,k(n-k)\,2^{-k^2-2}\Big(\frac{1+2^{-m}}2\Big)^{k-1}4^{-m}\binom{n-k-1}m2^{-km}(1-2^{-k})^{n-k-1-m}\beta_m^{\,n-k-1-m}\quad(m\ge0),$$

$$e^{\tau_2''}_{k,m}=\binom nk\,k(n-k)\,2^{-k^2-k-1}\,2^{-m}\Big(\frac{1+2^{-m}}2\Big)^{m-1}\binom{n-k-1}{m-1}2^{-k(m-1)}(1-2^{-k})^{n-k-m}\beta_m^{\,n-k-m}\quad(m\ge1).$$

(c) *(Sizes.)* Let $S^\tau(n)=\sum_{k,m}e^\tau_{k,m}(n)$ and $\theta_k=n2^{-k}/k$. For each of the three types:

- $S^\tau(n)$ is bounded: $\sup_nS^\tau(n)<\infty$;
- along the sizes $n_k=\lceil2\sqrt2\,k2^k\rceil$, $S^\tau(n_k)\le C\sqrt k\,e^{-0.107k}$;
- $S^\tau(n)\to0$ as $n\to\infty$ outside the set $W=\bigcup_k\{n:|n2^{-k}/k-2|<5\sqrt{\ln k/k}\}$, which has density 0.

(d) *(The logics.)* $\neg\hat\tau\in ML^d$ and $\neg\hat\tau\in ML^{as}_A$ for $A=\{n_k\}$. On the other hand $\neg\hat\tau\notin ML^r\oplus\kappa$: at depth 3 with one variable $ML^r\oplus\kappa$ is the logic $L$ of Conjecture 4.5, and $\tau$ occurs on simple frames of every size from 6 non-central points on ([Theorem 225](225-l-at-depth-three-with-one-variable.md); $\tau$ is neither a kernel type nor a complete type).

**Corollary (frames).** Let $\mathcal F$ be a finite frame with a central point on which some point has the type $\tau$ under some valuation. Then the probability that $\mathcal G_n$ has an $\mathcal F$-partition is at most $p_n(\tau)$. So it tends to 0 along $n_k$ and along every sequence of sizes outside $W$, and $\mathcal F$ is not present. (A partition is an onto p-morphism, and p-morphisms preserve types.) None of the three types is in `thesis/depth-three-known-types.txt`, so no frame listed there as not absent realises one, as must be.

What is not shown: whether $p_n(\tau)\to0$ also inside $W$. There $S^\tau$ is of order 1 (see the remarks), so the answer needs a second moment at the precision of a Poisson limit. If $\limsup p_n(\tau)>0$, then $\neg\hat\tau$ has no limiting probability and lies in $ML^d\setminus ML^{as}$. If $p_n(\tau)\to0$, then $\neg\hat\tau\in ML^{as}\setminus L$. (*Added 11 December 2026:* answered by Theorems [229](229-the-bounded-type-is-realised-with-positive-probability.md) and [231](231-the-siblings-of-the-bounded-type.md): for all three types $\liminf_kp_{n^*_k}(\tau)\ge0.0725$, so $\neg\hat\tau\in ML^d\setminus ML^{as}$; frames that are not absent: Theorems [230](230-frames-that-realise-the-bounded-type.md) and 231.)

## Proof of (a)

$P(\neg H)$: for fixed $r,c$ the $n-2$ points $v\ne r,c$ give independent pairs of arrows $r\to v$, $v\to c$, each pair present with probability $\frac14$. So no such $v$ exists with probability at most $(3/4)^{n-2}$; take the union over the $n^2$ pairs.

On $H$, every point $c$ is a successor of a successor of $r$. So the 1-type of $c$ is one of the 1-types that successors of $r$ see. In all three types these lie among $g_0,d_1,e_0$. Hence every point has a successor, and every point of colour 1 has the 1-type $d_1$: it sees only colour 0, so it has no arrow into $D$. A point outside $D$ has the colour 0. It has the 1-type $e_0$ iff it has no arrow into $D$, that is, iff it lies in $E$; otherwise it has the 1-type $g_0$. The 2-type $A$ contains $d_1$, so $D\ne\emptyset$.

*$\tau_2$.* All successors of $r$ have the colour 0, so $r$ has no arrow into $D$ and $r\in E$. If $r\to r$, then $r$ would be a successor of itself with 2-type $A$ or $(0,\{g_0\})$. But $r$ sees no point of type $d_1$, which rules out $A$, and it sees its successor of 2-type $(0,\{g_0\})$, which is of type $e_0$ since it sees only colour 0, which rules out $(0,\{g_0\})$. So $r\not\to r$. Let $y$ be a successor of 2-type $(0,\{g_0\})$. It sees only points of type $g_0$, so it has no arrow into $D$ or into $E$. Hence $y\in E$, and $y\ne r$ since $r\not\to r$. A successor $v$ of $r$ in $E$ sees no point of type $d_1$, so its 2-type is $(0,\{g_0\})$ and it has no arrow into $E$. A successor $v$ of $r$ outside $D\cup E$ has an arrow into $D$, so it sees $d_1$. Its 2-type is then $A$, so it sees $e_0$, that is, it has an arrow into $E$.

*$\tau_2'$.* Let $y$ be a successor of 2-type $(1,\{g_0\})$. It has the colour 1, so $y\in D$, and it sees only $g_0$, so it has no arrow into $E$. The same holds for every successor of $r$ in $D$. Since $r\to y\in D$, $r\notin E$; and $r\notin D$, as $r$ has the colour 0. A successor of $r$ in $E$ would have the colour 0 and see no $d_1$, so it would have neither of the two 2-types; hence $r$ has no arrow into $E$. If $r\to r$, then $r$ would have the 2-type $A$ and see a point of type $e_0$, which is impossible. A successor of $r$ outside $D\cup E$ has the 2-type $A$, as for $\tau_2$.

*$\tau_2''$.* $r$ has the colour 1, so $r\in D$. Then $y$ and the two kinds of successors are as for $\tau_2$. **Q.E.D.**

## Proof of (b)

By (a), outside $\neg H$ the event $\mathcal E^\tau_{D,r,y}$ of (a) holds for the set $D$ of the colour-1 points, for $r$, and for a suitable $y$. We compute $P(\mathcal E^\tau_{D,r,y})$ for fixed $D$ (with $|D|=k$), $r$ and $y$. First condition on the arrows into $D$ from the points outside $D\cup\{r\}$. Together with the position of $r$ (in $E$ for $\tau_2$, where its arrows into $D$ are prescribed absent; outside $E$ for $\tau_2'$, since $r\to y$; in $D$ for $\tau_2''$) these decide $E$, and given them the other arrows are still fair coins. In particular, for $\tau_2'$ the arrows from $r$ into $D$ stay fair coins.

*$\tau_2$* ($r,y\notin D$, $r\ne y$). The arrows inside $D$ are absent ($k^2$ arrows). So are the arrows from $r$ and from $y$ into $D$ ($2k$ arrows; this puts $r,y$ into $E$). Each of the other $n-k-2$ points lies in $E$ with probability $2^{-k}$, independently; let $m=|E|$. Given the arrows into $D$, the remaining conditions are as follows.
- $r\not\to r$, $r\to y$, $y\not\to y$, $y\not\to r$: probability $2^{-4}$.
- For each $v\in E\setminus\{r,y\}$: $y\not\to v$, and $r\not\to v$ or $v$ has no arrow into $E$. Probability $\frac12(\frac12+\frac122^{-m})=\frac{1+2^{-m}}4$.
- For each $v\notin D\cup E$: $r\not\to v$ or $v$ has an arrow into $E$. Probability $1-2^{-m-1}=\beta_m$.

These conditions concern different arrows: the arrows $r\to v$ and $y\to v$, and for each $v\notin D$ its own arrows into $E$. Multiplying and summing over $m$ and over the $\binom nk(n-k)(n-k-1)$ triples gives $e^{\tau_2}_{k,m}$.

*$\tau_2'$* ($y\in D$, $r\notin D$). The conditions are:
- no arrows inside $D$ ($2^{-k^2}$);
- $r\to y$ and $r\not\to r$ ($2^{-2}$);
- each of the $n-k-1$ points outside $D\cup\{r\}$ lies in $E$ with probability $2^{-k}$;
- $y$ has no arrow into $E$ ($2^{-m}$), and $r$ has no arrow into $E$ ($2^{-m}$);
- each $d\in D\setminus\{y\}$ has $r\not\to d$ or no arrow into $E$ (probability $\frac{1+2^{-m}}2$);
- each $v\notin D\cup E\cup\{r\}$ has $r\not\to v$ or an arrow into $E$ (probability $\beta_m$).

There are $\binom nkk(n-k)$ triples.

*$\tau_2''$* ($r\in D$, $y\notin D$). The conditions are:
- no arrows inside $D$ ($2^{-k^2}$);
- $y$ has no arrow into $D$ ($2^{-k}$), and $r\to y$ ($\frac12$);
- each of the other $n-k-1$ points outside $D$ lies in $E$ with probability $2^{-k}$, so that $|E|=m$;
- $y$ has no arrow into $E$ ($2^{-m}$);
- each $v\in E\setminus\{y\}$ has $r\not\to v$ or no arrow into $E$;
- each $v\notin D\cup E$ has $r\not\to v$ or an arrow into $E$.

There are $\binom nkk(n-k)$ triples. **Q.E.D.**

## Proof of (c)

Write $u=n2^{-k}$, $\theta=\theta_k=u/k$ and $a=n2^{-m}$. Note that $\theta_k/\theta_{k+1}=2(k+1)/k>2$. In all three cases

$$e^\tau_{k,m}\le c\cdot\frac{u^k}{k!}\cdot w\cdot\frac{(u/4)^j}{j!}\cdot(1-2^{-k})^{n-k-m}\cdot\beta_m^{\,n-k-m-1}\cdot\gamma,\tag{1}$$

with the following values.
- $\tau_2$: $(w,j,c)=(u^2,m-2,2^{-4})$.
- $\tau_2'$: $(w,j,c)=(2ku,m,2^{-1})$ (the exponent of $1-2^{-k}$ is $n-k-1-m$ there; $c=2^{-1}$ absorbs the difference).
- $\tau_2''$: $(w,j,c)=(ku,m-1,2^{-2})$.

Here $\gamma=(1+2^{-m})^{j}\le e^{m2^{-m}}\le e^{1/2}$ for $\tau_2,\tau_2''$, and $\gamma=(1+2^{-m})^{k-1}$ for $\tau_2'$. (1) uses $\binom nk2^{-k^2}\le u^k/k!$, $(n-k)2^{-k}\le u$ and $\binom Nj2^{-kj}\le u^j/j!$ for $N\le n$. For $\tau_2'$, $\gamma\beta_m^{\,n-k-m-1}\le\exp(k2^{-m}-(n-k-m-1)2^{-m-1})\le1$ once $n\ge4k+2m+2$; for $m>n/4$ the term is negligible anyway, by the last bullet of step 4.

*Step 1: the sum over $m$ without the factor $\beta_m$.* Drop the factor $\beta_m$ (keeping it against $\gamma$ for $\tau_2'$). The binomial theorem then gives

$$\sum_m\binom Nj(2^{-k}/4)^j(1-2^{-k})^{N-j}=(1-\tfrac342^{-k})^N\le e^{-3N2^{-k}/4},$$

so $\sum_me^\tau_{k,m}\le C\,k^2u^{k+1}(1+u)e^{-3u/4}/k!$.
- *$k<\frac12\log n$:* $u\ge\sqrt n$, and the sum over these $k$ is at most $n^{\log n}e^{-\frac34\sqrt n}\to0$.
- *$\theta\ge3.5$:* $u^k/k!\le(e\theta)^k$, so the bound is at most $Ck^4\theta^2e^{-k(3\theta/4-1-\ln\theta)}$. Here $3\theta/4-1-\ln\theta\ge0.37$ and grows with $\theta$, so this is at most $Ck^4e^{-0.3k}$. Summed over $k\ge\frac12\log n$ it tends to 0.
- *$k\ge\log n+1$:* $u\le\frac12$, and the sum over these $k$ is at most $C\sum_{k\ge\log n}k^2 2^{-k}/k!\to0$.

So only the $k$ with $\theta_k<3.5$ and $\log n-\log\log n-3\le k\le\log n+1$ remain. There are $O(\log\log n)$ of them, and for each, $u\le3.5k$.

*Step 2: small $m$.* If $m\le\log n-3\log\log n$, then $a\ge(\log n)^3$. Since $n-k-m-1\ge n/2$, $\beta_m^{\,n-k-m-1}\le e^{-a/4}\le e^{-(\log n)^3/4}$; for $\tau_2'$, $\gamma\beta_m^{\,n-k-m-1}\le\exp(-2^{-m}(\frac{n-k-m-1}2-k))\le e^{-a/5}$. The rest, summed over $m$ by Step 1, is at most $Ck^2u^{k+2}/k!\le Ck^4(3.5e)^{k}\le n^{4}$. So these terms tend to 0.

*Step 3: large $m$.* Suppose $j\ge2k$. For $m\le\sqrt n$ we have $(1-2^{-k})^{n-k-m}\le e^{-u+1}$, since $(k+m)2^{-k}\le(k+\sqrt n)\,3.5k/n\le1$. The ratio of consecutive terms $(u/4)^j/j!$ is at most $u/(8k)<\frac12$, so
$$\sum_{j\ge2k}\frac{(u/4)^j}{j!}\le2\frac{(u/4)^{2k}}{(2k)!}\le2\Big(\frac{e\theta}8\Big)^{2k}.$$
With $u^k/k!\le(e\theta)^k$ the exponent is $k(1+\ln\theta-\theta)+2k(1+\ln\frac\theta8)=k(3+3\ln\theta-\theta-6\ln2)$. This is largest at $\theta=3$, where it is $-0.86k$; so these terms are at most $Ck^4e^{-0.86k}$. For $m>\sqrt n$, $(u/4)^j/j!\le(eu/4j)^j\le n^{-\sqrt n/3}$.

*Step 4: the estimate (E).* Let $\log n-3\log\log n<m$ and $j<2k$. Then $j\ge k/2$, and $(k+m+1)2^{-k}\le1$, so $(1-2^{-k})^{n-k-m}\le e^{1-u}$. By Stirling, $u^k/k!\le(e\theta)^k/\sqrt{2\pi k}$ and $(u/4)^j/j!\le(eu/4j)^j/\sqrt{2\pi j}$. Write $j=k+\delta$. Since $j\ln(j/k)\ge j-k$,
$$k(1+\ln\theta)+j\Big(1+\ln\frac{\theta k}{4j}\Big)-\theta k\ \le\ 2k\,g(\theta)+\delta\ln\frac\theta4,\qquad g(\theta)=1+\ln\frac\theta2-\frac\theta2,$$
the exponent of Theorem 209, doubled. Next, $a=n2^{-m}=\theta k\,2^{k-m}$ gives $4^{-\delta}=4^{m-j}a^2/(\theta k)^2$, and $c\,w\,4^{m-j}/(\theta k)^2$ is $1$, $1/(2\theta)$ or $1/\theta$ for the three types. With $\beta_m^{\,n-k-m-1}\le e^{-a/4}$ (and, for $\tau_2'$, $\gamma\le\exp(k(\log n)^3/n)\le e$):
$$e^\tau_{k,m}\ \le\ \frac{C}{\min(\theta,1)}\,e^{2k\,g(\theta)}\,\theta^{\,j-k}\,\frac{a^2e^{-a/4}}{\sqrt{kj}}.\tag{E}$$
Also $\theta^{\,m-k}=(\theta k/a)^{\log\theta}$, and $a$ runs through the geometric sequence $n2^{-m}$.
- *If $\frac12\le\theta<3.5$:* the exponent $2-\log\theta$ lies in $[0.19,3]$, so $\sum_ma^{2-\log\theta}e^{-a/4}\le C$. Hence
$$\sum_me^\tau_{k,m}\ \le\ C\,e^{2k\,g(\theta)}\,k^{\log\theta-1}.\tag{2}$$
- *If $\theta<\frac12$:* $\theta k=u\ge\frac12$ gives $(\theta k)^{\log\theta}\le1/\theta\le2k$. Moreover $\sum_ma^\beta e^{-a/4}\le C(4\beta)^\beta$ with $\beta=2-\log\theta\le3+\log k$, and $g(\theta)\le g(\frac12)<-0.63$, so $e^{2kg(\theta)}\le e^{-1.27k}$. With the factors $\theta^{j-m}$ and $1/\min(\theta,1)$ these terms are at most $Ck^3(4\beta)^\beta e^{-1.27k}$, which tends to 0.

The check script verifies (E) term by term on a grid of $n$ up to $2^{650}$.

*Conclusions.* At most three $k$ have $\frac12\le\theta_k<3.5$, and by Steps 1 to 4 all other terms tend to 0.
- *Bounded.* For $\theta\le2$, (2) is at most $C$. For $2\le\theta<3.5$, write $x=\theta-2$. Then $\log\theta-1\le x/(2\ln2)$, and $g(\theta)\le-x^2/24.5$ (as $g''=-\theta^{-2}\le-1/12.25$ there). So the exponent in (2) is at most $x\ln k/(2\ln2)-2kx^2/24.5\le\frac{24.5(\ln k)^2}{32(\ln2)^2k}\to0$.
- *At $n_k$.* We have $\theta_k\in[2\sqrt2,2\sqrt2+2^{-k}]$, $\theta_{k+1}<\sqrt2$, $\theta_{k+2}<0.71$, $\theta_{k-1}>5.6$ and $\theta_{k+3}<\frac12$. Since $g$ increases on $(0,2]$ and decreases after, the largest of the exponents $2g$ is $2g(\sqrt2)=-0.1074$. With $k^{\log\theta-1}\le\sqrt k$ this gives the bound.
- *Outside $W$.* If $\frac12\le\theta<1.5$, then $g(\theta)\le g(1.5)<-0.037$. If $1.5\le\theta<3.5$ and $|\theta-2|\ge5\sqrt{\ln k/k}$, then $2k\,g(\theta)\le-50\ln k/24.5<-2.04\ln k$, and (2) is at most $Ck^{0.81-2.04}\to0$. These $k$ tend to infinity with $n$.
- *Density of $W$.* $W$ has density 0 by the argument of Theorem 209(c), with $\delta_k=5\sqrt{\ln k/k}$.

**Q.E.D.**

## Proof of (d)

A frame validates $\neg\hat\tau$ iff no point has the type $\tau$ under any valuation. So $P_n(\neg\hat\tau)=1-p_n(\tau)$, which tends to 1 along $n_k$ and outside $W$ by (b) and (c). Theorem 225 shows that every normal form other than the two kernel types and the two complete types, and their exchanges, occurs on simple frames of every size, which validate $ML^r\oplus\kappa$. The three types here are none of those. **Q.E.D.**

## Remarks

- **The first moment stays of order 1.** By (E) the exponent is $2k\,g(\theta)$, twice that of $T_2$ in Theorem 209 and largest at $\theta=2$. There the factor $\theta^{\,m-k}=(2k/a)$ cancels the polynomial factors exactly. For $T_2$ the first moment grows like $\sqrt k$ at $\theta=2$, and Theorem 213 shows that $T_2$ is then almost surely realised. Here it stays bounded. The reason is the successors of $r$ outside $E$: they must see $E$, which forces $|E|\ge\log n-O(1)$, while $y$ and $r$ must each avoid $E$ at a cost of $2^{-|E|}$. So $|E|$, whose mean is $u=2k$, must instead be about $\log n\approx k$.
- **Numerically,** the largest value of $S^{\tau_2}$ over a period of $\log n$ (found by searching near $\theta_k=2$, since the window has width about $1/\sqrt k$ in $\log n$) is $2^{-2.379}$, $2^{-2.269}$ and $2^{-2.164}$ near $n=2^{20},2^{80},2^{640}$. The computation in logarithms of the exponent's leading form gives about $2^{-2.124}\approx0.229$ for $n$ between $2^{10^6}$ and $2^{10^8}$. The siblings are close: $2^{-2.197}$ and $2^{-2.185}$ near $2^{640}$; the referee's leading-form computation gives about $2^{-2.123}$ for all three at $k=10^6$ and $10^7$. So probably $\limsup p_n(\tau)\le0.23$, but only boundedness is proved. The smallest value over a period is $2^{-110}$ near $2^{640}$.
- **What a Poisson limit would give.** Different sets $D$ need disjoint deviations of their sets $E$, and replacing one point of $D$ brings about $\log n$ new points into $E$. So the configurations should not cluster. If $Y$, the number of triples, is asymptotically Poisson in the window, then $\limsup p_n(\tau_2)\approx1-e^{-0.229}\approx0.20$ and $\liminf p_n(\tau_2)=0$. Then $\neg\hat\tau_2$ would have no limiting probability, and its probability of validity would stay in about $[0.8,1]$. This is the formula version of the six frames of [Corollary 94](094-no-limit-below-one.md), whose upper limit is $0.086$ by the Poisson limit of Theorems [159](159-upper-limit-below-one.md) and [161](161-poisson-limit.md).
- **The finite frame property.** By the corollary no frame realising one of these types is present. If $\limsup p_n(\tau)>0$, a frame read off the configuration, as $\mathcal F_2$ was in [Theorem 214](214-an-oscillating-frame-for-the-critical-type.md), should oscillate. If instead every frame realising $\tau$ were absent while $\limsup p_n(\tau)>0$, then $\tau$ would be a counterexample. So these types are the first among the unclassified ones whose status hangs on a second moment of order 1 rather than on an exponent.

## Check

- [`scripts/thm228_check.py`](../scripts/thm228_check.py) (standard library, about 35 seconds).
  - (a) by brute force for every valuation and every point of one of the three types. This covers all frames with 3 and 4 points and 23,000 random frames with 5 and 6 points; 7,671 of them lie in $H$ (149, 414 and 1,079 occurrences).
  - The exact sums of (b) in logarithms, for $n$ from $2^{20}$ to $2^{650}$, with the largest value over a period (searched near $\theta_k=2$) and the smallest.
  - The estimate (E) term by term on that grid, in its range.
  - The bound at $n_k$: $2^{-9.1}$, $2^{-36.3}$ and $2^{-131.3}$ for $k=50$, $200$ and $800$ for $\tau_2$, with the siblings within $0.6$.
- The value $2^{-2.124}$ comes from a scratch program that evaluates the leading form for $n$ up to $2^{10^8}$; it was not kept.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with minor corrections (made): the conditioning in (b) for $\tau_2'$ (the arrows from $r$ into $D$); the constants $c\,w\,4^{m-j}/(\theta k)^2$ and $c=2^{-1}$ for $\tau_2'$; the factor $\gamma$ for $\tau_2'$ in Steps 2 and 4; Step 1 for small $u$; the case $\theta<\frac12$ ($g(\frac12)<-0.63$); the peak values, which a grid of 50 points per period had missed (the script now searches near $\theta_k=2$); wording. The referee derived the three formulas by hand and checked them as exact rationals against brute force over all frames with 4 and 5 points for fixed $(D,r,y)$ and $k=1,2,3$ (15 cases), compared the script's sums with exact rationals at $n=40,100$, checked Steps 1 to 4 line by line, tested (E) with its own code for $n$ up to $2^{10^7}$ (the ratio stays below about $0.16$), confirmed that none of the types is a kernel or complete type or in the lists of known types, and recomputed the limit of the peak ($2^{-2.123}$).
- *Lean: verified for τ₂ (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S228a`, `S228b`, `S228c`, `S228d_MLd` (`Maths/Statements/S228.lean`, `Maths/Random/S228*.lean`), at p = 1/2, the limit only; the exact first moment e^(τ₂) confirmed. **Not verified:** the siblings τ₂′, τ₂″, the bound along ⌈2√2k2^k⌉, ¬τ̂ ∉ ML^r ⊕ κ. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean (21 December 2026)*: now also for the siblings τ₂′, τ₂″, `Modal.S231.S231_228a'`, `S231_228a''`, `S231_228b'`, `S231_228b''`, `S231_228c'`, `S231_228c''`, `S231_MLd'`, `S231_MLd''` (`Maths/Random/S231{Prob,Sum,First}.lean`): the structure lemmas, the exact first moments (the formulae here confirmed) and ¬τ̂ ∈ ML^d, the limit only. Only the standard axioms; the Lean statement was read by the author.
- *Lean: a corollary of Theorem 225 (23 December 2026)*, `Modal.S225Cor` (`Maths/Statements/S225Cor.lean`): the formula of τ₂ is in ML^d and not in L (`S225Cor_tau2`). By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
