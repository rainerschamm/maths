# Theorem 233: Two more types without $g_1$ are realised by random frames at all sizes

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. Two of the three types without $g_1$ that [Theorem 232](232-three-more-types-without-g1.md) leaves open. The second moment of [Theorem 229](229-the-bounded-type-is-realised-with-positive-probability.md), with a first moment that is exponentially large, so every loss that is polynomial in $\log n$ is paid. Not reviewed by a person. [Index and notation](README.md).*

Let $p=\frac12$, logarithms to base 2, types as in [Proposition 219](219-the-three-types-with-one-variable.md), and $A=(0,\{g_0,d_1,e_0\})$. The six unclassified normal forms without $g_1$ that Theorem 232 does not settle are $\tau_2,\tau_2',\tau_2''$ (Theorems 228 to 231, classified) and

$$\psi_1=(0,\{A,(0,\{g_0\}),(1,\{g_0,e_0\})\}),\qquad\psi_2=(0,\{A,(1,\{g_0,e_0\}),(1,\{g_0\})\}),$$
$$\psi_3=(0,\{A,(0,\{g_0,e_0\}),(0,\{g_0\}),(1,\{g_0,e_0\}),(1,\{g_0\})\}).$$

For a valuation:
- $D$ is the set of the points of colour 1;
- $E$ is the set of the points outside $D$ with no arrow into $D$;
- $T$ is the rest.

$p_n(\tau)$ is the probability that $\mathcal G_n$ has a valuation and a point of type $\tau$. Put $g(\theta)=1+\ln\frac\theta2-\frac\theta2$.

**Theorem 233.** $p_n(\psi_1)\to1$ and $p_n(\psi_2)\to1$.

**Corollary.** For $i=1,2$, $P_n(\neg\hat\psi_i)\to0$. So $\neg\hat\psi_i$ is in none of the logics $ML^{as}$, $ML^d$, $ML^{as}_A$ ($A$ infinite). Finite frames that are not absent and realise $\psi_i$, so that $\psi_i$ is not a counterexample to the finite frame property, are given in [Theorem 234](234-frames-for-the-two-types-realised-at-all-sizes.md).

## The configurations

Let $n$ be large and let $k$ be the integer with
$$\theta=\frac{n2^{-k}}k\in[1.2,\,2.5).$$
It exists, since $\theta_{k}/\theta_{k+1}=2(k+1)/k\le2.08<2.5/1.2$ for $k\ge25$. Put $u=n2^{-k}=\theta k$, so $1.2k\le u<2.5k$, and
$$m_1=\lceil\log n+\log k\rceil,\qquad a=n2^{-m}\ \text{ for }m=|E|.$$
So $a\le1/k$ when $|E|\ge m_1$, and $m_1=k+O(\log k)$.

A configuration is a triple $\tau=(D,r,y)$ with $|D|=k$, $r\notin D$, and:
- for $\psi_1$: $y\notin D$, $y\ne r$;
- for $\psi_2$: $y\in D$.

Here $E=E_D$ and $T=T_D$ depend only on $D$. Consider the conditions:
- (C1) no point of $D$ has an arrow into $D$ (loops included);
- (P) for $\psi_1$: $y$ has no arrow into $D$, and $r$ has an arrow into $D$ (so $y\in E$, $r\in T$); for $\psi_2$: $r\to y$ (so $r\in T$);
- (C3) for $\psi_1$: $r\to y$, and $y$ has no arrow into $E$; for $\psi_2$: $y$ and $r$ have no arrow into $E$, and $r\not\to r$;
- (C4) for $\psi_1$ only: every $v\in E\setminus\{y\}$ with $r\to v$ has no arrow into $E$;
- (W) $m_1\le|E|\le3k$;
- (C5) every $v\in T\setminus\{r\}$ has an arrow into $E$;
- (C6) for $\psi_1$: every $d\in D$ with $r\to d$ has an arrow into $E$; for $\psi_2$: some $d\in D$ with $r\to d$ has an arrow into $E$;
- (G) every point has an arrow into $T$, and $r$ has an arrow into $T\setminus\{r\}$.

Let $Y_0$ count the configurations with (C1), (P), (C3), (C4) and (W), and $Z^*$ those that also satisfy (C5), (C6) and (G). (C1), (P), (C3) and (C4) say that the arrows into $D$ form a given pattern and that certain points *miss* $E$; (C5), (C6) and (G) say that certain points *see* a set. As in Theorem 229, the conditions of the second kind are left out of the second moment and restored afterwards. Here this is cheap: (W) makes $E$ large enough that almost no point misses it.

**Lemma 1.** *If $\tau$ satisfies (C1), (P), (C3)–(C6) and (G), then $r$ has the type $\psi_1$ (resp. $\psi_2$) under the valuation true exactly on $D$.*

*Proof.* The 1-types are as in Lemma 1 of Theorem 229:
- every point has a successor in $T$, of colour 0, by (G);
- a point of $D$ has the colour 1 and no arrow into $D$ (C1): type $d_1$;
- a point of $E$ has the colour 0 and no arrow into $D$: type $e_0$;
- a point of $T$ has the colour 0, an arrow into $D$ and one into $T$: type $g_0$.

$r$ has the colour 0 and lies in $T$ by (P).

*$\psi_1$.* The successors of $r$:
- in $D$: they see $E$ (C6) and $T$, and not $D$ (C1), so their 2-type is $(1,\{g_0,e_0\})$; there is one by (P);
- in $E$: $y$ and the others miss $E$ ((C3), (C4)) and $D$, and see $T$, so their 2-type is $(0,\{g_0\})$; $y$ is one;
- in $T$: they see $D$ (definition of $T$), $E$ ((C5); for $r$ itself, if $r\to r$, through $y$) and $T$, so their 2-type is $A$; there is one by (G).

So the type of $r$ is $(0,\{A,(0,\{g_0\}),(1,\{g_0,e_0\})\})=\psi_1$.

*$\psi_2$.* The successors of $r$:
- in $D$: each has the 2-type $(1,\{g_0\})$ or $(1,\{g_0,e_0\})$, as it misses or sees $E$; $y$ has the first by (C3), and some successor has the second by (C6);
- in $E$: none, by (C3);
- in $T$: $r$ is not one ($r\not\to r$); the others have the 2-type $A$ as for $\psi_1$, and there is one by (G).

So the type of $r$ is $\psi_2$. **Q.E.D.**

## The first moment

**Lemma 2.** *$E[Y_0]=\sum_{m_1\le m\le3k}e_{k,m}$, where*
$$e^{\psi_1}_{k,m}=\binom nk(n-k)(n-k-1)\,2^{-k^2-k}(1-2^{-k})\binom{n-k-2}{m-1}2^{-k(m-1)}(1-2^{-k})^{n-k-1-m}\cdot2^{-1-m}\Big(\frac{1+2^{-m}}2\Big)^{m-1},$$
$$e^{\psi_2}_{k,m}=\binom nk\,k\,(n-k)\,2^{-k^2}\cdot\tfrac12\binom{n-k-1}m2^{-km}(1-2^{-k})^{n-k-1-m}\cdot4^{-m}\cdot\tfrac12.$$
*Moreover:*
- *(a) $\ln e_{k,m_1}\ge k\,(2g(\theta)+\ln2)-O(\log k)$, and $2g(\theta)+\ln2\ge0.47$ on $[1.2,2.5]$, so $E[Y_0]\ge e^{0.47k-O(\log k)}$;*
- *(b) $e_{k,m+1}\le0.7\,e_{k,m}$ for $m\ge k$, and $e_{k,m-1}\le5e_{k,m}$ for $2\le m\le m_1$ ($k$ large). Hence $\sum_{m\ge m_1-b}e_{k,m}\le C5^bE[Y_0]$ for every $b\ge0$.*

*Proof.* Fix $D$, $r$, $y$.
- *$\psi_1$.* (C1) and (P) prescribe the $k^2+k$ arrows inside $D$ and from $y$ into $D$ absent, and give $r$ an arrow into $D$: probability $2^{-k^2-k}(1-2^{-k})$. Each of the other $n-k-2$ points outside $D$ lies in $E$ with probability $2^{-k}$, independently, and $|E|=m$ means that $m-1$ of them do. Given the arrows into $D$, $E$ is fixed, and (C3), (C4) concern the arrows with heads in $E$: $r\to y$ ($\frac12$); the $m$ arrows from $y$ into $E$ ($2^{-m}$); and for each $v\in E\setminus\{y\}$, $r\to v$ and the $m$ arrows from $v$ into $E$, which fail together with probability $\frac12(1-2^{-m})$. These are different arrows.
- *$\psi_2$.* (C1) and (P): $2^{-k^2}\cdot\frac12$. Each of the other $n-k-1$ points outside $D$ lies in $E$ with probability $2^{-k}$. Given $E$, (C3): $2^{-m}$ for $y$, $2^{-m}$ for $r$ (whose arrows into $E$ are not prescribed by (P)), and $\frac12$ for $r\not\to r$ ($r\notin E$).

(a) For $m\le3k$: $\binom nk2^{-k^2}=(1+o(1))u^k/k!$, $\binom{N}{j}2^{-kj}=(1+o(1))u^j/j!$ for $N=n-O(k)$ and $j\le3k$, and $(1-2^{-k})^{n-O(k)}=(1+o(1))e^{-u}$. So, up to factors $1+o(1)$,
$$e^{\psi_1}_{k,m}=\frac{u^k}{k!}\cdot\frac{u^me^{-u}}{m!}\cdot m\,n4^{-m},\qquad e^{\psi_2}_{k,m}=\frac{u^k}{k!}\cdot\frac{u^me^{-u}}{m!}\cdot\frac k4\,n4^{-m}.$$
At $m=m_1=k+\delta$ with $\delta=\log(\theta k)+\log k+O(1)$, Stirling gives $\ln(u^k/k!)=k(1+\ln\theta)-O(\log k)$ and $\ln(u^me^{-u}/m!)=m(1+\ln\frac um)-u-O(\log k)=k(1+\ln\theta-\theta)-O(\log k)$. Also $n4^{-m_1}=a^2/n$ with $a\in(\frac1{2k},\frac1k]$ and $\ln n=k\ln2+O(\log k)$. Adding up, $\ln e_{k,m_1}=k(2+2\ln\theta-\theta-\ln2)-O(\log k)=k(2g(\theta)+\ln2)-O(\log k)$. The function $2g(\theta)+\ln2$ is concave with its maximum $\ln2$ at $\theta=2$; at the ends it is $0.471$ ($\theta=1.2$) and $0.639$ ($\theta=2.5$).

(b) The exact ratio $e_{k,m+1}/e_{k,m}$ is $\frac{(n-k-1-m)2^{-k}}{m(1-2^{-k})}\cdot\frac14\cdot(1+O(m2^{-m}))$ for $\psi_1$, and the same with $m+1$ in place of $m$ for $\psi_2$. For $m\ge k$ this is at most $(1+o(1))\frac{u}{4k}<0.7$. Conversely, for all $2\le m\le m_1$, $e_{k,m-1}/e_{k,m}$ is at most $(1+o(1))\frac{4m}{u}$ times a correction $(1+2^{1-m})^{m-2}\le e^{1/2}$ that matters only for bounded $m$, where $m/u$ is tiny. So it is at most $(1+o(1))\frac{4m_1}{1.2k}$, which tends to at most $4/1.2<3.4$, since $m_1=k+O(\log k)$, and it is below 5 for large $k$. (Numerically, over all $3\le m\le m_1$, the largest value is $4.56$ at $k=30$, $3.80$ at $k=100$ and $3.48$ at $k=400$, always near $m_1$.) **Q.E.D.**

## The second moment

**Lemma 3.** $E[Y_0^2]\le Ck^6E[Y_0]+(1+o(1))E[Y_0]^2$. *By Lemma 2(a), this is $(1+o(1))E[Y_0]^2$.*

$E[Y_0^2]=\sum_{\tau,\tau'}P(\mathcal E_\tau\cap\mathcal E_{\tau'})$, where $\mathcal E_\tau$ is (C1), (P), (C3), (C4) with (W). Let $\tau'=(D',r',y')$, $i=|D\cap D'|$, $l=k-i$, $E'=E_{D'}$, and $i_0=k-\lceil2\log k\rceil$. The cases are those of Lemma 3 of Theorem 229.

**(i) $D'=D$.** Then $E'=E$ and $m'=m$. Fix $\tau$ and condition on $\mathcal E_\tau$ and on all arrows into $D$. The arrows with heads outside $D$ are then independent fair coins, except those that (C3) and (C4) of $\tau$ constrain.

*$\psi_1$.* The constraints are: $r\to y$; $y$ misses $E$; and for each $v\in E\setminus\{y\}$ the event "$r\not\to v$ or $v$ misses $E$", independently over $v$. So each $v\in E\setminus\{y\}$ misses $E$ with conditional probability $2^{-m}/\frac{1+2^{-m}}2\le2^{1-m}$, independently. The point $r'$ lies in $T$ (by (P) for $\tau'$), so $r'\notin E$ and its arrows into $E$ are not constrained if $r'\ne r$.
- *$\tau'=\tau$*: this gives $E[Y_0]$.
- *$y'=y$, $r'\ne r$*: $\mathcal E_{\tau'}$ needs $r'\to y$ and, for each $v\in E\setminus\{y\}$, $r'\not\to v$ or $v$ misses $E$. The conditional probability is at most $\frac12(\frac12+2^{-m})^{m-1}\le C2^{-m}$. Summed over $r'$ this is at most $Cn2^{-m}=Ca\le C/k$.
- *$r'=r$, $y'\ne y$*: $y'\in E$ must miss $E$, with probability at most $2^{1-m}$. Summed over $y'$: $m2^{1-m}\to0$.
- *$r'\ne r$, $y'\ne y$*: both, at most $Cn\,m\,4^{-m}\to0$.

*$\psi_2$.* The constraints are: $y$ and $r$ miss $E$, and $r\not\to r$. The arrows from the points of $D\setminus\{y\}$, and from $r'\ne r$, into $E$ are free.
- *$y'=y$, $r'\ne r$*: $r'$ must miss $E$ and $r'\not\to r'$; at most $2^{-m-1}$. Summed: $a/2\le1/k$. (Drop $r'\to y$.)
- *$r'=r$, $y'\ne y$*: $y'$ must miss $E$: $k2^{-m}\to0$.
- *both different*: at most $k\,n\,4^{-m}\to0$.

So the pairs with $D'=D$ contribute at most $(1+O(1/k))E[Y_0]$.

**(ii) $i>i_0$, $D'\ne D$.** As in Theorem 229(ii). Suppose first that $r,y\notin D'\setminus D$, and put $B=(D'\setminus D)\cup(\{r',y'\}\setminus\{r,y\})$, so $|B|\le l+2$, and $E^B=E\setminus B$. Let $\mathcal E^B_\tau$ be (C1), (P), (C3), (C4) with $E^B$ in place of $E$, together with $m_1-|B|\le|E^B|\le3k$; it is implied by $\mathcal E_\tau$. Its arrows have their tails in $D$ or outside $B$, and their heads in $D\cup E^B$, or (for $\psi_2$) form the loop at $r$. Let $F$ be this part of $\mathcal E_{\tau'}$:
- no arrow from $D'\setminus D$ into $D'$, and none from $D\cap D'$ into $D'\setminus D$ ($l(2k-l)$ arrows);
- for $\psi_1$: no arrow from $y'$ into $D'$ if $y'\in B\setminus D$, and none into $D'\setminus D$ if $y'\in D\cup\{r,y\}$.

The arrows of $F$ have their tails in $B\setminus D$ or their heads in $D'\setminus D$, so they are disjoint from those of $\mathcal E^B_\tau$, and $P(\mathcal E_\tau\cap\mathcal E_{\tau'})\le P(\mathcal E^B_\tau)P(F)$. The other conditions of $\tau'$ are dropped, among them everything about $r'$.

*Summing over $\tau'$.* There are at most $(kn)^l$ sets $D'$, and $(kn)^l2^{-l(2k-l)}=(ku2^{l-k})^l\le(10k^42^{-k})^l$ for $l\le2\log k+1$. The point $r'$ has at most $n$ choices. The point $y'$ gives at most $n2^{-k}+(k+2)2^{-l}\le2u$ for $\psi_1$, and at most $k$ choices for $\psi_2$. So the sum of $P(F)$ over the $\tau'$ with a given $l\ge1$ is at most $2nu(10k^42^{-k})^l$, which is at most $Ck^6$ for $l=1$, using $n2^{-k}=u\le2.5k$.

*Summing over $\tau$.* $\sum_\tau P(\mathcal E^B_\tau)$ is the first moment on $n-|B\setminus D|$ points with the window lowered by $|B|$. By Lemma 2(b), and since removing points does not increase the terms by more than a factor $1+o(1)$, it is at most $C5^{|B|}E[Y_0]$.

Hence these pairs contribute at most $C\sum_{l\ge1}5^{l+2}\,2nu\,(10k^42^{-k})^l\,E[Y_0]\le Ck^6E[Y_0]$.

*If $r$ or $y$ lies in $D'\setminus D$*, there are fewer such $D'$, by a factor $l/n$. $F$ then loses the arrows from that point into $D\cap D'$, at most $i$ of them:
- for $y$ ($\psi_1$) they are already absent by (P);
- for $r$ they are dropped, since they meet the condition "$r$ has an arrow into $D$" (for $\psi_2$, if $y\in D\cap D'$ the pair is impossible, as $r\to y$).

Also the loop is shared: for $y$ ($\psi_1$) and for $r$ ($\psi_2$). With $r\in B$ the arrows of $\mathcal E^B_\tau$ need not have their tails outside $B$. But the arrows of $F$ with tail $r$ go into $D'$, while those of $\mathcal E^B_\tau$ with tail $r$ go to $y$, into $E^B$ and (for (P)) into $D$; once the arrows from $r$ into $D\cap D'$ are dropped, the two sets of arrows are disjoint. Since $2l\,2^i/n\le2l/u\le2$, the same bound holds up to a constant.

**(iii) $i\le i_0$.** Here $n2^{-2k+i}=u2^{-l}\le u/k^2\to0$. Write $S(\tau)=\{r,y\}$.

*Generic pairs.* These are the pairs with:
- $r\notin D'$ and $r'\notin D$;
- for $\psi_1$, $y\notin D'$ and $y'\notin D$;
- for $\psi_2$, $y\ne y'$;
- $S(\tau)\cap S(\tau')=\emptyset$.

Condition on all arrows into $D\cup D'$ (the patterns). They decide $E$ and $E'$. The arrows that (C1) and (P) of the two configurations prescribe are different: $2k^2-i^2$ absent arrows inside $D$ and $D'$; for $\psi_1$, the $2k$ arrows from $y$ into $D$ and from $y'$ into $D'$; for $\psi_2$, the arrows $r\to y$ and $r'\to y'$. The two conditions "has an arrow into $D$" of $\psi_1$ have probability $1-2^{-k}$ each and are dropped; this costs a factor $(1-2^{-k})^{-2}=1+o(1)$. Then $r$ may lie in $E$ (probability $2^{-k}$) and so in $H_1$; it is treated like the other special points. The weakened conditions still have probability at most $f(|H_1|)$: since $r\to y$ with $y\in H_1$, the condition at $v=r$ forces $r\not\to r$, probability $\frac12\le\frac{1+2^{-h}}2$. The same holds for $r'$. Put
$$H_1=E\setminus(D'\cup S(\tau')),\qquad H_2=\big(E'\setminus(D\cup E\cup S(\tau))\big)\cup(S(\tau')\cap E').$$
These are disjoint and disjoint from $D\cup D'$. Weaken (C3) and (C4) of $\tau$ by replacing $E$ with $H_1$, both as the set of heads and as the range of $v$ in (C4), and those of $\tau'$ by replacing $E'$ with $H_2$. For $\psi_1$, $y\in H_1$ and $y'\in H_2$, so $r\to y$ and $r'\to y'$ remain. Given the patterns, the weakened conditions of $\tau$ concern arrows with heads in $H_1$ (and, for $\psi_2$, the loop at $r$), and those of $\tau'$ arrows with heads in $H_2$ (and the loop at $r'$, with $r'\notin H_1$, $r\notin H_2$). So they are independent, with probabilities $f(|H_1|)$ and $f(|H_2|)$, where
$$f_{\psi_1}(x)=2^{-1-x}\Big(\frac{1+2^{-x}}2\Big)^{x-1},\qquad f_{\psi_2}(x)=\tfrac12\,4^{-x}.$$
In both cases $f(h)/f(m)\le e^{1/4}4^{m-h}$ for $1\le h\le m$, since $(1+2^{-h})^{h-1}\le e^{(h-1)2^{-h}}\le e^{1/4}$; this factor is $1+o(1)$ unless $h$ is bounded. From here the argument is that of Theorem 229(iii), word for word with $16$ as the weight:
- $f(|H_1|)f(|H_2|)\le e^{1/2}16^Xf(|E|)f(|E'|)$, with $X=|E\cap E'|+|E\cap D'|+|E'\cap D|+|S(\tau')\cap E|+|S(\tau)\cap E'\setminus E|$, and the factor $e^{1/2}$ only when $X>0$ (here $r\in T$, unlike in Theorem 229, so $r\in E'$ is a loss that must be counted; it has probability at most $2^{-k}$);
- the points of $D\triangle D'$ and of $S(\tau)\cup S(\tau')$ fall into the other configuration's set with probability at most $2^{-l}$ each, which costs $1+o(1)$. When they push the generic part of $|E|$ below $m_1$ by $s\le2l+4$, the terms so added are at most $5^s$ times larger (Lemma 2(b)), against a probability $(C2^{-l})^s$ with $l\ge2\log k$;
- the likelihood ratio of the joint law of the memberships against the product law gives $\mathbf E[(2^{i+4})^{|E\cap E'|}]\le\exp(144/u)$ given the sizes (at most $3k$ by (W)), and the other factors $(1-2^{-k})^{-6k}$ and $(1+2^{1-2k+i})^n\le e^{2u/k^2}$.

Altogether $P(\mathcal E_\tau\cap\mathcal E_{\tau'})\le(1+o(1))2^{i^2}P(\mathcal E_\tau)P(\mathcal E_{\tau'})$. With $\pi_i2^{i^2}\le u^{-i}$ for $1\le i\le i_0$ (Theorem 207), the generic pairs contribute at most $(1+o(1))E[Y_0]^2$.

*Coincidences.*
- *A special point of one configuration in the other set:* $r\in D'\setminus D$, $y\in D'\setminus D$ ($\psi_1$), or the same with the roles exchanged. Only a share $k/n$ of the sets $D'$ contain a given point. The patterns share at most the $i$ arrows from that point into $D\cap D'$. The conditions with that point as head are dropped from the weakened set, at most a factor 4. For $\psi_2$ with $y\in D\cap D'$ and $r\in D'$, the pair is impossible. The ratio is at most $4k2^{i}/n\le4k2^{i_0}/n=O(1/(uk))$.
- *$r'=r$*: one choice of $r'$ instead of about $n$. No arrow of the patterns is shared, since (P) prescribes no arrow at $r$ for $\psi_1$, and $r\to y\ne r\to y'$ for $\psi_2$. For $\psi_2$ the loop at $r$ is shared (a factor 2). The arrows from $r$ into $H_1$ and into $H_2$ are different. Ratio $O(1/n)$.
- *$y'=y$*: for $\psi_1$ this is one choice of $y'$ instead of about $u$. The patterns share the $i$ arrows from $y$ into $D\cap D'$, and $r\to y$ is dropped ($y\notin H_1$), at most a factor 2. Ratio $O(2^i/n)$. For $\psi_2$ it needs $y\in D\cap D'$ and $y'=y$ among the $k$ points of $D'$, which has weight $\frac ik\cdot\frac1k$; the arrows $r\to y$ and $r'\to y$ differ, and $y$ misses $H_1$ and $H_2$, which are disjoint. Ratio $O(1/k)$, against the weight $\pi_i2^{i^2}\le u^{-i}$ with $i\ge1$, so $O(1/k^2)$ overall.
- *$r'=y$ or $y'=r$* ($\psi_1$; $r'\in T$, $y\in E$, so $r'=y$ needs $y\in T'$): one choice. The patterns share at most the $i$ arrows from that point into $D\cap D'$. Ratio $O(2^i/n)$.

Pairs with several coincidences at once (for example $r'=r$ and $y'=y$, or $r\in D'$ and $y\in D'$) are bounded in the same way, the ratios multiplying. These contribute $o(E[Y_0]^2)$. **Q.E.D.**

## Proof of the theorem

Let $Z^*$ be as above; $Z^*\le Y_0$. Fix $\tau$ and condition on $\mathcal E_\tau$ and on the arrows into $D$ from the points other than $r$ (they decide $E$, since $r\notin E$ by (P)), with $|E|=m\ge m_1$; for $\psi_1$ condition also on the arrows from $r$ into $D$.
- *(C5).* The arrows from the points of $T\setminus\{r\}$ into $E$ are not constrained by $\mathcal E_\tau$; its conditions with heads in $E$ have tails $r$, $y$ and points of $E$. So (C5) fails with probability at most $n2^{-m}=a\le1/k$.
- *(C6).* The arrows from $D$ into $E$ are not constrained (their tails are in $D$, and (C1) concerns heads in $D$). For $\psi_1$, (C6) fails with probability at most $k2^{-m}$. For $\psi_2$, the arrows $r\to d$ for the $k-1$ points $d\in D\setminus\{y\}$ are fair coins not involved in $\mathcal E_\tau$, which involves only $r\to y$, the arrows from $r$ into $E$ and the loop at $r$. So (C6) fails with probability at most $(\frac12+2^{-m-1})^{k-1}$.
- *(G).* Given (C1)–(C6) and (W), the arrows into $T$ are fair coins, except the loop at $r$ for $\psi_2$ ((C5) constrains only arrows into $E$). Since $|T|\ge n-4k$, (G) fails with probability at most $n\,0.51^{\,n-4k-1}$.

So $E[Z^*]\ge(1-o(1))E[Y_0]$. By Lemma 1, Lemma 3 and the Cauchy–Schwarz inequality,
$$p_n(\psi_i)\ge P(Z^*>0)\ge\frac{E[Z^*]^2}{E[Z^{*2}]}\ge\frac{(1-o(1))E[Y_0]^2}{E[Y_0^2]}\to1.$$

The corollary follows: a frame validates $\neg\hat\psi$ iff no point has the type $\psi$ under any valuation. **Q.E.D.**

## Remarks

- **Why these two are easy.** Theorem 228's types are expensive because the point $r$ must miss most of $D$ ($\tau_2$, $\tau_2'$) or lie in $D$ ($\tau_2''$), a cost of about $2^{-k}$. That cancels the gain of the best $\theta$, where the number of sets $D$ with a small $E$ is about $2^k$. In $\psi_1$ and $\psi_2$ the successors of $r$ in $D$ need not miss $E$ (for $\psi_1$ they must see it, which is cheap), so this cost disappears and the first moment is about $e^{k(2g(\theta)+\ln2)}$. That is positive for $\theta$ between about $0.77$ and $4.15$, a range of ratio more than 2, so every size has a good $k$. With an exponentially large first moment, the losses of the second moment (cases (i) and (ii)) are harmless. The window $m\ge\log n+\log k$, which costs only a factor polynomial in $k$, makes (C5) automatic: almost no point misses $E$.
- **$\psi_3$ is different.** Its first moment, counted over $(D,r,y_C,y_B)$ as in Theorem 232's remark, is also exponentially large. But here $r$ is almost free: given $D$, $y_C\in D$ and $y_B\in E$ that both miss $E$, about $n/4$ points can serve as $r$. Counted over $(D,y_C,y_B)$, together with the condition that some admissible $r$ exists, the first moment behaves like that of $T_2$ (Theorem 209). Numerically, its largest value over a period of $\log n$ grows by about one bit per doubling of $\log n$ (from $2^{2.4}$ near $n=2^{40}$ to $2^{6.6}$ near $2^{640}$), and its smallest value tends to 0. So Theorem 232's remark that all three are presumably realised at all sizes is wrong for $\psi_3$. It is presumably a critical type, like $\upsilon_2$; [Theorem 235](235-the-last-three-types-without-g1-are-realised.md) shows that it is realised with probability tending to 1 along $\lceil2k2^k\rceil$ and not at almost all other sizes.
- **Frames.** For the finite frame property a finite frame that realises $\psi_1$ (resp. $\psi_2$) and is not absent is also needed ([Proposition 218](218-the-finite-frame-property-type-by-type.md)). [Theorem 234](234-frames-for-the-two-types-realised-at-all-sizes.md) gives them: it takes $|E|$ near $\frac98k$ at the sizes $\lceil2.4k2^k\rceil$, where the first moment is still exponentially large and no union of classes has about $\log n$ points, so partitions exist with probability tending to 1 there, without the sign patterns of Theorem 230. (An earlier version of this remark suggested $|E|$ near its typical value; that is not what the configurations do, since their terms fall with $|E|$.)

## Check

- [`scripts/thm233_check.py`](../scripts/thm233_check.py) (standard library, about a minute).
  - Lemma 1 on random frames: 4,720 $\psi_1$- and 300 $\psi_2$-configurations with all the conditions, found by search in 11,391 random frames with 8 to 12 points; each gives $r$ the type, computed from the definitions.
  - The exact $e_{k,m}$ of Lemma 2 against Monte Carlo frequencies on frames with 7 points ($k=1,2$, 60,000 frames each; largest $|z|=1.09$).
  - $\log_2E[Y_0]$ for $k=30$ to $800$ and $\theta=1.2,1.5,2,2.5$ against $k(2g(\theta)+\ln2)/\ln2$, and the ratios of Lemma 2(b) (largest $0.625$ upwards for $m\ge k$, and $4.56$ downwards for $m\le m_1$, at $k=30$; the limit is below $3.4$).
  - The correction terms of Lemma 3: $k^6/E[Y_0]$ (case (ii)) is below 1 from $k\approx100$ on and $2^{-457}$ at $k=800$; $144/u$ (case (iii)) is $1.2$ at $k=100$, $\theta=1.2$ and $0.07$ at $k=800$, $\theta=2.5$, a crude bound that tends to 0 like $1/k$. So the theorem is asymptotic and says nothing at sizes that can be simulated.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with minor corrections (made): Lemma 2(b) stated for all $m\le m_1$ and every $b$, as the proof uses it; in Lemma 3(iii) the term $|S(\tau)\cap E'\setminus E|$ in $X$ (here $r\in T$), the constant $e^{1/2}$, and the case $r\in E$ once "has an arrow into $D$" is dropped; the conditioning in the restoration of (C6) for $\psi_2$; a leftover from Theorem 229 in (G); the shared loop and the disjointness of arrows when $r\in D'\setminus D$ in Lemma 3(ii); multiple coincidences; two constants. The referee checked with its own classifier run that $\psi_1,\psi_2,\psi_3$ are among the nine unclassified normal forms without $g_1$, checked Lemma 1 by hand, rederived Lemma 2 and tested it with its own Monte Carlo (17 cells, $|z|\le2.37$), checked every case of Lemma 3 and the restoration step, recomputed the first moment of $\psi_3$ over $(D,y_C,y_B)$ ($2^{2.39}$ to $2^{6.64}$ at its largest, confirming the remark), and ran the check script. It relied on Theorem 229's own referee for the parts of 229(iii) taken over word for word.
- *Lean: verified (21 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S233.S233₁`, `S233₂`, `S233_notMem₁`, `S233_notMem₂`, `S233_lemma1₁`, `S233_lemma1₂` (`Maths/Statements/S233.lean`, `Maths/Random/S233*.lean`), at p = 1/2, the limit only, along all n. **Not verified:** the constants (the exponent 0.47, Ck⁶), the exact first moment, and the computation of case (iii) of Lemma 3, which the Lean proof replaces by another bound. No error found. Only the standard axioms; the Lean statement is still to be read by the author.
