# Theorem 229: Inside the window the type $\tau_2$ is realised with probability at least $0.0725$; a formula of depth 3 with one variable whose probability of validity stays below $0.93$ along a sequence of sizes

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. The lower bound to [Theorem 228](228-three-types-with-a-bounded-first-moment.md), for its first type; the method of [Theorem 213](213-the-critical-type-at-the-critical-sizes.md), with the condition that makes the first moment small handled after the second moment. Not reviewed by a person. [Index and notation](README.md).*

Let $p=\frac12$, logarithms to base 2, and types as in [Proposition 219](219-the-three-types-with-one-variable.md). Let $\tau_2=(0,\{A,(0,\{g_0\})\})$ with $A=(0,\{g_0,d_1,e_0\})$ be the first type of Theorem 228, and let $p_n=p_n(\tau_2)$ be the probability that $\mathcal G_n$ has a valuation and a point of type $\tau_2$. Put

$$n^*_k=\lceil2k2^k\rceil,\qquad S_1(a)=\frac1{4\pi}\sum_{j\ge0}a2^{-j}e^{-a2^{-j}/2},\qquad S_0(a)=\frac1{4\pi}\sum_{j\ge0}a2^{-j}=\frac{a}{2\pi}.$$

**Theorem 229.** (a) $\liminf_kp_{n^*_k}\ \ge\ \min_{1\le a\le2}\dfrac{S_1(a)^2}{S_0(a)+S_0(a)^2}\ =\ 0.0725\ldots$

(b) The first moment $S^{\tau_2}(n)$ of Theorem 228 at $n=n^*_k$ is $\frac1{4\pi}\sum_{j\in\mathbb Z}a_j e^{-a_j/2}+o(1)$, with $a_j=n2^{-j}$. This lies between $0.229609$ and $0.229615$; the mean over $\log a\bmod1$ is exactly $1/(2\pi\ln2)=0.229612$.

**Corollary.** (a) $P_n(\neg\hat\tau_2)=1-p_n$ has no limit. It tends to 1 along $n_k=\lceil2\sqrt2\,k2^k\rceil$ (Theorem 228), and its upper limit along $n^*_k$ is at most $0.9275$. So $\neg\hat\tau_2\in ML^d\setminus ML^{as}$. Unlike $\neg\hat T_2$ (Theorem 213), it does not tend to 0 along $n^*_k$: by the union bound of Theorem 228(b) and by (b) it is at least $1-0.2297-o(1)$ there, and presumably for all $n$ (see the remarks).

(b) *(The finite frame property.)* Since $\limsup p_n>0$, $ML^{as}=\Lambda$ at depth 3 with one variable requires a finite frame that realises $\tau_2$ and is not absent ([Proposition 218](218-the-finite-frame-property-type-by-type.md)(c)). By the corollary of Theorem 228 such a frame is not present, so it would have to oscillate, with an upper limit at most $\limsup p_n(\tau_2)$: finite by Theorem 228, presumably about $0.23$, and at most $0.2297$ along $n^*_k$. If every finite frame that realises $\tau_2$ is absent, the finite frame property fails. (*Added 11 December 2026:* [Theorem 230](230-frames-that-realise-the-bounded-type.md) gives frames $\mathcal F_\sigma$ that realise $\tau_2$, one of which is not absent, so $\tau_2$ is not a counterexample.)

## The configuration

Let $k$ be large, $n=n^*_k$, $u=n2^{-k}\in[2k,2k+2^{-k})$, $m_0=\lfloor\log n\rfloor$ and $a_0=n2^{-m_0}\in[1,2)$. For a triple $\tau=(D,r,y)$, with $|D|=k$ and $r\ne y$ outside $D$, let $E=E_D$ be the set of the points outside $D$ that have no arrow into $D$, and $T$ the set of the points outside $D\cup E$. Consider the conditions:

- (C1) no point of $D$ has an arrow into $D$;
- (C2) $r$ and $y$ have no arrow into $D$ (so $r,y\in E$);
- (C3) $r\not\to r$, $r\to y$, and $y$ has no arrow into $E$;
- (C4) every $v\in E\setminus\{r,y\}$ with $r\to v$ has no arrow into $E$;
- (W) $m_0\le|E|\le3k$;
- (C5) every $v\in T$ with $r\to v$ has an arrow into $E$;
- (G) every point has an arrow into $T$.

(C1) to (C5) are the conditions of Theorem 228(a). Let $Y_0$, $Z$ and $Z^*$ be the numbers of triples satisfying (C1)–(C4) with (W), then also (C5), then also (G).

**Lemma 1.** *If $\tau$ satisfies (C1)–(C5) and (G), then $r$ has the type $\tau_2$ under the valuation true exactly on $D$.*

*Proof.* Every point has a successor in $T$, which has the colour 0, by (G). A point of $D$ has the colour 1 and no arrow into $D$: type $d_1$. A point of $E$ has the colour 0 and no arrow into $D$: type $e_0$. A point of $T$ has the colour 0, an arrow into $D$ (as it is not in $E$) and one into $T$: type $g_0$. The point $r$ has the colour 0 and no successor in $D$ (C2). Its successors are of three kinds:
- $y$ and the successors in $E$: by (C3), (C4) and (C2) they see neither $E$ nor $D$, so they see only $T$, and their 2-type is $(0,\{g_0\})$;
- the successors in $T$: they see $D$, $E$ (C5) and $T$, so their 2-type is $A$;
- by (G), $r$ has a successor in $T$, so both 2-types occur. **Q.E.D.**

**Lemma 2 (first moments).** $E[Z]=S_1(a_0)+o(1)$ and $E[Y_0]=S_0(a_0)+o(1)$.

*Proof.* By the computation of Theorem 228(b), $E[Z]=\sum_{m_0\le m\le3k}e_{k,m}$ and $E[Y_0]=\sum_{m_0\le m\le3k}e_{k,m}\beta_m^{-(n-k-m)}$, with $e_{k,m}=e^{\tau_2}_{k,m}$ and $\beta_m=1-2^{-m-1}$. (Dropping (C5) removes exactly the factor $\beta_m^{\,n-k-m}$.) Write $j=m-2$, $d=j-k$ and $a=n2^{-m}$. For $m\le3k$ the following hold:
- $\binom nk2^{-k^2}=(1+O(k^2/n))u^k/k!$;
- $(n-k)(n-k-1)2^{-2k}=(1+o(1))u^2$;
- $\binom{n-k-2}j2^{-kj}=(1+o(1))u^j/j!$;
- $(1-2^{-k})^{n-k-m}=(1+o(1))e^{-u}$;
- $(1+2^{-m})^j=1+o(1)$;
- $\beta_m^{\,n-k-m}=(1+o(1))e^{-a/2}$.

So
$$e_{k,m}\beta_m^{-(n-k-m)}=(1+o(1))\,2^{-4}\frac{u^{k+2}(u/4)^je^{-u}}{k!\,j!}.$$
With $u=2k(1+o(k^{-1}))$ and Stirling this is
$$(1+o(1))\,2^{-d}e^{d}\Big(1+\frac dk\Big)^{-(k+d)}\frac{k^2}{8\pi\sqrt{kj}}=(1+o(1))\,2^{-d}e^{-d^2/(2k)}\frac{k}{8\pi},$$
uniformly for $|d|\le k^{0.6}$. Moreover $2^{-d}=2^{k+2-m}=4a/u=(1+o(1))\,2a/k$. Hence, uniformly for $k^{-1}\le a<2$ (where $|d|\le\log(2k^2)$),
$$e_{k,m}\beta_m^{-(n-k-m)}=(1+o(1))\frac a{4\pi}\qquad\text{and}\qquad e_{k,m}=(1+o(1))\frac{ae^{-a/2}}{4\pi}.$$
For $a<k^{-1}$, that is $j>k+\log(k^2/2)$, consecutive terms have the ratio $u/(4(j+1))\cdot(1+o(1))\le0.51$. So these terms sum to $O(1/k)$. **Q.E.D.**

The same computation with all $m$ gives part (b): only $m$ with $a\ge k^{-3}$ matter, and below $m_0$ the factor $e^{-a/2}$ makes the terms decay doubly exponentially. The mean of $\frac1{4\pi}\sum_ja_je^{-a_j/2}$ over $\log a_0\in[0,1)$ is $\frac1{4\pi}\int_{\mathbb R}2^te^{-2^{t-1}}dt=\frac1{4\pi}\cdot\frac2{\ln2}$. Its oscillation was computed numerically (the check script).

**Lemma 3 (second moment).** $E[Y_0^2]\le E[Y_0]+(1+o(1))E[Y_0]^2+o(1)$.

## Proof of Lemma 3

$E[Y_0^2]=\sum_{\tau,\tau'}P(\mathcal E_\tau\cap\mathcal E_{\tau'})$, where $\mathcal E_\tau$ is (C1)–(C4) with (W). Let $\tau'=(D',r',y')$, $i=|D\cap D'|$, $l=k-i$, and $E'=E_{D'}$. The diagonal $\tau'=\tau$ gives $E[Y_0]$.

**(i) $D'=D$, $\tau'\ne\tau$.** Then $E'=E$ and $r',y'\in E$.
- *$r'=r$, $y'\ne y$.* $\mathcal E_\tau$ contains, for $v=y'$, the factor $P(y\not\to y')\,P(r\not\to y'\text{ or }y'\text{ misses }E)=\frac{1+2^{-m}}4$. With $r\to y'$ added it becomes $\frac14\cdot2^{-m}$. So $\sum_{y'}P(\mathcal E_\tau\cap\mathcal E_{\tau'})\le m2^{-m}P(\mathcal E_\tau)\le(6k/n)P(\mathcal E_\tau)$.
- *$r'\ne r$.* The case $r'=y$ is impossible, since $y\to y'\in E$ contradicts (C3). The case $y'=r$ is impossible, since $r\to y\in E$. Otherwise $\mathcal E_{\tau'}$ requires that $r'\to y'$ and $r'\not\to r'$. It also requires, for each $v\in E\setminus\{r,y,r',y'\}$, that $r'\not\to v$ or $v$ misses $E$; given $\mathcal E_\tau$ this has probability at most $\frac12+2^{-m}$ unless $r\to v$. And if $y'\ne y$, it requires that $y'$ misses $E$ (probability $2^{-m}$). Given $\mathcal E_\tau$, each $v\in E$ has $r\to v$ with probability at most $2^{-m}$, independently. So the conditional probability is at most $C2^{-m}$, or at most $C4^{-m}$ when $y'\ne y$. Summed over $r',y'\in E$ this is $O(m^24^{-m}+m2^{-m})=o(1)$ times $P(\mathcal E_\tau)$.

**(ii) $i>i_0:=k-\lceil2\log k\rceil$, $D'\ne D$.** Suppose first that $r,y\notin D'$. Put $B=(D'\setminus D)\cup(\{r',y'\}\setminus\{r,y\})$, so $|B|\le l+2$, and $E^B=E\setminus B$. Let $\mathcal E^B_\tau$ be (C1), (C2), (C3) and (C4) with $E^B$ in place of $E$ (and (C4) only for $v\in E^B$), together with $m_0-|B|\le|E^B|\le3k$; it is the event for $Y_0$ on the ground set $V\setminus(B\setminus D)$. It is implied by $\mathcal E_\tau$. Its arrows have their tails in $D$ or outside $B$, and their heads in $D\cup E^B$. Let $F$ be the following part of $\mathcal E_{\tau'}$:
- no arrow from $D'\setminus D$ into $D'$, and no arrow from $D\cap D'$ into $D'\setminus D$ ($l(2k-l)$ arrows);
- no arrow from $r'$ into $D'$ if $r'\in B\setminus D$;
- no arrow from $r'$ into $D'\setminus D$ if $r'\in D\cup\{r,y\}$;
- the same two conditions for $y'$.

The arrows of $F$ have their tails in $B\setminus D$, or their heads in $D'\setminus D$, which is disjoint from $D\cup E^B$. So they are disjoint from those of $\mathcal E^B_\tau$, and $P(\mathcal E_\tau\cap\mathcal E_{\tau'})\le P(\mathcal E^B_\tau)P(F)$.

*Summing over $\tau'$.* There are at most $(kn)^l/l!$ sets $D'$. Summed over $r'$, the conditions on $r'$ give at most $n2^{-k}+(k+2)2^{-l}\le2u$; the same holds for $y'$. So the sum of $P(F)$ over the $\tau'$ with a given $l$ is at most $4u^2(kn2^{-2k+l})^l=4u^2(ku2^{-k+l})^l$, and $ku2^{-k+l}\le4k^4 2^{-k}$ for $l\le2\log k+1$.

*Summing over $\tau$.* $\sum_\tau P(\mathcal E^B_\tau)$ is computed like $E[Y_0]$, on $n-|B|$ points and with $m\ge m_0-|B|$. By Lemma 2's asymptotics, its terms are $(1+o(1))\,a/4\pi$ up to $a\le2^{|B|+1}$. So it is at most $C2^{|B|}$.

Hence these pairs contribute at most $C\sum_{l\ge1}2^{l+2}\cdot4u^2(4k^42^{-k})^l=o(1)$. If $r$ or $y$ lies in $D'\setminus D$, there are fewer such $D'$ by a factor $l/n$, at most $i+1$ arrows are lost from $F$ (those from $r$ into $D\cap D'$, already absent by (C2), and the loop at $r$, absent by (C3)), and $2l2^i/n\le2$. So the same bound holds up to a constant.

**(iii) $i\le i_0$.** Here $n2^{-2k+i}=u2^{-l}\le u/k^2\to0$.

*Generic pairs:* $r,y\notin D'$, $r',y'\notin D$, $\{r,y\}\cap\{r',y'\}=\emptyset$. Condition on all arrows into $D\cup D'$ (the *patterns*); they decide $E$ and $E'$. The pattern conditions (C1), (C2) of both triples concern $2k^2-i^2+4k$ different arrows. Put
$$H_1=E\setminus(D'\cup\{r',y'\}),\qquad H_2=(E'\setminus(D\cup E\cup\{r,y\}))\cup\{r',y'\}.$$
These are disjoint. Weaken (C3), (C4) of $\tau$ by replacing $E$ with $H_1$ (both as the set of heads, and as the range of $v$ in (C4)), and those of $\tau'$ by replacing $E'$ with $H_2$; the original conditions imply the weakened ones. Given the patterns, the weakened conditions of $\tau$ concern arrows with heads in $H_1$, and those of $\tau'$ arrows with heads in $H_2$. They are independent and have the probabilities $f(|H_1|)$ and $f(|H_2|)$, where
$$f(x)=2^{-4}\Big(\frac{1+2^{-x}}4\Big)^{x-2}.$$
For $h\le m$, $f(h)/f(m)=4^{m-h}(1+2^{-h})^{h-2}/(1+2^{-m})^{m-2}\le e^{1/8}4^{m-h}$, and $(|E|-|H_1|)+(|E'|-|H_2|)\le X$ with $X=|E\cap E'|+|E\cap D'|+|E'\cap D|$. So $f(|H_1|)f(|H_2|)\le e^{1/4}\,16^Xf(|E|)f(|E'|)$, with the factor $e^{1/4}$ only when $X>0$. So
$$P(\mathcal E_\tau\cap\mathcal E_{\tau'})\le(1+o(1))\,2^{-2k^2+i^2-4k}\;\mathbf E\big[16^Xf(|E|)f(|E'|)\mathbf 1_W\mathbf 1_{W'}\big],$$
the expectation being over the patterns given the pattern conditions. In it:
- The points of $D'\setminus D$, $D\setminus D'$ and $r,y,r',y'$ each fall into the other triple's set ($E$ or $E'$) with probability $2^{-l}$, independently. They contribute a factor at most $(1+16e^{1/4}\cdot2^{-l})^{2l+4}=1+o(1)$ (being in $E$ also lowers $f(|E|)$). When $S$ of them fall into $E$, the generic part of $|E|$ may lie below $m_0$ by up to $S\le2l+4$; the terms so added are of size about $a/4\pi$ with $a\le2^Sa_0$, against the probability at most $(C2^{-l})^S$ with $l\ge2\log k$, so they cost a factor $1+o(1)$.
- Every other point independently lies in $E$ only, in $E'$ only, in both, or in neither, with the probabilities $2^{-k}-2^{-2k+i}$, $2^{-k}-2^{-2k+i}$, $2^{-2k+i}$ and the rest.

Against the product law, in which membership in $E$ and in $E'$ are independent with probability $2^{-k}$ each, the likelihood ratio with the weight $16$ for "both" is at most $2^{i+4}$ for "both", $(1-2^{-k})^{-1}$ for "only one", and $1+2^{1-2k+i}$ for "neither". Under the product law $E$ and $E'$ are independent. Given their sizes, which are at most $3k$ by (W), $\mathbf E[c^{|E\cap E'|}]\le\exp(9ck^2/n)\le\exp(144/u)$ for $c=2^{i+4}$, because $2^{i_0}\le2^k/k^2$. The other factors are $(1-2^{-k})^{-6k}$ and $(1+2^{1-2k+i})^n\le e^{2u/k^2}$, both $1+o(1)$. Finally, the binomial laws of $|E|-2$ and $|E'|-2$ here have $O(k)$ fewer trials than in Lemma 2, which changes the probabilities by at most a factor $(1-2^{-k})^{-O(k)}$. Altogether
$$P(\mathcal E_\tau\cap\mathcal E_{\tau'})\le(1+o(1))\,2^{i^2}P(\mathcal E_\tau)P(\mathcal E_{\tau'}).$$
With $\pi_i$ the probability that two independent uniform $k$-sets meet in $i$ points, $\pi_0\le1$ and $\pi_i2^{i^2}\le u^{-i}$ for $1\le i\le i_0$ (Theorem 207). So the generic pairs contribute at most $(1+o(1))E[Y_0]^2\sum_{i\le i_0}\pi_i2^{i^2}=(1+o(1))E[Y_0]^2$.

*Coincidences.*
- $r\in D'\setminus D$ (or $y$, or $r',y'\in D\setminus D'$): only a share $k/n$ of the sets $D'$ contain $r$. The pattern conditions share the $i$ arrows from $r$ into $D\cap D'$. The conditions of $\tau$ with head $r$, which are dropped since $r\notin H_1$, cost at most a factor 4. So the ratio is at most $4k2^{i_0}/n=O(1/(uk))\to0$.
- $r'=r$ (or $y'=y$, $r'=y$, $y'=r$): one choice of $r'$ instead of $n$. The pattern conditions share $i$ arrows, at most two further arrows ($r\not\to r$, and the conditions with heads in $\{r,y\}$) are shared or dropped, and $r\in E\cap E'$ adds a factor 16. So the ratio is at most $C2^i/n\to0$.

**Q.E.D.**

## Proof of the theorem

*Proof of (a).* We have $Z^*\le Z\le Y_0$, so $E[Z^{*2}]\le E[Y_0^2]$.
- Given (C1)–(C4), (W) and the patterns, the arrows from points of $T$ into $E$ and the arrows $r\to v$ for $v\in T$ are fair coins. So (C5) holds with probability $\beta_m^{|T|}$; this is the identity $E[Z]=\sum e_{k,m}$.
- Given (C1)–(C5) and (W), the arrows into $T$ are fair coins, except the arrows $r\to v$ for $v\in T$. Each of those is present with probability at least $0.49$ under (C5). By (W), $|T|\ge n-4k$. So $P(\neg G\mid\cdot)\le n\,0.51^{\,n-4k}$, and $E[Z^*]=(1-o(1))E[Z]$.

By Lemma 1, Lemmas 2 and 3, and the Cauchy–Schwarz inequality,
$$p_n\ \ge\ P(Z^*>0)\ \ge\ \frac{E[Z^*]^2}{E[Z^{*2}]}\ \ge\ \frac{(1-o(1))\,S_1(a_0)^2}{S_0(a_0)+S_0(a_0)^2+o(1)},$$
and $a_0\in[1,2)$. The minimum over $[1,2]$ is $0.072521$, attained at $a\to2$ (check script). **Q.E.D.**

*Proof of (b).* This is in Lemma 2 and the remark after it. **Q.E.D.**

*Proof of the corollary.* (a) A frame validates $\neg\hat\tau_2$ iff no point has the type $\tau_2$. The limit along $n_k$ is Theorem 228(c), and $ML^d$ is Theorem 228(d). (b) This is Proposition 218(c) and the corollary of Theorem 228. **Q.E.D.**

## Remarks

- **Why (C5) is left out of the second moment.** (C5) is what makes $E$ small (about $\log n$ points rather than its mean $2k$). It is a condition "sees $E$", while all the others are "misses $E$" or patterns, and it is what would make the overlap of two triples awkward. Given the rest of a configuration it holds with probability $\beta_m^{|T|}$, about $e^{-a/2}$. So it is enough to restrict to $|E|\ge\log n$, where this is at least $e^{-1}$, and to count without it. This costs the configurations with $a>2$ and the factor $e^{-a/2}$ inside the second moment, and is why the bound is $0.0725$ and not about $0.19$.
- **The truth is probably about $0.2$.** If the number of triples with (C1)–(C5) is asymptotically Poisson along $n^*_k$, then $p_{n^*_k}\to1-e^{-0.2296}=0.205$. The union bound of Theorem 228 gives $p_n\le S^{\tau_2}(n)+o(1)$. The leading form of $e_{k,m}$ for general $\theta$ is $e^{2kg(\theta)}\theta^{\,m-2-k}a^2e^{-a/2}/(2\pi k)$ with $g(\theta)=1+\ln\frac\theta2-\frac\theta2$, and maximising over $\theta$ gains only a factor $\exp(O((\ln k)^2/k))$. So $\limsup_np_n\le0.2297$ is to be expected, but it is not proved here (Theorem 228 proves boundedness only). Either way $\limsup p_n\ge0.0725$ (proved) and presumably $\le0.23$, and $\liminf p_n=0$.
- **The siblings.** $\tau_2'=(0,\{A,(1,\{g_0\})\})$ and $\tau_2''=(1,\{A,(0,\{g_0\})\})$ have the same first-moment limit: the same computation gives $e_{k,m}=(1+o(1))\,ae^{-a/2}/4\pi$ at $\theta=2$ for both. The same proof should give the same lower bound, but it is not written out. (*Added 11 December 2026:* written out in [Theorem 231](231-the-siblings-of-the-bounded-type.md)(a): the same bound $0.0725$.) In $\tau_2'$ the point $y$ lies in $D$, and in $\tau_2''$ the point $r$ does, which changes the coincidences.
- **Comparison.** For $T_2$ (Theorems 209 and 213) the first moment grows like $\sqrt k$ in the window, and the probability tends to 1 there. For the six frames of [Corollary 94](094-no-limit-below-one.md) it is bounded, and their upper limit is exactly $0.0860$ by a Poisson limit (Theorem [161](161-poisson-limit.md)). $\tau_2$ is the formula counterpart of the latter: a 3-type with one variable realised with a probability that oscillates between 0 and a constant strictly between 0 and 1.

## Check

- [`scripts/thm229_check.py`](../scripts/thm229_check.py) (standard library, about 15 seconds).
  - Lemma 1 on 14,000 random frames with 7 to 10 points: 1,915 triples with (C1)–(C5) and (G), each giving $r$ the type $\tau_2$, computed from the definitions.
  - $E[Z]$ and $E[Y_0]$ exactly, in logarithms, at $n^*_k$ for $k=30$ to $800$. For example $0.1445$ and $0.2348$ at $k=800$, against the limits $0.1537$ and $0.2487$ for $a_0=1.5625$, so the convergence is slow. The bound $E[Z]^2/(E[Y_0]+E[Y_0]^2)$ is $0.050$, $0.066$ and $0.072$ at $k=30,200,800$.
  - The constant $0.072521$ (at $a=2$), and the oscillation of the limit in (b): between $0.2296098$ and $0.2296143$.
  - The correction terms of Lemma 3 at $k=100,400,800$. The largest, $144/u$, is $0.72$, $0.18$ and $0.09$; it is a crude bound that tends to 0 like $1/k$.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with minor corrections (made): a factor $k$ in the displayed Stirling step of Lemma 2 (a typo; the result stands); in Lemma 3(ii) the tails of the arrows of $\mathcal E^B_\tau$ (in $D$ or outside $B$) and the loop at $r$ when $r\in D'$; in Lemma 3(iii) the bound $f(|H_1|)f(|H_2|)\le e^{1/4}16^Xf(|E|)f(|E'|)$ by an exact identity, and a sentence on the special points and the window; the upper limit about $0.23$ marked as unproved; the constant $0.072521$, attained at $a=2$. The referee checked Lemma 1, the asymptotics of Lemma 2 (the leading form over $a/4\pi$ is $0.95$, $0.992$, $0.9998$ at $k=800$, $10^4$, $10^6$), every case of Lemma 3 (the factor in front of $E[Y_0]^2$ is $1+o(1)$, no hidden constant), $E[Z]$ and $E[Y_0]$ with its own code, the limit in (b), and the logical claims; the siblings' terms agree with those of $\tau_2$ within about 2% at $k=800$.
- *Lean: verified in part (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S229.S229_lemma1` (`Maths/Statements/S229.lean`): Lemma 1 ((W) is not needed). **Not verified:** Lemmas 2, 3, (a), (b), and ¬τ̂₂ ∉ ML^as. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified (a) with a smaller constant, and the corollary (21 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S229.S229a`, `S229_no_limit`, `S229_notMem_MLas`, `S229_MLd` (`Maths/Statements/S229B.lean`, `Maths/Random/S229B*.lean`), at p = 1/2: probability at least e^(−12)/32 along 2k2^k, by a simpler count (|E| fixed, y the only successor of r in E). **Not verified:** the constant 0.0725, the limits of Lemma 2, the factor 1+o(1) of Lemma 3, part (b). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean (21 December 2026)*: the analogue for the siblings τ₂′, τ₂″ is verified with the constant e^(−28)/448, `Modal.S231.S231_229'`, `S231_229''` (see [Theorem 231](231-the-siblings-of-the-bounded-type.md)). Only the standard axioms; the Lean statement was read by the author.
- *Lean: the sharp form begun (26 December 2026)* (`Maths/Random/S229SPlan.lean`, `S229SAsym.lean`, `S229SLim.lean`, `S229SOther.lean`, `S229SPartB.lean`; theorems `S229S_lemma2`, `S229S_partB_limit`): Lemma 2's limits S₁(a₀), S₀(a₀) for the sums of the first moments, and part (b) as a limit (the first moment minus Φ(a₀) tends to 0 along n*_k); the sizes j < k and k′ ≠ k shown negligible. Not verified yet: that the sums are the expectations, the mean 1/(2π ln 2), Lemma 3 and the constant 0.0725. No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the sharp form, session 2 (27 December 2026)* (`Maths/Random/S229SAFirst.lean`, `S229SDMean.lean`, `S229SKConst.lean`; theorems `s229s_stageA`, `s229s_stageD`, `s229s_stageK`): the expected first moments E[Y₀] and E[Z] equal the sums of Lemma 2 (so Lemma 2 holds as stated), the mean of part (b) is 1/(2π ln 2), and the constant 0.0725 < S₁(a)²/(S₀(a)+S₀(a)²) holds for every a in [1, 2]. Not verified yet: Lemma 3 (the second moment), restoring (G), Lemma 1 on coordinates, and the final step. No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the sharp form, Lemma 3 begun (27 December 2026)* (`Maths/Random/S229SEPlan.lean`, `S229SEAssem.lean`, `S229SECond.lean`, `S229SECount.lean`, `S229SECase1.lean`; theorem `s229se_stageE_of_open`): Lemma 3 is reduced to four pieces (case (i) for one fixed set D, case (ii), the likelihood ratio of case (iii), the coincidences); proved are the split of E[Y₀²], the conditioning on the patterns, the bound f(|H₁|)f(|H₂|) ≤ 16^X f(|E|)f(|E′|) and the count of the pairs. No error found; the factor e^{1/4} in case (iii) is not needed (f(h) ≤ 8^{m−h} f(m)). By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the sharp form, Lemma 3 continued (27 December 2026)* (`Maths/Random/S229SEFixed.lean`, `S229SECoinc.lean`; theorems `s229se_case1Set`, `s229se_piece3C`, `s229se_stageE_of_two`): case (i) of Lemma 3 (D′ = D) with the book's bounds, and the coincidences of case (iii) by a cruder route than the book's comparison (their total is at most 512e³k⁴(2/e)^k along n*_k); Lemma 3 now rests only on case (ii) and the likelihood ratio of the generic pairs. No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the sharp form, the likelihood ratio of Lemma 3 (27 December 2026)* (`Maths/Random/S229SERatioComb.lean`, `S229SERatioProb.lean`, `S229SERatio.lean`; theorems `s229se_piece3Ratio`, `s229se_stageE_of_piece2`): for the generic pairs of case (iii), E[wX] ≤ (1+δ_k)2^{i²}q_k² with δ_k → 0 uniformly in i ≤ i₀, as stated; Lemma 3 now rests only on case (ii). No error found; the o(1) is slow, about 8/k (an exact computation gives a ratio of 1.18 at k = 48, i = i₀). By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the sharp form, Lemma 3 complete (27 December 2026)* (`Maths/Random/S229SEBigPair.lean`, `S229SEBigSum.lean`; theorems `s229se_piece2`, `s229se_stageE`): case (ii), the pairs with a large overlap, contributes at most 2^15 k^12 e^{−k/2} along n*_k, by a cruder route than the book's events ℰ^B (the window is not needed there); with the earlier pieces, Lemma 3 (E[Y₀²] ≤ E[Y₀] + (1+o(1))E[Y₀]² + o(1)) is verified. Still to do for the sharp theorem: restoring (G), Lemma 1 on coordinates and the final step. No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the sharp form verified (27 December 2026)* (`Maths/Statements/S229Sharp.lean`, with `Maths/Random/S229SLRealise.lean`, `S229SFRestore.lean` and the files of the lines above; theorems `s229s_final`, `s229s_Pn_le`): p_{n*_k}(τ₂) ≥ 0.0725 for all large k, and the probability that ¬τ̂₂ is valid is at most 0.9275 along n*_k, by Paley–Zygmund with Lemmas 1 to 3, the restored condition (G) (by a union bound, cruder than the book's conditioning) and the constant. So part (a) is verified as stated, and part (b) as a limit with the mean 1/(2π ln 2); not verified: the numerical range of Φ. No error found in the book. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
