# Theorem 235: The last three types without $g_1$ are realised along a sequence of sizes; their formulae are in $ML^d$ but not in $ML^{as}$

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. The three types without $g_1$ left after [Theorem 234](234-frames-for-the-two-types-realised-at-all-sizes.md). They share one core, a set $D$, a point $y_C\in D$ and a point $y_B\in E$ that both miss $E$, and differ only in how many points can play the point $r$. The second moment of [Theorem 229](229-the-bounded-type-is-realised-with-positive-probability.md) is taken over the cores, and $r$ is restored afterwards. Not reviewed by a person. [Index and notation](README.md).*

Let $p=\frac12$, logarithms to base 2, types as in [Proposition 219](219-the-three-types-with-one-variable.md), $A=(0,\{g_0,d_1,e_0\})$, and
$$\upsilon_2=(0,\{A,(0,\{g_0,e_0\}),(0,\{g_0\}),(1,\{g_0\})\}),\qquad\upsilon_3=(0,\{A,(0,\{g_0\}),(1,\{g_0,e_0\}),(1,\{g_0\})\}),$$
$$\psi_3=(0,\{A,(0,\{g_0,e_0\}),(0,\{g_0\}),(1,\{g_0,e_0\}),(1,\{g_0\})\}).$$
For a valuation:
- $D$ is the set of the points of colour 1;
- $E$ is the set of the points outside $D$ with no arrow into $D$;
- $T$ is the rest.

$H$ is the event of [Theorem 228](228-three-types-with-a-bounded-first-moment.md) (every two points are joined by a path of length 2), $p_n(\tau)$ the probability that $\mathcal G_n$ has a valuation and a point of type $\tau$, $u=n2^{-k}$, $\theta=u/k$, $a=n2^{-m}$, $\beta_m=1-2^{-m-1}$, $g(\theta)=1+\ln\frac\theta2-\frac\theta2$. Finally, $W=\bigcup_k\{n:|n2^{-k}/k-2|<5\sqrt{\ln k/k}\}$ is the set of sizes of density 0 of Theorem 228, and $n^*_k=\lceil2k2^k\rceil$.

**Theorem 235.** (a) *(Upper bound for $\psi_3$.)* $p_n(\psi_3)\to0$ as $n\to\infty$ outside $W$. In the window the union bound below is $O(\log n)$.

(b) *(Realisation.)* $p_{n^*_k}(\upsilon_2)\to1$ and $p_{n^*_k}(\psi_3)\to1$.

(c) *(Realisation with positive probability.)* $\liminf_kp_{n^*_k}(\upsilon_3)\ge0.0143$.

**Corollary.** For $\tau\in\{\upsilon_2,\upsilon_3,\psi_3\}$, $\neg\hat\tau\in ML^d\setminus ML^{as}$. For $\upsilon_2,\upsilon_3$ the membership in $ML^d$ is [Theorem 232](232-three-more-types-without-g1.md); for $\psi_3$ it is (a). For $\upsilon_2$ and $\psi_3$ the probability of validity $P_n(\neg\hat\tau)$ tends to 0 along $n^*_k$ and to 1 outside a set of sizes of density 0, as for $\neg\hat T_2$ ([Theorem 213](213-the-critical-type-at-the-critical-sizes.md)). For $\upsilon_3$ its upper limit is 1 and its lower limit at most $0.986$, as for $\neg\hat\tau_2$ (Theorem 229). None of the three types is yet known to be realised by a frame that is not absent, so they stay unclassified for the finite frame property. (*Added 11 December 2026:* [Theorem 238](238-frames-for-the-last-three-types-without-g1.md) gives such frames, so all three are classified.)

## The cores

A *core* is a triple $\kappa=(D,y_C,y_B)$ with $|D|=k$, $y_C\in D$, $y_B\notin D$. Its conditions are:
- (C1) no point of $D$ has an arrow into $D$ (loops included);
- (C2) $y_B$ has no arrow into $D$ (so $y_B\in E$);
- (C3) $y_C$ and $y_B$ have no arrow into $E$.

For a window $W'$ of values of $m$, let $Y_{W'}$ be the number of cores with (C1)–(C3) and $|E|\in W'$.

**Lemma 1 (structure).** *Suppose that on a frame in $H$ a point $r$ has one of the types $\upsilon_2,\upsilon_3,\psi_3$ under some valuation. Then $D\ne\emptyset$ is independent, $r\notin D\cup E$, and there is a core $(D,y_C,y_B)$ with (C1)–(C3), $r\to y_C$ and $r\to y_B$. Every successor of $r$ in $T$ has an arrow into $E$.*

*Proof.* As in Theorem 232(a). On $H$ every point has one of the 1-types $g_0,d_1,e_0$; $D$ is independent; $E$ is the set of the points of type $e_0$, and $T$ that of the points of type $g_0$.
- A successor of 2-type $(1,\{g_0\})$ lies in $D$ and misses $E$: this is $y_C$.
- A successor of 2-type $(0,\{g_0\})$ sees only $g_0$, so it misses $D$ and $E$, and lies in $E$: this is $y_B$.
- A successor in $T$ sees $d_1$, so its 2-type is $A$ and it sees $e_0$.
- $r$ has the colour 0, and $r\notin E$ since $r\to y_C$. **Q.E.D.**

**Lemma 2 (first moment of the cores).**
$$E[Y_{W'}]=\sum_{m\in W'}e^\kappa_{k,m},\qquad e^\kappa_{k,m}=\binom nk\,k\,(n-k)\,2^{-k^2-k}\binom{n-k-1}{m-1}2^{-k(m-1)}(1-2^{-k})^{n-k-m}4^{-m}.$$
*At $n=n^*_k$, uniformly for $k^{-3}\le a\le\log k$: $e^\kappa_{k,m}=(1+o(1))\,a/4\pi$.*

*Proof.* (C1) and (C2) prescribe $k^2+k$ arrows absent. Each of the other $n-k-1$ points outside $D$ lies in $E$ with probability $2^{-k}$, independently, and $m-1$ of them do. Given $E$, (C3) prescribes the $2m$ arrows from $y_C$ and $y_B$ into $E$ absent.

For the asymptotics: in the notation of Theorem 228, $e^\kappa_{k,m}=e^{\tau_2''}_{k,m}/(\gamma\beta_m^{\,n-k-m})$ exactly, so it is bounded by (1) with $(c,w,j)=(2^{-2},ku,m-1)$ without the factors $\beta_m$ and $\gamma$. It equals the term $e_{k,m}\beta_m^{-(n-k-m)}$ of $\tau_2$ in Lemma 2 of Theorem 229 times $(1+o(1))\,k/(m-1)$, and $m=k+O(\log k)$ in this range. That term is $(1+o(1))\,a/4\pi$ uniformly for $k^{-1}\le a<2$. The proof there extends to $k^{-3}\le a\le\log k$: it needs $|d|=|m-2-k|\le k^{0.6}$, and here $d=\log(2k)-\log a+O(1)$. **Q.E.D.**

**Lemma 3 (second moment of the cores).** *Let $n=n^*_k$, $1\le A\le\log k$, and $W'\subseteq[\log n-\log A,\,3k]$. Then*
$$E[Y_{W'}^2]\le(1+o(1))E[Y_{W'}]+(1+o(1))E[Y_{W'}]^2+o(1),$$
*uniformly in $W'$.*

*Proof.* This is Lemma 3 of Theorem 229, with the special points $y_C\in D$ and $y_B\in E$ in place of $r,y\in E$, and with
$$f(x)=4^{-x},\qquad f(h)/f(m)=4^{m-h}\ \text{exactly}.$$
The changes are as follows. Let $\kappa'=(D',y_C',y_B')$, $i=|D\cap D'|$, $l=k-i$.

*(i) $D'=D$.* Condition on (C1)–(C3) for $\kappa$ and on the arrows into $D$. The arrows from the points of $D\setminus\{y_C\}$ and of $E\setminus\{y_B\}$ into $E$ are then free. So:
- $y_C'\ne y_C$ adds the factor $2^{-m}$, at most $k$ choices;
- $y_B'\ne y_B$ adds $2^{-m}$, at most $m$ choices.

The pairs with $D'=D$ contribute at most $(1+(k+m)2^{-m}+km4^{-m})E[Y_{W'}]=(1+o(1))E[Y_{W'}]$.

*(ii) $i>i_0=k-\lceil2\log k\rceil$, $D'\ne D$.* Put $B=(D'\setminus D)\cup(\{y_B'\}\setminus\{y_B\})$, so $|B|\le l+1$, and $E^B=E\setminus B$; $\mathcal E^B_\kappa$ is (C1)–(C3) with $E^B$ in place of $E$ and the window lowered by $|B|$, as in Theorem 229. $F$ consists of:
- the $l(2k-l)$ pattern arrows of $D'$;
- the arrows from $y_B'$ into $D'$ (or into $D'\setminus D$ if $y_B'\in D\cup\{y_B\}$).

The sum of $P(F)$ over the $\kappa'$ with a given $l$ is at most $k\cdot2u\cdot(4k^42^{-k})^l$ ($k$ choices of $y_C'\in D'$). $\sum_\kappa P(\mathcal E^B_\kappa)$ is at most $CA2^{|B|}$, since the terms are about $a/4\pi$ up to $a\le A2^{|B|}$. So these pairs contribute $O(Ak^62^{-k})=o(1)$. If $y_B\in D'\setminus D$, there are fewer sets $D'$ by a factor $l/n$; the arrows from $y_B$ into $D\cap D'$ are already absent by (C2) (its loop is not an arrow of $\mathcal E^B_\kappa$ then, so counting it only overcounts); and $2l2^i/n\le2$. The point $y_C$ lies in $D$, and its arrows into $D'\setminus D$ belong to $F$, with heads outside $D\cup E^B$.

*(iii) $i\le i_0$.* Generic pairs have $y_B\notin D'$, $y_B'\notin D$, $y_B\ne y_B'$, $y_C\ne y_C'$; $y_C\in D\cap D'$ is allowed. Put
$$H_1=E\setminus(D'\cup\{y_B'\}),\qquad H_2=(E'\setminus(D\cup E\cup\{y_B\}))\cup\{y_B'\}.$$
The weakened conditions "$y_C,y_B$ miss $H_1$" and "$y_C',y_B'$ miss $H_2$" concern arrows with heads in the disjoint sets $H_1,H_2$. The rest is Theorem 229(iii) word for word, with $X=|E\cap E'|+|E\cap D'|+|E'\cap D|+[y_B'\in E]$. For the window: when $s\le2l+4$ special or exchanged points push the generic part of $|E|$ below the lower end, the terms added are at most $2^sA$, against a probability $(C2^{-l})^s$. This gives $(1+o(1))2^{i^2}P(\mathcal E_\kappa)P(\mathcal E_{\kappa'})$, and with $\pi_i2^{i^2}\le u^{-i}$ the generic pairs give $(1+o(1))E[Y_{W'}]^2$.

*Coincidences.*
- $y_B\in D'\setminus D$, or $y_B'\in D\setminus D'$: ratio $O(k2^{i_0}/n)$.
- $y_B'=y_B$: the patterns share the $i$ arrows from $y_B$ into $D\cap D'$; ratio $O(2^i/n)$.
- $y_C'=y_C$: this needs $y_C\in D\cap D'$, of weight $\frac ik\cdot\frac1k$; the conditions "$y_C$ misses $H_1$" and "$y_C$ misses $H_2$" concern different arrows; ratio $O(1/k^2)$ against $\pi_i2^{i^2}\le u^{-i}$, $i\ge1$.
- Several coincidences at once: the ratios multiply.

All of these give $o(E[Y_{W'}]^2)$. **Q.E.D.**

## Restoring the point $r$

Fix a core $\kappa$ with (C1)–(C3) and $|E|=m\in W'$, and condition on these and on the *set* $E$ only. Then:
- the patterns into $D$ of the points of $T$ are independent and uniform on the nonzero patterns;
- all arrows with heads outside $D$ are fair coins, except the $2m$ arrows from $y_C$ and $y_B$ into $E$, which are absent.

Put
$$T_0=\{v\in T:\ v\text{ has no arrow into }E\},\qquad E_0=\{v\in E:\ v\text{ has no arrow into }E\}\ni y_B,\qquad D_0=\{d\in D:\ d\text{ has no arrow into }E\}\ni y_C.$$
$|T_0|$ is binomial with at most $n$ trials and probability $2^{-m}$, so its mean is at most $a$. $|E_0\setminus\{y_B\}|$ and $|D_0\setminus\{y_C\}|$ are binomial with means at most $m2^{-m}$ and $k2^{-m}$, so they are 0 with probability $1-o(1)$. Assume this from now on.

Call $r\in T$ a *candidate* for $\tau$ if:
- for all three types: $r\to y_C$, $r\to y_B$, and $r$ has no arrow into $T_0$;
- for $\upsilon_2$: $r$ has no arrow into $D\setminus\{y_C\}$, and $r$ has an arrow into $E\setminus\{y_B\}$;
- for $\upsilon_3$: $r$ has no arrow into $E\setminus\{y_B\}$, and an arrow into $D\setminus\{y_C\}$;
- for $\psi_3$: $r$ has an arrow into $D\setminus\{y_C\}$ and one into $E\setminus\{y_B\}$.

Let (G) be the event that every point has an arrow into $T$.

**Lemma 4.** *If (C1)–(C3) and (G) hold, $E_0=\{y_B\}$, $D_0=\{y_C\}$, and $r$ is a candidate for $\tau$ with an arrow into $T\setminus\{r\}$, then $r$ has the type $\tau$ under the valuation true exactly on $D$.*

*Proof.* The 1-types are $d_1$ on $D$, $e_0$ on $E$ and $g_0$ on $T$, by (C1), the definition of $E$, and (G). The successors of $r$ are as follows.
- In $D$: $y_C$ misses $E$ and has 2-type $(1,\{g_0\})$; the others see $E$ (as $D_0=\{y_C\}$) and have $(1,\{g_0,e_0\})$.
- In $E$: $y_B$ has $(0,\{g_0\})$; the others see $E$ (as $E_0=\{y_B\}$) and have $(0,\{g_0,e_0\})$.
- In $T$: they see $D$, $E$ (not in $T_0$) and $T$, so their 2-type is $A$. This includes $r$ itself if $r\to r$, since $r\to y_B$; and there is one other by assumption.

So the set of 2-types of the successors of $r$ is:
- $\{A,(1,\{g_0\}),(0,\{g_0\}),(0,\{g_0,e_0\})\}=\upsilon_2$, when $r$ sees no other point of $D$ but another point of $E$;
- $\{A,(1,\{g_0\}),(1,\{g_0,e_0\}),(0,\{g_0\})\}=\upsilon_3$, when it sees no other point of $E$ but another point of $D$;
- all five, which is $\psi_3$, when it sees both. **Q.E.D.**

**The number of candidates.** Given $E$, $T_0$, $E_0$, $D_0$, the events "$v$ is a candidate" for different $v\in T\setminus T_0$ concern different arrows, namely those from $v$, so they are independent. A point of $T_0$ is never a candidate, since a candidate has the arrow $r\to y_B$ into $E$. For $v\in T\setminus T_0$:
- its pattern into $D$ is uniform on the nonzero patterns;
- its arrows into $E$ are uniform on the nonzero patterns;
- its arrows into $T_0$ are fair coins.

Hence, with $t=|T_0|$, each $v\in T\setminus T_0$ is a candidate with probability, up to factors $1+O(2^{-k}+2^{-m})$:
- $\psi_3$: $\frac14\,2^{-t}$;
- $\upsilon_2$: $2^{-k}\cdot\frac12\cdot2^{-t}$ (pattern exactly $\{y_C\}$, then $r\to y_B$);
- $\upsilon_3$: $\frac12\cdot2^{-m}\cdot2^{-t}$ (pattern containing $y_C$ and something else, then arrows into $E$ exactly $\{y_B\}$, probability $1/(2^m-1)$).

With $|T\setminus T_0|=n-O(k+t)$, the expected numbers of candidates are $\frac n42^{-t}$, $\frac u22^{-t}$ and $\frac a22^{-t}$, up to factors $1+o(1)$. The probability that there is none is at most $\exp(-\text{that})$, and $\exp(-(1+o(1))\cdot\text{that})$ for $\upsilon_2,\upsilon_3$, where the probability for each point tends to 0. Only the upper bound is used for $\psi_3$. The condition "an arrow into $T\setminus\{r\}$" and (G) fail with probability $O(n2^{-n/3})$.

## Proofs

**(b).** Let $n=n^*_k$, $A=\frac13\log k$, and $W'=[\lceil\log n-\log A\rceil,3k]$. By Lemma 2,
$$E[Y_{W'}]=(1+o(1))\sum_{a_j\le A}\frac{a_j}{4\pi}+O(1/k)\ \ge\ (1+o(1))\frac A{4\pi}\to\infty,$$
where the $a_j=n2^{-m}$ form a geometric sequence of ratio 2. By Lemma 3, $E[Y_{W'}^2]\le(1+o(1))E[Y_{W'}]^2$.

Fix a core with $|E|\in W'$, so $a\le A$. $|T_0|$ is binomial with mean at most $a\le A$, so $P(|T_0|\ge2A)\le(e/4)^{A}=k^{-0.186}$ by Chernoff; and if $|T_0|<2A$, then $2^{-|T_0|}>k^{-2/3}$. The expected number of candidates is then at least $(1-o(1))\frac u2k^{-2/3}\ge(1-o(1))k^{1/3}$ for $\upsilon_2$, and more for $\psi_3$. So, given the core, a candidate with Lemma 4's assumptions exists with probability $1-o(1)$, uniformly.

Let $Z$ be the number of cores in $W'$ for which such a candidate exists. Then $E[Z]\ge(1-o(1))E[Y_{W'}]$, $Z\le Y_{W'}$, and
$$p_n(\tau)\ge P(Z>0)\ge\frac{E[Z]^2}{E[Y_{W'}^2]}\to1.\qquad\textbf{Q.E.D.}$$

**(c).** Let $n=n^*_k$, $m_t=\lceil\log(n/4)\rceil$, so $a_t=n2^{-m_t}\in(2,4]$, and $W'=\{m_t,m_t+1,m_t+2\}$ (the values $a_t,a_t/2,a_t/4$). Given a core with $|E|=m$, the probability that a candidate for $\upsilon_3$ exists is
$$q(a)+o(1),\qquad q(a)=\mathbf E\big[1-e^{-\frac a2 2^{-t}}\big],\quad t\sim\mathrm{Poisson}(a),$$
since $|T_0|$ is asymptotically Poisson with mean $a$. By Lemmas 2 and 3,
$$p_n(\upsilon_3)\ge\frac{E[Z]^2}{E[Y_{W'}^2]}\ge\frac{S_1^2}{S_0+S_0^2}-o(1),\qquad S_0=\frac1{4\pi}\sum_{j=0}^2a_t2^{-j},\quad S_1=\frac1{4\pi}\sum_{j=0}^2a_t2^{-j}q(a_t2^{-j}).$$
The minimum over $a_t\in[2,4]$ is $0.0143$ (check script; $q(1)=0.252$, $q(2)=0.280$, $q(4)=0.200$). **Q.E.D.**

**(a).** By Lemma 1, outside $\neg H$ some core $(D,y_C,y_B)$ with (C1)–(C3) has a point $r\notin D\cup E$ with $r\to y_C$, $r\to y_B$ and all successors in $T$ seeing $E$. For a fixed core with $|E|=m$, and a fixed $r$, the conditions on $r$ concern the arrows $r\to y_C$, $r\to y_B$, $r\to v$ and those from $v\in T\setminus\{r\}$ into $E$. Apart from $r\to y_C$, which points into $D$ and takes $r$ out of the points that may lie in $E$, these are disjoint from the core's arrows; they hold with probability at most $(1-2^{-k})^{-1}\frac14\beta_m^{\,n-k-m-1}$, the factor $(1-2^{-k})^{-1}$ from that change in the binomial count of $E$ (it is absorbed in $C$). So
$$p_n(\psi_3)\le n^2(3/4)^{n-2}+\sum_{k,m}e^\kappa_{k,m}\min\Big(1,\ \frac n4\beta_m^{\,n-k-m-1}\Big).$$
Now follow the proof of Theorem 228(c) for $\tau_2''$, whose bound (1) is $e^\kappa_{k,m}$ times $\gamma\beta_m^{\,n-k-m-1}$ (Lemma 2). In each step replace that factor by $\min(1,\frac n4\beta_m^{\,n-k-m-1})\le\min(1,ne^{-a/4})$:
- Steps 1 and 3 do not use $\beta_m$.
- In Step 2 ($a\ge(\log n)^3$) the factor is at most $ne^{-(\log n)^3/4}$.
- In Step 4 the estimate (E) becomes
$$e^\kappa_{k,m}\min(1,ne^{-a/4})\le\frac C{\min(\theta,1)}e^{2kg(\theta)}\theta^{\,j-k}\frac{a^2\min(1,ne^{-a/4})}{\sqrt{kj}}.$$
  With $\theta^{\,m-k}=(\theta k/a)^{\log\theta}$, the sum over the geometric sequence of values of $a$ is
$$\sum_ma^{2-\log\theta}\min(1,ne^{-a/4})\le C(4\ln n)^{2-\log\theta}.$$
  For $a\le4\ln n$ this is a geometric sum. For $a>4\ln n$, $ne^{-a/4}\le e^{-(a-4\ln n)/4}$; with $a=2^s\cdot4\ln n$ ($s\ge1$) these terms are at most $(4\ln n)^{2-\log\theta}2^{s(2-\log\theta)}n^{-(2^s-1)}$, so their sum is $O((4\ln n)^{2-\log\theta})$.
  - For $\frac12\le\theta<3.5$, with $\ln n\le k$ for the $k$ in question, $\sum_m\le Ce^{2kg(\theta)}(\theta k)^{\log\theta}(4\ln n)^{2-\log\theta}/k\le C\,k\,e^{2kg(\theta)}$.
  - For $\theta<\frac12$ the extra factor $(4\ln n)^{3+\log k}=e^{O(\log^2k)}$ is beaten by $e^{-1.27k}$.

So, as in Theorem 228, outside $W$:
- the $k$ with $\frac12\le\theta<1.5$ give $Cke^{-0.074k}\to0$;
- the $k$ with $1.5\le\theta<3.5$ and $|\theta-2|\ge5\sqrt{\ln k/k}$ give $Ck\,e^{-2.04\ln k}=Ck^{-1.04}\to0$;
- all other terms tend to 0.

At $\theta=2$ the bound is $O(k)=O(\log n)$. **Q.E.D.**

**The corollary.** A frame validates $\neg\hat\tau$ iff no point has the type $\tau$. By (b) and (c), $\limsup_np_n(\tau)>0$, so $\neg\hat\tau\notin ML^{as}$. By (a) and Theorem 232, $p_n(\tau)\to0$ outside a set of sizes of density 0, so $\neg\hat\tau\in ML^d$. **Q.E.D.**

## Remarks

- **One core, three types.** The types differ only in what the successors of $r$ in $D$ and in $E$, other than $y_C$ and $y_B$, must do.
  - In $\psi_3$ nothing is required, so about $n/4$ points can serve as $r$, as long as $r$ avoids the about $a$ points of $T$ that miss $E$. The cores with $a$ up to about $\log n$ count, and the first moment grows like $\log n$.
  - In $\upsilon_2$, $r$ must miss the rest of $D$, so about $u/2\approx k$ points qualify, and the cores with $a$ up to about $\log k$ count.
  - In $\upsilon_3$, $r$ must miss the rest of $E$, so only about $a/2$ points qualify, a bounded number. This is the regime of $\tau_2$ (Theorem 229): probability bounded away from 0, and presumably from 1.

  This corrects the first-moment heuristics of Theorem 232, which counted the quadruples $(D,r,y_C,y_B)$ and so multiplied the count of cores by the number of choices of $r$.
- **Rates.** The bound $E[Y_{W'}]\ge A/4\pi$ with $A=\frac13\log k$ grows extremely slowly: the bound is $0.150$, $0.203$ and $0.256$ at $k=50$, $200$ and $800$ (the computed $E[Y_{W'}]$ is $0.17$, $0.21$, $0.47$), and it reaches 1 only for $\log k\approx38$; the true $E[Y_{W'}]$, between $A/4\pi$ and $A/2\pi$, reaches 1 somewhere between $\log k\approx19$ and $38$. For $\psi_3$ one can presumably take $A$ up to a small multiple of $\log n$, giving $1-O(1/\log n)$; Lemmas 2 and 3 are written only for $A\le\log k$. For $\upsilon_2$, $A$ must stay below about $\log k$, since each core has only about $k$ candidates for $r$. The theorem is asymptotic and gives nothing at sizes that can be simulated.
- **Frames.** For the finite frame property, frames that realise these types and are not absent are still needed ([Proposition 218](218-the-finite-frame-property-type-by-type.md)). They would be read off from the cores and a candidate $r$, as in [Theorem 230](230-frames-that-realise-the-bounded-type.md). Here $|E|$ is close to $\log n$, so the borderline classes and sign patterns of that theorem return, and for $\upsilon_2$ also the second level of [Theorem 231](231-the-siblings-of-the-bounded-type.md): the points that see $D$ only through $y_C$. Not done here. (*Added 11 December 2026:* done in [Theorem 238](238-frames-for-the-last-three-types-without-g1.md).)
- **What is left without $g_1$.** With this theorem, every one of the 43 normal forms without $g_1$ has its formula placed relative to $ML^{as}$ and $ML^d$. Of the types that are realised, only these three lack a frame that is not absent. (*Added 11 December 2026:* [Theorem 238](238-frames-for-the-last-three-types-without-g1.md) supplies them; every type without $g_1$ is now classified.)

## Check

- [`scripts/thm235_check.py`](../scripts/thm235_check.py) (standard library, about 10 seconds).
  - Lemma 1 for $\psi_3$ on 7,229 random frames in $H$ with 10 to 12 points, over the independent colour-1 sets of size 1 to 4 (on $H$ the colour-1 set is independent): 300 occurrences of $\psi_3$, the conditions held in all.
  - Lemma 4 on 2,992 random frames with 9 to 13 points: 200, 269 and 216 candidates for $\upsilon_2$, $\upsilon_3$, $\psi_3$, each giving $r$ the predicted type, computed from the definitions.
  - $e^\kappa_{k,m}$ against $a/4\pi$ at $n^*_k$: the ratio is $0.67$, $0.84$, $0.93$ at $a\approx0.78$ for $k=50,200,800$, and lower for $a\approx1/k$ ($0.29$, $0.56$, $0.79$), so the convergence is slow. $E[Y_{W'}]$ for $A=\frac13\log k$: $0.166$, $0.208$, $0.470$.
  - The union bound of (a): its largest value over a period of $\log n$ is $2^{2.38}$, $2^{3.51}$, $2^{4.58}$, $2^{5.58}$, $2^{6.64}$ near $n=2^{40},\dots,2^{640}$ (about one bit per doubling of $\log n$, as $O(\log n)$ predicts), and its smallest value is $2^{-92}$ near $2^{640}$.
  - The constant $0.0143$.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with corrections (made): the constant of (c) is $0.01438$, so the bound is stated as $0.0143$ (it had been rounded up to $0.0144$); the tail of the sum in Step 4 of (a); the factor for the conditions on $r$ in (a) ($r\to y_C$ points into $D$); the probability of no candidate for $\psi_3$ only as an upper bound; the wording of Lemma 2, of Lemma 3(ii) ($B$ defined) and of the remarks on rates and on what is left. The referee checked Lemmas 1 and 4 by hand, Lemma 2 against an exhaustive enumeration of all frames with 4 points in exact rationals, every case of Lemma 3 apart from the likelihood-ratio computation taken over from Theorem 229, the restoring of $r$, the transfer of Theorem 228's Steps 1 to 4, recomputed the constant with its own code (best with three scales), and confirmed with the repository's code that each of the 43 normal forms without $g_1$ is now placed relative to $ML^{as}$ and $ML^d$.
- *Lean: verified with a constant (21 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S235.S235_ups2`, `S235_ups3`, `S235_psi3`, `S235a`, `S235_notMem₂`, `S235_notMem₃`, `S235_notMem_psi3`, `S235_MLd_psi3`, `S235_lemma4` (`Maths/Statements/S235.lean`, `Maths/Random/S235*.lean`), at p = 1/2: all three types realised with probability at least e^(−12)/16384 along 2k2^k, ψ₃ not realised outside a set of density 0, so the three formulae are in ML^d \ ML^as without a limiting probability. **Not verified:** p → 1 for υ₂, ψ₃; the constant 0.0143 for υ₃; the asymptotics of Lemmas 2 and 3. In Lemma 4 the hypothesis "r has an arrow into T \ {r}" is not needed. No error found. Only the standard axioms; the Lean statement is still to be read by the author.
