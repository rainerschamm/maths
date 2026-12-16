# Theorem 223: A realisation criterion for 3-types: an independent set, a few points of colour 1, and witnesses

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. Extends [Theorem 222](222-the-smallest-open-type-is-realised.md)(a) from one special point to a bounded number; the second moment of Theorems [207](207-the-type-t-in-random-frames.md) and 222 with the coincidences of special points handled uniformly. [Index and notation](README.md).*

Let $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $\frac12$. Logarithms are to base 2. Types are as in [Proposition 219](219-the-three-types-with-one-variable.md): $g_0=(0,\{0,1\})$, $g_1=(1,\{0,1\})$, $d_1=(1,\{0\})$, $e_0=(0,\{0\})$; a 2-type is $(c,X)$ with $X$ a set of 1-types, and a 3-type is $\tau=(c,T)$ with $T$ a set of 2-types. A frame *realises* $\tau$ if under some valuation some point has the type $\tau$.

## Schemes

A *scheme* for $\tau=(c,T)$ is $\Sigma=(h,r_S,r_G,W)$ with $h\ge0$ an integer, $r_S,r_G\in\{0,1\}$ ($r_G=0$ if $h=0$), and $W\subseteq T$ a set of 2-types each containing $g_0$, with $h\ge1$ if some member of $W$ contains $g_1$. It describes the configuration below: a set $S$ of $k$ points of type $d_1$, a set $G$ of $h$ points of type $g_1$, the point $r$, and one *witness* $w_\sigma$ for each $\sigma\in W$. The *special points* are $P=\{r\}\cup\{w_\sigma:\sigma\in W\}$.

*Flags.* For $\sigma=(c_\sigma,X)\in W$: $w_\sigma$ has the colour $c_\sigma$, has arrows into $S$ iff $d_1\in X$, into $G$ iff $g_1\in X$, and *must miss $e_0$* iff $e_0\notin X$. The point $r$ has the colour $c$, arrows into $S$ iff $r_S=1$, into $G$ iff $r_G=1$. $P_1$ is the set of special points of colour 1.

*1-types of the special points.* $t(w_\sigma)=(c_\sigma,\{0,1\})$ if $d_1\in X$ or $g_1\in X$, else $(c_\sigma,\{0\})$; $t(r)=(c,\{0,1\})$ if $r_S=1$, $r_G=1$ or some witness has the colour 1, else $(c,\{0\})$.

*Profiles.* A profile is $\pi=(b,A)$ with $b\in\{0,1\}$ and $A\subseteq P$ (whether a point has an arrow into $G$, and the set of special points it has arrows to). Put $\operatorname{seen}(\pi)=\{t(p):p\in A\}\cup(\{g_1\}$ if $b=1)$, the *small 2-type* $s(\pi)=(0,\{g_0,e_0\}\cup\operatorname{seen}(\pi))$, the *bulk 2-types* $(0,\{g_0,d_1\}\cup\operatorname{seen}(\pi))$ and $(0,\{g_0,d_1,e_0\}\cup\operatorname{seen}(\pi))$. $\pi$ is *e0-like* if $b=0$ and $A\cap P_1=\emptyset$. Its weight is $\omega(\pi)=\Pr(b)\,2^{-|P|}$ with $\Pr(b=1)=1-2^{-h}$, so that $\sum_\pi\omega(\pi)=1$. Let $a$ be the number of witnesses that must miss $e_0$, and $\beta(\pi)=1-\frac12[s(\pi)\notin T]$.

*The numbers of the scheme.*
$$\lambda=\sum_\pi\omega(\pi)\Big(1-\beta(\pi)\,2^{-a[\pi\text{ e0-like}]}\Big),\qquad m_e=\sum_{\pi\text{ e0-like}}\omega(\pi)\,\beta(\pi)\,2^{-a},$$
$N_2=[c=1\text{ and }r_S=0]+\#\{\sigma\in W:c_\sigma=1,\ d_1\notin\sigma\}$, and for $\theta>0$ the set $T(\Sigma,\theta)$ is the union of

- the small 2-types $s(\pi)$ that lie in $T$, over all profiles of positive weight;
- the bulk 2-types with $e_0$, over all profiles of positive weight; and those without $e_0$ if $\theta m_e<1$;
- $(1,\{g_0,e_0\})$ if $r_S=1$; $(1,\{g_0,g_1,d_1,e_0\})$ if $r_G=1$;
- $W$.

**Theorem 223.** Let $\tau=(c,T)$, let $\Sigma$ be a scheme for $\tau$ and $\theta>0$ such that

- (H1) $T(\Sigma,\theta)=T$;
- (H2) $m_e>0$ and $\theta m_e\ne1$;
- (H3) $\dfrac{1+\ln\theta-\theta\lambda}{\ln2}>N_2$.

(a) Along the sizes $n_k=\lceil\theta k2^k\rceil$ the probability that $\mathcal G_{n_k}$ realises $\tau$ tends to $1$. So $\neg\hat\tau\notin ML^{as}$.

(b) If (H1) to (H3) hold for every $\theta$ in an interval $[\theta_1,\theta_2]$ with $\theta_2>2\theta_1$, the probability that $\mathcal G_n$ realises $\tau$ tends to $1$ along all $n$. So $\neg\hat\tau$ is in none of the logics $ML^d$, $ML^{as}_A$ ($A$ infinite).

The same holds for the type obtained by exchanging the colours (exchange the valuation with its complement).

*The instance of Theorem 222.* For $t_0=(0,\{(0,\{g_0,d_1,e_0\})\})$ take $h=0$, $r_S=0$, $W=\emptyset$. Every profile is e0-like with $s(\pi)=(0,\{g_0,e_0\})\notin T$, so $\lambda=m_e=\frac12$ and $N_2=0$. The bulk 2-type without $e_0$, $(0,\{g_0,d_1\})$, is not in $T$, so (H1) needs $\theta>2$, and (H3) is $1+\ln\theta-\theta/2>0$, that is $\theta<5.36$. The interval $(2,5.36)$ has ratio more than $2$, so (b) gives Theorem 222(a) again.

## The configuration

Let $s=h+|P|$. A configuration is $Z=(S,G,P)$: a set $S$ of $k$ points, a set $G$ of $h$ points and distinct points for the roles in $P$, all different. Under the valuation true exactly on $S\cup G\cup P_1$, let $D_Z$ be the event that:

- (Z1) no point of $S$ has an arrow to a point of $S$ (loops included);
- (Z2) no point of $S$ has an arrow to a point of $G\cup P_1$;
- (Z3) a special point without arrows into $S$ (a witness $w_\sigma$ with $d_1\notin\sigma$; $r$ if $r_S=0$) has no arrow to a point of $S$;
- (Z4) among $G\cup P$: every point of $G$ has an arrow to every point of $G\cup P$ (loops included); a special point has an arrow to every point of $G$ if it has arrows into $G$ and to none otherwise; $r$ has an arrow to every witness; there is no other arrow between points of $P$ (no loops at points of $P$, no arrow from a witness to $r$ or to another witness);
- (Z5) no point $v\notin Z$ without an arrow into $S$ is *forbidden*, where $v$ is forbidden if, with $\pi(v)$ its profile, either $r\to v$ and $s(\pi(v))\notin T$, or $\pi(v)$ is e0-like and some witness that must miss $e_0$ has an arrow to $v$.

For a special point $p$ let $c_p\in\{0,1,2\}$ be the number of the blocks of $k$ arrows that (Z2) and (Z3) prescribe between $p$ and $S$ (one for $S\to p$ if $p$ has the colour 1, one for $p\to S$ if $p$ has no arrows into $S$), and $c_g=1$ for $g\in G$. So $c_p=2$ for exactly $N_2$ special points. (Z1) to (Z4) prescribe $a(k)=k^2+k\sum_{x\in G\cup P}c_x+a_0$ arrows, with $a_0$ the number prescribed by (Z4), a constant. The event in (Z5) for a point $v\notin Z$ concerns the arrows from $v$ into $S\cup G\cup P$ and from $P$ to $v$, so it has the same probability $q_0=2^{-k}\lambda$ for every $v$ ($2^{-k}$ for no arrow into $S$, and then $\lambda$ is exactly the probability of being forbidden: given the profile, $r\to v$ is excluded when $s(\pi)\notin T$, with probability $\frac12$, and when $\pi$ is e0-like, all $a$ arrows from the witnesses that must miss $e_0$ must be absent). Different points $v$ concern different arrows, none prescribed. Hence
$$P(D_Z)=2^{-a(k)}(1-q_0)^{n-k-s}.$$

Let $Y$ be the number of configurations $Z$ with $D_Z$ and $u=n2^{-k}$, so $u=\theta k+o(1)$ along $n_k$. With $M=\binom nk2^{-k^2}=e^{k(1+\ln\theta)+O(\log k)}$ (Theorem 207), $2^{-k}=u/n$ and $(1-q_0)^n=e^{-u\lambda+o(1)}$:
$$E[Y]=(n)_s\binom{n-s}k2^{-a(k)}(1-q_0)^{n-k-s}=M\,e^{-u\lambda}\prod_{x\in G\cup P}n^{1-c_x}\cdot2^{O(\log k)},$$
so $\log E[Y]=k\big(\frac{1+\ln\theta-\theta\lambda}{\ln2}+\sum_x(1-c_x)\big)+O(\log k)\ge k\big(\frac{1+\ln\theta-\theta\lambda}{\ln2}-N_2\big)+O(\log k)\to\infty$ by (H3).

## Lemma 1: the second moment

**Lemma 1.** Under (H3), $E[Y^2]\le(1+o(1))E[Y]^2$ along $n_k$.

*Proof.* Since $P(D_Z)$ is the same for all $Z$, $E[Y^2]/E[Y]^2$ is the average over $Z'$ of $R(Z,Z')=P(D_Z\cap D_{Z'})/(P(D_Z)P(D_{Z'}))$, for a fixed $Z$. Let $i=|S'\cap Z|$, let $Q$ be the set of the roles of $Z'$ in $G'\cup P'$ whose point lies in $Z$, and $q=|Q|$.

*The ratio.* Let $b$ be the number of arrows prescribed by both $Z$ and $Z'$ (with the same value; if some arrow is prescribed with different values, $R=0$). For $v\notin Z\cup Z'$ the conditions (Z5) of $Z$ and $Z'$ concern arrows between $v$ and $Z\cup Z'$, which neither prescribes, so they are independent of the prescribed arrows and of each other for different $v$. Dropping (Z5) at the points of $Z\cup Z'$,
$$P(D_Z\cap D_{Z'})\le2^{-a(k)-a(k)+b}\prod_{v\notin Z\cup Z'}(1-2q_0+q_{ZZ'}),$$
with $q_{ZZ'}$ the probability that $v$ is forbidden for both. Being forbidden for $Z$ is determined by the arrows from $v$ into $S$, $G$, $P$ and from $P$ to $v$, and being forbidden for $Z'$ needs in particular no arrow from $v$ into $S'\setminus Z$, which has $k-i$ points outside $Z$. So $q_{ZZ'}\le2^{-(k-i)}q_0$. As $(1-2q_0+x)/(1-q_0)^2\le1+x/(1-q_0)^2$ and $(1-q_0)^{-2(k+s)}=1+o(1)$,
$$R(Z,Z')\le(1+o(1))\,2^b\exp\big((1+o(1))\,u\lambda2^{-(k-i)}\big).$$
Every arrow prescribed by both joins two points of $Z\cap Z'$ and is prescribed by $Z'$: inside $S'\cap Z$ at most $i^2$ arrows, between $S'\cap Z$ and the point of a role $\rho\in Q$ at most $c_\rho i$ (the blocks of (Z2), (Z3) of $Z'$ restricted to $S'\cap Z$), and at most $a_0$ among the points of the roles in $Q$. So $b\le i^2+ic_Q+a_0$ with $c_Q=\sum_{\rho\in Q}c_\rho\le2q$.

*The count.* Given $i$, $Q$, the $i$ points of $S'\cap Z$ and the points of $Z$ taken by the roles in $Q$, there are at most $\binom n{k-i}n^{s-q}$ configurations $Z'$; these choices number at most $\binom{k+s}i\binom sq(k+s)^q$; and there are $(n)_s\binom{n-s}k=(1+o(1))n^s\binom nk$ configurations in all. So the contribution of $(i,Q)$ to the average of $R$ is at most
$$C\,\binom{k+s}i\frac{\binom n{k-i}}{\binom nk}\,2^{i^2+ic_Q}\Big(\frac{k+s}n\Big)^q\exp\big((1+o(1))u\lambda2^{-(k-i)}\big),$$
with $C$ depending only on $s$ (on $\binom sq$ and $2^{a_0}$; $C=1+o(1)$ when $q=0$).

*Small overlaps*, $i\le i_0=k-\lceil2\log k\rceil$. Then $2^i\le n/(uk^2)$ and the exponential is $1+o(1)$. With $\binom{k+s}i\le(k+s)^i$ and $\binom n{k-i}/\binom nk\le(k/(n-k))^i$: $(k+s)^i(k/(n-k))^i2^{i^2}\le\big((k+s)k2^i/(n-k)\big)^i\le(2/u)^i$, and $2^{2iq}((k+s)/n)^q=(2^i\cdot2^i(k+s)/n)^q\le(2^{i+1}/(uk))^q$, for large $k$. So the contribution is at most $C(2^{q+1}/u)^i(2/(uk))^q$. Summed over $1\le i\le i_0$ with $q=0$, and over $0\le i\le i_0$ and the finitely many $Q\ne\emptyset$, this is $O(1/u)\to0$. The term $i=q=0$ (disjoint configurations) contributes at most $1+o(1)$.

*Large overlaps*, $i>i_0$, $l=k-i<\lceil2\log k\rceil$. Now $\binom{k+s}i=\binom{k+s}{l+s}\le(k+s)^{l+s}$, $\binom n{k-i}2^{i^2}/\binom nk\le n^l2^{k^2-2kl+l^2}/\binom nk=(u^22^l/n)^l/M$, $2^{ic_Q}\le2^{kc_Q}=(n/u)^{c_Q}$, and the exponential is at most $(1+o(1))e^{u\lambda}$ (the $o(1)$ in the exponent is $O(u/n)$). So the contribution is at most
$$C(k+s)^{l+s}\Big(\frac{2u^2k^2}n\Big)^l\frac{e^{u\lambda}}M\,(k+s)^q\,u^{-c_Q}\,n^{c_Q-q},$$
and the sum over $l\ge0$ is $k^{O(1)}n^{c_Q-q}/(Me^{-u\lambda})$. Every role has $c_\rho\le2$, and the roles with $c_\rho=2$ are among the $N_2$ special points with two blocks, so $c_Q-q\le N_2$. With $\log n=k+O(\log k)$ and $\log(Me^{-u\lambda})=k(1+\ln\theta-\theta\lambda)/\ln2+O(\log k)$, the logarithm of the contribution is at most $-k\big(\frac{1+\ln\theta-\theta\lambda}{\ln2}-N_2\big)+O(\log k)\to-\infty$ by (H3). There are finitely many $Q$.

So $E[Y^2]/E[Y]^2\le1+o(1)$. **Q.E.D.**

## Lemma 2: the structure given $D_Z$

Fix $Z$ and condition on $D_Z$. The prescribed arrows are fixed; for each point $v\notin Z$ its *pattern* (its arrows into $S\cup G\cup P$ and the arrows from $P$ to $v$) is uniform on the patterns that are not forbidden, independently for different $v$; every other arrow is a fair coin, independent of the patterns. Call a point $v\notin Z$ *bulk* if it has an arrow into $S$ (then nothing about its pattern is excluded), and let $B$ be the set of bulk points and $E$ the set of the points $v\notin Z$ without an arrow into $S$ whose profile is e0-like. Fix $\varepsilon>0$ with $\varepsilon<|\theta m_e-1|$ and $\varepsilon<\theta m_e/2$.

**Lemma 2.** Given $D_Z$, with probability $1-o(1)$ (uniformly in $Z$):

- (S1) every point has an arrow to a point of $B$; for every profile $\pi$ of positive weight there are points of $B$ with profile $\pi$ and an arrow from $r$;
- (S2) $(\theta m_e-\varepsilon)k\le|E|\le(\theta m_e+\varepsilon)k$, and at most $2u$ points outside $Z$ have no arrow into $S$;
- (S3) every point of $S\cup G$, every witness that does not have to miss $e_0$, and every point outside $Z$ without an arrow into $S$, has an arrow to a point of $E$;
- (S4) if $\theta m_e>1$, every point of $B$ has an arrow to a point of $E$; if $\theta m_e<1$, for every profile $\pi$ some points of $B$ with profile $\pi$ and an arrow from $r$ have an arrow into $E$ and some have none;
- (S5) for every profile $\pi$ of positive weight with $s(\pi)\in T$ there is a point $v\notin Z$ without an arrow into $S$, with profile $\pi$, with $r\to v$;
- (S6) every point of $G$, every special point with arrows into $S$ (including $r$ if $r_S=1$) has an arrow to a point of $S$.

*Proof.* A point $v\notin Z$ is bulk with probability at least $1-2^{-k}$, and given that, the rest of its pattern is uniform. (S1): $|B|\ge n/2$ outside probability $e^{-cn}$; for any point $x$ the arrows from $x$ to the points of $B$ are fair coins (for $x\notin P$ they are not part of any pattern; for $x\in P$ they are part of the pattern of a bulk point, which is uniform), so $x$ misses $B$ with probability at most $2^{-n/2}$; each of the boundedly many classes of bulk points with a given profile and $r\to v$ has expected size at least $n/(2\cdot4^{s+1})$. (S2): $|E|$ is binomial with mean $(n-k-s)2^{-k}m_e/(1-q_0)=(\theta m_e+o(1))k$, and the number of points without an arrow into $S$ has mean at most $u+1$; Chernoff. (S3): for $v\in E$ the arrows from $x$ to $v$ are fair coins: for $x\notin P$ they are in no pattern; for a witness $x$ that does not have to miss $e_0$ the arrow $x\to v$ is in the pattern of $v$ but does not enter the condition (Z5), so it stays fair given $v\in E$. Given (S2) the failure probability is at most $(k+s+2u)2^{-(\theta m_e-\varepsilon)k}\to0$. (S4): the arrows from bulk points to points of $E$ are fair coins independent of $E$. If $\theta m_e>1$, a bulk point misses $E$ with probability $2^{-|E|}$, and $n2^{-(\theta m_e-\varepsilon)k}=2^{(1-\theta m_e+\varepsilon)k+O(\log k)}\to0$. If $\theta m_e<1$, each class $C$ of (S1) has $|C|\ge n/4^{s+2}$ with high probability, $P(\text{all of }C\text{ see }E)\le\exp(-|C|2^{-|E|})\le\exp(-2^{(1-\theta m_e-\varepsilon)k-O(\log k)})$, and $P(\text{none sees }E)=2^{-|E||C|}$. (S5): when $s(\pi)\in T$, the points with profile $\pi$, no arrow into $S$, $r\to v$ and no arrow from a witness that must miss $e_0$ are not forbidden; their number is binomial with mean at least $(n-k-s)2^{-k}\omega(\pi)2^{-|P|}\ge cu\to\infty$. (S6): these arrows are not prescribed, so each such point misses $S$ with probability $2^{-k}$. **Q.E.D.**

## Proof of the theorem

Let $Y^*$ count the configurations $Z$ for which $D_Z$ and (S1) to (S6) hold. By Lemma 2, $E[Y^*]=(1-o(1))E[Y]$, and $E[Y^{*2}]\le E[Y^2]$, so by Lemma 1 $P(Y^*>0)\ge E[Y^*]^2/E[Y^{*2}]\to1$. Take $Z$ counted by $Y^*$ and the valuation true exactly on $S\cup G\cup P_1$.

*1-types.* Every point has a successor in $B$, of colour 0 (S1). A point of $S$ has the colour 1 and only successors of colour 0 ((Z1), (Z2): outside points and special points of colour 0): $d_1$. A point of $G$ has the colour 1 and a loop: $g_1$. A bulk point has the colour 0 and an arrow into $S$: $g_0$. A point outside $Z$ without an arrow into $S$ has the colour 0 and is $e_0$ exactly if it has no arrow into $G\cup P_1$, that is if it lies in $E$; otherwise $g_0$. A special point $p$ sees colour 1 exactly if it has an arrow into $S$ ((Z3), (S6)) or into $G$ ((Z4)), or, for $r$, to a witness of colour 1 ((Z4): the witnesses have no arrows to special points); so its 1-type is $t(p)$.

*The successors of $r$.* They are:

- *bulk points*: a bulk point $v$ with profile $\pi$ sees $d_1$ (in $S$), $g_0$ (in $B$), $g_1$ iff it has an arrow into $G$ or to a special point of type $g_1$, the 1-types $t(p)$ of the special points it sees, and $e_0$ iff it has an arrow into $E$ or to a special point of type $e_0$. Its 2-type is a bulk 2-type of $\pi$, with $e_0$ if it has an arrow into $E$. By (S1) and (S4), the 2-types of the bulk successors of $r$ are exactly the bulk 2-types with $e_0$, and those without $e_0$ too iff $\theta m_e<1$;
- *points outside $Z$ without an arrow into $S$*: such a successor $v$ is not forbidden, so $s(\pi(v))\in T$; it sees $g_0$ (S1), $e_0$ (S3), and $\operatorname{seen}(\pi(v))$, and nothing else, so its 2-type is $s(\pi(v))$; by (S5) every $s(\pi)\in T$ occurs;
- *points of $S$*, if $r_S=1$ (they exist by (S6); if $r_S=0$ there are none by (Z3)): a point of $S$ sees only points of colour 0: bulk points ($g_0$), points of $E$ ($e_0$, by (S3)), and special points of colour 0, whose 1-types are $g_0$ or $e_0$. Its 2-type is $(1,\{g_0,e_0\})$;
- *points of $G$*, if $r_G=1$: such a point sees $S$ (S6), itself, $B$, $E$ (S3) and the special points; its 2-type is $(1,\{g_0,g_1,d_1,e_0\})$;
- *the witnesses* $w_\sigma$, $\sigma=(c_\sigma,X)\in W$: $w_\sigma$ sees $g_0$ (S1), $d_1$ iff $d_1\in X$ ((Z3), (S6)), $g_1$ iff $g_1\in X$ ((Z4); $h\ge1$ then), no special point, and among the points outside $Z$ only points of types $g_0$ and $e_0$; it sees $e_0$ iff $e_0\in X$: if $e_0\in X$ by (S3), and if $e_0\notin X$ then it has no arrow into $E$ by (Z5), and the points of type $e_0$ outside $Z$ are exactly those of $E$. Its 2-type is $\sigma$.

$r$ has no loop and no other successors ((Z4)). So the set of the 2-types of the successors of $r$ is $T(\Sigma,\theta)=T$ by (H1), and $r$ has the colour $c$: $r$ has the type $\tau$. This proves (a): $\neg\hat\tau$ is refuted on $\mathcal G_{n_k}$ with probability tending to 1, so it is not almost surely valid.

(b) For every $n$ there is $k$ with $\theta_n=n2^{-k}/k\in[\theta_1,\theta_2]$ once $\theta_2/\theta_1>2(k+1)/k$, since consecutive values of $n2^{-k}/k$ differ by the factor $2(k+1)/k$. The bounds above hold with $u=\theta_nk$, and every $o(1)$ is uniform for $\theta$ in the compact interval $[\theta_1,\theta_2]$ (the margins in (H2) and (H3) are bounded away from 0 there, and $(H1)$ holds on the same side of $1/m_e$). So $P(\mathcal G_n\text{ realises }\tau)\to1$. **Q.E.D.**

## Remarks

- **What the criterion covers.** [`scripts/thm223_check.py`](../scripts/thm223_check.py) searches, for each normal form, a scheme with $h\in\{0,1,2,3,4,6,8,10,14,20,30\}$ and at most eight witnesses (adding a witness for every 2-type of $T$ not yet produced until $T(\Sigma,\theta)=T$ or a 2-type outside $T$ is produced) and the best $\theta$. It finds schemes for **12,227** of the 65,761 normal forms (8,027 with $h\le4$ alone). All of them are open for [Theorem 220](220-a-general-first-moment-criterion.md); none is shown never realised by Theorem 220 or [Theorem 221](221-three-large-blocks.md), and none is critical. Since a scheme gives a configuration in random frames, this is a consistency check of the three theorems. 12,083 of them are among the 59,169 types that Theorems 220 and 221 leave open or critical and that no frame known not to be absent realises. (Counts with the list of known types regenerated in December 2026, [`depth3_known_types.py`](../scripts/depth3_known_types.py); with the first list they were 12,100 of 59,368.) For 8,833 the scheme found has a window of $\theta$ of ratio more than 2, so (b) applies. Schemes with at most three witnesses suffice for 2,857 types; the largest use eight, and $N_2$ is at most 4.
- **Large $G$.** For all but 179 of the types the best scheme found has $h=30$. A larger $G$ makes the points without an arrow into $G$ rare ($2^{-h}$), and with them the e0-like profiles and most of the forbidden mass: $\lambda$ tends to its value over the profiles with $b=1$, and $m_e$ to $0$ (but stays positive for fixed $h$). Since $\theta m_e<1$ then, the bulk 2-types without $e_0$ must lie in $T$. The asymptotics set in very late: $E$ has about $\theta m_ek$ points, which needs $k\gg2^h$. That is enough for (a) and (b), which are statements about $n\to\infty$.
- **Why the forbidden points are charged once.** In the heuristic search of [depth-three-types.md](../depth-three-types.md) each witness that must miss $e_0$ paid $2^{-|E|}$ for a set $E$ of typical size, and its budget charged the witnesses one by one. That is not a second-moment condition: given $S$, all such witnesses miss the same set $E$, so two configurations with the same $S$ and different witnesses are positively correlated through $|E|$. The theorem counts instead the configurations in which these witnesses and $r$ avoid their forbidden points, with $E$ of whatever size results ($\theta m_e k$); the cost $e^{-u\lambda}$ is paid once by the count of $S$, and the second moment is clean. The price is (H2): $E$ is smaller than in the model, so the bulk 2-types without $e_0$ appear already when $\theta m_e<1$.
- **What is not covered.** A set $G$ of about $\gamma\log n$ points (the pool regime of the heuristic search), a second independent block, and special points that see only part of $S$ would each need a second moment over two blocks of logarithmic size. The finite frames: a frame read off from the configuration, as in Theorem 222(b), would need every small class to have more than $\log n$ points, which fails for most schemes: $|E|\approx\theta m_ek$ and the small classes have about $\theta k2^{-s}$ points, both below $\log n$ for most schemes (for $h=30$ far below); so the theorem says that $\neg\hat\tau\notin ML^{as}$, not that $\tau$ is realised by a frame that is not absent. *Superseded by [Theorem 224](224-frames-for-the-realisation-criterion.md):* sorting the bulk by the classes of points without an arrow into $S$ that it sees removes the need for classes of more than $\log n$ points, and every type covered here is realised by a frame that is not absent.
- **Other $p$.** Not worked out.

## Check

- [`scripts/thm223_check.py`](../scripts/thm223_check.py) (standard library): the scheme of $t_0$ (as above); the criterion over all normal forms, with the consistency check against Theorems 220 and 221; with the files of the types realised by frames known not to be absent, the number of new types; and *cluster frames*: for 100 random schemes with at most four special points (seed 223), a finite frame with one point for $S$, one for $G$, one for each special point and one for each class of outside points (profile, arrows from $r$ and from the witnesses that must miss $e_0$, and for bulk classes an arrow into $E$ or not), with $X\to Y$ standing for "every point of $X$ has a successor in $Y$" as in Lemma 2, and the forbidden classes removed. The 3-type at $r$ computed on this frame is exactly $T$ in all 100, which checks the type computation in the proof by a second route. It is not independent of Lemma 2, whose structural claims it builds in. The full run takes about 8 minutes. Planted configurations were tried and dropped: at simulable sizes ($k\le10$) the set $E$ is nearly empty for most schemes.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: the mathematics is correct. Corrections made: a bug in the script's choice of $\theta$ (it was capped at $10^{12}$, which put some schemes on the wrong side of $1/m_e$; the counts fell from 14,145 to 12,227), the remarks on the range of $h$ and the counts, "profiles of positive weight" (for $h=0$), a garbled parenthesis, and the description of the cluster-frame check. The referee checked every step of Lemmas 1 and 2 by hand, including the overlap patterns where roles differ between $Z$ and $Z'$. It also wrote its own code: $\lambda$, $m_e$, $N_2$, $a(k)$ and $T(\Sigma,\theta)$ from raw arrow patterns, agreeing with the script on 741 schemes with $h\le4$; and a sampler of the law of the frame given $D_Z$ by rejection, for $k=4,5$ and $n$ up to 26,000. On the side $\theta m_e>1$ the sampled 3-type of $r$ was exactly $T$ every time. On the side $\theta m_e<1$ the only differences were finite-size effects in the bulk 2-types without $e_0$ (with $|E|\approx8$), and no 2-type outside $T$ ever appeared.
- *Lean: verified (a), (b) (16 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S223.S223a`, `S223b`, `S223a_scheme`, `S223b_scheme`, `S223_t0` (`Maths/Statements/S223.lean`, `Maths/Random/S223*.lean`), at p = 1/2, the limit only, as a general criterion; it re-derives Theorem 222(a). **Not verified:** (c), the colour exchange. The claim that w_σ has the 2-type σ needs σ ⊆ {g₀, g₁, d₁, e₀}, which the definition of a scheme leaves implicit. No error found. Only the standard axioms; the Lean statement is still to be read by the author.
