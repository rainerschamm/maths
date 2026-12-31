# Theorem 240: A two-block realisation criterion: the points that the independent set misses, coloured 1 where the special points allow, and an abundant point r

*New statement (27 December 2026); it had no earlier name. Range of $p$: p = 1/2. Generalises [Theorem 227](227-colouring-the-points-that-the-independent-set-misses.md) (the configuration) with the second moment of [Theorem 223](223-a-realisation-criterion.md), Lemma 1, sharpened by overlap patterns; the frames are read off as in [Theorem 224](224-frames-for-the-realisation-criterion.md) and Theorem 227(c). It makes the levels "plain" and "refined" of the scoping [depth3-g1-realise-scoping.md](../depth3-g1-realise-scoping.md) a theorem, by the single-stage route that the referee of the scoping proposed (the two-stage route of the scoping is not used). Proof by an AI session, not reviewed by a person; checked by one independent AI referee (27 December 2026), see Check. [Index and notation](README.md).*

Notation as in Theorems 223 and 227: $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $\frac12$; logarithms are to base 2 unless written $\ln$; 1-types $g_0=(0,\{0,1\})$, $g_1=(1,\{0,1\})$, $d_1=(1,\{0\})$, $e_0=(0,\{0\})$; 2-types $(c,X)$; 3-types $\tau=(c,T)$. Throughout $n=\theta k2^k$, $u=n2^{-k}=\theta k$.

## Schemes

A *scheme* for $\tau=(c,T)$ is $\Sigma=(\rho_S,\rho_G,z,\ell,W)$ with $\rho_S\in\{\mathrm{none},\mathrm{part}\}$, $\rho_G\in\{\mathrm{excl},\mathrm{part}\}$, $z,\ell\in\{0,1\}$ and $W\subseteq T$ a set of 2-types each containing $g_0$. It describes a configuration with an independent set $S$ of $k$ points and the *special points* $P$:

- the point $r$, of colour $c$; it has arrows into $S$ iff $\rho_S=\mathrm{part}$, it is *excluded* iff $\rho_G=\mathrm{excl}$, and it has a loop iff $\ell=1$;
- one *witness* $w_\sigma$ for each $\sigma=(c_\sigma,X)\in W$, of colour $c_\sigma$, with arrows into $S$ iff $d_1\in X$, *excluded* iff $g_1\notin X$;
- if $z=1$, an auxiliary point $z$ of colour 0, without arrows into $S$, excluded.

$P_1$ and $P_0$ are the special points of colour 1 and 0. A special point is *designated* if it has the colour 0, is excluded, has no arrows into $S$ and has no arrow to a special point of colour 1. The arrows among $P$ are exactly: $r$ to every witness; $r$ to itself iff $\ell=1$; a witness with $e_0\in X$ to every designated point other than itself. The scheme is *admissible* if every witness with $e_0\in X$ has a designated point other than itself. The *1-type* $t(p)$ of a special point is $(c_p,\{0,1\})$ if $p$ has arrows into $S$, is not excluded, or has an arrow to a special point of colour 1 (for $r$ with a loop and $c=1$, to itself); otherwise $(c_p,\{0\})$. Designated points have the type $e_0$.

*Profiles and good profiles.* For $A\subseteq P$ put $\operatorname{seen}(A)=\{t(p):p\in A\}$ and

- the *small 2-type* $s(A)=(0,\{g_0,g_1\}\cup\operatorname{seen}(A))$; $A$ is *bad* if $s(A)\notin T$;
- the *$G$-type* $\gamma(A)=(1,\{g_0,g_1,d_1\}\cup\operatorname{seen}(A))$;
- for $I\subseteq P_0$, the *$S$-type* $\sigma_S(I)=(1,\{g_0\}\cup\operatorname{seen}(I))$.

*The numbers of the scheme.* With $|P|=s$:

- $\lambda=2^{-s-1}\#\{A\subseteq P: s(A)\notin T\}$;
- $q_D=1-2^{-|P_0|-1}\#\{I\subseteq P_0:\sigma_S(I)\notin T\}$ if $\rho_S=\mathrm{part}$, and $q_D=1$ otherwise; $L_D=\log(1/q_D)\in[0,1]$;
- $w_G=2^{-s}\#\{A\subseteq P:\gamma(A)\in T\}$;
- $q=2^{-e'}\cdot\frac12$ if $\rho_G=\mathrm{excl}$ and $q=2^{-e'}\cdot\frac{1+w_G}2$ if $\rho_G=\mathrm{part}$, where $e'$ is the number of excluded special points other than $r$ (the *pool fraction*);
- the *blocks* $b_p=[c_p=1]+[p$ has no arrows into $S]$ and the *costs* $c_p=b_p$ for $p\ne r$, $c_r=b_r+[\rho_S=\mathrm{part}]\,L_D$. So $c_r=[c=1]+1$ if $\rho_S=\mathrm{none}$ and $c_r=[c=1]+L_D$ if $\rho_S=\mathrm{part}$.

We require $\#\{I:\sigma_S(I)\in T\}>0$ if $\rho_S=\mathrm{part}$ and $w_G>0$ if $\rho_G=\mathrm{part}$ (otherwise use none, excl).

*The 2-types produced.* $T_2(\Sigma)$ is the union of

- the *bulk 2-types* $(0,\{g_0,g_1,d_1\}\cup\operatorname{seen}(A))$ for all $A\subseteq P$;
- the small 2-types $s(A)$ that lie in $T$;
- if $\rho_G=\mathrm{part}$, the $G$-types $\gamma(A)$ that lie in $T$;
- if $\rho_S=\mathrm{part}$, the $S$-types $\sigma_S(I)$ that lie in $T$;
- $W$;
- if $\ell=1$, the *loop type* $(c,\{g_0\}\cup\{g_1:\rho_G=\mathrm{part}\}\cup\{d_1:\rho_S=\mathrm{part}\}\cup\{t(w):w\text{ a witness}\}\cup\{t(r)\})$.

## Overlap patterns

A *pattern* is a partial injective map $\mu$ from $P$ to $P$ (it will say which special role of a second configuration $Z'$ sits on which special point of $Z$); $Q=\operatorname{dom}\mu$. Put
$$C(\mu)=\sum_{\rho\in Q}(c_\rho-1)\;+\;[\rho_S=\mathrm{part},\ r\notin Q,\ Q\cap P_0\ne\emptyset]\;L_D,$$
$$\lambda_2(\mu)=f_\mu\cdot\Pr\big[A\text{ bad and }A'\text{ bad}\big],\qquad f_\mu=\tfrac12\text{ if }\mu(r)=r,\ f_\mu=\tfrac14\text{ otherwise},$$
where $A\subseteq P$ contains each point independently with probability $\frac12$, and $A'$ (read with the 1-types $t(\rho)$ of the roles) contains a role $\rho\in Q$ iff $\mu(\rho)\in A$ and each role $\rho\notin Q$ independently with probability $\frac12$. For $\theta>0$ let
$$\Psi(\mu,\theta)=\log(e\theta)-\frac{\theta\,\lambda_2(\mu)}{\ln2}-C(\mu).$$
The identity pattern has $\lambda_2=\lambda$ and $C=\sum_p(c_p-1)$, so $\Psi(\mathrm{id},\theta)$ is the first-moment exponent; the empty pattern has $\lambda_2=\lambda^2$ and $C=0$. Since $s(A)$ always contains $g_0,g_1$, badness depends only on whether $A$ contains a point of type $d_1$ and one of type $e_0$; this makes $\max_\mu$ easy to compute (see Check).

**Theorem 240.** Let $\tau=(c,T)$ and let $\Sigma$ be an admissible scheme for $\tau$ with

- (K1) $T_2(\Sigma)=T$;
- (K2) at $\theta$: $\theta q>1$, and $\Psi(\mu,\theta)>0$ for every pattern $\mu$.

(a) Along $n_k=\lceil\theta k2^k\rceil$ the probability that $\mathcal G_{n_k}$ realises $\tau$ tends to $1$. So $\neg\hat\tau\notin ML^{as}$.

(b) The set of $\theta$ with (K2) is an open interval. If it contains $[\theta_1,\theta_2]$ with $\theta_2>2\theta_1$, the probability that $\mathcal G_n$ realises $\tau$ tends to 1 along all $n$, and $\neg\hat\tau$ is in none of the logics $ML^d$, $ML^{as}_A$ ($A$ infinite).

(c) For generic $\theta$ with (K2) (defined below; all but finitely many), the frame $\mathcal F_{\Sigma,\theta}$ (below) has a partition with probability tending to 1 along $n_k$, so it is not absent, and under the valuation $V$ below it realises $\tau$ at $r$. So $\neg\hat\tau\notin\Lambda$.

The same holds for the type with the colours exchanged (exchange the valuation with its complement).

*Example.* $\tau_\star=(0,\{X^e,X,(1,\{g_0,e_0\}),(1,\{g_0,g_1\})\})$ with $X=(0,\{g_0,g_1,d_1\})$, $X^e=(0,\{g_0,g_1,d_1,e_0\})$, one of the types left unclassified after Theorem 239. Take $\rho_S=\mathrm{part}$, $\rho_G=\mathrm{excl}$, $z=1$, $\ell=0$, $W=\{(1,\{g_0,g_1\})\}$. Then $t(r)=g_0$, the witness $w$ has colour 1, no arrows into $S$, is not excluded ($t(w)=g_1$, $c_w=2$), $z$ is designated ($e_0$, $c_z=1$), $P_0=\{r,z\}$. The bulk 2-types are $X$ and $X^e$; no small 2-type lies in $T$, so $\lambda=\frac12$; the $S$-types are $(1,\{g_0\})\notin T$ (for $z\notin I$) and $(1,\{g_0,e_0\})\in T$, so $q_D=\frac34$, $c_r=\log\frac43\approx0.415$; $q=\frac14$. (K1) holds. Every $A$ is bad, so $\lambda_2(\mu)=\frac12$ if $\mu(r)=r$ and $\frac14$ otherwise. At this level only $\theta q>1$ and the identity pattern ($C=\log\frac43$, $\lambda_2=\frac12$) bind: (K2) holds exactly for $4<\theta<4.378$, the upper end coming from the identity, with $\max\min_\mu\Psi\approx0.142$ at $\theta\to4$; the pattern $\mu=\{w\mapsto w,z\mapsto z\}$ ($C=1+\log\frac43$, $\lambda_2=\frac14$) has $\Psi\approx0.585$ at $\theta=4$, but it is the one that fails at the plain level. No earlier theorem covers $\tau_\star$, and with every $\lambda_2$ replaced by $\lambda$, as in Lemma 1 of Theorem 223, the second pattern would need $\log(4e)-4\cdot\frac12/\ln2-1-\log\frac43\approx-0.858<0$ at the best $\theta=4$: the type needs the abundance of $r$ (Remarks).

## The configuration

A configuration is $Z=(S,P)$: a set $S$ of $k$ points and distinct points for the roles of $P$, all different. Write $U(S)$ for the points outside $Z$ that no point of $S$ has an arrow to, and for $v\notin Z$ let $A(v)=\{p\in P:v\to p\}$ be its *profile*; for $x\in S$ let $I(x)=\{p\in P_0:x\to p\}$. Let
$$G=\{v\in U(S):\ \text{no excluded special point has an arrow to }v,\ \text{and if }r\to v\text{ then }\gamma(A(v))\in T\},$$
and take the valuation true exactly on $S\cup G\cup P_1$. $D_Z$ is the event:

- (Y1) no point of $S$ has an arrow to a point of $S\cup P_1$ (loops included);
- (Y2) a special point without arrows into $S$ has no arrow to a point of $S$;
- (Y3) if $\rho_S=\mathrm{part}$: for every $x\in S$, if $r\to x$ then $\sigma_S(I(x))\in T$;
- (Y4) the arrows among $P$ are exactly those of the scheme;
- (Y5) no *small* point $v$ (outside $Z$, without an arrow into $S$) is *forbidden*: $r\to v$ and $s(A(v))\notin T$.

$G$ does not enter $D_Z$; it is a function of the arrows. (Y1), (Y2) prescribe $k^2+k\sum_pb_p$ arrows and (Y4) a constant number $a_0$. The events (Y3) for different $x$ concern disjoint sets of arrows ($r\to x$ and $x\to P_0$), each of probability $q_D$ ($\Pr[\sigma_S(I(x))\notin T]=2(1-q_D)$, and then $r\not\to x$ with probability $\frac12$), and they are disjoint from the prescribed arrows (for $c=1$ the arrow $x\to r$ is prescribed absent and $r\notin P_0$). The event (Y5) for $v\notin Z$ has probability $q_0=2^{-k}\lambda$ and concerns the arrows from $v$ into $S\cup P$ and $r\to v$; different $v$ concern different arrows. Hence
$$P(D_Z)=2^{-k^2-k\sum_pb_p-a_0}\,q_D^{\,k}\,(1-q_0)^{n-k-s}.$$
Let $Y$ be the number of configurations with $D_Z$ and $M=\binom nk2^{-k^2}=2^{k\log(e\theta)+O(\log k)}$. As in Theorem 223,
$$\log E[Y]=k\Big(\log(e\theta)-\frac{\theta\lambda}{\ln2}+\sum_{p\in P}(1-c_p)\Big)+O(\log k)=k\,\Psi(\mathrm{id},\theta)+O(\log k)\to\infty.$$

## Lemma 1: the second moment

**Lemma 1.** Under (K2), $E[Y^2]\le(1+o(1))E[Y]^2$ along $n_k$.

*Proof.* As in Theorem 223, $E[Y^2]/E[Y]^2$ is the average over $Z'$ of $R(Z,Z')=P(D_Z\cap D_{Z'})/(P(D_Z)P(D_{Z'}))$ for a fixed $Z$. We use one elementary inequality throughout.

*(Shared coins.)* If an event $E$ depends on a set $\mathcal A\cup\mathcal C$ of arrows and $E'$ on $\mathcal A'\cup\mathcal C$, with $\mathcal A,\mathcal A',\mathcal C$ disjoint, then $P(E\cap E')=\sum_c2^{-|\mathcal C|}P(E\mid c)P(E'\mid c)\le P(E)\max_cP(E'\mid c)\le2^{|\mathcal C|}P(E)P(E')$.

*The outside points.* As in Theorem 223, for $v\notin Z\cup Z'$ the conditions (Y5) of $Z$ and $Z'$ concern the arrows from $v$ into $S\cup S'\cup P\cup P'$ and $r\to v$, $r'\to v$, which neither configuration otherwise involves; dropping (Y5) at the points of $Z\cup Z'$,
$$R(Z,Z')\le R_0(Z,Z')\prod_{v\notin Z\cup Z'}\frac{1-2q_0+q_v}{(1-q_0)^2}\cdot(1+o(1)),$$
where $R_0$ is the ratio for (Y1) to (Y4) and $q_v$ is the probability that $v$ is forbidden for both.

*The overlap.* Write $i=|S'\cap Z|$ and let $Q$ be the set of the roles of $Z'$ whose point lies in $Z$, $q=|Q|$. In the notation of Theorem 223, $R_0\le C\,2^{i^2+i(c^b_Q+[q\ge1])}$, with $c^b_Q=\sum_{\rho\in Q}b_\rho\le2q$ and $C$ depending only on $s$: the arrows inside $S'\cap Z$ give at most $2^{i^2}$; for a point $x\in S\cap S'$, let $\Lambda_x,\Lambda'_x$ be the parts of the two events on the arrows between $x$ and the points of $P\cup P'\cup(S\setminus S')\cup(S'\setminus S)$. The part $N'_x$ of $\Lambda'_x$ on arrows to points not in $Z$ (the blocks of the roles of $Z'$ outside $Z$, and $x\not\leftrightarrow S'\setminus Z$) is independent of $\Lambda_x$; the blocks of the roles in $Q$ have probability $2^{-c^b_Q}$; and the event (Y3) of $Z'$ at $x$ uses the arrows $r'\to x$ and $x\to P'_0$, disjoint from all blocks, and is independent of everything else unless $r'\in Q$ or a colour-0 role lies in $Q$. Dropping the shared parts of $\Lambda'_x$,
$$\frac{P(\Lambda_x\cap\Lambda'_x)}{P(\Lambda_x)P(\Lambda'_x)}\le2^{c^b_Q}\,q_D^{-\kappa},\qquad\kappa=[\rho_S=\mathrm{part}\text{ and }(r'\in Q\text{ or }Q\cap P'_0\ne\emptyset)],\tag{1}$$
(here the arrows between $x$ and points of $S'\cap P$ are counted in $i^2$); the remaining arrows shared by the two events join two of the boundedly many points of $(S'\cap P)\cup(P'\cap Z)$, so the shared-coins inequality gives the constant $C$. Since $q_D\ge\frac12$, (1) is at most $2^{c^b_Q+1}$, and $\kappa=0$ when $q=0$.

For $v\notin Z\cup Z'$, being forbidden for $Z'$ needs no arrow from $v$ into $S'\setminus Z$, so $q_v\le2^{-(k-i)}2^{-k}$, and in general (below) $q_v=2^{-|S\cup S'|}\lambda_2$ for a number $\lambda_2\le1$.

*Small overlaps*, $i\le i_0=k-\lceil2\log k\rceil$. The computation of Theorem 223 applies with $c_Q$ replaced by $c^b_Q+1$ when $q\ge1$: the contribution of $(i,Q)$ is at most $C(2^{q+2}/u)^i(2/(uk))^q$ for $q\ge1$ and at most $C(2/u)^i$ for $q=0$, $i\ge1$, and the exponential factor is $1+o(1)$. Summed, $O(1/u)\to0$; the term $i=q=0$ is at most $1+o(1)$.

*Large overlaps*, $i>i_0$. Write $K=S\setminus S'$ ($l=|K|<\lceil2\log k\rceil+s$), $J=P\cap S'$ (special points of $Z$ in $S'$), $X$ the roles of $Z'$ whose point lies in $S$ (so in $K$), $\mu$ the map from the roles of $Z'$ whose point is a special point of $Z$ to that point, $F=S'\setminus Z$; so $l=|J|+|F|$, $|X|\le l$, $|J|\le l$. For $x\in S\cap S'$ the bound (1) now reads, with the arrows to $J$ and $X$ included,
$$\rho_x\le2^{2|J|+\sum_{\rho\in X\cup\operatorname{dom}\mu}b_\rho}\,q_D^{-\kappa},\quad\kappa=[\rho_S=\mathrm{part}\text{ and }(r'\in X\cup\operatorname{dom}\mu\text{ or a colour-0 role lies in }X\cup\operatorname{dom}\mu)].$$
For $v\notin Z\cup Z'$: forbidden for $Z$ needs $v\not\to S$, $r\to v$, $A(v)$ bad; for $Z'$, $v\not\to S'$, $r'\to v$, $A'(v)$ bad. The arrows $r\to v$, $r'\to v$ are one arrow if $r'$ sits on $r$ and two fair coins otherwise; given $v\not\to S\cup S'$, the arrows from $v$ to $J$ and to the points of $X$ are absent and the others are fair. So
$$q_v=2^{-(k+l)}\lambda_2(\pi),\quad\lambda_2(\pi)=f\cdot\Pr[A\text{ bad},A'\text{ bad}\mid v\not\to J,\ v\not\to X],$$
with $f=\frac12$ iff $\mu(r')=r$. The number of $Z'$ with given $(K,J,F,X,\mu)$ is at most $\binom kl\binom s{|J|}n^{|F|}k^{|X|}s^{|\operatorname{dom}\mu|}n^{s-|X|-|\operatorname{dom}\mu|}$, out of $(1+o(1))n^s\binom nk$; the arrows inside $S\cap S'$ give $2^{(k-l)^2}$. With $2^{-2kl+2k|J|}=2^{-2k|F|}=(u/n)^{2|F|}$, $2^{(k-l)c}\le(n/u)^c$, $\log n=k+O(\log k)$ and $l^2\le2s^2+2|F|^2$, the contribution is at most
$$k^{O(1)}\Big(\frac{2^{2|F|}u^2k}n\Big)^{|F|}\cdot2^{-k\Psi(\pi)+o(k)},\qquad\Psi(\pi)=\log(e\theta)-\frac{\theta\,2^{-l}\lambda_2(\pi)}{\ln2}-C(X\cup\operatorname{dom}\mu),$$
where $C(\cdot)$ is defined as for patterns ($\sum(c_\rho-1)$ over the roles, plus $L_D$ when $\rho_S=\mathrm{part}$, $r'$ is not among them and a colour-0 role is). A point of $J$ in $S'$ costs nothing: the $2^{2k}$ of its arrows to $S\cap S'$ replaces the $2^{2k}$ of the point of $K$ it stands in for.

*Reduction to patterns.* Pair the points of $J$ with the roles of $X$ as far as possible, and let $\tilde\mu$ be the pattern that extends $\mu$ by these pairs (a role of $X$ paired with a point $p\in J$ is sent to $p$). Then:

- $\lambda_2(\pi)\le2^{\max(|J|,|X|)}\lambda_2(\tilde\mu)\le2^l\lambda_2(\tilde\mu)$: the law of $(A,A')$ in $\pi$ is that of $\tilde\mu$ conditioned on $\max(|J|,|X|)$ coins being 0 (one shared coin per pair, one coin per unpaired point of $J$ or role of $X$), and $f$ does not increase ($r\in J$ or $r'\in X$ forces $f=\frac14$);
- $C(X\cup\operatorname{dom}\mu)\le C(\tilde\mu)+u_X$, where $u_X$ is the number of unpaired roles of $X$: such a role adds $c_\rho-1\le1$, a colour-0 role adds $c_\rho-1\le0$ and at most one $L_D\le1$, and $r'$ adds $c_r-1\le1$;
- each unpaired role of $X$ forces a point of $F$ ($|F|=l-|J|\ge|X|-|J|=u_X$), and each point of $F$ costs a factor $2^{-k+O(\log k)}$ above.

So the contribution of $\pi$ is at most $k^{O(1)}2^{-k\Psi(\tilde\mu,\theta)+o(k)}$, summed over the finitely many shapes and $l$, $|F|$. By (K2) every $\Psi(\tilde\mu,\theta)>0$, so the large overlaps contribute $o(1)$. **Q.E.D.**

The term with $\tilde\mu=\mathrm{id}$, $l=0$ is $Z'=Z$, of size $1/E[Y]$; the term $\tilde\mu=\emptyset$, $l=0$ is $S'=S$ with disjoint special points, of size $e^{u\lambda^2}/M$: given $S$ the small points are the same for $Z$ and $Z'$, but their forbidden events for two different points $r,r'$ are independent.

## Lemma 2: the structure given $D_Z$

Given $D_Z$: the prescribed arrows are fixed; for $x\in S$ the pair ($r\to x$, the arrows from $x$ to $P_0$) is uniform on the pairs allowed by (Y3), independently; the *pattern* of a point $v\notin Z$ (its arrows into $S\cup P$ and from $P$ to $v$) is uniform on the patterns that are not forbidden, independently; every other arrow is a fair coin, independent of these. A point $v\notin Z$ is *bulk* if it has an arrow into $S$ and $v\notin G$. Fix $\varepsilon>0$ with $(1-\varepsilon)\theta q>1+\varepsilon$.

**Lemma 2.** Given $D_Z$, with probability $1-o(1)$ uniformly in $Z$:

- (S1) every point has an arrow to a bulk point; for every $A\subseteq P$ some bulk point outside $U(S)$ has the profile $A$ and receives an arrow from $r$;
- (S2) at most $2u$ points outside $Z$ are small, and none of them lies in $U(S)$;
- (W1) $|G|\ge(1-\varepsilon)\theta qk>(1+\varepsilon)k$, and every point other than the points of $S$ and the excluded special points has an arrow into $G$;
- (W2) every point of $G$ has an arrow into $S$ and an arrow into $G$; if $\rho_G=\mathrm{part}$, for every $A$ with $\gamma(A)\in T$ some point of $G$ has the profile $A$ and receives an arrow from $r$;
- (S5) for every $A$ with $s(A)\in T$ some small point has the profile $A$ and receives an arrow from $r$;
- (S6) every witness with arrows into $S$ has one; if $\rho_S=\mathrm{part}$, for every $I\subseteq P_0$ with $\sigma_S(I)\in T$ some $x\in S$ has $I(x)=I$ and $r\to x$.

*Proof.* (S1), (S2), (S5) as in Theorem 223 (no small point lies in $U(S)$: $|U(S)|=O(k)$ with high probability, and each of its points is small with probability $2^{-k}$, the arrows from $S$ being independent of the patterns). (W1): a point $v\notin Z$ that is not small has a uniform pattern, and the arrows from $S$ to $v$ are fair coins independent of it; $v\in G$ iff the $k$ arrows from $S$ to $v$ and the $e'$ arrows from the excluded witnesses and $z$ are absent, and $r\not\to v$ (if $\rho_G=\mathrm{excl}$) or ($r\to v\Rightarrow\gamma(A(v))\in T$) (if $\rho_G=\mathrm{part}$), which has probability $2^{-k}q$; so $|G|$ is binomial with mean $(1+o(1))\theta qk$, Chernoff. For a point $y\ne r$ outside $S$ that is not an excluded special point, the arrows from $y$ to the points of $G$ are fair coins given $G$: for $y\notin P$ they are in no pattern; for a witness that is not excluded they are in the patterns but do not enter the definition of $G$. So $y$ misses $G$ with probability $2^{-|G|}$, and $(n+s)2^{-(1+\varepsilon)k}\to0$. The point $r$, if it is not excluded, has arrows into $G$ by (W2). (W2): the arrows from a point of $G$ into $S$ are part of its pattern, uniform given that it is not small; into $G$ they are fair coins; the classes $\{v\in G:A(v)=A,\ r\to v\}$ for good $A$ have expected size $\Theta(k)$, Chernoff. (S6): the arrows from witnesses with arrows into $S$ to $S$ are not prescribed; the pairs at $x\in S$ are uniform on the allowed ones, so $I(x)=I$ and $r\to x$ with probability $2^{-|P_0|-1}/q_D>0$ for good $I$, independently over the $k$ points. **Q.E.D.**

## Proof of (a) and (b)

Let $Y^*$ count the configurations with $D_Z$ and (S1) to (S6), (W1), (W2). By Lemma 2, $E[Y^*]=(1-o(1))E[Y]$ and $E[Y^{*2}]\le E[Y^2]$, so by Lemma 1 $P(Y^*>0)\to1$. Take such a $Z$ and the valuation true exactly on $S\cup G\cup P_1$.

*1-types.*

- A point of $S$ has the colour 1 and sees no point of $S$ or $P_1$ (Y1) and none of $G\subseteq U(S)$; it sees a bulk point (S1): $d_1$.
- A point of $G$ has the colour 1 and sees $S$ and $G$ (W2): $g_1$.
- Every point outside $Z$ not in $G$ (bulk or small) has the colour 0 and sees $G$ (W1): $g_0$.
- A special point $p$ has the 1-type $t(p)$: it sees colour 1 iff it sees $S$ ((Y2), (Y3) with (S6)), or $G$ (not excluded: (W1); excluded: by the definition of $G$), or a special point of colour 1 ((Y4)). A designated point sees only points of colour 0: $e_0$.

So the points of type $e_0$ are exactly the designated points.

*The successors of $r$.*

- *Bulk points*: a bulk point with profile $A$ sees $S$ ($d_1$), $G$ ($g_1$), a bulk point ($g_0$) and the special points of $A$; its 2-type is the bulk 2-type of $A$. By (S1) all of them occur. (A successor of $r$ in $U(S)\setminus G$ is bulk: when $\rho_G=\mathrm{excl}$ every successor of $r$ is outside $G$, and when $\rho_G=\mathrm{part}$ these are the successors with a bad $G$-type.)
- *Small points*: a small successor is not forbidden (Y5), so its 2-type $s(A(v))$ lies in $T$; by (S5) every $s(A)\in T$ occurs.
- *Points of $G$*: if $\rho_G=\mathrm{excl}$, there are none (definition of $G$); if $\rho_G=\mathrm{part}$, they have good profiles (definition of $G$) and 2-type $\gamma(A(v))$: a point of $G$ sees $S$, $G$, bulk points and its profile. By (W2) every $\gamma(A)\in T$ occurs.
- *Points of $S$*: none if $\rho_S=\mathrm{none}$ (Y2); if $\rho_S=\mathrm{part}$, a successor $x$ has $\sigma_S(I(x))\in T$ (Y3), and its 2-type is $\sigma_S(I(x))$: it sees bulk and small points ($g_0$) and the special points of colour 0 in $I(x)$, and nothing of colour 1. By (S6) every $\sigma_S(I)\in T$ occurs.
- *The witnesses*: $w_\sigma$ sees $g_0$; $d_1$ iff $d_1\in X$ ((Y2), (S6)); $g_1$ iff it is not excluded ((W1), definition of $G$; it sees no special point of colour 1); $e_0$ iff it sees a designated point, iff $e_0\in X$. So its 2-type is $\sigma$.
- *$r$ itself*, if $\ell=1$: its 2-type is the loop type, as its successors have the 1-types $g_0$, $g_1$ (iff $\rho_G=\mathrm{part}$), $d_1$ (iff $\rho_S=\mathrm{part}$), $t(w)$ and $t(r)$.

$r$ does not see $z$. So the set of the 2-types of the successors of $r$ is $T_2(\Sigma)=T$ by (K1), and $r$ has the type $\tau$. This proves (a).

(b) $\theta\mapsto\Psi(\mu,\theta)$ is concave in $\ln\theta$, so $\min_\mu\Psi$ is too, and with $\theta>1/q$ the set of (K2) is an open interval. The rest is Theorem 223(b): every $o(1)$ above is uniform for $\theta$ in a compact subinterval. **Q.E.D.**

## Part (c): the frames

Let $w_I=2^{-|P_0|}\big(1-\frac12[\rho_S=\mathrm{part},\ \sigma_S(I)\notin T]\big)/q_D$ for $I\subseteq P_0$ (so $\sum_Iw_I=1$, and $|S_I|\approx w_Ik$ below), and for the *classes*
$$\omega(N_A)=2^{-s}\big(1-\tfrac12[s(A)\notin T]\big),\qquad\omega(G_A)=2^{-s-e'}\cdot\begin{cases}\frac12&\rho_G=\mathrm{excl}\\ \frac12(1+[\gamma(A)\in T])&\rho_G=\mathrm{part}\end{cases}\qquad(A\subseteq P),$$
so $\sum_A\omega(G_A)=q$. For a non-empty set $K$ of subsets of $P_0$ and a set $M$ of classes put $\delta(K,M)=\sum_{I\notin K}w_I+\theta\sum_{X\in M}\omega(X)$. $\theta$ is *generic* if $\delta(K,M)\ne1$ for all $K\ne\emptyset$ and $M$.

**The frame $\mathcal F_{\Sigma,\theta}$.** Its points: the special points; $j_I$ for $I\subseteq P_0$; $\nu_A$ and $\gamma_A$ for $A\subseteq P$; $v_{K,A,M}$ for $K\ne\emptyset$, $A\subseteq P$, $M$ a set of classes with $\delta(K,M)<1$. Its arrows (all others absent):

| from | to |
|---|---|
| $j_I$ | the special points in $I$; every $\nu_A$; every $v$ |
| a special point $p$ | $j_I$: if $p$ is a witness with arrows into $S$, all; if $p=r$ and $\rho_S=\mathrm{part}$, those with $\sigma_S(I)\in T$; otherwise none. The special points of the scheme's arrows among $P$ ($r\to r$ iff $\ell=1$). $\nu_A$: all, except that $r$ only those with $s(A)\in T$. $\gamma_A$: none if $p$ is excluded; if $p=r$ (then $\rho_G=\mathrm{part}$) those with $\gamma(A)\in T$; otherwise all. Every $v$ |
| $\nu_A$ | every $\gamma_{A'}$; the special points in $A$; every $\nu_{A'}$; every $v$ |
| $\gamma_A$ | every $j_I$; every $\gamma_{A'}$; the special points in $A$; every $\nu_{A'}$; every $v$ |
| $v_{K,A,M}$ | $j_I$ for $I\in K$; the special points in $A$; the classes $\nu,\gamma$ not in $M$; every $v$ |

$V$ is true at the points $j_I$, $\gamma_A$ and the special points of colour 1. $v_{K,P,\emptyset}$ with $K$ all parts is central. (Every $v_{K,A,M}$ sees some class $\gamma$: $\theta\sum_A\omega(G_A)=\theta q>1$, so no allowed $M$ contains all of them.)

*The partition.* Given $D_Z$, the clusters are: $\{p\}$ for special points; $S_I=\{x\in S:I(x)=I\}$; $N_A$ the small points with profile $A$; $G_A$ the points of $G$ with profile $A$; $V_{K,A,M}$ the bulk points whose parts hit are $K$, profile $A$, and that have no arrow into the clusters of $M$ and an arrow into every other $N$- and $G$-cluster. Let $H_Z$ be the event that, besides (S1) to (S6), (W1), (W2):

- (P1) $|S_I|=(1\pm\varepsilon)w_Ik$; (P2) $|N_A|=(1\pm\varepsilon)\theta\omega(N_A)k$, $|G_A|=(1\pm\varepsilon)\theta\omega(G_A)k$;
- (P3) every point of $S$, of $G$, every small point and every special point has an arrow into each cluster $N_A$, $G_A$, $S_I$ to which the table gives the corresponding point an arrow;
- (P5) $V_{K,A,M}$ has at least $n^\eta$ points outside $U(S)$ if $\delta(K,M)<1$ and is empty if $\delta(K,M)>1$;
- (P6) every point has an arrow into every non-empty $V_{K,A,M}$.

**Lemma A.** On $D_Z\cap H_Z$ the clusters form an $\mathcal F_{\Sigma,\theta}$-partition.

*Proof.* Covering: a point outside $Z$ is small (in some $N_A$: not forbidden, and every profile is allowed), in $G$ (in some $G_A$; by (S2) not small), or bulk (in the cluster given by its arrows, non-empty only if $\delta<1$ by (P5)). Row by row, for every two clusters either every point of the first has an arrow into the second or none has:

- *$S_I$*: to $p\in P_0$ by the definition of $S_I$; to $P_1$, $S$ none (Y1); into $G_A$ none ($G\subseteq U(S)$); into $N_A$ (P3); into $V$ (P6).
- *special $p$*: into $S_I$: none by (Y2) for points without arrows into $S$; for $r$ with $\rho_S=\mathrm{part}$, none for $\sigma_S(I)\notin T$ (Y3) and some for the others (P3); for witnesses with arrows into $S$, (P3). Among $P$ by (Y4). Into $N_A$: $r$ none if $s(A)\notin T$ (Y5), otherwise (P3). Into $G_A$: excluded points none (definition of $G$), $r$ none if $\gamma(A)\notin T$ (definition of $G$), otherwise (P3). Into $V$ (P6).
- *$N_A$*: into $S$ none (small); into $G$, $N$ (P3); to $P$ by the profile; into $V$ (P6).
- *$G_A$*: into $S_I$, $G$, $N$ (P3); to $P$ by the profile; into $V$ (P6).
- *$V_{K,A,M}$*: into $S_I$, $P$, $N$, $G$ by definition; into $V$ (P6). **Q.E.D.**

**Lemma B.** $P(H_Z\mid D_Z)\to1$ uniformly in $Z$, for generic $\theta$.

*Proof.* As Lemma B of Theorem 224, with the law of Lemma 2. (P1): the pairs at the points of $S$ are independent and $I(x)=I$ has probability $w_I$. (P2): a point outside $Z$ lies in $N_A$ with probability $2^{-k}\omega(N_A)/(1-q_0)$ and in $G_A$ with probability $(1+o(1))2^{-k}\omega(G_A)$, independently; Chernoff. (P3): the arrows from points of $S$, $G$ and small points to points outside $Z$ are in no pattern; from a special point $p$ to a point $y$ of $N_A$ or $G_A$ the arrow is in the pattern of $y$, and is a fair coin given the cluster of $y$ except when the table forbids it (for $r\to y$ with $s(A)\in T$, resp. $\gamma(A)\in T$, both values are allowed); the arrows from $r$ to $S_I$ with $\sigma_S(I)\in T$ are fair given $I$; from a point of $G$ into $S_I$ they are in its pattern, uniform given that it is not small. Each cluster has $\Theta(k)$ points, so each requirement fails with probability $2^{-\Theta(k)}$, for $O(k)$ points (by (S2)). (P5): a point $v\notin Z$ with an arrow into $S$ has a uniform pattern, its arrows to the points of the $N$- and $G$-clusters are fair coins independent of the clusters, and it lies outside $U(S)$ with probability $1-2^{-k}$; so it lies in $V_{K,A,M}\setminus U(S)$ with probability $2^{-k\delta(K,M)\pm\eta k}$ as in Theorem 224 ($\sum_{I\notin K}|S_I|=k\sum_{I\notin K}w_I(1\pm\varepsilon)$), and genericity gives the gap $|\delta-1|\ge4\eta$. The emptiness for $\delta>1$ also needs the bulk points inside $U(S)$ (in $U(S)$ but not in $G$): there are $O(k)$ of them by (S2), and each lies in a given cluster with probability at most $2^{-k\delta+\eta k}$, so with probability $1-o(1)$ none lies in a cluster with $\delta>1$. (P6): for $y\in V_{K,A,M}\setminus U(S)$ the arrow $x\to y$ is a fair coin given the clusters (for $x\in P$ it is in the pattern of $y$, which is uniform, and the cluster of $y$ does not depend on it since $y\notin U(S)$ is not in $G$ whatever the arrows from $P$); for $x\in S$ the arrow $x\to y$ is not in any pattern, and conditioning on $y\notin U(S)$ changes the law of the arrows from $S$ to $y$ only by excluding one of $2^k$ patterns. So the failure probability is at most $n\cdot\#\{(K,A,M)\}\cdot(\frac12+o(1))^{n^\eta}\to0$. **Q.E.D.**

*Proof of (c).* Let $Y^{**}$ count the configurations with $D_Z$ and $H_Z$. By Lemmas 2 and B, $E[Y^{**}]=(1-o(1))E[Y]$, and by Lemma 1 $P(Y^{**}>0)\to1$ along $n_k$; by Lemma A such a frame has an $\mathcal F_{\Sigma,\theta}$-partition, so $\mathcal F_{\Sigma,\theta}$ is not absent. The valuation of the proof of (a) is the preimage of $V$ under the onto p-morphism of Lemma A, so $r$ has in $\mathcal F_{\Sigma,\theta}$ the type $\tau$ ([Theorem 224](224-frames-for-the-realisation-criterion.md)(b)). Directly from the table: $j_I$ has the 2-type $\sigma_S(I)$, $\gamma_A$ has $\gamma(A)$, $\nu_A$ has $s(A)$, $v_{K,A,M}$ has the bulk 2-type of $A$ (it sees a part, a class $\gamma$, and points of colour 0), the witnesses $\sigma$, and $r$ the loop type; these are exactly the successors of $r$ listed above. $\neg\hat\tau$ is refuted at $r$, so $\neg\hat\tau\notin\Lambda$. The set of non-generic $\theta$ is finite, and (K2) is open. **Q.E.D.**

## Remarks

- **What it covers.** [`scripts/thm240_check.py`](../scripts/thm240_check.py) searches, for each of the 65,761 normal forms, the 16 options ($\rho_S,\rho_G,z,\ell$) with the witnesses added by closure (every 2-type of $T$ not yet produced, at most ten), as the scripts of Theorems 227 and the scoping do, and decides (K2) exactly at a rational $\theta$. (The closure is a search heuristic, not a hypothesis of the theorem; it misses schemes that the theorem allows, see the remark on the exhaustive witness search below.)
  - **15,377** normal forms satisfy (K1) and (K2): all **12,849** of Theorem 227, 4,254 of the 12,227 of Theorem 223, 13,126 of the 32,816 of Theorem 226, and **984** of the 8,673 types left unclassified after Theorem 239. These 984 are all among the 7,162 types that the three-block scoping left open, all of pattern (A); none of them is critical or a heuristic never type.
  - By level: **619** pass with every $\lambda_2(\mu)$ replaced by $\lambda$ ("plain"; exactly the 619 plain types of the scoping), and **365** need the exact $\lambda_2$ ("refined": the scoping's 299 refined types and 66 that the scoping listed under "tail" because it reported only the highest level; they need no tail).
  - For **139** the window of $\theta$ has ratio more than 2, certified at two rational points, so (b) applies (all $n$).
  - Margins ($\max_\theta\min_\mu\Psi$, bits per $k$): smallest $0.01055$, median $0.499$; 193 below $0.02$. The smallest come from closed forms at the edge $\theta q=1$, such as $\log(e\cdot\frac{64}3)-\frac{64}3\cdot\frac18/\ln2-2=(1+\ln\frac{16}3-\frac83)/\ln2>0$; every one is decided in rational arithmetic (smallest certified value $0.010546$).
  - The schemes use 2 to 9 special points (up to 8 witnesses); $\rho_S=\mathrm{part}$ in 830 (with $q_D<1$ in 505), $\rho_G=\mathrm{part}$ in 802, a loop at $r$ in 46.
  - So the table of [logic.md](../logic.md), section 7, moves from 22,162 never realised, 34,926 realised by frames that are not absent and 8,673 unclassified to 22,162, **35,910** and **7,689** (the open types of the scoping from 7,162 to 6,178). By (c) none of the 984 is a counterexample to the finite frame property.
- **Relation to Theorems 223 and 227.** Theorem 227 is the case $\rho_S=\mathrm{part}$ with every $S$-type in $T$ ($q_D=1$) or $\rho_S=\mathrm{none}$, $\rho_G=\mathrm{excl}$ ($x_r=1$) or $\rho_G=\mathrm{part}$ with every $G$-type in $T$ ($x_r=0$), no loop, and Lemma 1 of Theorem 223, that is, every $\lambda_2(\mu)$ bounded by $\lambda$ and every pattern cost by the excess $N_2$. Its parameter $\delta\in\{\mathrm{all},\mathrm{none}\}$ is replaced by $\rho_S=\mathrm{part}$, which costs $L_D\le1$ instead of a block of $k$ arrows per designated point.
- **Why an abundant $r$ helps, and witnesses do not.** In Theorems 223 and 227 the cost $e^{-u\lambda}$ of (Y5) is paid once by the count of $S$, because two configurations with the same $S$ have the same small points and the same forbidden events. That holds when they share $r$; when they do not, the forbidden events of two different points $r,r'$ are independent given the small points, and the correlation is $\lambda_2\le\lambda/2$ (for the empty pattern, $\lambda^2$). So a cheap $r$ (colour 0, arrows into $S$: $c_r=L_D<1$, which makes $\sum_p(1-c_p)$ large) pays for $\lambda$ only in the patterns that contain $r$, where its own negative $c_r-1$ is credited. This is the "refined" level of the scoping. Witnesses with the same $r$ share the forbidden events, so their multiplicity cannot be used the same way (the joint estimate $J$ of the scoping fails its controls).
- **What the scoping got wrong, and what is used instead.** The scoping proposed a two-stage second moment (count $S$, then a good $r$ given $S$). Its referee showed that the supremum of the scoping's $H^*$ is always reached where a good $r$ is rare for a typical $S$, so that route fails. The single-stage Lemma 1 above, over $(S,P)$ jointly with the patterns, is the route the referee proposed: the fractional cost of $r$ is credited when the pair shares $r$, and for the pairs that do not, the correlation $\lambda_2(\mu)$ and the factor $q_D^{-1}$ of (1) appear. The referee also found a missing correlation term at the plain level ($r'\ne r$ with a shared colour-0 special point, which enters the profiles on $S$): it is the term $[\ldots]L_D$ of $C(\mu)$. With both, all 619 plain and all 299 refined types of the scoping satisfy (K2) (see the counts).
- **Not covered: the tail levels.** The scoping's levels "tail" and "refined-tail" (1,303 and 721 types) need $G$ to exist by a large deviation ($\theta q<1$) and a decoupling lemma for the two tails in Lemma 1. They are left to a later statement; 66 of the scoping's "tail" types satisfy (K2) here without the tail. (*Added 28 December 2026:* [Theorem 241](241-the-two-block-criterion-with-a-pool-large-deviation.md) extends this theorem to $\theta q\le1$, with the pool made large by a large deviation and a decoupling lemma; it proves all 1,237 + 721 remaining types of these levels. [Theorem 242](242-the-two-block-criterion-with-self-designation.md) lets a designated witness of 2-type $(0,\{g_0,e_0\})$ see itself instead of needing a second designated point such as $z$; 389 of its 846 new types satisfy (K2) of this theorem on the extended schemes. [Theorem 243](243-the-two-block-criterion-with-the-joint-pool-rate.md) charges a pair of overlapping configurations the joint large deviation of its two pools instead of the full tail of one: 652 more. [Theorem 244](244-the-two-block-criterion-counted-in-two-stages.md) counts in two stages, the cheap inert witnesses after the rest: 903 more. [Theorem 245](245-the-two-block-criterion-with-a-small-pool.md) takes this theorem to the other side of $\theta q=1$, with a small pool whose missing bulk points form one more forced class: 507 more.)
- **At margin 0.** (*Added 30 December 2026:* [Theorem 247](247-the-two-block-criterion-at-margin-zero.md) takes this theorem, with the schemes of Theorems 242 and 245, to a size $\theta^*k2^k$ where the best value is exactly 0 and every pattern of value 0 is tangent; 33 of its 652 new types use the schemes of this theorem, realised in windows of density 0 around $\theta^*k2^k$.)
- **Other $p$.** Not worked out.
- **The exhaustive witness search** (*added 31 December 2026; by an AI session, refereed by one AI session, not reviewed by a person*). The hypotheses allow any witness set $W\subseteq T$ of 2-types containing $g_0$; the closure search above is only how the script looks for one, and it misses schemes. The exhaustive search over all $W$ ([depth3-witness-search.md](../depth3-witness-search.md), script [`scripts/depth3_witness_search.py`](../scripts/depth3_witness_search.py)), with this theorem's own criterion and exact certificates, finds **100** more normal forms that satisfy (K1) and (K2), among the 1,835 types left unclassified after Theorem 247: all open types of pattern (A), 23 with a certified window of all sizes (part (b)); smallest certified margin 0.0105 bits per $k$. All 100 are attributed to this theorem. In the table of [logic.md](../logic.md), section 7, these types are counted in a row of their own, "by the witness search" (765 in all), each under the first of Theorems 240, 241, 242, 243, 244, 245, 247 that it passes. The theorem and its proof are unchanged.

## Check

- [`scripts/thm240_check.py`](../scripts/thm240_check.py) (standard library, 2 processes, about 10 minutes; it needs the pickles of `depth3_g1_upper.py`, `--cache` and `--upper`, as `thm239_check.py` does, and optionally the per-type results of `depth3_g1_realise.py`, `--realise`, for the comparison with the scoping):
  - **(K2) in exact arithmetic.** Every probability is a dyadic rational. The patterns are enumerated in a reduced form: since badness depends only on the 1-types $d_1$ and $e_0$, $\lambda_2(\mu)$ depends only on the $2\times2$ matrix of matched points of these types, on whether $r'$ is matched to $r$, elsewhere or not at all, and $C(\mu)$ on how many roles of each 1-type are matched (the most expensive ones); the feasible combinations are a superset of the patterns. For each scheme the script keeps, for each integer part of $C$ and each multiplicity of $L_D$, the largest $\lambda_2$, picks $\theta$ by golden section in floating point, rounds it to a rational, and checks $1+\ln\theta-\theta\lambda_2-C\ln2>0$ for every kept pattern with rigorous rational bounds for $\ln\theta$, $\ln2$ and $\ln(1/q_D)$ (atanh series, as in `thm239_check.py`), and $\theta q>1$ exactly. For the all-$n$ claim it certifies two rational points $\theta_2>2\theta_1$ (concavity in $\ln\theta$ does the rest).
  - **The reduction against brute force:** for 150 schemes with at most 5 special points, the table over all partial injections $\mu$, with $\lambda_2$ computed by enumerating the arrows from $v$ to the points of $Z$ and $Z'$, is dominated by the reduced table, and every Pareto point of the reduced table is attained (so the reduction loses nothing there).
  - **Controls:** none of the never types of Theorems 220 (3,840), 221 (2,048), 236 (8,192), no kernel type, none of the 11,422 heuristic never types of the scoping (which contain the 11,086 of Theorem 239) and none of the 1,173 critical types passes; all 12,849 types of Theorem 227 pass; Theorem 239's exact criterion, run on all 15,377 passing types, declares none never.
  - **Frames:** for all 984 new types and 300 types of Theorem 227, the 3-type at $r$ on $\mathcal F_{\Sigma,\theta}$ computed from the arrow table with the bulk points $v_{K,A,M}$ handled by the observation in the proof of (c) (their 2-type depends on $(K,A,M)$ only through $A$ and whether $M$ contains every class $\gamma$; the second is decided exactly): $\tau$ in all 1,284. Fully built frames, smallest schemes first (at most 400,000 points), with the type at $r$ computed on the frame (every arrow evaluated except those between two bulk points, which the table makes complete; for frames up to 2,500 points also by the plain $O(n^2)$ computation, which agrees), the central point found, and $\theta$ generic (exactly): 111 new types (all with at most 3 special points; 152 to 315,863 points) and 37 of 100 tried of Theorem 227 (up to 5 special points; 40 to 321,811 points; genericity checked exactly for 13, the others have too many classes for the exact check). Frames with more special points are too large to build (the bulk clusters are sorted by the sets of classes they miss); for them the check is the computation above.
- The scoping's counts (619 plain, 299 refined, and the comparison with its levels) are reproduced; the referee of the scoping had found that the plain level lacks a correlation term and that 71 refined margins are lower than reported, by up to 0.086. Against the referee's computation in which a shared point keeps its 1-type, the margin here is lower for 60 of the 918 types, by up to $0.0857$, consistent with the referee's own cross-type computation; the patterns here also include $r'$ on a witness and a witness on $r$, which the referee's code did not. No type fails. (Margins here can also be higher than the scoping reports: it gave the value of the highest level reached, not the best value.)
- **Independent referee (27 December 2026, an AI session, not a person): correct as a proof, no error that changes a count.** It reimplemented the criterion from the text (exact enumeration of the patterns as orbits of partial injections, margins in 60-digit decimals): for all 984 new types (K1) and (K2) hold at the stored schemes, with $\lambda,q,q_D$ identical and margins equal to $2\cdot10^{-11}$; the reduced pattern table dominates every exact pattern for every one of these schemes (2 to 9 special points), and its orbit enumeration agrees with a literal brute force over all partial injections on 33 schemes with 6 to 9 special points; its own search agrees with the script on 916 types (400 passing, 400 failing, all 193 with margin below 0.02), no control type passes (23,669) and all 12,849 of Theorem 227 pass; the 139 all-sizes certificates were re-verified. Counterexample hunt: for every new type the heuristic upper bound and Theorem 239's exact $F$ (928 in its scope) are at least 0.356 and at least the criterion's value; the smallest margins are the closed form $(1+\ln\frac{16}3-\frac83)/\ln2$ at the edge $\theta q=1$, certified at a rational $\theta$ inside the window. Frames built independently from the table: 15 with 2 special points (152 to 762 points, full $O(n^2)$ computation) and 5 with 3 (6,525 to 315,863 points, among them $\tau_\star$'s): $\tau$ at $r$, a central point, $\theta$ generic. It re-derived bound (1), the outside points with $\lambda_2\le\lambda/2$, the large-overlap accounting, the reduction to patterns, Lemmas 2, A and B and (P6), and the small-overlap computation. Fixed after it: the bulk points inside $U(S)$ in (P5), and the sentence on the binding patterns of $\tau_\star$. Not reproduced: the comparison of 60 of 918 margins with the scoping referee's computation (not needed for the proof). Notation left as it is: $q$ is both the pool fraction and $|Q|$ in Lemma 1, and $C$, $K$, $M$, $X$ have two meanings each.
- Proof by an AI session, not reviewed by a person. Before the referee the author flagged: Lemma 1 (the pattern bound (1), the reduction of the shapes with points of $J$ and $X$, and the claim that the reduced enumeration covers all patterns) and Lemma B should be checked by hand.
