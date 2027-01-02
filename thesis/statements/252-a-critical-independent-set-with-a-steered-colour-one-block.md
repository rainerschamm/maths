# Theorem 252: A critical independent set with a steered colour-1 block: 124 critical types of the group R2 realised in windows around 2k2^k

*New statement (1 January 2027); it had no earlier name. Range of $p$: p = 1/2. Recommendation 3 of the scoping [depth3-critical-457-scoping.md](../depth3-critical-457-scoping.md), for the 124 types of its group R2 that its model closes without the truncation of the second moment. The configuration is the upper bound's own: an independent set $S$ at its critical size, the point $r$ and witnesses, and a block $G$ of colour 1 of about $\log k-\log\log k$ points, in the manner of [Theorem 226](226-a-realisation-criterion-with-a-near-dominating-set.md), that determines a set $E$ of order $\log k$ points of type $e_0$. The circularity of the scoping (§3: the event of the configuration needs $E$, which needs $G$, which is chosen afterwards) is broken by the order of the argument: the *core* $(S,P)$ forbids $r$ every point without an arrow into $S$, so its event does not mention $G$; its second moment is [Theorem 247](247-the-two-block-criterion-at-margin-zero.md)'s Lemma 1⁰ at margin 0; and $G$ is steered afterwards, in the conditional space given the core, by a plain second moment over its superpolynomially many choices. Proof by an AI session; refereed by an independent AI session (1 January 2027; correct with fixes, F1–F8 applied); not reviewed by a person. [Index and notation](README.md).*

Notation as in Theorems 223, 226, 240 and 247: $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $\frac12$; logarithms are to base 2 unless written $\ln$; 1-types $g_0=(0,\{0,1\})$, $g_1=(1,\{0,1\})$, $d_1=(1,\{0\})$, $e_0=(0,\{0\})$; 2-types $(c,X)$; 3-types $\tau=(c,T)$; $n=\theta k2^k$, $L=\log k$. For a point $v$ and a set $B$, "$v$ sees $B$" means that $v$ has an arrow into $B$.

## Schemes

A *scheme* for $\tau=(c,T)$ is $\Sigma=(r_S,r_G,W)$ with $r_S,r_G\in\{0,1\}$ and $W\subseteq T$ a set of 2-types $\sigma=(c_\sigma,X_\sigma)$, each with $g_0\in X_\sigma$ and not of colour 0 with $d_1\in X_\sigma$.

- *Special points:* $P=\{r\}\cup\{w_\sigma:\sigma\in W\}$, $s=|P|$; $P_0$, $P_1$ those of colour 0, 1 ($r$ has the colour $c$, $w_\sigma$ the colour $c_\sigma$).
- *Flags:* $r$ has free arrows into $S$ iff $r_S=1$ and none otherwise, free arrows into $G$ iff $r_G=1$ and none otherwise. $w_\sigma$ has free arrows into $S$ iff $d_1\in X_\sigma$ (none otherwise), arrows into $G$ iff $g_1\in X_\sigma$ (none otherwise), and sees $E$ iff $e_0\in X_\sigma$. Write $P_{\neg e}$ for the witnesses with $e_0\notin X_\sigma$ (they *must miss* $E$), $P_e$ for the others, and $Q^*=\{w_\sigma:g_1\in X_\sigma\}\cup(\{r\}$ if $r_G=1)$.
- *Cuts:* $\operatorname{cut}(p)=[c_p=1]+[p$ has no arrows into $S]$: $\operatorname{cut}(r)=[c=1]+[r_S=0]$, $\operatorname{cut}(w_\sigma)=[c_\sigma=1]+[d_1\notin X_\sigma]$. By the choice of $W$, every witness has cut 1 or 2.
- *1-types:* $t(r)=(c,\{0\}\cup\{1:r_S=1\text{ or }r_G=1\text{ or some witness has colour 1}\})$, $t(w_\sigma)=(c_\sigma,\{0\}\cup\{1:d_1\in X_\sigma\text{ or }g_1\in X_\sigma\})$; $t(A)=\{t(p):p\in A\}$ for $A\subseteq P$.
- *The closure* $T'(\Sigma)$ is the union of
  - the *bulk 2-types*: for every $A\subseteq P$, the 2-types $(0,\{g_0,d_1\}\cup t(A)\cup Y)$ for every $Y\subseteq\{g_1,e_0\}$ that contains $g_1$ if $g_1\in t(A)$ and $e_0$ if $e_0\in t(A)$;
  - $(1,\{g_0,e_0\})$ if $r_S=1$ (the points of $S$ that $r$ sees);
  - $(1,\{g_0,g_1,d_1,e_0\})$ if $r_G=1$ (the points of $G$);
  - $W$.

## The theorem

**Theorem 252.** Let $\tau=(c,T)$ and let $\Sigma$ be a scheme for it with

- (K1) $T'(\Sigma)=T$;
- (K2) exactly one special point $w^*$ has cut 2, and no special point has cut 0.

Put $\theta^*=2$ and $a=|\{r,w^*\}|-\frac12$ ($a=\frac32$ if $w^*\ne r$, $a=\frac12$ if $w^*=r$).

**(a) Random frames in a window.** Let $0\le c_0<\sqrt{2a}$ and $W_k=\{n:|n/(\theta^*k2^k)-1|\le c_0\sqrt{\ln k/k}\}$. As $k\to\infty$, the probability that $\mathcal G_n$ realises $\tau$ tends to 1, uniformly for $n\in W_k$. So $\neg\hat\tau\notin ML^{as}$.

**(b) Frames that are not absent.** The frames $\mathcal F^+$, $\mathcal F^-$ defined in the proof (part (b)) realise $\tau$ at $r$ under the valuation true on the points $\delta_{A'}$, $\gamma$ and $P_1$, and have a central point. Let $n_k=\lceil\theta^*(1\pm\varepsilon_k)k2^k\rceil$ with $\varepsilon_k\sqrt k\to\infty$ and $\varepsilon_k\le c_0\sqrt{\ln k/k}$, $c_0<\sqrt{2a}$ (sign $+$ for $\mathcal F^+$, $-$ for $\mathcal F^-$). Then $\mathcal F^\pm$ has a partition with probability tending to 1 along $n_k$. So it is not absent, $\neg\hat\tau\notin\Lambda$, and $\tau$ is not a counterexample to the finite frame property ([Proposition 218](218-the-finite-frame-property-type-by-type.md)).

**(c) Counts.** (K1) and (K2) are decided exactly (they are finite conditions on sets of 2-types; `thesis/scripts/thm252_check.py`). Over all 65,761 normal forms a scheme with (K1) and (K2) exists for **2,304**. Of the 605 unclassified after Theorem 251 (22,498 never, 42,658 realised), it exists for exactly **124**: all critical types without a zero scheme, all in the group R2 of the scoping, and exactly the 124 of R2 that the scoping's model passes without the truncation. For all 124, $r$ has colour 1 and cut 1, so $a=\frac32$ and $w^*$ is the witness $(1,\{g_0,g_1,e_0\})$ (60 types) or $(1,\{g_0,g_1\})$ (64); $2$ to $7$ special points. So the table of [logic.md](../logic.md), section 7, moves from 22,498 / 42,658 / 605 to **22,498 / 42,782 / 481** (unclassified: 137 critical without a zero scheme, the 9 of R1 without a split at 0 and the 128 of R2 that need the truncation, and the 344 open types; *later, 2 January 2027:* 64 of the 128 by [Theorem 253](253-a-truncated-second-moment-for-the-critical-independent-set.md), a truncated second moment, so 417 remained, 73 of them critical: the 64 of R2 that need a bounded $E$ and the 9 of R1; then those 64 by [Theorem 254](254-a-single-point-of-type-e0-for-the-critical-independent-set.md), a single point of type $e_0$, so 353 remained, 9 of them critical: the 9 of R1; then those 9 by [Theorem 255](255-the-critical-independent-set-with-the-whole-pool-of-colour-one.md), the whole pool of colour 1, so 344 remain, none of them critical). Adopted after the referee (1 January 2027; `depth3_table.py` recomputes the schemes, re-certifies each of the 124 in exact arithmetic with `certify` over all partial injections, and computes the type at $r$ on $\mathcal F^+$). The other 2,180 normal forms with a scheme were realised before (1,683 by Theorem 223, 181 by 247, 131 by 245, 127 by 242 to 244, 41 by 241, 11 by 240, 6 by 227); none is proved never or a heuristic never (Check).

The same holds for the type with the colours exchanged.

**Not proved: $ML^d$.** As for Theorems 247 and 249 to 251: whether $\neg\hat\tau\in ML^d$, whether $\tau$ is realised outside the windows of (a), and whether $\neg\hat\tau$ has a limiting probability are **open** for all 124. All are critical for the three-block upper bound of [depth3-g1-upper-scoping.md](../depth3-g1-upper-scoping.md), with its critical size $\theta_{up}=2$ equal to $\theta^*$; if that bound were a theorem at polylogarithmic precision, the windows would be the only sizes where they are realised and the frames would oscillate, as in Theorems 213 and 214. [Theorems 239](239-a-three-block-first-moment-criterion.md) and [246](246-the-three-block-first-moment-without-a-forced-block.md) prove only its negative part.

*Remark on (K2).* (K2) is the hypothesis (K2⁰)/(K3⁰) of Theorem 247 for the core below: its overlap patterns have $\lambda_2\in\{\frac14,\frac12\}$ and $C(\mu)=\sum_{\rho\in\operatorname{dom}\mu}(\operatorname{cut}(\rho)-1)$, so at $\theta^*=2$, $\Psi(\mu)=1-C(\mu)$ if $\mu(r')=r$ and $1-C(\mu)+\frac1{2\ln2}$ otherwise. With exactly one cut 2 and no cut 0, $C(\mu)\in\{0,1\}$, the zeros are exactly the patterns with $\mu(r')=r$ and $w^{*\prime}\in\operatorname{dom}\mu$ (tangent: $\lambda_2=\frac12=1/\theta^*$, $C=1=\log\theta^*$), and every other pattern has $\Psi\ge\frac1{2\ln2}\approx0.721$ bits. Two witnesses of cut 2 give the pattern that shares both but not $r$, with $\Psi=\log(2e)-\frac1{2\ln2}-C$; for the scoping's 128 types that need the truncation, $r$ has colour 0, and every scheme has at least two witnesses of cut 2: where $\sum_p(\operatorname{cut}(p)-1)=1$ the profile is a cut-0 $r$ and two cut-2 witnesses, and this pattern has $C=2$, $\Psi=\log(2e)-\frac1{2\ln2}-2=-0.2787$ bits, exactly the failing pattern of the scoping; the other schemes have $\sum_p(\operatorname{cut}(p)-1)\ge2$ ($=2$ for the 64 with $(1,\{g_0\})\in T$, which must then be a cut-2 witness: $\Sigma=2$ with $r_S=1$, $3$ with $r_S=0$) and an exponentially small first moment (corrected 1 January 2027, from the referee of the truncation scoping; it said $=3$). No cut 2 gives $\Psi(\mathrm{id},2)=1>0$, a positive margin; a cut 0 makes the pattern without that role exceed $C=1$.

## Example

Let $\tau_{252}=(1,T)$ with
$$T=\{(0,\{g_0,d_1\}),(0,\{g_0,d_1,e_0\}),(0,\{g_0,g_1,d_1\}),(0,\{g_0,g_1,d_1,e_0\}),(1,\{g_0,e_0\}),(1,\{g_0,g_1,d_1,e_0\}),(1,\{g_0,g_1,e_0\})\},$$
one of the 124. Take $r_S=r_G=1$ and $W=\{(1,\{g_0,g_1,e_0\})\}$: $P=\{r,w\}$, both of colour 1 and 1-type $g_1$; $\operatorname{cut}(r)=1$ (no arrows from $S$), $\operatorname{cut}(w)=2$ (no arrows from or to $S$). The bulk gives the four 2-types of colour 0 ($A=\emptyset$ leaves $g_1$ and $e_0$ free; $A\ne\emptyset$ forces $g_1$); $r_S$ gives $(1,\{g_0,e_0\})$ and $r_G$ gives $(1,\{g_0,g_1,d_1,e_0\})$; $W$ the last. So $T'(\Sigma)=T$. The core is an independent set $S$ of $k$ points, a point $r$ of colour 1 that $S$ does not see and that sees no point outside $S\cup\{r,w\}$ without an arrow into $S$, and $w$ of colour 1 cut off from $S$ in both directions, $r\to w$. Its first moment at $n=2k2^k$ is
$$E[Y]=\binom nk(n-k)(n-k-1)\,2^{-k^2-3k-4}\big(1-2^{-k-1}\big)^{n-k-2}=(1+o(1))\frac{k^{3/2}}{4\sqrt{2\pi}}$$
(Check: $\log E[Y]=3.151, 4.654, 6.156, 7.656$ against $3.157, 4.657, 6.157, 7.657$ for $k=20,40,80,160$). It has seven overlap patterns; the identity is the only tangent one ($|\operatorname{dom}|=2$, so $a=\frac32$). In a realisation, $G$ is a set of about $L-\log L$ points of colour 1 with arrows into $S$ and none from $S$ or to $r,w$, seen by $r$ and $w$; $E$ is the set of the points outside $S\cup\{r,w\}$ that see neither $S$, nor $G$, nor $r,w$ (1 January 2027, from the chapter referee); every point of $S$ sees $E$. Then the points of $S$ that $r$ sees have the 2-type $(1,\{g_0,e_0\})$, those of $G$ the 2-type $(1,\{g_0,g_1,d_1,e_0\})$, $w$ the 2-type $(1,\{g_0,g_1,e_0\})$, and the bulk the four 2-types of colour 0. $\mathcal F^+$ has 1,932 points and $\mathcal F^-$ 2,060 (Check, section 6).

## Proof

Throughout $\theta=n/(k2^k)$ and $x=\theta/\theta^*$, with $|x-1|\le c_0\sqrt{\ln k/k}$; every constant depends only on $\Sigma$. "With high probability" (whp) means with probability $1-o(1)$, uniformly in the configuration and in the window.

### The core and its first moment

A *core* is $Z=(S,P)$: a set $S$ of $k$ points and distinct points for the roles of $P$, outside $S$. Its event $D_Z$:

- (C1) no arrow between two points of $S$ (loops included);
- (C2) for every special point $p$: no arrow from $S$ to $p$ if $p$ has colour 1; no arrow from $p$ into $S$ if $p$ has no arrows into $S$ by its flag. These are $\operatorname{cut}(p)$ blocks of $k$ arrows;
- (C3) $r\to w$ for every witness, and no other arrow among the points of $P$ (no loops);
- (C4) no point $v\notin Z$ is *forbidden*: $v$ is forbidden if it does not see $S$ and $r\to v$.

For $v\notin Z$ the event (C4) has probability $1-q_0$, $q_0=2^{-k}\lambda$, $\lambda=\frac12$, independently over $v$. So
$$P(D_Z)=2^{-k^2-k\sum_p\operatorname{cut}(p)-s^2}(1-q_0)^{n-k-s},\qquad E[Y]=\binom nk(n-k)_s\,P(D_Z),$$
and with $\binom nk2^{-k^2}=(1+o(1))(e\theta)^k/\sqrt{2\pi k}$ and $\sum_p(\operatorname{cut}(p)-1)=1$ by (K2),
$$E[Y]=(1+o(1))\frac{(\theta k)^s}{2^{s^2}\sqrt{2\pi k}}\,e^{-k(x-1-\ln x)} .$$
So $\log E[Y]=k\Psi(\mathrm{id},\theta)+O(\log k)$ with $\Psi(\mathrm{id},\theta)=(1+\ln x-x)/\ln2\le0$, equal to 0 at $\theta^*$: the critical size of the three-block bound. (The core is the configuration of [Theorem 240](240-a-two-block-realisation-criterion.md) with every small 2-type bad, $\lambda=\frac12$, $q_D=1$, and without its pool.)

### Lemma 1: the second moment of the core at margin 0

**Lemma 1.** Under (K2), for $0\le c_0<\sqrt{2a}$, uniformly in the window,
$$\frac{E[Y^2]}{E[Y]^2}\le1+O\big(k^{c_0^2/2-a+o(1)}\big)+O(k^{-1}).$$

*Proof.* This is Lemma 1⁰ of Theorem 247 for the core; we go through its steps, with the quantities of the core. For a second core $Z'=(S',P')$ write, as there, $i=|S'\cap Z|$; for $i>i_0=k-\lceil2\log k\rceil$: $K=S\setminus S'$ ($l=|K|$), $J=P\cap S'$, $F=S'\setminus Z$ (so $l=|J|+|F|$), $X$ the roles of $Z'$ on points of $K$, $\mu$ the partial injection from the other roles of $Z'$ inside $Z$ to the special points outside $J$, $R=X\cup\operatorname{dom}\mu$; the *shape* is $\pi=(J,X,\mu,|F|)$.

*The quantities.* A point $v$ outside $Z\cup Z'$ is forbidden for both iff it sees neither $S$ nor $S'$ and $r\to v$, $r'\to v$; the probability is $2^{-(k+l)}f_\pi$ with $f_\pi=\frac12$ if $r'$ is hosted at $r$ and $\frac14$ otherwise (if $r'$ is hosted at a point of $K$ or at a witness, $r'\to v$ is an arrow that no event of $Z$ involves). So $\lambda_2(\pi)=f_\pi$ does not depend on the arrows of $v$ to the special points. For a special point $y$, the number of the two arrows between $y$ and a point of $S$ that $D_Z$ prescribes is $\beta_y=\operatorname{cut}(y)$; a role $\rho$ of $Z'$ prescribes $b_\rho=\operatorname{cut}(\rho)$ of them; there is no factor $q_D$ ($\kappa=0$).

*Step 1 (small overlaps, $i\le i_0$).* As in Theorem 240: for $Z'$ disjoint from $Z$, the events at the points outside $Z\cup Z'$ are independent ($S,S',r,r'$ distinct), and dropping (C4) of each core at the points of the other gives $R(Z,Z')\le(1-q_0)^{-2(k+s)}=1+O(k2^{-k})$. An overlap of $i$ points of $S'$ with $Z$ and $q$ roles of $Z'$ in $Z$ multiplies the count by at most $C(k^2/n)^i(k/n)^q$ and the ratio by at most $2^{i^2+O(i+q)}\exp(\theta k2^{-k+i})$: the arrows prescribed by both cores join points of $(S\cap S')\cup P\cup P'$, at most $i^2+O(i+q)$ of them at a point of $S\cap S'$, and the joint forbidden event at an outside point adds $2^{-(2k-i)}(f-\frac14)\le2^{-2k+i}$ to the product of the two. For $i\le i_0$ the sum over $i\ge1$ or $q\ge1$ is $O(1/k)$.

*Step 2 (the bound for one shape).* The number of $Z'$ of shape $\pi$ is at most $\binom kl\,l^{|X|}n^{|F|}n^{s-|R|}$, out of $(1+o(1))\binom nkn^s$. The arrows prescribed by both cores: the $(k-l)^2$ inside $S\cap S'$; at each $x\in S\cap S'$, at most $\beta_y$ to or from each $y\in J$ (both are prescribed absent by $Z'$, $\beta_y$ of them by $Z$) and at most $b_\rho$ to or from the host of each $\rho\in R$; and $O((s+l)^2)$ among the points of $P\cup J\cup K\cup(P'\cap Z)$. The arrows between $S\cap S'$ and $K$ or $F$ are prescribed by one core only, once (C4) of the other core is dropped at the $O(k)$ points of $Z\cup Z'$, at a cost $(1-q_0)^{-O(k)}=1+o(1)$. At an outside point, $(1-2q_0+2^{-(k+l)}f_\pi)/(1-q_0)^2\le\exp(2^{-(k+l)}f_\pi+O(q_0^2))$, so the outside points give $(1+o(1))\exp(\theta k2^{-l}f_\pi)$. Multiplying, with $1/\binom nk\le(1+o(1))\sqrt{2\pi k}(e\theta)^{-k}2^{-k^2}$,
$$T(\pi)\le C_s\,2^{c_s(1+|F|)^2}\,k^{e(\pi)}\,2^{-kE(\pi,\theta)},$$
$$E(\pi,\theta)=\log(e\theta)-\frac{\theta2^{-l}f_\pi}{\ln2}-C(R)+\sum_{y\in J}(2-\beta_y)+|F|,\qquad e(\pi)=\tfrac12+|J|+2|F|-|R|,$$
with $C(R)=\sum_{\rho\in R}(b_\rho-1)$: the bound (2) of Theorem 247 with $\lambda_2(\pi)=f_\pi$. For $J=X=F=\emptyset$ it is the pattern $\mu$: $E=\Psi(\mu,\theta)$, $e=\frac12-|\operatorname{dom}\mu|$.

*Step 3 (the reduction to patterns).* Pair $p=\min(|J|,|X|)$ roles of $X$ with points of $J$, let $\tilde\mu$ extend $\mu$ by the pairs, and $J_u,X_u$ the unpaired points and roles. As in Theorem 247, $E(\pi,\theta)=\Psi(\tilde\mu,\theta)+\sigma_1+\sigma_2+\sigma_3+\theta\sigma_4/\ln2$ with $\sigma_1=\sum_J(2-\beta_y)\ge0$, $\sigma_2=|F|-|X_u|\ge0$, $\sigma_3=\sum_{\rho\in X_u}(2-b_\rho)\ge0$ and
$$\sigma_4=f_{\tilde\mu}-2^{-l}f_\pi\ \ge\ f_{\tilde\mu}(1-2^{-l}),$$
since $f_\pi\le f_{\tilde\mu}$ ($r'$ hosted at $r$ in $\pi$ implies it in $\tilde\mu$). So $\sigma_4>0$ whenever $l\ge1$: **a shape with zero slack has $l=0$**, hence $J=F=X=\emptyset$, and is a pattern. This is simpler than in Theorem 247, where $\lambda_2$ depends on the coins of the special points and pairs can be free; here there are no free pairs, points or roles.

*Step 4 (the sum).* By (K2) (the remark after the theorem) every pattern has $\Psi(\mu,\theta^*)\ge0$, the zeros are the tangent patterns, and the others have $\Psi(\mu,\theta^*)\ge\frac1{2\ln2}$. Shapes with $|F|>s$ are handled as in Theorem 247 ($\sigma_2\ge|F|/(s+1)$, sum $O(2^{-k/(2s+2)})$). The shapes with $|F|\le s$ are finitely many types; each has $E(\pi,\theta^*)\ge\delta'>0$ (then $T(\pi)=O(k^{c_s}2^{-k\delta'/2})$ in the window), or zero slack, and then it is a tangent pattern $\mu$ with $E(\pi,\theta)=(1+\ln x-x)/\ln2$ and $e(\pi)=\frac12-|\operatorname{dom}\mu|\le-a$, as a tangent pattern contains $r'$ and the role of $w^*$. So $T(\pi)\le C_sk^{-a}e^{k(x-1-\ln x)}\le C_sk^{-a+c_0^2/2+o(1)}$. **Q.E.D.**

### Lemma 2: the structure given $D_Z$

Given $D_Z$: the prescribed arrows are fixed; the *pattern* of each $v\notin Z$ (its arrows into $S$ and into $P$, and the arrows from $P$ to $v$) is uniform on the patterns that are not forbidden, independently over $v$; every other arrow is a fair coin, independent of the patterns. For $v\notin Z$ let $A(v)\subseteq P$ be the special points $v$ sees and $Q(v)$ those that see $v$. Let $U$ be the points outside $Z$ that see $S$ (the *bulk*), $M$ those that do not (then $r\notin Q(v)$). For $A'\subseteq P_0$ let the *part* $S_{A'}$ be the points $x\in S$ whose arrows into $P_0$ go exactly to $A'$. Let
$$C_2=\{v\in U:\ \text{no arrow from }S\text{ to }v,\ A(v)=\emptyset,\ Q(v)=Q^*\},\qquad B=\{v\in M:A(v)\cap P_1=\emptyset\},$$
$B_1=\{v\in B:Q(v)\cap P_{\neg e}\ne\emptyset\}$, $B_2=B\setminus B_1$.

**Lemma 2.** Given $D_Z$, whp: every part has at least $k2^{-|P_0|-1}$ points; every special point with arrows into $S$ has an arrow into every part; for all $A\subseteq P$, $Q\subseteq P\setminus\{r\}$, the number of $v\in M$ with $A(v)=A$, $Q(v)=Q$ is $(1\pm\varepsilon)\theta k2^{-2s}$; $|C_2|=(1\pm\varepsilon)\theta k4^{-s}$; every point has an arrow to a point of colour 0 of $U\setminus C_2$, and every point of $S$ and every special point with arrows into $S$ has arrows into at least $n^{1/2}$ points of $U$ with each profile $A$ that $r$ sees.

*Proof.* The conditional law: $P(v\in M)=2^{-k-1}/(1-q_0)$, and given $v\in M$ the arrows $v\to P$ and $w\to v$ ($w\ne r$) are fair; $P(v\in C_2)=2^{-k}4^{-s}(1+O(2^{-k}))$ (the arrows from $S$ to $v$ are free). Chernoff bounds with means $\Theta(k)$, and union bounds over the $O(k)$ points of $Z$. **Q.E.D.**

### Lemma 3: steering $G$

Let $\kappa=2^{-1-s-|P_{\neg e}|}$ and $h=h_k=\lfloor\log(\theta^*k\kappa/(4L))\rfloor$, so $h=L-\log L-O(1)$ and $\theta k2^{-h}\kappa\in[4L,8L]\cdot(1+o(1))$. For $G\subseteq C_2$ with $|G|=h$ put
$$E_G=\{v\in B:\ v\text{ does not see }G\},\quad E_{A_0}=\{v\in E_G:A(v)=A_0\}\ (A_0\subseteq P_0),\quad N_A=\{v\in M\setminus B:A(v)=A,\ v\text{ does not see }G\}\ (A\cap P_1\ne\emptyset),$$
and call $E_{A_0}$, $N_A$ the *small classes*.

**Lemma 3.** Given $D_Z$, whp there is $G\subseteq C_2$ with $|G|=h$ such that:

- (G1) every point of $B_1$ sees $G$; so $E_G\subseteq B_2$, and no witness of $P_{\neg e}$ has an arrow into $E_G$;
- (G2) every small class has between $2L$ and $C_1L$ points ($C_1$ depending on $\Sigma$);
- (G3) every point of $S$, of $G$ and of $M$, and every witness, sees every small class, with two exceptions: $r$ sees none (it sees no point of $M$), and a witness of $P_{\neg e}$ sees no $E_{A_0}$; every point of $G$ sees $G$;
- (G4) for every $A\subseteq P$ and $y_G,y_E\in\{0,1\}$ there is $v\in U\setminus G$ with $r\to v$, $A(v)=A$, and $v$ sees $G$ iff $y_G=1$ and sees $E_G$ iff $y_E=1$.

*Proof.* Lemma 3 is proved in the σ-field below, and its event is then intersected with the events of Lemma 2, which hold whp: for whp events $A$, $B$, $P(A^c\mid B)\le P(A^c)/P(B)=o(1)$; this also covers the union bound of (G4). Condition on $D_Z$, on the patterns, on the arrows from $S$ to the points of $U$ and on the arrows from $S$ to $P_0$; these determine $U,M,C_2,B_1,B_2$ and the parts. The arrows among the points outside $Z$ and the arrows from $S$ to $M$ are still fair coins, independent. In particular, for $v\in M$ and $g\in C_2$ the arrow $v\to g$ is a fair coin.

*(G1) by a second moment.* Let $N=|C_2|=\Theta(k)$ and $Y_G$ the number of $h$-sets $G\subseteq C_2$ with (G1). Each point of $B_1$ misses $G$ with probability $2^{-h}$, independently, so
$$E[Y_G]=\binom Nh(1-2^{-h})^{|B_1|}\ge\binom Nh e^{-2\mu_1},\qquad\mu_1=|B_1|2^{-h}\le\theta k2^{-h}=O(L/\kappa)=O(L),$$
and $\log\binom Nh\ge h\log(N/h)=(L-\log L-O(1))^2$, so $E[Y_G]\ge2^{L^2-2L\log L-O(L)}\to\infty$: **the superpolynomial count of $G$ pays every polynomial cost**, as in Theorem 226. For two $h$-sets with $|G\cap G'|=i$, a point of $B_1$ sees both with probability $1-2^{1-h}+2^{i-2h}$, so
$$\frac{P(G,G'\text{ both satisfy (G1)})}{P(G\text{ satisfies (G1)})^2}\le\exp\big(2|B_1|2^{-2h}(2^i-1)\big)\le\exp\big(2\mu_12^{i-h}\big).$$
The fraction of $G'$ with $|G\cap G'|=i$ is $p_i=\binom hi\binom{N-h}{h-i}/\binom Nh$. For $1\le i\le h-2\log h$ the ratio is $\exp(O(L/h^2))=1+o(1)$ and $\sum_{i\ge1}p_i\le h^2/(N-h)\to0$; for $i>h-2\log h$ the ratio is at most $e^{2\mu_1}=k^{O(1)}$ and $p_i\le(hN)^{2\log h}/\binom Nh=2^{O(L\log L)-L^2(1-o(1))}$. So $E[Y_G^2]\le(1+o(1))E[Y_G]^2$.

*(G2), (G3) given (G1).* Fix $G$. The event (G1) concerns only the arrows from $B_1$ to $G$. The sizes of the small classes depend on the arrows from $M\setminus B_1$ to $G$: each is binomial, over a set of $(1\pm\varepsilon)\theta k2^{-1-s}2^{-|P_{\neg e}|}$ (for $E_{A_0}$, whose points lie in $B_2$) or $(1\pm\varepsilon)\theta k2^{-1-s}$ (for $N_A$) points with success probability $2^{-h}$, so its mean is between $4L(1-o(1))$ and $C_1L/2$, and (G2) fails with probability $k^{-\Omega(1)}$. Given the classes: a point of $S$ misses a class with probability at most $2^{-2L}=k^{-2}$ (arrows $S\to M$), and so does a point of $G$ or of $M$ (arrows among outside points, not involved in the classes, which are defined by the arrows *into* $G$); there are $O(k)$ such points and $O(1)$ classes. For a witness $w$ and a class $E_{A_0}$ ($w\in P_e$) or $N_A$: the points $v\in M$ with $w\in Q(v)$ and the right $A(v)$, outside $B_1$, number $\Theta(k)$ by Lemma 2, and each lies in the class independently with probability $2^{-h}$, so $w$ misses the class with probability at most $\exp(-\Theta(k2^{-h}))=\exp(-\Theta(L))$. A point of $G$ misses $G\setminus\{g\}$ with probability $2^{-(h-1)}$, and $h2^{-h}\to0$. So, for every fixed $G$, $P(\text{(G2), (G3)}\mid\text{(G1)})=1-o(1)$ uniformly. With $Y^*\le Y_G$ the number of $G$ with (G1) to (G3), $E[Y^*]=(1-o(1))E[Y_G]$ and $P(Y^*>0)\ge E[Y^*]^2/E[Y_G^2]\to1$.

*(G4) for all $G$ at once.* The arrows from the points of $U\setminus C_2$ into $C_2\cup M$ are not involved in anything above. For a fixed $G$ with (G2), and fixed $(A,y_G,y_E)$, each of the at least $n2^{-s-2}$ points $v\in U\setminus C_2$ with $A(v)=A$ and $r\to v$ has the required arrows into $G$ and $E_G$ with probability at least $2^{-h}2^{-C_1L\cdot2^{|P_0|}}=k^{-O(1)}$, independently; so the failure probability is $\exp(-n^{1-o(1)})$, and a union over the at most $N^h=2^{O(L^2)}$ sets $G$ and the $4\cdot2^s$ triples gives $o(1)$. **Q.E.D.**

### Proof of (a)

Let $Y^*$ count the cores with $D_Z$ and the events of Lemmas 2 and 3. Then $Y^*\le Y$ and $E[Y^*]=(1-o(1))E[Y]$, so by Lemma 1 $P(Y^*>0)\ge E[Y^*]^2/E[Y^2]\to1$ uniformly for $n\in W_k$. Take such a core and $G$ as in Lemma 3, write $E=E_G$, and let $V$ be the valuation true exactly on $S\cup G\cup P_1$.

*1-types.*

- A point of $S$ has colour 1; it sees no point of colour 1 ((C1), (C2), and $G\subseteq C_2$ has no arrows from $S$) and sees $E$ (G3): $d_1$.
- A point of $G$ has colour 1, sees $S$ ($G\subseteq U$) and $E$: $g_1$.
- A point of $U\setminus G$ has colour 0 and sees $S$: $g_0$.
- A point $v\in M$ has colour 0 and sees colour 1 iff it sees $G$ or a point of $P_1$; so the points of $M$ of 1-type $e_0$ are exactly those of $E$ (they see colour 0, by Lemma 2), and the others are $g_0$.
- A special point $p$ has the 1-type $t(p)$: $r$ sees colour 1 iff $r_S=1$ (Lemma 2), $r_G=1$ ($r\in Q^*$, so $r$ sees all of $G$) or some witness has colour 1 ((C3)); a witness sees colour 1 iff it sees $S$ ($d_1\in X_\sigma$, Lemma 2) or $G$ ($g_1\in X_\sigma$: $w_\sigma\in Q^*$), and it sees no special point.

So the points of 1-type $d_1$ are $S$ and the special points with $t(p)=d_1$; of type $g_1$, $G$ and the special points with $t(p)=g_1$; of type $e_0$, $E$ and the special points with $t(p)=e_0$.

*The successors of $r$.* By (C3), (C4) and the flags they are: points of $U$ (some of which may lie in $G$), points of $S$ if $r_S=1$, all of $G$ if $r_G=1$ (and no point of $G$ otherwise), and the witnesses.

- $v\in U\setminus G$ with $A(v)=A$: it sees $S$ ($d_1$), the points of $A$ ($t(A)$), points of $U\setminus G$ ($g_0$), $g_1$ iff it sees $G$ or $g_1\in t(A)$, $e_0$ iff it sees $E$ or $e_0\in t(A)$, and no other 1-type. So its 2-type is a bulk 2-type of $A$, and by (G4) every bulk 2-type of every $A$ occurs.
- $x\in S$ with $r\to x$: it sees colour-0 points of $U$ ($g_0$), $E$ ($e_0$) and the points of $P_0$ in its part, whose 1-types are $g_0$ or $e_0$: $(1,\{g_0,e_0\})$.
- $g\in G$: it sees $S$, $G$ (G3), $E$ (G3), $U\setminus G$, and no special point ($A(g)=\emptyset$): $(1,\{g_0,g_1,d_1,e_0\})$.
- $w_\sigma$: it sees $g_0$ (Lemma 2), $d_1$ iff $d_1\in X_\sigma$, $g_1$ iff $g_1\in X_\sigma$, and $e_0$ iff $e_0\in X_\sigma$ (G3, G1: a witness of $P_{\neg e}$ sees no point of $E$ and no special point, and every other point it sees has 1-type $g_0$, $g_1$ or $d_1$): $\sigma$.

So the set of the 2-types of the successors of $r$ is $T'(\Sigma)=T$ by (K1), and $r$ has the type $\tau$. **Q.E.D.**

### Part (b): the frames

*The frame $\mathcal F^\pm$.* Its points are:

- the special points;
- $\delta_{A'}$ for $A'\subseteq P_0$ (the parts of $S$);
- $\gamma$ (for $G$);
- the *small* points $e_{A_0}$ ($A_0\subseteq P_0$) and $\nu_A$ ($A\subseteq P$, $A\cap P_1\ne\emptyset$), and the *big* points $m_A$ ($A\subseteq P$; the points of $M$ with $A(v)=A$ that see $G$);
- $v_{K,A,\mathcal M}$ for $\emptyset\ne K\subseteq\{\delta_{A'}\}$, $A\subseteq P$ and $\mathcal M$ a set of small and big points with $\delta(K,\mathcal M)<1$ for $\mathcal F^+$ ($\le1$ for $\mathcal F^-$), where
$$\delta(K,\mathcal M)=\frac{\#\{A':\delta_{A'}\notin K\}}{2^{|P_0|}}+\frac{|\mathcal M\cap\{m_A\}|}{2^s}\qquad(=\textstyle\sum_{\text{parts}\notin K}w+\theta^*\sum_{m_A\in\mathcal M}\omega(m_A),\ w=2^{-|P_0|},\ \omega(m_A)=2^{-1-s}).$$

Its arrows:

| from | to |
|---|---|
| $r$ | every witness; every $\delta_{A'}$ iff $r_S=1$; $\gamma$ iff $r_G=1$; every $v$ |
| $w_\sigma$ | every $\delta_{A'}$ iff $d_1\in X_\sigma$; $\gamma$ iff $g_1\in X_\sigma$; every $e_{A_0}$ iff $e_0\in X_\sigma$; every $\nu_A$, $m_A$, $v$ |
| $\delta_{A'}$ | the special points in $A'$; every $e,\nu,m,v$ |
| $\gamma$ | every $\delta_{A'}$; $\gamma$; every $e,\nu,m,v$ |
| $e_{A_0}$, $\nu_A$ | the special points in $A_0$, resp. $A$; every $e,\nu,m,v$ |
| $m_A$ | the special points in $A$; $\gamma$; every $e,\nu,m,v$ |
| $v_{K,A,\mathcal M}$ | the parts in $K$; the special points in $A$; $\gamma$ unless $\gamma\in\mathcal M$ (*); every $e,\nu,m$ not in $\mathcal M$; every $v$ |

(*) $\gamma$ is treated as a small point: $\mathcal M$ may contain it. The valuation is true on the $\delta_{A'}$, $\gamma$ and $P_1$. The point $v_{\text{all},P,\emptyset}$ is present ($\delta=0<1$) and central: it sees every part, every special point, $\gamma$, every small and big point and every $v$ (itself included, a loop), and every row contains "every $v$", so every point sees it.

*The clusters.* In a realisation as in the proof of (a): the special points; the parts $S_{A'}$; $G$; the small classes $E_{A_0}$, $N_A$; the big classes $M_A=\{v\in M\setminus B... \}$, precisely $M_A=\{v\in M:A(v)=A,\ v\text{ sees }G\}$; and $V_{K,A,\mathcal M}$, the points of $U\setminus G$ that see exactly the parts in $K$, with $A(v)=A$, that miss exactly the classes in $\mathcal M$ (among $G$, the small and the big classes). Every point lies in exactly one cluster.

Let $\eta>0$ be such that $|\delta(K,\mathcal M)-1|\ge4\eta$ for every pair with $\delta(K,\mathcal M)\ne1$; it exists since $\delta$ takes finitely many dyadic values, which do not depend on $\theta$ (1 January 2027, from the chapter referee).

**Lemma B.** Along $n_k=\lceil\theta^*(1+\varepsilon_k)k2^k\rceil$ with $|\varepsilon_k|\sqrt k\to\infty$ and $|\varepsilon_k|\le c_0\sqrt{\ln k/k}$, given $D_Z$ and the events of Lemmas 2 and 3, whp: every big class has $(1\pm\varepsilon)\theta k2^{-1-s}$ points; every cluster $V_{K,A,\mathcal M}$ with $\delta(K,\mathcal M)<1$ has at least $n^\eta$ points, every one with $\delta>1$ is empty, and every borderline one ($\delta=1$) is empty if $\varepsilon_k>0$ and has at least $2^{\sqrt k}$ points if $\varepsilon_k<0$; every point of $S$, $G$, $M$ and every special point with an arrow into $U$ (by its row) has an arrow into every non-empty $V$-cluster, and every point of $S$, $G$, $M$ and every witness has an arrow into every big class ($r$ has none, by (C4)); every point of $C_2$ (so every point of $G$, whichever $G$ is chosen) sees every part; and every bulk point sees every non-empty $V$-cluster.

*Proof.* As Lemma B⁰ of Theorem 247. A point of $U\setminus G$ lies in $V_{K,A,\mathcal M}$ with probability between $2^{-W-s-2}$ and $2^{-W}(1+o(1))$, with $W=\sum_{\text{parts}\notin K}|S_{A'}|+\sum_{Y\in\mathcal M}|Y|$ the number of points it must miss; the parts and the big classes contribute $k\delta(K,\mathcal M)+\varepsilon_kk\theta^*\omega(\mathcal M)+O(\omega_k\sqrt k)$ whp, with $\omega_k=(|\varepsilon_k|\sqrt k)^{1/2}\to\infty$ (Chernoff bounds for $O(1)$ sums with means $\Theta(k)$; so $|\varepsilon_k|k\gg\omega_k\sqrt k+\log k$), the small classes and $G$ at most $C_1L2^{s+1}+h=O(\log k)$. So $n2^{-W}=2^{k(1-\delta)+o(k)}$ off the borderline (the term in $\varepsilon_k$ is up to $c_0\sqrt{k\ln k}$), at least $n^{2\eta}$ if $\delta<1$ and at most $n^{-2\eta}$ if $\delta>1$, and on a borderline pair ($\mathcal M$ then contains a big point, as $K\neq\emptyset$), with fluctuations $O(\omega_k\sqrt k)$ that $|\varepsilon_k|k\gg\omega_k\sqrt k+\log k$ dominates, $n2^{-W}\le\theta k2^{-\varepsilon_kk\theta^*\omega(\mathcal M)/2}\to0$ for $\varepsilon_k>0$ and $\ge2^{2\sqrt k}$ for $\varepsilon_k<0$. The arrows from a point into a cluster of at least $2^{\sqrt k}$ (or $\Theta(k)$) points are fair coins that the cluster's definition does not involve (clusters are defined by arrows *out of* their points), and there are $n$ points. Since $G$ is chosen from the data, the statements about $G$ are proved for every point of $C_2$: a point of $C_2$ has arrows into $S$ uniform among the non-empty patterns, so it misses a part of at least $k2^{-|P_0|-1}$ points with probability $2^{-\Omega(k)}$, and there are $\Theta(k)$ of them. The points of $U\setminus G$ that lie in a borderline cluster depend on $G$ through $|G|=h$ and the small classes: a union bound over the $2^{O(L^2)}$ choices of $G$ against the probability $2^{-\Omega(|\varepsilon_k|k)}$ (at most $2^{-\Omega(\omega_k^2\sqrt k)}$, smaller than any $2^{-L^3}$) covers them (the absolute values $|\varepsilon_k|$ here, the definition of $\eta$ and the $o(k)$ off the borderline (1 January 2027, from the chapter referee)). So the borderline clusters are decided by the sign of $\varepsilon_k$ alone: empty for $\varepsilon_k>0$ and large for $\varepsilon_k<0$, so one frame on each side and no family of frames and no pigeonhole, unlike Theorems 249 to 251. **Q.E.D.**

*Proof of (b).* On $D_Z$ and the events of Lemmas 2, 3 and B, the map sending each cluster to its point is a p-morphism onto $\mathcal F^+$ ($\varepsilon_k>0$) or $\mathcal F^-$ ($\varepsilon_k<0$): every arrow of $\mathcal G_n$ goes to a point of the cluster's row (the absent rows are prescribed: (C1) to (C4), $G\subseteq C_2$, $A(v)$ and the definitions of the classes and of $\mathcal M$; a witness of $P_{\neg e}$ sees no $E_{A_0}$ by (G1); $r$ sees no point of $M$ by (C4)), and every point has a successor in every cluster of its row (Lemma 2, (G3), Lemma B; $r\to$ every point of $G$ if $r_G=1$ and $w_\sigma\to$ every point of $G$ if $g_1\in X_\sigma$, by $Q(v)=Q^*$ on $C_2$). Let $Y^{**}$ count these cores; $E[Y^{**}]=(1-o(1))E[Y]$ and $Y^{**}\le Y$, so $P(Y^{**}>0)\to1$ by Lemma 1 ($n_k\in W_k$). So $\mathcal F^\pm$ is not absent. The valuation of (a) is the preimage of the valuation on $\mathcal F^\pm$, so $r$ has the type $\tau$ in $\mathcal F^\pm$ ([Theorem 224](224-frames-for-the-realisation-criterion.md)(b)); this is also computed on the frames (Check). **Q.E.D.**

## How the schemes were found, and why the earlier theorems miss these types

The bulk produces only 2-types of colour 0 with $d_1$; $r_S$ only $(1,\{g_0,e_0\})$; $r_G$ only $(1,\{g_0,g_1,d_1,e_0\})$. So (K1) forces $W$ to contain every other 2-type of $T$, and the search over $(r_S,r_G)$ and the two optional 2-types is exhaustive (checked against the search over every $W\subseteq T$ on the 605 unclassified types). In every passing scheme the one witness of cut 2 is $(1,\{g_0,g_1,e_0\})$ or $(1,\{g_0,g_1\})$: a point of colour 1 that neither sees $S$ nor is seen by it, and sees $G$; such a 2-type cannot come from $G$ (whose points see $S$) or from $S$ (whose points see no colour 1).

**Why earlier theorems miss them** (as the scoping found on a sample): in Theorems 240 to 245, 247 and 249 to 251, $e_0$ reaches the points of $S$ through a designated point or a pool, at a cost $q_D<1$ per point of $S$, or the colour-1 block has at least $\log n$ points, so that every point without an arrow into $S$ sees it and there is no set $E$. Here the colour-1 block has about $\log k-\log\log k$ points, so about $\log k$ of the $\Theta(k)$ points that miss $S$ also miss it; they form $E$, which every point of $S$ sees for free ($q_D=1$). In Theorem 226 the block $G$ is large ($\log n-\log\log n$ points) and the independent set bounded; here the independent set is at its critical size and $G$ has only $\log k-\log\log k$ points, still with superpolynomially many ($k^{(1-o(1))\log k}$) choices.

## Remarks

1. *What is new.* The first realisation result in which a block is steered *after* a margin-0 second moment, inside the conditional space of the core: the core's event (C4) forbids $r$ every point that does not see $S$, which does not depend on $G$, and $G$ is then chosen among the $\Theta(k)$ points of $C_2$ by a plain second moment whose count, $\binom{|C_2|}h=k^{(1-o(1))\log k}$, pays the polynomial cost $e^{-\mu_1}=k^{-O(1)}$ of dominating $B_1$. This resolves the circularity named in §3 of the scoping. The model of the scoping let $r$ see the points of $E$; the core does not, and the 2-types of colour 0 without $d_1$ that the model took from such points come from witnesses of cut 1 instead (colour 0, no arrows into $S$), which add nothing to $C(\mu)$. That the two criteria pick out exactly the same 124 types is a consistency check, not a proof of either.
2. *The 128 other types of R2 and the 9 of R1.* The scoping's model passes them only with the truncation of Theorem 229. In the present configuration $r$ has colour 0 and every scheme for them has at least two witnesses of cut 2, with a cut-0 $r$ where $\sum_p(\operatorname{cut}(p)-1)=1$ (so none passes (K2); the referee enumerated them), and the pattern sharing the two witnesses but not $r$ has $\Psi=-0.2787$ bits (the other schemes have $\sum_p(\operatorname{cut}(p)-1)\ge2$, $=2$ for the 64 with $(1,\{g_0\})\in T$, and an exponentially small first moment (1 January 2027, from the referee of the truncation scoping)); a plain second moment over the core fails for them. A truncated second moment (the count of points without an arrow into $S$ truncated at the first moment's tilt) is the next step; it is not attempted here.
3. *The order.* The first moment of the core is of order $k^{s-1/2}$; the excess of the second moment is of order $k^{-3/2}$, from the tangent pattern that shares $r$ and $w^*$ only. As in Theorem 247 the windows have width $c_0\sqrt{\ln k/k}$ with $c_0<\sqrt3$.
4. *Asymptotics.* The steering needs $L^2\gg L/\kappa$, that is $\log k\gg2^{s+|P_{\neg e}|}$: the theorem is asymptotic, with no useful constants for realistic $k$ (Check, section 6: for $s=7$ the margin of the steering count, at the expected sizes, is negative at $k=2^{200}$ and positive at $k=2^{1000}$; for the four types with $s=2$ nothing has to be dominated, $B_1=\emptyset$). The constant 4 in the choice of $h$ only makes every small class have at least $2L$ points, which the frames need; (a) alone needs only $|E_{A_0}|\ge(1+\varepsilon)L$.
5. *The frames.* The number of points of $\mathcal F^\pm$ is dominated by the bulk, $2^s(2^{2^{|P_0|}}-1)$ times the number of admissible sets $\mathcal M$ among $1+2^{|P_0|}$ small points of kind $g,e$, up to $2^s$ of kind $\nu$ and $2^s$ big points (9 to 257 classes): 1,932 points for the example, astronomically many for $s=7$. They are described exactly and checked by a compressed computation; only the four with $s=2$ are built in full.
6. *Other $p$.* Not worked out. The core and the steering use $p=\frac12$ only through constants; the critical size and the tangency ($\lambda=\frac12$, $C=1$) would move.

## Points of doubt for the referee

1. Lemma 1 follows Lemma 1⁰ of Theorem 247 step by step with $\lambda_2=f_\pi$; the new simplification is that every shape with $l\ge1$ has $\sigma_4>0$. Step 1 is only sketched (as in Theorem 247, by reference to Theorem 240).
2. Lemma 3: which arrows are conditioned on and which are still free (the arrows from $S$ to $U$ are conditioned, those from $S$ to $M$ are not; the arrows into $G$ from $B_1$ are used for (G1), from $M\setminus B_1$ for (G2)); the union bound of (G4) over all $G$.
3. Part (b): the small classes have $\Theta(\log k)$ points, so the bulk is sorted by them as well; their contribution to $W$ is $O(\log k)$ and does not disturb the borderline argument.
4. The whp statements of Lemma 2 that (a) uses: every point sees a point of $U$; the witnesses with $d_1$ and $r$ (if $r_S=1$) see every part.

## Check

`thesis/scripts/thm252_check.py` (standard library only; imports `thm240_check.py`, `thm251_check.py` (the state), `thm239_check.py`; reads the caches of the earlier theorems and `c457/results.pkl`; writes `t252/results.pkl` and `t252/thm252_passed.pkl` in the scratch directory) checks:

1. the table after Theorem 251 (22,498 / 42,658 / 605, asserted); the criterion over all 65,761 normal forms (2,304 pass); the fast search equal to the search over every $W\subseteq T$ on the 605; the passing unclassified types exactly the 124 of R2 that the scoping passes without the truncation; (K2), (K3) by brute force over all partial injections of every scheme of every passing type (7 to 130,922 patterns; $a=\frac32$ for all; the non-tangent patterns at least $1/(2\ln2)=0.7213$ bits, certified with rational bounds on $1/\ln2$; $C=\sum_{\rho}(\operatorname{cut}(\rho)-1)$ over the roles in the domain is an upper bound on the true overlap of prescribed arrows, so the values are lower bounds on $\Psi$, the safe direction); $\theta_{up}=2$ for all;
2. controls: no type proved never (by source: Theorems 215, 220, 221, 232, 236, 239, 246, the kernel types) and none of the 11,422 heuristic nevers passes; of the 2,304 passing types, 305 are among the 1,173 critical types (the 124 and 181 realised by Theorem 247), the others realised before; Theorem 239 (recomputed exactly) and Theorem 246 (stored) declare none of the 124 never;
3. the shapes $(J,X,\mu,|F|)$ of Lemma 1 against brute force, for one scheme of each cut profile with at most 5 special points and $|F|\le\max(0,|X|-|J|)+2$ ($+1$ with 5 special points) (74,168 shapes), with $E$ computed from the formula of Step 2, so that this tests the reduction of Step 3, not the derivation of Step 2: $E\ge0$, every zero shape is a tangent pattern ($l=0$), and the largest polynomial exponent at a zero is exactly $-a$;
4. a planted realisation from raw arrows for the canonical scheme of every passing type (two seeds; 366 to 1,859 points): the configuration of the proof with $k=10$, $h=6$, the events of Lemmas 2 and 3 enforced and fair coins elsewhere; the 3-type of $r$ computed from the arrows is $\tau$ for all 124, and the blocks have the 1-types the proof says;
5. the frames $\mathcal F^\pm$: the 3-type at $r$ is $\tau$ for all 124 (compressed: when the bulk is large, its 2-types over a family of sets $\mathcal M$, the unions of the kinds with one class of kind $g$ or $e$ added or removed and 60 random sets); enumerated in full for the 4 types with $s=2$ (1,932 and 2,060 points). The script does not build a Kripke frame: it computes the 2-types at $r$ from the rows of the table, with every node seeing every bulk node; its test of a central point reduces to $\delta(\text{all parts},\emptyset)<1$, and the centrality of $v_{\text{all},P,\emptyset}$ is shown by hand (part (b)). A control without $G$ (the 2-types at $r$ change for all 124) is weak: the 2-types with $g_1$ from $G$ vanish trivially;
6. the first moment of the core for the example against $k^{3/2}/(4\sqrt{2\pi})$, the steering count at $k=2^{20}$ to $2^{100000}$, and the example.

Running time: about 100 s from scratch with 2 processes, about 95 s with `--reuse` (1 January 2027).

Not checked by the computer: the inequalities of Lemma 1 as written (only their consequences on finite shapes), Lemma 2, Lemma 3 and Lemma B.

## Referee

1 January 2027, an independent AI session: **correct with fixes**, no error, no gap; F1–F8 applied (F1 $r$ has no arrow into the big classes; F2 the fluctuations $O(\omega_k\sqrt k)$ in Lemma B, so the borderline clusters are decided by the sign of $\varepsilon_k$; F3 the statements on $G$ for every point of $C_2$ and the union bound over $G$; F4 the σ-field of Lemma 3 and the intersection with Lemma 2; F5 the 128: $r$ of colour 0 and at least two cut-2 witnesses; F6 the frames are enumerated from their rows, the central point by hand; F7 the range of the shapes and the safe direction of $C$; F8 $\mathcal F^-$ printed, the control called weak). It verified: the script from scratch (97 s) and with `--reuse` (93 s), with identical outputs and byte-identical caches; the counts 2,304 / 124 / 2,180; $a=\frac32$ for all; the cut-2 witness $(1,\{g_0,g_1,e_0\})$ for 60 and $(1,\{g_0,g_1\})$ for 64; the smallest non-tangent value $1/(2\ln2)$; the 74,168 shapes; the planted realisations and $\tau$ at $r$ on $\mathcal F^\pm$ for all 124 ($\mathcal F^-$ of the example recomputed: 2,060 points, $\tau$ at $r$, a central point); the second moment over $G$ re-derived (ratio 1 at $i=0$, at most $\exp(2\mu_1/h^2)$ for $1\le i\le h-2\log h$, $k^{O(1)}$ against $p_i$ above); the arrows fixed by the core event and the free arrows used by (G1) to (G4); Lemma 1's identity $E=\Psi(\tilde\mu)+\sigma_1+\sigma_2+\sigma_3+\theta\sigma_4/\ln2$ and $\sigma_4>0$; $\log_2E[Y]$ at $k=20,\dots,320$ against $k^{3/2}/(4\sqrt{2\pi})$; the 128 enumerated: $r$ of colour 0 and at least two cut-2 witnesses in every scheme. Not reviewed by a person.
