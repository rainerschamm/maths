# Theorem 253: A truncated second moment for the critical independent set: 64 critical types of the group R2 realised in windows around 2k2^k

*New statement (1 January 2027); it had no earlier name. Range of $p$: p = 1/2. Recommendation 1 of the scoping [depth3-truncation-scoping.md](../depth3-truncation-scoping.md) (refereed; W1–W5 applied there). [Theorem 252](252-a-critical-independent-set-with-a-steered-colour-one-block.md)'s configuration (an independent set $S$ at its critical size, the point $r$ and witnesses, a steered colour-1 block $G$ of about $\log k-\log\log k$ points that determines the set $E$), for the cut profile (P): $r$ of colour 0 with free arrows into $S$ (cut 0) and exactly two witnesses of cut 2. Its plain second moment fails on one class of patterns ($S$ and the two cut-2 witnesses shared, $r$ not; $-0.2787$ bits). The core is therefore counted only when $N_S$, the number of points outside $S$ without an arrow into $S$, is at least the **fixed critical level** $k$, the device of [Theorem 229](229-the-bounded-type-is-realised-with-positive-probability.md) in the form of a lower truncation of a block size. New: a decoupling lemma for the two truncations on pairs of cores that overlap little (Lemma D), the patterns under the truncation (the failing class becomes a zero of order $k^{-2}$ at every size), and the observation that the truncation event is measurable for the σ-field on which Theorem 252's Lemma 3 conditions, so that lemma holds under the truncation unchanged. Proof by an AI session; refereed by an independent AI session (1 January 2027; correct with fixes, F1–F3 applied); **not reviewed by a person.** [Index and notation](README.md).*

Notation as in Theorems 223, 226, 240, 247 and 252: $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $\frac12$; logarithms are to base 2 unless written $\ln$; 1-types $g_0=(0,\{0,1\})$, $g_1=(1,\{0,1\})$, $d_1=(1,\{0\})$, $e_0=(0,\{0\})$; 2-types $(c,X)$; 3-types $\tau=(c,T)$; $n=\theta k2^k$, $x=\theta/2$, $L=\log k$; $h(u)=u\ln u-u+1$. For a point $v$ and a set $B$, "$v$ sees $B$" means that $v$ has an arrow into $B$, "$v$ misses $B$" that it has none.

## Schemes

Schemes $\Sigma=(r_S,r_G,W)$, special points $P=\{r\}\cup\{w_\sigma:\sigma\in W\}$, $s=|P|$, flags, cuts $\operatorname{cut}(p)=[c_p=1]+[p$ has no arrows into $S]$, 1-types and the closure $T'(\Sigma)$ are those of Theorem 252, unchanged. For a special point $p$ let $D(p)\subseteq\{\mathrm{in},\mathrm{out}\}$ be the directions of the arrows between $S$ and $p$ that the core prescribes absent ("in": from $S$ to $p$, if $p$ has colour 1; "out": from $p$ into $S$, if $p$ has no arrows into $S$ by its flag), so $|D(p)|=\operatorname{cut}(p)$.

## The theorem

**Theorem 253.** Let $\tau=(c,T)$ and let $\Sigma$ be a scheme for it with

- (K1) $T'(\Sigma)=T$;
- (P) $\operatorname{cut}(r)=0$ (that is, $c=0$ and $r_S=1$), exactly two witnesses have cut 2, and every other witness has cut 1.

Put $\theta^*=2$. For a core $Z=(S,P)$ (below) let $N_S$ be the number of points outside $S$ that miss $S$, $T_S=\{N_S\ge k\}$, and let $Y_{tr}$ count the cores with $D_Z\cap T_S$.

**(a) Random frames in a two-sided window.** Let $0\le c_0<\sqrt5$, $0\le c_0'<\sqrt2$ and
$$W_k=\Big\{n:\ -c_0'\sqrt{\ln k/k}\ \le\ \frac n{\theta^*k2^k}-1\ \le\ c_0\sqrt{\ln k/k}\Big\}.$$
As $k\to\infty$, the probability that $\mathcal G_n$ realises $\tau$ tends to 1, uniformly for $n\in W_k$. So $\neg\hat\tau\notin ML^{as}$.

**(b) A frame that is not absent.** Theorem 252's frame $\mathcal F^+$ for $\Sigma$ (its part (b), unchanged) realises $\tau$ at $r$ under the valuation true on the points $\delta_{A'}$, $\gamma$ and $P_1$, and has a central point. Let $n_k=\lceil\theta^*(1+\varepsilon_k)k2^k\rceil$ with $\varepsilon_k>0$, $\varepsilon_k\sqrt k\to\infty$ and $\varepsilon_k\le c_0\sqrt{\ln k/k}$, $c_0<\sqrt5$. Then $\mathcal F^+$ has a partition with probability tending to 1 along $n_k$. So it is not absent, $\neg\hat\tau\notin\Lambda$, and $\tau$ is not a counterexample to the finite frame property ([Proposition 218](218-the-finite-frame-property-type-by-type.md)). (Theorem 252's lower frame $\mathcal F^-$ is **not** claimed; Remark 3.)

**(c) Counts.** (K1) and (P) are decided exactly (finite conditions on sets of 2-types; `thesis/scripts/thm253_check.py`). Over all 65,761 normal forms a scheme with (K1) and (P) exists for **1,536**. Of the 481 unclassified after Theorem 252 (22,498 never, 42,782 realised) it exists for exactly **64**: all critical types without a zero scheme, all in the group R2 of the scoping of the 457, and exactly the 64 of the truncation scoping's closure L. For all 64: $r$ has colour 0 and $r_S=1$; the two cut-2 witnesses are $(1,\{g_0,g_1,e_0\})$ and $(1,\{g_0,g_1\})$; $r_G=0$ for 32 and $r_G=1$ for 32; 3 to 8 special points (3: 2 types, 4: 10, 5: 20, 6: 20, 7: 10, 8: 2). So the table of [logic.md](../logic.md), section 7, moves from 22,498 / 42,782 / 481 to **22,498 / 42,846 / 417** (unclassified: 73 critical without a zero scheme, the 64 of R2 that need a bounded $E$ and the 9 of R1, and the 344 open types; *later, 2 January 2027:* those 64 by [Theorem 254](254-a-single-point-of-type-e0-for-the-critical-independent-set.md), a single point of type $e_0$, so 353 remained, 9 of them critical: the 9 of R1; then those 9 by [Theorem 255](255-the-critical-independent-set-with-the-whole-pool-of-colour-one.md), the whole pool of colour 1, so 344 remain, none of them critical). Adopted after the referee (2 January 2027; `depth3_table.py` recomputes the schemes of (P), re-certifies every scheme of each of the 64 by count matrices and the canonical one by brute force over all partial injections in exact arithmetic with `brute`, and computes the type at $r$ on $\mathcal F^+$). The other 1,472 normal forms with a scheme were realised before (900 by Theorem 223, 271 by 242 to 244, 178 by 245, 102 by 241, 13 by 240, 8 by 227); none is proved never or a heuristic never (Check).

The same holds for the type with the colours exchanged.

**Not proved: $ML^d$.** As for Theorems 247 and 249 to 252: whether $\neg\hat\tau\in ML^d$, whether $\tau$ is realised outside the windows of (a), and whether $\neg\hat\tau$ has a limiting probability are **open** for all 64. All are critical for the three-block upper bound of [depth3-g1-upper-scoping.md](../depth3-g1-upper-scoping.md), with $\theta_{up}=2=\theta^*$ (Check).

*Remark on (P): the three kinds of patterns.* A *pattern* is a second core $Z'$ with $S'=S$, described by the partial injection $\mu$ from the roles of $Z'$ to the special points of $Z$ that host them. Put $f_\mu=\frac12$ if $\mu(r')=r$ and $\frac14$ otherwise, and
$$C(\mu)=\sum_{\rho\in\operatorname{dom}\mu}\big(|D(\rho)\cap D(\mu(\rho))|-1\big),\qquad \Psi(\mu,\theta)=\log(e\theta)-\frac{\theta f_\mu}{\ln2}-C(\mu),$$
with the *exact* overlaps (so cross-role placements are included at their true value; $C$ is at most its value with $\operatorname{cut}(\rho)$ in place of the overlap, the safe direction of Theorem 252). Under (P) a role of $r'$ in $\operatorname{dom}\mu$ contributes $-1$ (its $D$ is empty), a cut-2 role at most $+1$, a cut-1 role at most $0$. So every pattern is of exactly one of three kinds:

- *positive*: $\Psi(\mu,2)\ge\frac1{2\ln2}=0.7213$ bits ($f=\frac14$, $C\le1$; or $f=\frac12$, $C\le0$, where $\Psi(\mu,2)\ge1$);
- *tangent*: $f=\frac12$, $C=1$: $r'$ on $r$ and both cut-2 roles on the two cut-2 points (any order), cut-1 roles with overlap 1 optional; $\Psi(\mu,\theta)=\Psi(\mathrm{id},\theta)=(1+\ln x-x)/\ln2$, $|\operatorname{dom}\mu|\ge3$;
- *sloped*: $f=\frac14$, $C=2$: both cut-2 roles on the two cut-2 points, $r'$ not on $r$, cut-1 roles with overlap 1 optional; $\Psi(\mu,2)=-1+\frac1{2\ln2}=-0.2787$ bits, $|\operatorname{dom}\mu|\ge2$. This is the failing class of the scoping.

Equivalently, $\Psi_{tr}(\mu):=1-C(\mu)-\log(2f_\mu)\ge0$ for every pattern, with equality exactly at the tangent and sloped patterns. The orders are $a=\min_{\text{tangent}}|\operatorname{dom}\mu|-\frac12=\frac52$ and $b=\min_{\text{sloped}}|\operatorname{dom}\mu|=2$. The check confirms all of this by brute force over every partial injection of the canonical scheme of each of the 64 types (34 to 1,441,729 patterns per scheme).

## Example

Let $\tau_{253}=(0,T)$ with
$$T=\{(0,\{g_0,d_1\}),(0,\{g_0,d_1,e_0\}),(0,\{g_0,g_1,d_1\}),(0,\{g_0,g_1,d_1,e_0\}),(1,\{g_0,e_0\}),(1,\{g_0,g_1,e_0\}),(1,\{g_0,g_1\})\},$$
one of the two among the 64 with 3 special points. Take $r_S=1$, $r_G=0$, $W=\{w_1=(1,\{g_0,g_1,e_0\}),\,w_2=(1,\{g_0,g_1\})\}$: $r$ has colour 0 and the 1-type $g_0$, $w_1,w_2$ colour 1 and the 1-type $g_1$; cuts $0,2,2$. The bulk gives the four 2-types of colour 0 ($A=\emptyset$ leaves $g_1$ and $e_0$ free, $A\ni w_i$ forces $g_1$), $r_S$ gives $(1,\{g_0,e_0\})$, and $W$ the last two, so $T'(\Sigma)=T$. The core is an independent set $S$ of $k$ points, $r$ of colour 0 with free arrows to and from $S$, two points $w_1,w_2$ of colour 1 cut off from $S$ in both directions, $r\to w_1$, $r\to w_2$, and (C4): $r$ has no arrow to a point outside the core that misses $S$. In a realisation $G$ is seen by $w_1$ and $w_2$ (not by $r$), $w_1$ sees $E$ and $w_2$ misses it. At $n=\lceil2k2^k\rceil$,
$$E[Y]=(1+o(1))\frac{k^{5/2}}{64\sqrt{2\pi}},\qquad P(T_S\mid D_Z)\to\tfrac12$$
(Check: $\log E[Y]=3.473,\,8.478,\,13.479$ against $3.479,\,8.479,\,13.479$ and $\log P(T_S\mid D_Z)=-0.51,\,-0.73,\,-0.86$ at $k=20,80,320$). The core has 34 patterns: 2 tangent ($r'$ on $r$, the witnesses in either order) and 2 sloped (the witnesses in either order, $r'$ elsewhere). $\mathcal F^+$ has 1,806,358 points (built in full; Check).

## Proof

Throughout $\theta=n/(k2^k)$ and $x=\theta/\theta^*$, with $n\in W_k$; on the upper side $x=1+c\sqrt{\ln k/k}$ with $0\le c\le c_0$, on the lower side $x=1-c\sqrt{\ln k/k}$ with $0<c\le c_0'$. Every constant depends only on $\Sigma$. "With high probability" (whp) means with probability $1-o(1)$, uniformly in the configuration and in the window. $X$ denotes a binomial variable $\operatorname{Bin}(n-k-s,p_{1/2})$ with $p_{1/2}=2^{-k-1}/(1-2^{-k-1})$.

### The core, its first moment and the truncation

The core $Z=(S,P)$ and its event $D_Z$ ((C1) to (C4)) are those of Theorem 252. Under (P), $\sum_p(\operatorname{cut}(p)-1)=-1+2=1$, so, exactly as there,
$$P(D_Z)=2^{-k^2-k(s+1)-s^2}(1-q_0)^{n-k-s},\qquad E[Y]=(1+o(1))\frac{(\theta k)^s}{2^{s^2}\sqrt{2\pi k}}e^{-k(x-1-\ln x)},\qquad q_0=2^{-k-1}.$$

*The structure of $N_S$ given $D_Z$.* Write $N_S=N^o_Z+\alpha_Z$, where $N^o_Z$ counts the points outside $Z$ that miss $S$ and $\alpha_Z$ the special points that miss $S$. Given $D_Z$, the points $v\notin Z$ are independent, and $v$ misses $S$ with probability $2^{-k}\cdot\frac12/(1-q_0)=p_{1/2}$ (by (C4) it must then have no arrow from $r$). So $N^o_Z\sim X$. Let $R_Z$ be the arrows from $P$ into $S$. Within $D_Z$ they occur only in (C2), and $\alpha_Z$ is a function of them. So, given $D_Z$, $\alpha_Z$ is independent of $N^o_Z$. The two cut-2 witnesses have no arrow into $S$, so $2\le\alpha_Z\le s$. Put
$$\pi_1=P(T_S\mid D_Z)=E\big[P(X\ge k-\alpha_Z)\big],$$
which does not depend on $Z$; $E[Y_{tr}]=\pi_1E[Y]$.

**Lemma T (binomial tails).** Let $Y\sim\operatorname{Bin}(N,p)$ with $p\le2^{-k}$ and $\mu=Np\in[k/3,2k]$.

- (T1) If $m\ge1.5\mu$, then $P(Y\ge m)\le3m^{-1/2}e^{-\mu h(m/\mu)}$.
- (T2) If $\mu\le m\le1.5\mu$, then $P(Y\ge m)\ge\frac15\exp\big(-(1+4p)(m-\mu+\sqrt\mu+1)^2/(2\mu)\big)$.
- (T3) If $m\le2.5\mu$ and $j\ge0$, then $P(Y\ge m-j)\le3^{j+1}P(Y\ge m)$.
- (T4) If $Y'\preceq_{st}\operatorname{Bin}(N,p(1+\delta))$ with $0\le\delta\le2^{-k}$ and $\mu\le1.05k$, then $P(Y'\ge m)\le e^{4k\delta}P(Y\ge m)+e^{-k}$ for every $m$.
- (T5) $\pi_1\ge\frac12$ if $x\ge1$, and $\pi_1\ge k^{-c^2/2-o(1)}$ if $x=1-c\sqrt{\ln k/k}$, uniformly for $0<c\le c_0'$.

*Proof.* (T1): $\binom Nm\le e^{NH(m/N)}/\sqrt{2\pi m(1-m/N)}$ gives $P(Y=m)\le(1+o(1))(2\pi m)^{-1/2}e^{-ND(m/N\|p)}$, and $ND(m/N\|p)\ge\mu h(m/\mu)$, since $(1-a)\ln\frac{1-a}{1-p}\ge p-a$. For $t\ge m$ the ratio $P(Y=t+1)/P(Y=t)=\frac{(N-t)p}{(t+1)(1-p)}$ is at most $\frac{\mu}{m(1-p)}\le0.67$. So $P(Y\ge m)\le3.1\,P(Y=m)$. (T2): $\binom Nt\ge e^{NH(t/N)}/\sqrt{8t}$ gives $P(Y=t)\ge(8t)^{-1/2}e^{-ND(t/N\|p)}$. Also $ND(t/N\|p)\le\mu h(t/\mu)+(t-\mu)^2/(N(1-p))$, since $(1-a)\ln\frac{1-a}{1-p}\le(p-a)+\frac{(p-a)^2}{1-p}$, and $h(1+u)\le u^2/2$ for $u\ge0$. Sum over the $\lfloor\sqrt\mu\rfloor+1$ integers $t\in[m,m+\sqrt\mu]$, where $8t\le24\mu$. (T3): for $t\le m$, $P(Y=t-1)/P(Y=t)=\frac{t(1-p)}{(N-t+1)p}\le\frac{t}{\mu-tp}\le3$. So $P(Y\ge m-j)\le P(Y\ge m)+\sum_{l\le j}3^lP(Y=m)$. (T4): couple $Y'\le Y^+\sim\operatorname{Bin}(N,p(1+\delta))$. The likelihood ratio of $Y^+$ to $Y$ at $t$ is at most $(1+\delta)^t\le e^{\delta t}$, so $P(Y^+\ge m,\,Y^+\le4k)\le e^{4k\delta}P(Y\ge m)$. Also $P(Y^+>4k)\le e^{-\mu^+h(4k/\mu^+)}\le e^{-1.1k}$, since $\mu^+\le1.06k$. (T5): the mean of $X$ is $\mu_1=(n-k-s)p_{1/2}\ge xk-1$, and $\pi_1\ge P(X\ge k)$ since $\alpha_Z\ge0$. If $x\ge1$, then $\mu_1\ge k-1$, and the median of a binomial is $\lfloor\mu_1\rfloor$ or $\lceil\mu_1\rceil$ (Kaas–Buhrman). So $\pi_1\ge P(X\ge k-2)\ge P(X\ge\lfloor\mu_1\rfloor)\ge\frac12$, using $\alpha_Z\ge2$. If $x=1-c\sqrt{\ln k/k}$, then $k-\mu_1\le c\sqrt{k\ln k}+1$. By (T2), $\pi_1\ge\frac15\exp(-(c\sqrt{k\ln k}+\sqrt k+2)^2(1+o(1))/(2xk))=k^{-c^2/2}e^{-O(\sqrt{\ln k})}$. **Q.E.D.**

### Lemma 1ᵗʳ: the truncated second moment

**Lemma 1ᵗʳ.** Under (P), uniformly for $n\in W_k$,
$$\frac{E[Y_{tr}^2]}{E[Y_{tr}]^2}\le1+C\Big(\frac1{k^2\pi_1^2}+\frac{e^{k(x-1-\ln x)}}{k^{5/2}\pi_1}+\frac1k+\frac{k2^{-k}}{\pi_1^2}\Big)+O\big(2^{-\delta k}\pi_1^{-2}\big)\ \longrightarrow\ 1,$$
for some $\delta>0$. On the upper side the bracket is $O(k^{-2}+k^{c_0^2/2-5/2}+k^{-1})$. On the lower side it is $O(k^{c^2-2+o(1)}+k^{c^2-5/2+o(1)}+k^{-1})$, by (T5) and $k(x-1-\ln x)=\frac{c^2}2\ln k+o(1)$.

*Proof.* $E[Y_{tr}^2]=\sum_{Z,Z'}P(D_Z\cap D_{Z'}\cap T_S\cap T_{S'})$ and $E[Y_{tr}]^2=\sum_{Z,Z'}P(D_Z)P(D_{Z'})\pi_1^2$. The pairs are split as in Lemma 1 of Theorem 252: $i=|S'\cap Z|$, $q$ the number of roles of $Z'$ hosted in $Z$, $i_0=k-\lceil2\log k\rceil$.
- For $i\le i_0$: the *disjoint* pairs ($Z\cap Z'=\emptyset$) and the *small overlaps* (the others).
- For $i>i_0$: the *shapes* $\pi=(J,X,\mu,|F|)$ with $l=|S\setminus S'|\ge1$, and the *patterns* ($l=0$, so $S'=S$).

*Step 0 (the outside points).* For a pair $(Z,Z')$ let $V$ be the points outside $Z\cup Z'$, and $\mathcal F_{in}$ the σ-field of the arrows with both ends in $Z\cup Z'$. For $v\in V$ let $\mathrm{ok}_v$ be the event that $v$ is forbidden for neither core. It concerns only the arrows $v\to S\cup S'$, $r\to v$, $r'\to v$. Then $D_Z\cap D_{Z'}=I\cap\bigcap_{v\in V}\mathrm{ok}_v$ with $I\in\mathcal F_{in}$, and the events $\mathrm{ok}_v$ are independent of each other and of $\mathcal F_{in}$. Let $a_v=[v\text{ misses }S]$, $b_v=[v\text{ misses }S']$, $A=\sum_Va_v$ and $B=\sum_Vb_v$. Given $\bigcap_V\mathrm{ok}_v$, the pairs $(a_v,b_v)$ are independent and identically distributed. Moreover
$$p_a:=P(a_v=1\mid\mathrm{ok}_v)\le\frac{P(v\text{ misses }S,\ r\not\to v)}{P(\mathrm{ok}_v)}\le\frac{2^{-k-1}}{1-2^{-k}}\le p_{1/2}(1+2^{-k}),$$
and the same for $b$. Finally $N_S=A+\alpha_S$, where $\alpha_S$ counts the points of $(Z\cup Z')\setminus S$ that miss $S$.

**Lemma D (the two truncations on pairs with a small overlap).** Let $i\le i_0$.

- (i) $P(D_Z\cap D_{Z'}\cap T_S\cap T_{S'})\le P(D_Z\cap D_{Z'})\big[(C_s\pi_1+e^{-k})^2+5\theta k2^{-k+i}+2(2^s/k)^3\big]$.
- (ii) If $Z\cap Z'=\emptyset$: $P(D_Z\cap D_{Z'}\cap T_S\cap T_{S'})\le P(D_Z\cap D_{Z'})\big[e^{8k2^{-k}}\pi_1^2+3e^{-k}+5\theta k2^{-k}+2(k+s)2^{-k}\big]$.

*Proof.* *Decoupling.* Let $(\bar a_v)$ and $(\bar b_v)$ be independent families, independent of each other, with $\bar a_v\overset d=a_v$ and $\bar b_v\overset d=b_v$ (under the conditional law given $\bigcap\mathrm{ok}_v$). The total variation between the law of $(a_v,b_v)$ and the product of its marginals is $2|P(a_vb_v=1)-p_ap_b|$. The total variation between product measures is at most the sum over the factors. So for all $m,m'$,
$$\big|P(A\ge m,B\ge m'\mid\textstyle\bigcap\mathrm{ok}_v)-P(\bar A\ge m)P(\bar B\ge m')\big|\le2\sum_{v\in V}\big(P(a_vb_v=1\mid\mathrm{ok}_v)+p_ap_b\big)\le5\theta k2^{-k+i},$$
since $v$ misses $S\cup S'$, a set of at least $2k-i$ points, with probability $2^{-(2k-i)}$, and $p_ap_b\le2^{-2k}$. Here $\bar A\sim\operatorname{Bin}(|V|,p_a)\preceq_{st}\operatorname{Bin}(n-k-s,p_{1/2}(1+2^{-k}))$. So by (T4), $P(\bar A\ge m)\le e^{4k2^{-k}}P(X\ge m)+e^{-k}$, and the same for $\bar B$.

*(i)* Let $\zeta$ be the number of points of $S'\setminus Z$ that miss $S$. For such a point $x$, consider the arrows from $x$ into $S\setminus Z'$; there are at least $k-i-s\ge2\log k-s$ of them.
- *They occur in $D_Z\cap D_{Z'}$ only in (C4) of $Z$ at $x$* ("$x$ sees $S$ or $r\not\to x$"), which is increasing in them. Check, condition by condition. (C1) of $Z$ concerns arrows inside $S$. (C2) of $Z$ concerns arrows between $S$ and $P$, and $x\notin P$. (C1) and (C2) of $Z'$ concern arrows inside $S'$ or between $S'$ and $P'$, and their targets are outside $S'\cup P'$. (C4) of $Z'$ at a point $y\in S\setminus Z'$ concerns arrows *out of* $y$.
- The event that every $x$ in a set $J$ misses $S\setminus Z'$ is decreasing in these arrows. So by Harris' inequality (conditionally on all other arrows), $P(D_Z\cap D_{Z'}\cap\{\text{every }x\in J\text{ misses }S\})\le2^{-|J|(k-i-s)}P(D_Z\cap D_{Z'})$.
- Summing over the sets $J$ of three points: $P(D_Z\cap D_{Z'}\cap\{\zeta\ge3\})\le\binom k32^{-3(2\log k-s)}P(D_Z\cap D_{Z'})\le(2^s/k)^3P(D_Z\cap D_{Z'})$. The same holds for $\zeta'$, the points of $S\setminus Z'$ that miss $S'$.
- On $\{\zeta\le2\}$ we have $\alpha_S\le|P\cup P'|+\zeta\le2s+2$, since $S'\setminus S\subseteq P\cup(S'\setminus Z)$. So $T_S\subseteq\{A\ge k-2s-2\}$ there, and the same for $S'$.

Hence, with $m=k-2s-2$ and $I\in\mathcal F_{in}$ independent of the outside arrows,
$$P(D_Z\cap D_{Z'}\cap T_S\cap T_{S'})\le2(2^s/k)^3P(D_Z\cap D_{Z'})+P(D_Z\cap D_{Z'})\,P(A\ge m,B\ge m\mid\textstyle\bigcap\mathrm{ok}_v).$$
By the decoupling and by (T3) with $j=2s+2$, the last factor is at most $(e^{4k2^{-k}}3^{2s+3}P(X\ge k)+e^{-k})^2+5\theta k2^{-k+i}$. Finally $P(X\ge k)\le\pi_1$.

*(ii)* Now $(Z\cup Z')\setminus S=P\cup Z'$, so $\alpha_S=\alpha_Z+\zeta$ with $\zeta$ the number of points of $Z'$ that miss $S$. For every point of $Z'$ all its $k$ arrows into $S$ occur only in (C4) of $Z$ at that point, by the same check (for a point of $P'$, (C2) of $Z'$ concerns its arrows into $S'$). So by Harris, $P(D_Z\cap D_{Z'}\cap\{\zeta\ge1\})\le(k+s)2^{-k}P(D_Z\cap D_{Z'})$, and the same for $\zeta'$. On $\{\zeta=\zeta'=0\}$,
$$T_S\cap T_{S'}=\{A\ge k-\alpha_Z\}\cap\{B\ge k-\alpha_{Z'}\},$$
with $\alpha_Z,\alpha_{Z'}$ measurable for $\mathcal F_{in}$. By the decoupling and (T4), given $\mathcal F_{in}$ and $\bigcap\mathrm{ok}_v$ this has probability at most $e^{8k2^{-k}}P(X\ge k-\alpha_Z)P(X\ge k-\alpha_{Z'})+3e^{-k}+5\theta k2^{-k}$.

It remains to average over $I$. As an upper bound, the indicator of $\{\zeta=\zeta'=0\}$ is dropped before averaging (the case $\zeta\ge1$ or $\zeta'\ge1$ is already paid for by the Harris term above). The arrows $R_Z$ (from $P$ into $S$) and $R_{Z'}$ (from $P'$ into $S'$) are disjoint sets of arrows. In $I$ they occur only in (C2) of $Z$, resp. $Z'$: (C4) of $Z'$ at a point of $P$ concerns its arrows into $S'$. So $I=\{R_Z\in\mathcal C_Z\}\cap\{R_{Z'}\in\mathcal C_{Z'}\}\cap I'$, with $I'$ independent of $R_Z,R_{Z'}$. Moreover $E[\varphi(\alpha_Z)\mid R_Z\in\mathcal C_Z]=E[\varphi(\alpha_Z)\mid D_Z]$ for every $\varphi$, because $R_Z$ occurs in $D_Z$ only in (C2), so $D_Z$ too factorises as $\{R_Z\in\mathcal C_Z\}$ times an event independent of $R_Z$. Hence
$$E\big[\mathbf 1_IP(X\ge k-\alpha_Z)P(X\ge k-\alpha_{Z'})\big]=P(I)\,E[P(X\ge k-\alpha_Z)\mid D_Z]\,E[P(X\ge k-\alpha_{Z'})\mid D_{Z'}]=P(I)\pi_1^2.$$
Multiplying by $\prod_VP(\mathrm{ok}_v)$ gives (ii). **Q.E.D.**

*Step 1 (disjoint pairs and small overlaps).*
- *Disjoint pairs.* For them $P(D_Z\cap D_{Z'})\le(1+O(k2^{-k}))P(D_Z)P(D_{Z'})$ (Step 1 of Theorem 252: drop (C4) of each core at the points of the other). So by Lemma D(ii), the disjoint pairs contribute at most $(1+O(k2^{-k}))\big(e^{8k2^{-k}}+O(k2^{-k})\pi_1^{-2}\big)E[Y_{tr}]^2=(1+o(1))E[Y_{tr}]^2$, as $\pi_1^{-2}\le k^{2}$ in the window by (T5).
- *Small overlaps.* By Lemma D(i), a pair with $1\le i\le i_0$ or $q\ge1$ contributes at most $C_s+(5\theta k2^{-k+i}+2(2^s/k)^3)\pi_1^{-2}+O(e^{-k}\pi_1^{-2})$ times its untruncated contribution. By Step 1 of Theorem 252, the untruncated contribution of the pairs with given $(i,q)$ is at most $w(i,q)=C^{1+i+q}(k^2/n)^i(k/n)^q2^{i^2}e^{\theta k2^{-k+i}}$. For $i\le i_0$ we have $(k^2/n)^i2^{i^2}\le k^{-i}$, so $\sum_{(i,q)\ne(0,0)}w(i,q)=O(1/k)$. Also $\sum_iw(i,\cdot)\,\theta k2^{-k+i}k^2\to0$: for $i\le k/2$ because of the factor $2^{-k/2}$, above because of $k^{-i}$. And $(2^s/k)^3\pi_1^{-2}\le2^{3s}k^{-1}$.
- So the small overlaps contribute $O(1/k)+o(1)$ to the ratio, on both sides of the window.

*Step 2 (shapes with $l\ge1$).* The truncated pair probability is at most the untruncated one. So the ratio's part from these shapes is at most $\pi_1^{-2}$ times the untruncated part. Steps 2 and 3 of Theorem 252 give $T(\pi)\le C_s2^{c_s(1+|F|)^2}k^{e(\pi)}2^{-kE(\pi,\theta)}$, with
$$E(\pi,\theta)=\Psi(\tilde\mu,\theta)+\sigma_1+\sigma_2+\sigma_3+\theta\sigma_4/\ln2,\qquad\sigma_4\ge f_{\tilde\mu}(1-2^{-l}).$$
Here $C$ is computed with the safe direction $\operatorname{cut}(\rho)$; under (P) it is still at most 2, and at most 1 when $r'$ is on $r$. If $f_{\tilde\mu}=\frac12$, then $\Psi(\tilde\mu,2)\ge0$ and $2\sigma_4/\ln2\ge\frac1{2\ln2}$. If $f_{\tilde\mu}=\frac14$, then $\Psi(\tilde\mu,2)\ge-1+\frac1{2\ln2}$ and $2\sigma_4/\ln2\ge\frac1{4\ln2}$. So $E(\pi,2)\ge-1+\frac3{4\ln2}=0.0820$ bits for every shape with $l\ge1$ (the scoping's W4; the Check finds exactly this minimum). In the window $E(\pi,\theta)\ge0.04$. Shapes with $|F|>s$ are summed as in Theorem 247 ($\sigma_2\ge|F|-s$). So the shapes contribute $O(2^{-\delta k})\pi_1^{-2}\to0$.

*Step 3 (patterns).* For a pattern, $S'=S$, so $T_S=T_{S'}$ and the truncation is a single event. The arrows prescribed by both cores between $S$ and the host $y$ of a role $\rho$ are exactly $|D(\rho)\cap D(y)|$ blocks of $k$ arrows. So Step 2 of Theorem 252 holds with the exact $C(\mu)$, and the untruncated contribution of the pattern $\mu$ is
$$T(\mu)\le C_sk^{\frac12-|\operatorname{dom}\mu|}(e\theta)^{-k}2^{kC(\mu)}e^{\theta kf_\mu}.$$
Here the factor $e^{\theta kf}$ is $(1-2^{-k}(1-f))^{|V|}/(1-q_0)^{2(n-k-s)}$ up to $1+O(k^22^{-k})$. Now $\alpha_S\le|P\cup P'|\le2s$. Given $\bigcap\mathrm{ok}_v$, $A\sim\operatorname{Bin}(|V|,p_f)$ with $p_f=2^{-k}f/(1-2^{-k}(1-f))$; this tilt is exact, since $r'\to v$ is independent of $r\to v$ when $r'\ne r$. So
$$T_{tr}(\mu)\le T(\mu)\,\frac{P(\operatorname{Bin}(|V|,p_f)\ge k-2s)}{\pi_1^2}.$$
- *Positive patterns:* $\Psi(\mu,\theta)\ge0.7$ in the window, so $T_{tr}(\mu)\le k^{O(1)}2^{-0.7k}\pi_1^{-2}\to0$.
- *Tangent patterns:* $p_f=p_{1/2}$ and $|V|\le n-k-s$. So by (T3), $P(\operatorname{Bin}(|V|,p_{1/2})\ge k-2s)\le3^{2s+1}P(X\ge k)\le3^{2s+1}\pi_1$. Also $(e\theta)^{-k}2^ke^{\theta k/2}=e^{k(x-1-\ln x)}$. So $T_{tr}(\mu)\le C_sk^{-5/2}e^{k(x-1-\ln x)}\pi_1^{-1}$ ($|\operatorname{dom}\mu|\ge3$). The identity ($Z'=Z$, $|\operatorname{dom}|=s\ge3$) is one of them: its term is $1/E[Y_{tr}]$.
- *Sloped patterns:* $f=\frac14$, $C=2$, and the mean $\mu''=|V|p_{1/4}$ lies within 1 of $\theta k/4$, so $(k-2s)/\mu''\ge1.9$ in the window. By (T1), $P(\operatorname{Bin}(|V|,p_{1/4})\ge k-2s)\le3k^{-1/2}(1+o(1))e^{-\mu''h((k-2s)/\mu'')}$. The function $g(\mu)=\mu h(m/\mu)=m\ln(m/\mu)-m+\mu$ is decreasing in $\mu$ for $\mu<m$. So, with $m=k-2s$,
$$\mu''h\Big(\frac m{\mu''}\Big)\ \ge\ k\ln\frac4\theta-k+\frac{\theta k}4-c_s.$$
Hence
$$T_{tr}(\mu)\le C_sk^{\frac12-|\operatorname{dom}\mu|}k^{-\frac12}\exp\Big(-k(1+\ln\theta)+2k\ln2+\frac{\theta k}4-k\ln\frac4\theta+k-\frac{\theta k}4\Big)\pi_1^{-2}=C_s\,k^{-|\operatorname{dom}\mu|}\pi_1^{-2}\le C_sk^{-2}\pi_1^{-2}.$$
**The exponent cancels exactly, at every $\theta$**: $2^{-k\Psi(\mu,\theta)}$ and the pair's tail at the fixed level $k$ balance, whatever the size. This is why the level is fixed at $k$ rather than at the tilt of the current size (W1 of the scoping). There are finitely many patterns.

*Step 4 (the sum).* Adding Steps 1 to 3 gives the displayed bound. On the upper side $\pi_1\ge\frac12$ by (T5), and $k(x-1-\ln x)\le k(x-1)^2/2=\frac{c^2}2\ln k$ (as $x\ge1$). So the tangent terms are $O(k^{c_0^2/2-5/2})\to0$ for $c_0<\sqrt5$, the sloped ones $O(k^{-2})$, and the rest $O(1/k)$. On the lower side $\pi_1\ge k^{-c^2/2-o(1)}$ and $e^{k(x-1-\ln x)}=k^{c^2/2+o(1)}$. So the sloped terms are $k^{c^2-2+o(1)}\to0$ for $c\le c_0'<\sqrt2$, the tangent ones $k^{c^2-5/2+o(1)}$, the disjoint pairs' excess $O(k^{3}2^{-k})$, and the rest $O(1/k)$. **Q.E.D.**

### Lemmas 2 and 3 under the truncation

Theorem 252's Lemma 2 (the structure given $D_Z$) and Lemma 3 (steering $G$) are used unchanged, with the following justification under $T_S$.

- *Lemma 2.* Its failure probability given $D_Z$ is superpolynomially small. It consists of Chernoff bounds with means $\Theta(k)$ at a fixed relative deviation, bounds $2^{-\Omega(k)}$ for missing a part, and bounds $2^{-\Omega(n^{1/2})}$. So $P(\text{Lemma 2 fails}\mid D_Z\cap T_S)\le P(\text{Lemma 2 fails}\mid D_Z)/\pi_1\to0$, also on the lower side, where $\pi_1\ge k^{-1}$. Its statements are consistent with $T_S$: it gives $|M|=(1\pm\varepsilon)xk$, and $k-xk=o(\varepsilon k)$ in the window.
- *Lemma 3 holds given $D_Z\cap T_S$ with the same failure bound.*
  - Lemma 3 is proved conditionally on the σ-field $\mathcal G_3$ generated by $D_Z$, the patterns of the points outside $Z$, the arrows from $S$ to $U$ and the arrows from $S$ to $P_0$. It uses only arrows that are still fair coins given $\mathcal G_3$: those among the points outside $Z$, from $S$ to $M$, and from $U\setminus C_2$ into $C_2\cup M$.
  - Add the arrows $R_Z$ from $P$ into $S$ to $\mathcal G_3$, getting $\mathcal G_3'$. The proof of Lemma 3 does not use them, and given $\mathcal G_3'$ the arrows it uses are still independent fair coins: (C2) and (C4) concern only arrows in $\mathcal G_3'$.
  - $T_S=\{|M|+\alpha_Z\ge k\}$ is $\mathcal G_3'$-measurable ($M$ is determined by the patterns, $\alpha_Z$ by $R_Z$).
  - The bound of Lemma 3, $P(\text{Lemma 3 fails}\mid\mathcal G_3')=o(1)$, is uniform over the values of $\mathcal G_3'$ on which the size statements of Lemma 2 hold (the parts, the counts of the points of $M$ by $(A(v),Q(v))$, $|C_2|$; these are $\mathcal G_3'$-measurable, and they are all that Lemma 3 uses from Lemma 2). So $P(\text{Lemma 3 fails}\mid D_Z\cap T_S)\le P(\text{they fail}\mid D_Z\cap T_S)+o(1)=o(1)$, with no division of Lemma 3's own failure bound by $\pi_1$.
  - *This settles the scoping's caveat for (a): the truncation event is fixed by the data on which the steering conditions.*

### Proof of (a)

Let $Y^*$ count the cores with $D_Z$, $T_S$ and the events of Lemmas 2 and 3. Then $Y^*\le Y_{tr}$ and, by the last section, $E[Y^*]=(1-o(1))E[Y_{tr}]$. By Lemma 1ᵗʳ, $P(Y^*>0)\ge E[Y^*]^2/E[Y_{tr}^2]\to1$, uniformly for $n\in W_k$. Take such a core and $G$ as in Lemma 3, and let $V$ be the valuation true exactly on $S\cup G\cup P_1$. The rest is the proof of (a) of Theorem 252, word for word (the 1-types of the blocks and the 2-types of the successors of $r$). That proof uses neither (K2) nor the colour of $r$. Here $r$ has colour 0, so the arrows from $S$ to $r$ are free and $r$ is one of the points of $P_0$ that define the parts of $S$. A point of $S$ that $r$ sees still has the 2-type $(1,\{g_0,e_0\})$: the points of $P_0$ in its part have the 1-types $g_0$ (e.g. $r$) or $e_0$, and it sees $E$. So the successors of $r$ have exactly the 2-types of $T'(\Sigma)=T$, and $r$ has the type $\tau$. **Q.E.D.**

### Part (b): the frame $\mathcal F^+$

Along $n_k=\lceil\theta^*(1+\varepsilon_k)k2^k\rceil$ with $\varepsilon_k>0$, $\varepsilon_k\sqrt k\to\infty$ and $\varepsilon_k\le c_0\sqrt{\ln k/k}$, we have $n_k\in W_k$ and $\pi_1\ge\frac12$ (T5). Theorem 252's Lemma B (cluster sizes, emptiness of the clusters with $\delta\ge1$ for $\varepsilon_k>0$, and the arrows into every non-empty cluster) holds whp given $D_Z$ and the events of Lemmas 2 and 3. Hence it also holds whp given in addition $T_S$: its failure probability is divided by at most $\pi_1-o(1)\ge\frac13$.

Let $Y^{**}$ count the cores with $D_Z$, $T_S$ and the events of Lemmas 2, 3 and B. Then $E[Y^{**}]=(1-o(1))E[Y_{tr}]$, and $P(Y^{**}>0)\to1$ by Lemma 1ᵗʳ. On that event the map of Theorem 252's proof of (b) (each cluster to its point) is a p-morphism onto $\mathcal F^+$. So $\mathcal F^+$ is not absent. The valuation of (a) is the preimage of the valuation on $\mathcal F^+$, so $r$ has the type $\tau$ in $\mathcal F^+$ ([Theorem 224](224-frames-for-the-realisation-criterion.md)(b)); this is also computed on the frames (Check). The central point $v_{\text{all},P,\emptyset}$ is that of Theorem 252: $\delta(\text{all parts},\emptyset)=0<1$. **Q.E.D.**

## How the schemes were found, and why earlier theorems miss these types

As in Theorem 252: the bulk produces only 2-types of colour 0 with $d_1$, $r_S$ only $(1,\{g_0,e_0\})$, $r_G$ only $(1,\{g_0,g_1,d_1,e_0\})$. So (K1) forces $W$ to contain every other 2-type of $T$, and the search over $(r_S,r_G)$ and the two optional 2-types is exhaustive. The Check confirms this against the search over every $W\subseteq T$ on the 481 and against the truncation scoping's cache on all normal forms.
- In every scheme of the 64, $T$ contains $(1,\{g_0,g_1,e_0\})$ and $(1,\{g_0,g_1\})$. These are 2-types of colour 1 with $g_1$ but without $d_1$, which only a witness cut off from $S$ in both directions (cut 2) can give, and $r$ has colour 0.
- So $\sum_p(\operatorname{cut}(p)-1)=1$ forces $r_S=1$ and profile (P), and (K2) of Theorem 252 can never hold.
- The untruncated second moment of the core then fails on the sloped class. Theorem 252 stops exactly there (its Remark 2).
- The earlier theorems miss these types for the reasons given in Theorem 252.

## Remarks

1. *What is new.* This is the first realisation result with a truncated second moment whose truncated variable is a block size common to the failing patterns. It differs from Theorem 229 in three ways:
   - nothing is dropped and restored: the truncation adds a condition and $Y_{tr}>0$ is a realisation;
   - the first moment grows like $k^{s-1/2}$, so the probability tends to 1;
   - the level is fixed at the critical size ($N_S\ge k$), not at the tilt of the current size.

   The technical points are these.
   - The sloped patterns' exponent cancels at every $\theta$.
   - Lemma D gives the factor $1+o(1)$ for the disjoint pairs under two truncations by a decoupling in total variation with additive error $O(k2^{-k})$. Against $\pi_1^2\ge k^{-2}$ this suffices, and no local limit theorem is needed.
   - A Harris argument bounds the points of the other core that miss $S$.
   - The truncation event is measurable for the σ-field of Theorem 252's Lemma 3.
2. *The window.* Each side has its own binding term.
   - *Above $\theta^*$* the truncation is almost free ($\pi_1\ge\frac12$, $\to1$ for $\varepsilon_k\sqrt k\to\infty$). The binding terms are the tangent patterns ($a=\frac52$, $c_0<\sqrt5$, wider than Theorem 252's $\sqrt3$), and the sloped patterns are $O(k^{-2})$ at every size.
   - *Below $\theta^*$* the truncation event has probability $k^{-c^2/2+o(1)}$, and the sloped patterns give $k^{c^2-2}$, whence $c_0'<\sqrt2$. The first moment $E[Y_{tr}]=k^{s-1/2-c^2+o(1)}$ stays large ($s\ge3$).
   - Finite $k$ (Check, section 4): at $x=1$ the sloped term times $k^2$ stays between $2^{1.9}$ and $2^{2.9}$ for $k=20$ to $1280$. At $c=-1$ it falls by about 0.8 to 0.95 bits per doubling of $k$, approaching the 1 bit of $k^{c^2-2}=k^{-1}$. At $c=-1.35$ it is still $2^{6.9}$ at $k=1280$, and the lower side is asymptotic only. Worse, at $c=-1.35$ (and at $c=-1$ for $k\le80$) even $E[Y_{tr}]<1$ for $s=3$ ($\log E[Y_{tr}]=-9.7,\,-7.2,\,-5.1$ at $k=80,320,1280$ for $c=-1.35$; $-5.37,\,-1.93$ at $k=20,80$ for $c=-1$), and near $c_0$ on the upper side ($c=2$) the diagonal $1/E[Y_{tr}]$ is about $2^{-0.2}$ to $2^{-0.4}$ for $k=80$ to $1280$. So the claims are asymptotic; near the edges of the window the second moment says nothing at any tested $k$ (from the referee, F1).
3. *Why not $\mathcal F^-$.* Below $\theta^*$, conditioning on $T_S$ forces $|M|\ge k-\alpha_Z$, while the mean of $|M|$ is $xk<k$. The big classes $M_A\subseteq M$ of Theorem 252's frames are then biased upwards by about $(1-x)k2^{-s}$, which cancels, to leading order, the shift $-(1-x)k\,\omega(\mathcal M)$ that made the borderline clusters ($\delta=1$) large in Theorem 252's Lemma B. What remains is $n2^{-W}=2^{\pm\Theta(\sqrt k)}$ with a random sign. So under the truncation the borderline clusters are neither empty nor large whp, and a lower frame would need a family of frames and a pigeonhole, as in Theorems 249 to 251. This is not attempted: one frame that is not absent suffices for (b). The check script computes the type at $r$ on $\mathcal F^-$ too (it is $\tau$ for all 64), but only for information.
4. *The other 64 of R2 and the 9 of R1.* *(Later, 2 January 2027: the other 64 are realised by [Theorem 254](254-a-single-point-of-type-e0-for-the-critical-independent-set.md), with $E$ a single point and a block $G$ of $3\lceil\log k\rceil$ points that exactly one point without an arrow into $S$ misses; the 9 of R1 remain.)* The other 64 of the 128 have a scheme of (P) only in the truncation scoping's closure B, with a bounded $E$, which is a model (its W5). The core, the patterns and Lemma 1ᵗʳ would be the same. But the steering to a set $E$ of fixed size and frames whose parts are split by $E$ are a real change to Lemma 3 and to part (b); they are the next step (the scoping's recommendation 2). The 9 of R1 need a boundary-pool configuration (its recommendation 3). Neither is touched here.
5. *Asymptotics.* As in Theorem 252, Remark 4, the steering needs $\log k\gg2^{s+|P_{\neg e}|}$. For the example ($s=3$) the margin of the steering count, at the expected sizes, is positive from $k=2^{200}$ on; for $s=8$ it is negative at $k=2^{200}$ and positive from $k=2^{1000}$ (Check, section 6). The lower side of the window is further limited by the slow decay $k^{c^2-2}$.
6. *Other $p$.* Not worked out. The cancellation of Step 3 uses $\lambda=\frac12$ and $\theta^*=2$.

## Points of doubt for the referee

1. Lemma D(i): that the arrows from $x\in S'\setminus Z$ into $S\setminus Z'$ occur only in (C4) of $Z$ at $x$; Harris' inequality applied conditionally on all other arrows; the bound $|S\setminus Z'|\ge k-i-s$.
2. Lemma D(ii): the factorisation of $I$ over the arrows $R_Z$, $R_{Z'}$; that $\pi_1=E[P(X\ge k-\alpha_Z)\mid D_Z]$ exactly (independence of $N^o_Z$ and $\alpha_Z$ given $D_Z$).
3. The measurability argument for Lemma 3 (adding $R_Z$ to its σ-field). This is what makes the lower side possible without a rate for Lemma 3.
4. Step 3, sloped patterns: the exact cancellation of the exponent; the use of (T1) at $m=k-2s$ with $\alpha_S\le2s$.
5. Step 1: the weights $w(i,q)$ taken from Theorem 252's Step 1, which is itself only sketched there (by reference to Theorem 240).
6. Lemma T: the binomial coefficient bounds (Robbins; MacWilliams–Sloane) and the median of the binomial (Kaas–Buhrman).
7. Remark 3: whether a family of frames would give the lower side a frame as well. This is not needed for the classification.

## Check

`thesis/scripts/thm253_check.py` (standard library only). It imports `thm252_check.py` (specials, closure, certificate helpers, the frames and planted realisations), `depth3_truncation.py` (the closures and the fast scheme search, the count-matrix certificate, the shapes), `thm251_check.py` (the state) and `thm240_check.py`; it copies none of them. It reads the caches of Theorems 250 to 252 and `c457/results.pkl`, and writes `t253/results.pkl`, `t253/brute.pkl` and `t253/thm253_passed.pkl` in the scratch directory. It checks:

1. **The table and the criterion.**
   - The table after Theorem 252 (22,498 / 42,782 / 481, asserted).
   - The criterion over all 65,761 normal forms: 1,536 pass. This agrees with the truncation scoping's cache on all normal forms and with the search over every $W\subseteq T$ on the 481.
   - The passing unclassified types are exactly 64, all critical without a zero scheme, all of R2.
   - Every scheme of every passing type by count matrices (128 schemes): $\Psi_{tr}\ge0$; the zeros only at $(f,C)=(\frac12,1)$ and $(\frac14,2)$; the failing untruncated patterns exactly $(\frac14,2)$.
   - The canonical scheme of each type by brute force over all partial injections (34 to 1,441,729 patterns; 4,492,296 in all): every pattern positive, tangent or sloped; $a=\frac52$ and $b=2$ for all 64; the smallest positive untruncated value $\frac1{2\ln2}$.
   - Brute force and count matrices agree on the zero classes for all 64.
2. **Controls.**
   - No type proved never (by source: Theorems 215, 220, 221, 232, 236, 239, 246, the kernel types) and none of the 11,422 heuristic nevers passes.
   - The 64 are among the 481, and none was passed by Theorems 250 to 252.
   - The 124 of Theorem 252 are disjoint from the 64. Their schemes have profile (K2), none has a scheme of (P), and their truncated certificate passes with $\Psi_{tr}\ge\Psi$ and $a=\frac32$ (unaffected).
   - Theorem 239 (recomputed exactly; none of the 64 is in its scope) and Theorem 246 (stored) declare none of the 64 never.
   - $\theta_{up}=2$ for all 64.
3. **The shapes of Lemma 1⁰ with $l\ge1$**, untruncated, with the safe direction, for one scheme of each cut and direction profile with at most 5 special points (858 to 64,688 shapes): negative or zero only at $l=0$; the smallest value at $l\ge1$ is exactly $-1+\frac3{4\ln2}=0.082021$ bits, the bound of Step 2.
4. **Finite $k$** ($s=3$; floating point; exact binomial tails in log space; $k=20,80,320,1280$; $c=0,1,2,-1,-1.35$):
   - $\log\pi_1$ (e.g. $-0.51,-0.73,-0.86,-0.93$ at $x=1$; about $-(c^2/2)\log k$ minus lower-order terms below);
   - the sloped term with the truncation and times $k^2$ (between $2^{1.9}$ and $2^{2.9}$ at $x=1$; bounded above; growing like $k^{c^2}$ below);
   - the same untruncated (growing like $2^{0.2787k}$: $+340$ bits at $k=1280$);
   - the tangent and diagonal terms, and Lemma D's excess for the disjoint pairs ($2^{-68}$ at $k=80$);
   - near the edges of the window the table is vacuous for $s=3$: $E[Y_{tr}]<1$ at $c=-1.35$ ($\log E[Y_{tr}]=-9.7,-7.2,-5.1$ at $k=80,320,1280$) and at $c=-1$ for $k\le80$, and $1/E[Y_{tr}]\approx1$ at $c=2$ for $k\le1280$ (Remark 2).
5. **Frames and planted realisations.** Theorem 252's $\mathcal F^+$ (its function, unchanged) gives $\tau$ at $r$ for all 64 (compressed as in Theorem 252; $\mathcal F^-$ for information: also $\tau$). Planted realisations from raw arrows ($k=10$, $h=6$, two seeds) give $\tau$ at $r$ for 128 of 128, with the blocks of the right 1-types.
6. **The example.**
   - The first moment against $k^{5/2}/(64\sqrt{2\pi})$, and $\pi_1$ at $x=1$ ($\to\frac12$).
   - The steering count of Lemma 3 for $s=3$ and $s=8$.
   - $\mathcal F^+$ built in full for the two types with 3 special points: 1,806,358 points each, a central point, $\tau$ at $r$.

Running time: about 110 s from scratch with 2 processes, about 105 s with `--reuse`, most of it the planted realisations (1 January 2027).

Not checked by the computer: Lemma T, Lemma D and the inequalities of Lemma 1ᵗʳ as written (only their consequences on finite shapes and patterns and the finite-$k$ table), Lemmas 2, 3 and B of Theorem 252, and the measurability argument.

## Referee

1 January 2027, an independent AI session: **correct with fixes**, no error, no gap; F1–F3 applied (F1 the finite-$k$ vacuity near the edges of the window, in Remark 2 and Check §4; F2 the misleading "built in full for 0" in section 5 of the script's output; F3 two steps of Lemma D(ii) made explicit: the indicator of $\{\zeta=\zeta'=0\}$ dropped as an upper bound, and $E[\varphi(\alpha_Z)\mid R_Z\in\mathcal C_Z]=E[\varphi(\alpha_Z)\mid D_Z]$). Verified by hand: Lemma D(i)'s Harris step (the arrows $x\to S\setminus Z'$ occur only in (C4) of $Z$ at $x$; the pair event increasing and "$x$ misses $S\setminus Z'$" decreasing in them; the total variation at most $5\theta k2^{-k+i}$); Lemma D(ii)'s factorisation (the arrows from $Z'$ into $S$ only through (C4) of $Z$, the $\zeta$ term; $R_Z$ only in (C2) of $Z$; $\pi_1^2$ exact); the measurability for Lemma 3 ($T_S=\{|M|+\alpha_Z\ge k\}$; $R_Z$ independent of the rest given $D_Z$; the steering uses only the arrows from $S$ to $M$ and outside arrows into $G$); the small-overlap weights inherited from Step 1 of Theorem 252; the sloped exponent exactly 0 at $m=k$ and the window constants $\sqrt2$ and $\sqrt5$; the frame $\mathcal F^+$ valid for $r$ of colour 0, and its size 1,806,358 explained ($|P_0|=1$, 225,792 admissible pairs times 8, plus 22); Lemma T (T1)–(T5); the example. It ran the script from scratch (116 s) and with `--reuse` (106 s), with `thm253_passed.pkl` byte-identical; all counts and controls reproduced; the finite-$k$ table reproduced by its own exact-tail script to three decimals for $k=20,80,320$. Not reviewed by a person.
