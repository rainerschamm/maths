# Theorem 249: The two-block criterion at margin 0 at the edge of the pool and with the pool's large deviation: the boundary and pool-LD zeros of the critical types

*New statement (31 December 2026); it had no earlier name. Range of $p$: p = 1/2. [Theorem 247](247-the-two-block-criterion-at-margin-zero.md) (margin 0, the polynomial order $k^a$) taken to the two kinds of zeros it left: the **boundary zeros**, where the tangency sits at $\theta^*=1/q$, the edge of Theorem 240's range, so that the pool has exactly $\log n$ points on average and the sizes must be shifted upwards as in [Theorem 213](213-the-critical-type-at-the-critical-sizes.md); and the **pool-LD zeros**, where the pool needs the large deviation of [Theorem 241](241-the-two-block-criterion-with-a-pool-large-deviation.md) and its decoupling lemma is used at polynomial precision. Section 4.3 of the scoping [depth3-critical-scoping.md](../depth3-critical-scoping.md) (its referee item W6) for these two groups. Proof by an AI session; refereed by an independent AI session (1 January 2027; confirmed, wording fixes F1 to F3 applied); not reviewed by a person. [Index and notation](README.md).*

Notation as in Theorems 240, 241 and 247: $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $\frac12$; logarithms are to base 2 unless written $\ln$; 1-types $g_0=(0,\{0,1\})$, $g_1=(1,\{0,1\})$, $d_1=(1,\{0\})$, $e_0=(0,\{0\})$; 2-types $(c,X)$; 3-types $\tau=(c,T)$; $n=\theta k2^k$, $u=\theta k$. From [Theorem 240](240-a-two-block-realisation-criterion.md), with the extended schemes of [Theorem 242](242-the-two-block-criterion-with-self-designation.md) allowed: schemes $\Sigma$, admissibility, the special points $P$ ($|P|=s$), the 2-types $T_2(\Sigma)$, the numbers $\lambda,q_D,L_D,w_G$, the pool fraction $q$, the configuration $Z=(S,P)$, the event $D_Z$, the set $G$ (the *pool*), the overlap patterns $\mu$ with $C(\mu)$, $\lambda_2(\mu)$ and
$$\Psi(\mu,\theta)=\log(e\theta)-\frac{\theta\lambda_2(\mu)}{\ln2}-C(\mu).$$
From Theorem 247: *tangent* patterns at $\theta^*$ ($\lambda_2(\mu)=1/\theta^*$ and $C(\mu)=\log\theta^*$), the numbers $\beta_p$, the free pairs, points and roles, $\operatorname{sw}(\mu)$, $u(\mu)$, and the shape bound (2) and the slack decomposition of its Lemma 1⁰. From Theorem 241: the pool tail $\tau_0(x)=(\ln\frac1x-1+x)/\ln2$ for $0<x\le1$, $\tau_0(x)=0$ for $x\ge1$, and Lemma D.

## Tangencies of the two kinds

Fix a scheme $\Sigma$ and a rational $\theta^*>0$.

- **Boundary.** $\theta^*q=1$, and a pattern is *tangent* as in Theorem 247. For a tangent pattern $\lambda_2(\mu)=q$: the pattern's own optimum $1/\lambda_2(\mu)$ coincides with the edge $1/q$ of Theorem 240's range ($\theta q>1$), and with $\theta=y\theta^*$, $\Psi(\mu,\theta)=(1+\ln y-y)/\ln2$.
- **Pool-LD.** $x^*:=\theta^*q<1$, and the exponent of a pattern is that of Theorem 241,
$$f(\mu,\theta)=\Psi(\mu,\theta)-\tau_0(\theta q)=\frac{2+2\ln\theta+\ln q-\theta(\lambda_2(\mu)+q)-C(\mu)\ln2}{\ln2}\qquad(\theta q\le1).$$
A pattern is *LD-tangent* at $\theta^*$ if $\theta^*(\lambda_2(\mu)+q)=2$ and $\theta^{*2}q=2^{C(\mu)}$ (with $C(\mu)=C_{\rm int}+m\log\frac1{q_D}$: $\theta^{*2}q\,q_D^{\,m}=2^{C_{\rm int}}$, an equation between rationals). Then, with $\theta=y\theta^*$,
$$f(\mu,\theta)=\frac{2(1+\ln y-y)}{\ln2}\le0,$$
with equality only at $y=1$.

In both cases the *order* $a=a(\Sigma,\theta^*)$ is Theorem 247's, $\min(|\operatorname{dom}\mu|-\operatorname{sw}(\mu)-u(\mu))-\frac12$ over the tangent (resp. LD-tangent) patterns. In the pool-LD case put
$$a_L=a-\tfrac12-\log\tfrac1{x^*}.$$

## The theorem

**Theorem 249.** Let $\tau=(c,T)$, let $\Sigma$ be an admissible scheme for $\tau$ (an extended scheme of Theorem 242 allowed) with

- (K0) $q_D>\frac12$;
- (K1) $T_2(\Sigma)=T$.

**(A) Boundary zeros.** Let $\theta^*=1/q$, and suppose

- (K2ᴮ) $\Psi(\mu,\theta^*)\ge0$ for every pattern $\mu$, every pattern with $\Psi(\mu,\theta^*)=0$ is tangent, and there is at least one;
- (K3ᴮ) $a=a(\Sigma,\theta^*)>0$.

(a) *Random frames, above the critical size.* Let $n_k$ be sizes with $\varepsilon_k:=n_k/(\theta^*k2^k)-1$ such that $\varepsilon_k\sqrt k\to\infty$ and $\varepsilon_k\le c_0\sqrt{\ln k/k}$ for a constant $c_0<\sqrt{2a}$. Then
$$P(\mathcal G_{n_k}\text{ realises }\tau)\ \ge\ 1-O\big(k^{-a}e^{(1+o(1))k\varepsilon_k^2/2}\big)-e^{-(1-o(1))k\varepsilon_k^2/2}-O(k^{-1})\ \to\ 1 .$$
With $\varepsilon_k=\sqrt{a\ln k/k}$ this is $1-O(k^{-\min(a/2,1)+o(1)})$ (the $O(1/k)$ terms come from Step 1 of Lemma 1⁰ and from (W1) in Lemma 2ᴮ). So $\neg\hat\tau\notin ML^{as}$.

(b) *Frames.* Let $\mathcal F^+$ be the frame $\mathcal F_{\Sigma,\theta'}$ of Theorem 240(c) (with Theorem 242's loop for an extended scheme) for $\theta'$ in a short interval $(\theta^*,\theta^*+\eta)$ on which it does not depend: its bulk points are the $v_{K,A,M}$ with $\delta(K,M)<1$ at $\theta^*$. Along the $n_k$ of (a), $\mathcal F^+$ has a partition with probability tending to 1. So it is not absent, and under the valuation $V$ of Theorem 240 it realises $\tau$ at $r$; $\neg\hat\tau\notin\Lambda$, and $\tau$ is not a counterexample to the finite frame property ([Proposition 218](218-the-finite-frame-property-type-by-type.md)).

**(B) Pool-LD zeros.** Let $\theta^*$ be rational with $x^*=\theta^*q<1$, and suppose

- (K2ᴸ) $f(\mu,\theta^*)\ge0$ for every pattern $\mu$, every pattern with $f(\mu,\theta^*)=0$ is LD-tangent, and there is at least one;
- (K3ᴸ) $a_L>0$.

(a) *Random frames in a window.* Let $0\le c_0<\sqrt{a_L}$. Uniformly for $n$ with $|n/(\theta^*k2^k)-1|\le c_0\sqrt{\ln k/k}$,
$$P(\mathcal G_n\text{ realises }\tau)\ \ge\ 1-O\big(k^{c_0^2-a_L+o(1)}\big)-O\Big(\frac1{\log k}\Big)\ \to\ 1 .$$
So $\neg\hat\tau\notin ML^{as}$.

(b) *Frames.* Give the classes $G_A$ the weights $\omega(G_A)/q$ (the weight of the pool *pinned* at 1, Theorem 241(c) with $\beta=0$) and put $\delta_0(K,M)=\sum_{I\notin K}w_I+\theta^*\sum_{N_A\in M}\omega(N_A)+\sum_{G_A\in M}\omega(G_A)/q$. Let $\mathfrak B$ be the set of the *borderline* pairs, $\delta_0(K,M)=1$ with $M\neq\emptyset$ and $(K,M)\ne(\text{all parts},\{\text{all }G_A\})$. For $B\subseteq\mathfrak B$ let $\mathcal F_B$ be the frame of Theorem 240(c) whose bulk points are the $v_{K,A,M}$ with $\delta_0(K,M)<1$ or $(K,M)\in B$. Along every sequence of sizes in the window of (a), the probability that $\mathcal G_n$ has an $\mathcal F_B$-partition for some $B\subseteq\mathfrak B$ tends to 1. So some $\mathcal F_B$ has partition probability at least $2^{-|\mathfrak B|}-o(1)$ infinitely often and is not absent. Every $\mathcal F_B$ realises $\tau$ at $r$ under $V$ and has a central point. So $\neg\hat\tau\notin\Lambda$. ($\mathcal F_\emptyset$ is the frame $\mathcal F_{\Sigma,\theta',\beta}$ of Theorem 241(c) for $(\theta',\beta)$ near $(\theta^*,0)$ with $\theta'>\theta^*$, $\beta>0$.)

**(C) Counts.** The hypotheses are decided in exact rational arithmetic (`thesis/scripts/thm249_check.py`). Of the 1,514 normal forms with a boundary or pool-LD zero scheme among the builders of Theorems 241 and 242 (Theorem 247's greedy search on all 65,761 normal forms, and the exhaustive witness search on the 1,835 left after Theorem 247), **870 pass**: 510 by (A), 360 by (B). **104 are new**: exactly the 84 boundary zeros and the 20 pool-LD zeros among the 905 types left unclassified after Theorem 248, all critical. The 84 new by (A) have $\theta^*=2$ (24) or $4$ (60), $a=\frac12$ (8), $\frac32$ (16), $\frac52$ (30), $\frac72$ (30), 2 to 5 special points, 58 plain schemes and 26 extended schemes of Theorem 242. The 20 new by (B) have $\theta^*=4$, $x^*=\frac12$, $a_L=1$ (5), 2 (12), 3 (3), 3 to 6 special points, all plain schemes. In every one $q_D=1$, and the order equals the heuristic order $a_s$ of the scoping. The table of [logic.md](../logic.md), section 7, moves from 22,498 / 42,358 / 905 to **22,498 / 42,462 / 801** (adopted 1 January 2027: `depth3_table.py` re-certifies the 104 in exact arithmetic from the cache of the script below; a row of their own; HISTORY, step 382). The 766 other passing types were realised already.

The same holds for the types with the colours exchanged.

**Not proved: $ML^d$.** As for Theorem 247: whether $\neg\hat\tau\in ML^d$, whether $\tau$ is realised at other sizes, and whether $\neg\hat\tau$ has a limiting probability are **open** for every type covered here. All 104 new types are critical: if the three-block bound of [depth3-g1-upper-scoping.md](../depth3-g1-upper-scoping.md) were a theorem at polylogarithmic precision, the windows of (A)(a) and (B)(a) would be the only sizes where they are realised, and the frames above would oscillate, as in Theorems 213 and 214. [Theorems 239](239-a-three-block-first-moment-criterion.md) and [246](246-the-three-block-first-moment-without-a-forced-block.md) prove only the negative part of that bound.

*Example (boundary).* $\tau=(1,\{(0,\{g_0,g_1,d_1\}),(1,\{g_0,g_1,d_1\}),(1,\{g_0,d_1\})\})$, unclassified and critical after Theorem 248. Scheme: $\rho_S=\mathrm{none}$, $\rho_G=\mathrm{part}$, no $z$, no loop, $W=\{(1,\{g_0,d_1\})\}$. There are two special points: $r$ (colour 1, no arrow into $S$) and one witness (colour 1, arrows into $S$, excluded from $G$). $\lambda=q=\frac12$, $q_D=1$. The reduced pattern table is $\{(C_{\rm int},m):\lambda_2\}=\{(0,0):\frac14,\ (1,0):\frac12\}$. At $\theta^*=2=1/q$ the pattern $r\mapsto r$ has $\lambda_2=\frac12=1/\theta^*$ and $C=1=\log\theta^*$ ($c_r-1=1$), so it is tangent (the pattern that maps the witness to itself has $\lambda_2=\frac14$, $C=0$, since the witness has arrows into $S$). There are 2 tangent kind tables: $r\mapsto r$ with $a=\frac12$ (dom 1, sw 0, $u$ 0), and $\{r\mapsto r,w\mapsto w\}$ with $a=\frac32$ ($\beta_w=1$, so $w$ gives no free pair); the order is $\frac12$. The empty pattern has $\Psi=\log(2e)-\frac{1}{2\ln2}>0$ with a margin of at least $0.5$ nats. (A)(a) gives $1-O(k^{-1/4+o(1)})$ at $\varepsilon_k=\sqrt{\ln k/(2k)}$. $\mathcal F^+$, built in full, has 383 points, realises $\tau$ at $r$ and has a central point.

*$T_2$.* $T_2=(1,\{(0,\{g_0,g_1,d_1\}),(1,\{g_0,g_1\})\})$ of Theorem 213 is the scheme $\rho_S=\mathrm{none}$, $\rho_G=\mathrm{excl}$, $z=0$, $\ell=1$, $W=\emptyset$: $r$ has colour 1, a loop and no arrows to or from $S$, $G=U(S)$ minus the successors of $r$ (Theorem 213's $U'$ without $r$), $q=\lambda=\frac12$; it is a boundary zero at $\theta^*=2$ with one tangent pattern ($r\mapsto r$) and $a=\frac12$. Theorem 213's sizes $(2+\sqrt{2\ln s/s})s2^s$ are $\varepsilon_k=\sqrt{\ln k/(2k)}$, that is $c_0^2=\frac12<2a=1$, and (A)(a) gives $1-O(k^{-1/4})$, Theorem 213's rate; $\mathcal F^+$ has 16 points, as Theorem 214's frame (Check). So (A) is Theorem 213 for the schemes of Theorems 240 and 242.

## Proof of (A)

The configuration $Z=(S,P)$, the event $D_Z$, the number $Y$ of configurations with $D_Z$, the set $G$ and the valuation (true on $S\cup G\cup P_1$) are those of Theorem 240 (Theorem 242 for an extended scheme). Write $\theta=n/(k2^k)=\theta^*(1+\varepsilon)$.

**Lemma 1⁰ applies.** Lemma 1⁰ of Theorem 247 gives, uniformly for $|\varepsilon|\le c_0\sqrt{\ln k/k}$,
$$\frac{E[Y^2]}{E[Y]^2}\le1+O\big(k^{-a}e^{k(\varepsilon-\ln(1+\varepsilon))}\big)+O(k^{-1})\le1+O\big(k^{-a}e^{(1+o(1))k\varepsilon^2/2}\big)+O(k^{-1}).$$
Its hypotheses are (K2⁰), (K3⁰) and $q_D>\frac12$, which are (K2ᴮ), (K3ᴮ), (K0). The condition $\theta^*q\ne1$ of Theorem 247 is not used in Lemma 1⁰: the lemma concerns $D_Z\cap D_{Z'}$ only, that is (Y1) to (Y5) of both configurations, none of which involves $G$ (Theorem 240, Lemma 1, and Theorem 245, "Lemma 1 (unchanged)", which goes through the steps one by one). Theorem 247 excludes $1/q$ from its neighbourhood $I$ of $\theta^*$ only for its Lemma 2 (resp. 2♭). The bound in the display is the last line of Step 4 of Lemma 1⁰ before $x$ is replaced by its window: $T(\pi)\le C_sk^{-a}e^{k(x-1-\ln x)}$ with $x=1+\varepsilon$.

**Lemma 2ᴮ (the structure given $D_Z$, above the edge).** Let $\varepsilon\sqrt k\to\infty$, $0<\varepsilon\le c_0\sqrt{\ln k/k}$. Given $D_Z$, uniformly in $Z$, the properties (S1), (S2), (W1), (W2), (S5), (S6) of Theorem 240, Lemma 2 hold with probability at least $1-e^{-(1-o(1))k\varepsilon^2/2}-O(k^{-1})$; in (W1) the bound on $|G|$ is replaced by $|G|\ge k+2\log k$.

*Proof.* All parts except (W1) are proved in Theorem 240 without using $\theta q>1$, with failure probabilities $e^{-\Omega(k)}$ or $O(k2^{-k})$, uniformly for $\theta$ in a compact interval of $(0,\infty)$. (W1): given $D_Z$, $|G|$ is binomial $\mathrm{Bin}(N_0,p_G)$ (Theorem 241, Lemma 0) with mean $m=\theta qk(1+O(k2^{-k}))=(1+\varepsilon)k+o(1)$. The lower Chernoff bound $P(X\le m-t)\le e^{-t^2/(2m)}$ with $t=\varepsilon k-2\log k-1$ gives
$$P(|G|<k+2\log k)\le\exp\Big(-\frac{(\varepsilon k-2\log k-1)^2}{2(1+\varepsilon)k}\Big)=e^{-(1-o(1))k\varepsilon^2/2},$$
since $\varepsilon k\ge\varepsilon\sqrt k\cdot\sqrt k\gg\log k$ and $\varepsilon\to0$. On $|G|\ge k+2\log k$, each of the at most $n+s$ points other than the points of $S$ and the excluded special points misses $G$ with probability $2^{-|G|}$ (the arrows from it to $G$ are fair coins given $G$, Theorem 240), so (W1) fails with probability at most $(n+s)2^{-k-2\log k}\le2\theta/k$. **Q.E.D.**

*Proof of (a).* Let $Y^*$ count the configurations with $D_Z$ and the events of Lemma 2ᴮ. Then $E[Y^*]=(1-\delta_k)E[Y]$ with $\delta_k\le e^{-(1-o(1))k\varepsilon_k^2/2}+O(k^{-1})$, $Y^*\le Y$, and
$$P(Y^*>0)\ge\frac{E[Y^*]^2}{E[Y^{*2}]}\ge\frac{(1-\delta_k)^2}{1+O(k^{-a}e^{(1+o(1))k\varepsilon_k^2/2})+O(k^{-1})},$$
which is the bound of (a); it tends to 1 since $k\varepsilon_k^2\to\infty$ and $k\varepsilon_k^2/2\le\frac{c_0^2}2\ln k$ with $\frac{c_0^2}2<a$. On $Y^*>0$ the proof of Theorem 240(a) (Theorem 242's for an extended scheme) applies word for word: it uses (W1) only to say that every point other than the points of $S$ and the excluded special points sees $G$, and that $G\ne\emptyset$; with (K1) the point $r$ has the type $\tau$. **Q.E.D.**

*Proof of (b).* As in Theorem 247(b), with $\theta^*q=1$. The frame: $\delta(K,M)=\sum_{I\notin K}w_I+\theta\sum_{X\in M}\omega(X)$ is constant in $\theta$ for $M=\emptyset$ (and then $<1$) and strictly increasing otherwise, so for $\theta'$ just above $\theta^*$ the bulk points are the $v_{K,A,M}$ with $\delta(K,M)<1$ at $\theta^*$, and $\theta'$ is generic. Every class, $N_A$ and $G_A$, has a weight proportional to $\theta$ in $\delta$; so every borderline pair ($M\ne\emptyset$, $\delta(K,M)=1$ at $\theta^*$) is decided by the sign of $\varepsilon_k$, and Lemma B⁰ of Theorem 247 applies verbatim with $\varepsilon_k>0$ (it uses only the gap $|\delta-1|\ge4\eta$ of the other pairs, $\varepsilon_k\sqrt k\to\infty$ and $\varepsilon_k\to0$): every cluster with $\delta<1$ at $\theta^*$ has at least $n^\eta$ points outside $U(S)$ and every other cluster is empty. Among the borderline pairs is $(K,M)=(\text{all parts},\{\text{all }G_A\})$, $\delta=\theta^*q=1$: its cluster, the bulk points that miss $G$, is empty, as (W1) says too. Lemma A of Theorem 240(c) then gives an $\mathcal F^+$-partition on $D_Z$, the events of Lemma 2ᴮ and those of Lemma B⁰; these hold with probability $1-o(1)$ given $D_Z$, uniformly in $Z$, so by the second moment of (a) such a configuration exists with probability tending to 1, and $\mathcal F^+$ is not absent. The type at $r$: $\theta'q>1$, so no allowed $M$ contains every class $G_A$ and every $v_{K,A,M}$ sees a class $\gamma$; the 2-types of the successors of $r$ are those listed in the proof of Theorem 240(c), that is $T_2(\Sigma)=T$ by (K1). **Q.E.D.**

## Proof of (B)

The configuration, $D_Z$ and $G$ are those of Theorem 240 (242). Put $x=\theta q$ (so $x\to x^*<1$ in the window),
$$h=\lceil\log n+\log\log k\rceil=k+\log(\theta k)+\log\log k+O(1),\qquad T_Z=\{|G|\ge h\},$$
and let $Y$ count the configurations with $D_Z\cap T_Z$. This is Theorem 241's configuration with $h$ in place of $\lceil(1+\beta)\log n\rceil$: the pool exceeds $\log n$ by $\log\log k$ instead of $\beta\log n$, so that its large deviation costs only a polylogarithmic factor more than $2^{-k\tau_0(x)}$.

**Lemma 0ᴸ.** Uniformly for $\theta$ in a compact interval around $\theta^*$ inside $(0,1/q)$, $\pi:=P(T_Z\mid D_Z)$ (the same for all $Z$) satisfies
$$\frac1\pi\le C\,k^{\frac12+\log\frac1x}(\log k)^{\log\frac1x}\,2^{k\tau_0(x)}.$$

*Proof.* By Lemma 0 of Theorem 241, $|G|$ is $\mathrm{Bin}(N_0,p_G)$ with $m=N_0p_G=xk(1+O(k2^{-k}))$. As there, $\pi\ge P(|G|=h)\ge(1-o(1))\frac{m^h}{h!}e^{-m}\ge\frac{1-o(1)}{e\sqrt h}\exp\big(h+h\ln\frac mh-m\big)$ (Stirling, $h!\le e\sqrt h(h/e)^h$). Write $h=k+d$, $d=\log(\theta k)+\log\log k+O(1)$. Then $\ln\frac mh=\ln x-\ln(1+\frac dk)+O(k2^{-k})\ge\ln x-\frac dk-o(\frac1k)$ and
$$h+h\ln\frac mh-m\ge(k+d)+(k+d)\Big(\ln x-\frac dk\Big)-xk-o(1)=-k(x-1-\ln x)+d\ln x-\frac{d^2}k-o(1).$$
Here $k(x-1-\ln x)=k\tau_0(x)\ln2$, $d^2/k=o(1)$, and $e^{d\ln x}=x^d\ge c(\theta k\log k)^{-\log\frac1x}$ since $x<1$. With $\sqrt h=O(\sqrt k)$ the claim follows. **Q.E.D.**

**Lemma D holds.** Lemma D of Theorem 241 holds with this $h$: its proof uses $h$ only through (T1) and (T2), and (T2) needs $\Lambda\le1+\frac{h(1-p^+)}{(N_0-h+1)p^+}\le L_0:=2+\frac2x$ for large $k$, true as $h=(1+o(1))k$ and $N_0p^+=(1+o(1))xk$. So, uniformly in $Z,Z'$: (i) $P(T_Z\mid D_Z\cap D_{Z'})\le(1+o(1))L_0^{|Z'\setminus Z|}\pi$; (ii) if $i=|S'\cap Z|\le i_0=k-\lceil2\log k\rceil$, $P(T_Z\cap T_{Z'}\mid D_Z\cap D_{Z'})\le(1+O(1/k))\pi^2$.

**Lemma 1ᴸ.** Under (K0), (K2ᴸ), (K3ᴸ), for $0\le c_0<\sqrt{a_L}$, uniformly for $|\theta/\theta^*-1|\le c_0\sqrt{\ln k/k}$,
$$\frac{E[Y^2]}{E[Y]^2}\le1+O\big(k^{c_0^2-a_L+o(1)}\big)+O(k^{-1}).$$

*Proof.* As in Lemma 1′ of Theorem 241, $E[Y^2]/E[Y]^2$ is the average over $Z'$ of $\tilde R(Z,Z')=R(Z,Z')\,P(T_Z\cap T_{Z'}\mid D_Z\cap D_{Z'})/\pi^2$, with $R$ the ratio of Theorem 240.

*Small overlaps* ($i\le i_0$, any shared roles). By Lemma D(ii) the second factor is $1+O(1/k)$, and Theorem 240's bound for $R$ (Step 1 of Lemma 1⁰ of Theorem 247: $1+O(k^{-1})$, no margin used) gives $1+O(k^{-1})$ in total.

*Large overlaps* ($i>i_0$). Drop $T_{Z'}$ and use Lemma D(i): the second factor is at most $(1+o(1))L_0^{|Z'\setminus Z|}/\pi$ with $|Z'\setminus Z|\le|F|+s$ (notation of Theorem 247: shapes $\pi=(J,X,\mu,|F|)$, $l=|J|+|F|$). With the shape bound (2) of Lemma 1⁰ of Theorem 247 and Lemma 0ᴸ, the contribution of the shapes $\pi$ is at most
$$C_s\,L_0^{|F|}2^{c_s(1+|F|)^2}\,k^{e(\pi)+\frac12+\log\frac1x}(\log k)^{\log\frac1x}\,2^{-k(E(\pi,\theta)-\tau_0(x))},$$
and by the slack decomposition of Step 3 there,
$$E(\pi,\theta)-\tau_0(x)=f(\tilde\mu,\theta)+\sigma_1+\sigma_2+\sigma_3+\theta\sigma_4/\ln2,\qquad\sigma_j\ge0,$$
since $\tau_0(x)$ does not depend on the shape. Step 4 of Lemma 1⁰ now runs with $f$ in place of $\Psi$ and LD-tangent in place of tangent:

- By (K2ᴸ) and the finiteness of the set of patterns there is $\delta>0$ with $f(\mu,\theta^*)\ge\delta$ for every pattern that is not LD-tangent; for an LD-tangent one $f(\mu,y\theta^*)=2(1+\ln y-y)/\ln2\ge-(y-1)^2(1+O(|y-1|))/\ln2$. So in the window every pattern has $f\ge\delta/2$ or $f\ge-(1+o(1))c_0^2\ln k/(k\ln2)$.
- *Shapes with $|F|>s$:* $\sigma_2\ge|F|/(s+1)$, and the factors $L_0^{|F|}2^{c_s(1+|F|)^2}k^{O(|F|)}$ (with $|F|\le l<2\log k+s$) are $2^{o(k)|F|/(s+1)}$; these shapes contribute $O(2^{-k/(2s+2)})$ in all.
- *Shapes with $|F|\le s$* (finitely many types): either $f(\tilde\mu,\theta^*)+\sigma_1+\sigma_2+\sigma_3+\theta^*\sigma_4/\ln2>0$, and then the exponent is at least some $\delta'/2>0$ in the window, contribution $2^{-\Omega(k)}$; or it is 0, and then $\tilde\mu$ is LD-tangent and the slack is 0, so $e(\pi)\le-a$ by (3) of Lemma 1⁰ (whose derivation uses only the zero slack and the definition of $a$ over the tangent patterns), and the contribution is at most
$$C\,k^{-a+\frac12+\log\frac1x}(\log k)^{O(1)}e^{2k(y-1-\ln y)}\le k^{-a+\frac12+\log\frac1{x^*}+c_0^2+o(1)}=k^{c_0^2-a_L+o(1)},$$
using $\log\frac1x=\log\frac1{x^*}+O(|y-1|)$ and $|y-1|\ln k\to0$.

Here $L_0^{|F|+s}$ is a constant: at a shape with zero slack $|F|\le s$, so $|Z'\setminus Z|\le2s$. **Q.E.D.**

**Lemma 2ᴸ.** Given $D_Z\cap T_Z$, with probability $1-O(1/\log k)-o(1)$ uniformly in $Z$: (S1), (S2), (S5), (S6), (W2) of Theorem 240, Lemma 2, and (W1′) of Theorem 241: $h\le|G|\le h+\log k$, and every point other than the points of $S$ and the excluded special points has an arrow into $G$.

*Proof.* Lemma 2′ of Theorem 241 with this $h$ and $x<1$: $P(|G|=g+1\mid\cdot)/P(|G|=g\mid\cdot)\le\frac m{g+1}(1+o(1))\le x(1+o(1))<1$ for $g\ge h$, so $P(|G|>h+\log k\mid T_Z)\to0$; a point misses $G$ with probability $2^{-|G|}\le2^{-h}$, and there are at most $n$ of them: $n2^{-h}\le1/\log k$. The rest is unchanged. **Q.E.D.**

*Proof of (a).* Let $Y^*$ count the configurations with $D_Z\cap T_Z$ and the events of Lemma 2ᴸ: $E[Y^*]=(1-O(1/\log k))E[Y]$, $Y^*\le Y$, and by Lemma 1ᴸ $P(Y^*>0)\ge1-O(k^{c_0^2-a_L+o(1)})-O(1/\log k)$. On $Y^*>0$ the proof of Theorem 241(a) (Theorem 240(a) with (W1′)) gives the type $\tau$ at $r$. **Q.E.D.**

*Proof of (b).* Take a configuration counted by $Y^*$, and the clusters $S_I$, $N_A$, $G_A$, $V_{K,A,M}$ of Theorem 240(c). By Lemma 2ᴸ, $|G|=h+O(\log k)=k+O(\log k)$, so with the weights pinned at 1 the number of points that a point of $V_{K,A,M}$ must miss,
$$W(K,M)=\sum_{I\notin K}|S_I|+\sum_{X\in M}|X|,$$
has mean $k\,\delta_0(K,M)+O(\log k)+O(|\varepsilon|k)$ (the term $|\varepsilon|k=O(\sqrt{k\ln k})$ from the classes $N_A$, whose weight carries $\theta$), and a point outside $U(S)$ with an arrow into $S$ lies in $V_{K,A,M}$ with probability between $2^{-W-s-1}$ and $2^{-W}(1+o(1))$ given the clusters (Lemma B⁰ of Theorem 247).

- *Pairs with $\delta_0\ne1$:* the gap $|\delta_0-1|\ge4\eta$ gives at least $n^\eta$ points or none, as in Lemma B of Theorem 241(c) (the pinned weight there is $1+\beta$; here $1$, with $|G|-k=O(\log k)$).
- *The pair (all parts, all $G_A$):* $W=|G|\ge h=\log n+\log\log k$, so its cluster has expected size at most $n2^{-h}\le1/\log k$: empty (this is (W1′)).
- *Borderline pairs, $(K,M)\in\mathfrak B$:* every such pair has $K\ne$ all parts or a class $N_A$ in $M$ (if $K$ is all parts and $M$ has only classes $G_A$, then $\delta_0=\sum_{G_A\in M}\omega(G_A)/q=1$ forces $M$ to be all of them). In the first case $\sum_{I\notin K}|S_I|$ is binomial $\mathrm{Bin}(k,w)$ with $w=\sum_{I\notin K}w_I\in(0,1)$, independent of the other clusters given $D_Z\cap T_Z$ (the pairs at the points of $S$ are independent of the patterns of the outside points); in the second, $|N_A|$ given the other classes is binomial with mean and variance $\Theta(k)$. In both cases the probability that $W(K,M)$ lies in a given interval of length $2k^{0.4}+1$ is $O(k^{0.4}/\sqrt k)=o(1)$ (the largest point probability of a binomial with variance $\Theta(k)$ is $O(k^{-1/2})$). So with probability $1-o(1)$, $|W(K,M)-\log n|\ge k^{0.4}$ for every one of the finitely many borderline pairs. If $W\le\log n-k^{0.4}$, the cluster has a binomial number of points outside $U(S)$ with mean at least $2^{k^{0.4}-s-2}$, so at least $2^{k^{0.4}/2}$ of them with probability $1-o(1)$; if $W\ge\log n+k^{0.4}$, the expected number of its points (inside or outside $U(S)$) is at most $2^{-k^{0.4}}(1+o(1))$, and it is empty with probability $1-o(1)$.
- (P1) to (P4) and (P6) as in Theorem 240(c) and Lemma B⁰ (for a non-empty borderline cluster (P6) fails with probability at most $n\cdot\#\{(K,A,M)\}(\frac12+o(1))^{2^{k^{0.4}/2}}$).

Let $B$ be the set of the borderline pairs whose clusters are non-empty. Lemma A of Theorem 240(c) (its covering step and its rows use only that every bulk point lies in a non-empty cluster, and the definition of the clusters) gives an $\mathcal F_B$-partition. So $P(\bigcup_B\{\mathcal F_B\text{-partition}\})\ge P(Y^{**}>0)\to1$, with $Y^{**}$ counting the configurations with all the events above, $E[Y^{**}]=(1-o(1))E[Y]$ and Lemma 1ᴸ. As there are $2^{|\mathfrak B|}$ sets $B$, for every $k$ some $B_k$ has probability at least $2^{-|\mathfrak B|}(1-o(1))$, and some $B$ occurs infinitely often.

*The type at $r$ on $\mathcal F_B$, for every $B$.* A borderline pair has $M\not\supseteq\{\text{all }G_A\}$ (otherwise $\delta_0\ge1+\sum_{I\notin K}w_I+\theta^*\sum_{N_A\in M}\omega(N_A)>1$, as $(K,M)$ is not (all parts, all $G_A$)), so its points $v_{K,A,M}$ see a class $\gamma$, have the 1-type $g_0$ and the 2-type of $v_{\text{all},A,\emptyset}$, the bulk 2-type of $A$. Every point of $\mathcal F_B$ sees every $v$. So adding or removing borderline points changes no 1-type, no 2-type and the 3-type at $r$ not, and $\mathcal F_B$ has the 3-type of $\mathcal F_\emptyset$ at $r$. $\mathcal F_\emptyset$ is the frame $\mathcal F_{\Sigma,\theta',\beta}$ of Theorem 241(c) just above $(\theta^*,0)$, whose 2-types at $r$ are $T_2(\Sigma)=T$ (no $M$ with $\delta<1$ contains every $G_A$, since that has $\delta\ge1+\beta$). $v_{\text{all},P,\emptyset}$ is a central point. **Q.E.D.**

## How the schemes were found

The schemes are those of Theorem 240 (builder `std`) and Theorem 242 (builder `x242`):

- For the 1,835 types left after Theorem 247, every witness set $W$ is tried (`depth3_witness_search.closing`).
- For the other normal forms, Theorem 247's greedy closure is used (stage 0 of `depth3_critical_scoping.all_schemes`).

A scheme is a candidate if `depth3_critical_scoping.analyse_scheme` finds its best value 0 with kind boundary or pool-LD. The candidates are certified exactly, largest heuristic order first, at most 8 per type, and a scheme with more than 20,000 kind tables is skipped. 289 candidates in types that do not pass were skipped as too large (327 in all, 38 of them in types where a later candidate passed) and 8 failed (K3). No new type needed a skipped one. How the schemes were found does not matter for the theorem: each passing scheme is checked in full.

## Remarks

1. *What is new.* (A) is Theorem 213's shift for the schemes of Theorems 240 and 242: at the edge $\theta^*=1/q$ the pool has $\log n-\log(\theta k)$ points on average and must have $\log n+\omega(1)$, so the sizes are moved up by a factor $1+\varepsilon_k$ with $\varepsilon_k\sqrt k\to\infty$: the pool then exceeds $\log n$ by $\varepsilon_kk\gg\sqrt k$ standard deviations' worth, at the price $e^{-k\varepsilon_k^2/2}$ in the first moment of the binding sub-configuration, which has order $k^a$. The second moment is Theorem 247's Lemma 1⁰ unchanged; the pool's own fluctuation enters only through Lemma 2ᴮ, a conditional probability given $D_Z$, as in Theorems 213 and 245 (no joint event for two pools is needed, since $Y^*\le Y$). (B) combines Lemma 1⁰ with Theorem 241's Lemma D: the decoupling lemma loses only the constant $L_0^{|Z'\setminus Z|}$ at the shapes with zero slack (where $|F|\le s$), and the pool tail costs exactly the factor $k^{\frac12+\log\frac1x}$ (up to $(\log k)^{O(1)}$) that the scoping's heuristic order $a_s=J_s-1-\log\frac1{x^*}$ predicted; the frames need sign patterns over the borderline clusters, as in Theorems 230 and 238, because the weight of $G$ is pinned at 1 and a borderline cluster that misses only parts of $S$ and classes $G_A$ is decided by fluctuations of order $\sqrt k$ that no shift of $\theta$ moves.
2. *Exactly at $\theta^*$* (boundary). The pool's mean is $k=\log n-\log(\theta^*k)$, and every point must see $G$, which needs $|G|\ge\log n+\omega(1)$: a deviation of about $\log k=o(\sqrt k)$ above the mean, of probability about $\frac12$ for a given configuration (heuristic, as in the first remark of Theorem 213). Whether $\tau$ is realised with probability tending to 1 at $n=\lceil\theta^*k2^k\rceil$ is not decided here. The window of (A)(a) is one-sided: below $\theta^*$ the configurations of Theorem 240 lack a pool of $\log n$ points, and the configurations of Theorem 245 (the small pool) would need the forced classes $\varphi(A)$ in $T$.
3. *The other side of the edge.* A boundary zero of the small-pool family of Theorem 245 (approached from $\theta q<1$) would need the downward shift and Theorem 245's Lemma 2♭; no type left unclassified needs it (all 84 boundary zeros left are of the families of Theorems 241 and 242), and it is not claimed here.
4. *What is left.* Of the 905 unclassified types of the table after Theorem 248, the 104 here leave **801**: 457 critical types without a zero scheme ((R1)/(R2) of the scoping), 316 open of pattern (B), 28 open of pattern (A). The 457 need configurations other than the two-block schemes (section 3 of the scoping).
5. *Polylogarithmic slack.* The choice $h=\lceil\log n+\log\log k\rceil$ costs $(\log k)^{\log(1/x)}$ and gives the error $O(1/\log k)$ of (B)(a); any $h=\log n+\omega_k$ with $\omega_k\to\infty$, $\omega_k=O(\log\log k)$ would do.

## Points of doubt for the referee

- (A): that Lemma 1⁰ of Theorem 247 is valid at $\theta^*q=1$. The author's reading: its four steps concern $D_Z\cap D_{Z'}$ only; the uniformity statement of Theorem 247 ("a compact neighbourhood $I$ of $\theta^*$ that excludes $1/q$") is there for Lemma 2 and 2♭, which are replaced by Lemma 2ᴮ.
- (B): Lemma D(i) inside the shapes with zero slack: the bound $L_0^{|Z'\setminus Z|}$ with $|Z'\setminus Z|\le|F|+s\le2s$ is a constant; Lemma 0ᴸ's polynomial order $k^{\frac12+\log(1/x)}$; and that the slack decomposition of Lemma 1⁰ holds with the tail subtracted (the tail does not depend on the shape, only on $\theta$).
- (B)(b): the anti-concentration of $W(K,M)$ for the borderline pairs, and the reading that "some $\mathcal F_B$ is not absent" suffices for $\neg\hat\tau\notin\Lambda$ (it does: a frame is absent if its partition probability tends to 0; here it is at least $2^{-|\mathfrak B|}-o(1)$ along infinitely many sizes; this is the argument of Theorems 230 and 238).
- The scheme search is exhaustive in $W$ only on the 1,835 types left after Theorem 247; on the others it is Theorem 247's greedy closure. The theorem does not depend on how the schemes were found.

## Check

`thesis/scripts/thm249_check.py` (standard library only; by an AI session, not reviewed by a person). It takes 6,437 s from scratch with 2 processes: the criterion 4,565 s, the brute force 956 s, the frames about 906 s. With `--reuse` the criterion is read from the cache in the scratch subdirectory `t249/`. It checks:

0. The table after Theorem 248 (22,498 / 42,358 / 905), from the caches. Among the 905 unclassified types it finds 84 boundary zeros and 20 pool-LD zeros.
1. The criterion and the counts above.
2. Controls, all passed:
   - None of the proved-never types passes (by source: 215, 220, 221, 232, 236, 239, 246, kernel).
   - None of the 11,422 heuristic nevers passes.
   - No new type has a positive scheme, either here or in the witness search (Theorems 240 to 245). None passes 247, 248 or 223.
   - On the 870 passing types, Theorem 239 (recomputed exactly) and Theorem 246 (stored, $M=16$) declare none never.
   - $T_2$ passes as a boundary zero with $\theta^*=2$, one tangent table and $a=\frac12$. Theorem 213's sizes lie in the window with rate $k^{-1/4}$. Its $\mathcal F^+$ has 16 points and realises $T_2$ at $r$ with a central point.
3. Brute force:
   - The certificate against all partial injections agrees on all 183 boundary and 91 pool-LD passing schemes with at most 6 special points, in the tangency, the order $a$ and the signs.
   - For the boundary, all 274,107 shapes of Lemma 1⁰ on 143 schemes with at most 4 special points: $E\ge0$ and $E\ge\Psi$ (reduced), every zero shape tangent, and the largest $e$ of a zero shape equal to $-a$.
4. Frames:
   - The 3-type at $r$ is $\tau$ for all 870 passing schemes: on $\mathcal F^+$ (510) and on $\mathcal F_\emptyset$ (360).
   - Control: just below $\theta^*$ the boundary frames give a different type in 504 of 510 cases.
   - Every new scheme has borderline pairs. None contains every class $G_A$ except (all, $M_G$). All 20 pool-LD schemes have borderline pairs with classes $N_A$.
   - 15 new frames were built in full (383 to 64,631 points; 14 boundary, 1 pool-LD). Each realises $\tau$ at $r$ and has a central point. 7 frames were too large to build.
5. The example above.

**Referee (1 January 2027).** An independent AI session refereed the statement and the script: confirmed, no fatal error and no gap. It checked by hand that Lemma 1⁰ of Theorem 247 holds at $\theta^*q=1$ (247 excludes $1/q$ only for its Lemma 2, replaced here by Lemma 2ᴮ), Lemma 2ᴮ and the rate of (A)(a) (with T_2 as Theorem 213: $c_0^2=\frac12$, $k^{-1/4}$), that the shift moves no non-tangent pattern across 0 (margins at least 0.7213 bits at $\theta^*$), (A)(b) (δ strictly increasing in θ for $M\ne\emptyset$), the algebra of (B) (LD-tangency, Lemma 0ᴸ by Stirling, the tail independent of the shape, Lemma D at zero slack and at $h=\lceil\log n+\log\log k\rceil$, $a_L$), and (B)(b) (anti-concentration $O(k^{-1/2})$, the pigeonhole $\limsup\ge2^{-|\mathfrak B|}$, $\neg\hat\tau\notin\Lambda$ by Proposition 218). With its own code from the texts of Theorems 240, 242, 247 and 249 (brute force over all partial injections, exact coins) it recertified all 104 new types ((K1), $q_D=1$, $\theta^*q=1$ or $x^*=\frac12$, the order $a$ equal to the script's, $a_L>0$, smallest non-tangent margins 0.7213 and 0.082 bits), T_2, the example, and the frames of every new type with at most 3 special points (30 boundary and 1 pool-LD; τ at r, a central point; the side below θ* changes the type). Findings applied: F1 the tangent pattern of the example is $r\mapsto r$, not the witness; F2 the rate of (A)(a) is $k^{-\min(a/2,1)+o(1)}$; F3 the count of skipped candidates qualified. Not rerun: the shape brute force of Lemma 1⁰ and the controls by Theorems 239 and 246; the pool-LD frames with 4 or more special points rest on the script. Not reviewed by a person.
