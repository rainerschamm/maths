# Theorem 220: A general first-moment criterion for 3-types with one variable; 3,840 types that random frames do not realise

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. Generalises the first moments of [Theorem 209](209-a-critical-type.md) and [Theorem 217](217-a-robust-witness.md); for [Proposition 218](218-the-finite-frame-property-type-by-type.md) at depth 3 with one variable. [Index and notation](README.md).*

Let $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows independently with probability $\frac12$. Logarithms are to base 2. Types are as in [Proposition 219](219-the-three-types-with-one-variable.md): 1-types $(c,K)$, 2-types $(c,S)$, 3-types $(c,T)$; $g_0=(0,\{0,1\})$, $g_1=(1,\{0,1\})$, $d_1=(1,\{0\})$, $e_0=(0,\{0\})$. For a 2-type $\sigma=(c_\sigma,S_\sigma)$ let $t(\sigma)=(c_\sigma,\mathrm{col}(S_\sigma))$ be its 1-type.

**Set-up.** Let $\tau=(c,T)$ be a 3-type in *normal form*: no 1-type in any $S_\sigma$, $\sigma\in T$, sees only colour 1 (otherwise exchange the colours; by Proposition 219(a) this is always possible for the types that matter). The point $r$ that has the type $\tau$ has the 1-type $\rho_1=(c,\mathrm{col}(T))$ and the 2-type $\rho=(c,\{t(\sigma):\sigma\in T\})$. Call $\tau$ *$D$-forced* if $\rho_1=d_1$ or $d_1\in S_\sigma$ for some $\sigma\in T$.

A *witness set* is a set $Q\subseteq T$ of 2-types with $\sigma\ne\rho$ and $t(\sigma)\ne d_1$ for $\sigma\in Q$. For $\sigma\in Q$ put $\mathrm{cut}(\sigma)=[c_\sigma=1]+[d_1\notin S_\sigma]$; if $\rho_1\ne d_1$, put $\mathrm{cut}(r)=[c=1]+[\text{no }\sigma\in T\text{ has }t(\sigma)=d_1]$. The *special points* are $r$ (if $\rho_1\ne d_1$) and one point for each $\sigma\in Q$; let $k$ be their number, $\kappa$ the sum of their cut numbers, and $\Delta=k-\kappa$. For a 1-type $u$ let $m_u$ be the number of special points with the 1-type $u$ (that of $r$ is $\rho_1$, that of the point for $\sigma$ is $t(\sigma)$). Let $T'=\{\sigma\in T:t(\sigma)\ne d_1\}$. For $h,b\in\{0,1\}$ and a set $Y$ of 1-types of special points, call $(h,b,Y)$ *bad* if no $\sigma\in T'$ satisfies

$$h=1\Rightarrow c_\sigma=0,\qquad b=1\iff d_1\in S_\sigma,\qquad Y\subseteq S_\sigma ,$$

and put $\beta_{hb}=\sum_Y w(Y)\,[(h,b,Y)\text{ bad}]$ with $w(Y)=\prod_{u\in Y}(1-2^{-m_u})\prod_{u\notin Y,\,m_u>0}2^{-m_u}$. Finally $\lambda=\frac12(\beta_{10}+\beta_{01})$ if $\rho_1\ne d_1$ and $\lambda=\frac12\beta_{10}$ if $\rho_1=d_1$.

(The meaning: $D$ will be the set of the points of type $d_1$; a successor $v$ of $r$ is *hit* by $D$ if some point of $D$ has an arrow to $v$ ($h=1$), *sees* $D$ if it has an arrow into $D$ ($b=1$), and $Y$ is the set of the 1-types of the special points it has arrows to. A bad triple is inconsistent with every 2-type that a successor outside $D$ may have.)

**Theorem 220.** Let $\tau$ be $D$-forced and $Q$ a witness set. (The normal form only fixes which colour plays the part of $d_1$; the proof does not use it otherwise.)

(a) If $\beta_{11}>0$, then $p_n(\tau)\le e^{-cn}$ for some $c>0$ and large $n$.

(b) If $\lambda>2^\Delta$, then $p_n(\tau)\le n^{-(\log\lambda-\Delta)+o(1)}$; in particular $p_n(\tau)\to0$.

(c) *(The classification.)* Of the 65,761 normal forms of the 3-types realised by finite frames with a central point (Proposition 219; 65,760 classes under exchanging the colours, plus one class whose two types are both in normal form, $(0,T_0)$ and $(1,T_0)$ with $T_0=\{(0,\{g_0,g_1\}),(1,\{g_0,g_1\})\}$), 3,840 satisfy (b) for some witness set, with rate exponents $\log\lambda-\Delta$ between $0.17$ and $1$; none satisfies (a); for 2,454 the best witness set gives $\lambda=2^\Delta$ exactly (the bound then does not tend to $0$; it grows like a power of $\log n$, as for $T_2$); 59,408 have $\lambda<2^\Delta$ for every witness set (37,098 of them with $\lambda=0$); and 59 are not $D$-forced.

(d) The 3,840 normal forms of (b) stand for 7,680 types (each with its exchange of colours). These types are in $\mathcal A_{3,1}$ (they are realised by frames with a central point, and by Proposition 218(b) a type with $p_n\to0$ is realised by no frame that is not absent), and the formulae $\neg\hat\tau$ are in $ML^{as}$ and in $\Lambda$ and not in $ML^r$ (Proposition 218(d)). None of them is realised by a frame that is known not to be absent (509 such normal forms at the time, 758 now; computation), as it must be.

## Proof

**Structure.** Let $r$ have the type $\tau$ under some valuation, and let $D$ be the set of all points of type $d_1$.

1. A point of type $d_1$ has the colour 1 and only successors of colour 0. So there is no arrow inside $D$, and no arrow from $D$ to a point of colour 1.
2. $D\ne\emptyset$: if $\rho_1=d_1$, then $r\in D$; if $d_1\in S_\sigma$ for some $\sigma\in T$, a successor of $r$ with the 2-type $\sigma$ sees a point of type $d_1$.
3. $r\in D$ iff $\rho_1=d_1$. If $r\notin D$: if $c=1$, no point of $D$ has an arrow to $r$ (by 1); and $r$ has an arrow into $D$ iff some successor of $r$ has the 1-type $d_1$, iff some $\sigma\in T$ has $t(\sigma)=d_1$.
4. For $\sigma\in Q$ let $q_\sigma$ be a successor of $r$ with the 2-type $\sigma$. These points are different from each other (different 2-types), from $r$ (whose 2-type is $\rho\ne\sigma$) and from the points of $D$ (their 1-type $t(\sigma)$ is not $d_1$). If $c_\sigma=1$, no point of $D$ has an arrow to $q_\sigma$ (by 1); if $d_1\notin S_\sigma$, $q_\sigma$ has no arrow into $D$.
5. Let $v$ be a successor of $r$ outside $D$ and different from the special points, with the 2-type $\sigma_v\in T$; then $v\ne r$ (if $r\notin D$, $r$ is special; if $r\in D$, $v\notin D$). Then $t(\sigma_v)\ne d_1$ (as $v\notin D$), so $\sigma_v\in T'$; if $v$ is hit by $D$, it has the colour 0 (by 1), so $c_{\sigma_v}=0$; $v$ sees $D$ iff it sees a point of type $d_1$, iff $d_1\in S_{\sigma_v}$; and if $v$ has an arrow to a special point of 1-type $u$, then $u\in S_{\sigma_v}$. So the triple of $v$ is not bad. If $r\in D$, every successor of $r$ is hit by $D$.

**The first moment.** Fix $s\ge1$, a set $D$ of $s$ points, and the special points outside $D$ (if $\rho_1=d_1$, also the point $r\in D$). By 1, 3 and 4 the following $s^2+\kappa s$ arrows are prescribed to be absent: those inside $D$, and for each special point and each of its cut-off directions the $s$ arrows between it and $D$ in that direction. They are different arrows. For a point $v$ outside $D$ and the special points, let $B_v$ be the event that $r\to v$ and the triple of $v$ is bad. By 5 no $B_v$ occurs. $B_v$ depends on the arrow $r\to v$, the $s$ arrows from $v$ into $D$, the $s$ arrows from $D$ to $v$, and the arrows from $v$ to the special points; these are different for different $v$ and are not among the prescribed ones. "Hit", "sees" and the arrows to the special points are independent, the set $Y$ of the 1-types reached has the law $w$, and so, if $r\notin D$,

$$\Pr(B_v)=\tfrac12\Big[\beta_{11}(1-2^{-s})^2+(\beta_{10}+\beta_{01})2^{-s}(1-2^{-s})+\beta_{00}4^{-s}\Big]\ \ge\ \lambda\,2^{-s}(1-2^{-s}),$$

and if $r\in D$ (then $r\to v$ makes $v$ hit, and "sees" concerns the arrows from $v$ into $D$, $r$ included), $\Pr(B_v)=\frac12[\beta_{11}(1-2^{-s})+\beta_{10}2^{-s}]\ge\lambda2^{-s}$. There are at most $\binom ns\,n^k$ (respectively $\binom ns\,s\,n^k$) choices. Hence

$$p_n(\tau)\le\sum_{s\ge1}E_s,\qquad E_s=\binom ns\,s\,n^k\,2^{-s^2-\kappa s}\Big(1-\lambda2^{-s}(1-2^{-s})\Big)^{n-s-k}.$$

**(a)** If $\beta_{11}>0$, then $\Pr(B_v)\ge\beta_{11}/8$, so $E_s\le\binom ns s n^k2^{-s^2}(1-\beta_{11}/8)^{n-s-k}$. For $s\le n/2$ this is at most $n^{k+1}2^{(\log n)^2/4}(1-\beta_{11}/8)^{n/2-k}$; for $s>n/2$, $\binom ns2^{-s^2}\le2^{n-n^2/4}$. The sum is at most $e^{-cn}$ for large $n$.

**(b)** Put $u=n2^{-s}$, $\theta=u/s$, $h(\theta)=1+\ln\theta+\Delta\ln2-\lambda\theta$, and $\gamma=\log\lambda-\Delta>0$; $h$ is concave with maximum $h(1/\lambda)=\ln(1/\lambda)+\Delta\ln2=-\gamma\ln2$.

*$s<\frac12\log n$.* Then $2^{-s}(1-2^{-s})\ge\frac12n^{-1/2}$ and $E_s\le n^{s+k+1}\exp(-\frac\lambda2(n-s-k)n^{-1/2})\le n^{\log n}e^{-\lambda\sqrt n/3}$ for large $n$; there are fewer than $\log n$ such $s$.

*$s\ge\frac12\log n$.* $\binom ns2^{-s^2}\le u^s/s!\le(e\theta)^s/\sqrt{2\pi s}$; $n^k2^{-\kappa s}=(\theta s)^k2^{\Delta s}$; and since $u2^{-s}=n4^{-s}\le1$ and $(s+k)2^{-s}$ is bounded, $(1-\lambda2^{-s}(1-2^{-s}))^{n-s-k}\le C\,e^{-\lambda u}$. So $E_s\le C\,\theta^ks^{k+1/2}e^{s\,h(\theta)}$, with $C$ depending only on $k$. Choose $\theta_1\ge1/\lambda$ with $h(\theta)\le-\lambda\theta/2$ for $\theta\ge\theta_1$ (possible, as $h(\theta)+\lambda\theta/2\to-\infty$). For $\theta\le\theta_1$: $E_s\le C\theta_1^ks^{k+1/2}2^{-\gamma s}$, and $\theta\le\theta_1$ forces $2^s\ge n/(\theta_1s)$, so $s\ge\log n-\log\log n-\log\theta_1$; these terms sum to $n^{-\gamma+o(1)}$. For $\theta>\theta_1$: $E_s\le C\theta^ks^{k+1/2}e^{-\lambda u/2}\le e^{-\lambda u/4}$ for large $n$ (here $u\ge\theta_1s\ge\frac12\theta_1\log n$); as $s$ decreases by one $u$ at least doubles, so these terms sum to $O(n^{-\lambda\theta_1/9})$, which is $o(n^{-\gamma})$ if $\theta_1$ is taken large enough. **Q.E.D. (a), (b)**

**(c), (d)** By computation (Check section): for each normal form, the witness sets tried are all sets consisting of every admissible 2-type with $\mathrm{cut}\ge1$ (adding such a witness never increases $\Delta$ and never decreases a $\beta$, since a bad triple stays bad when a coordinate is added) together with any subset of the admissible 2-types with $\mathrm{cut}=0$. The best value of $\log\lambda-\Delta$ is reported. (d) follows from (b) and Proposition 218(d). **Q.E.D.**

## Remarks

- **The known cases.** $T_2$ gives $\Delta=-1$, $\lambda=\frac12$: critical, as Theorems [209](209-a-critical-type.md) and [213](213-the-critical-type-at-the-critical-sizes.md) found. $\tau^\dagger$ gives, with the two witnesses of 2-types $B$ and $C'$, $\Delta=-2$ and $\lambda=\frac7{16}$, so $p_n(\tau^\dagger)\le n^{-0.807+o(1)}$, better than the rate $n^{-0.585}$ of Theorem 217, which used only the witness of type $B$. $\tau^*$ gives $\Delta=-1$, $\lambda=\frac12$: critical at this level; Theorem 215 needed a second argument (the points of type $g_1$ must be many) to show $p_n(\tau^*)\to0$. $t$ gives $\lambda<2^\Delta$, as it must, since random frames realise it.
- **What the criterion does not see.** It uses only the set $D$ of the points of type $d_1$ and arrows between special points and $D$. It ignores the points of type $e_0$ and $g_1$, and the requirement that certain successors see a point of type $g_1$ (which gave Theorem 215 its extra factor). So the 2,454 critical and the 22,310 types with $0<\lambda<2^\Delta$ include types that are never realised by a sharper argument; the 37,098 with $\lambda=0$ are presumably mostly realised, which needs constructions.
- **What it means for the finite frame property.** By Proposition 218(c) the finite frame property at depth 3 with one variable needs $p_n\to0$ for every type realised only by absent frames. The 3,840 types of (b) satisfy this. The other types still have to be shown either realised by a frame that is not absent or never realised.

## Check

- [`scripts/thm220_check.py`](../scripts/thm220_check.py) (standard library; about fifteen seconds): the criterion on $T_2$, $\tau^\dagger$, $\tau^*$, $t$; the classification of (c); with the list of the types realised by frames known not to be absent (computed by a scratch program from the classes with at most six points, the frames of Theorems 208 and 210 and 1,200 random anchor frames) as argument, the consistency check of (d).
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, corrections of wording only (made). The referee checked the structure lemma and the first moment by hand, compared both formulas for $\Pr(B_v)$ with exact enumeration of all arrow configurations (150 random types, $s=1,2,3$, exact rationals), reimplemented the classification independently from the criterion of Proposition 219(b) with exact arithmetic (the same counts: 131,520 types, 65,761 normal forms, 3,840 never with rates from $\log\frac98=0.170$ to 1, 2,454 critical, 59,408 open of which 37,098 with $\lambda=0$, 59 not $D$-forced, none for (a)), confirmed the optimality of the search over witness sets by proof and by an exhaustive search for 3,295 types, recomputed the known cases by hand (for $\tau^\dagger$: $\lambda=\frac7{16}$ with two witnesses, $\frac38$ with the one of Theorem 217), ran the consistency check, and tested the structure lemma on 460,000 random frames with 4 to 10 points (1.8 million checks, 235 realisations of types classified never, no failure).
