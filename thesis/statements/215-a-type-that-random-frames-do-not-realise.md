# Theorem 215: A 3-type with one variable that is consistent with $ML^r\oplus\kappa$ and that random frames almost surely do not realise; a second axiom of $ML^{as}$ at depth 3

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. Answers the question in the remarks of [Proposition 206](206-one-variable-depth-three.md); uses the estimate of [Theorem 209](209-a-critical-type.md)(c). [Index and notation](README.md).*

Let $p=\frac12$; a random frame $\mathcal G$ has $n$ points and each of the $n^2$ arrows independently with probability $\frac12$. Logarithms are to base 2. Types are as in Proposition 206, for a valuation of one variable (colour $1$ where it is true): the 1-types $g_0,g_1$ (colour $0$ or $1$, sees both colours) and $d_1$ (colour $1$, sees only colour $0$); 2-types (colour, set of the 1-types of the successors); 3-types (colour, set of the 2-types of the successors). Put

$$A=(0,\{g_0,g_1,d_1\}),\qquad B'=(1,\{g_0,d_1\}),\qquad\tau^*=(1,\{A,B'\}).$$

So a point has the type $\tau^*$ if it has the colour $1$ and its successors are of two kinds, both occurring: points of colour $0$ that see points of the types $g_0,g_1,d_1$ and no others; and points of colour $1$ that see points of the types $g_0$ and $d_1$ and no others. $\varphi^*$ is the formula of depth 3 with one variable that holds at a point iff it does not have the type $\tau^*$. $\kappa$ is the kernel formula ([Proposition 205](205-depth-two.md)), $L$ the logic axiomatised over $ML^r$ by the $\chi_{\mathcal F}$ of the absent frames and $\Lambda$ the logic of the finite frames with a central point that are not absent ([Proposition 203](203-between-two-logics.md)).

**The frame $\mathcal F^*$.** Five points: the central point $x$; $r$, $p$, $d$ with $r\to p\to d$ and no other arrows among them; and a point $l$ whose only arrow to a non-central point is its loop.

**Theorem 215.** (a) *(Structure.)* Let a point $r$ have the type $\tau^*$ in a model on a frame, let $D$ be the set of the points of type $d_1$ and $P$ the set of the successors of $r$ of colour $1$. Then $D,P\ne\emptyset$, and $D$, $P$, $\{r\}$ are disjoint, and

- (a1) there is no arrow inside $D$, none between $r$ and $D$ in either direction, and $r\not\to r$;
- (a2) there is no arrow from $D$ to $P$, none inside $P$, and none from $P$ to $r$;
- (a3) every successor of $r$ has an arrow into $D$;
- (a4) every successor of $r$ outside $P$ has an arrow into $\{r\}\cup P\cup W$, where $W$ is the set of the points outside $D\cup P\cup\{r\}$ that receive no arrow from $D$, from $P$ or from $r$.

(b) *(Random frames.)* The probability that $\mathcal G$ has a valuation and a point of type $\tau^*$ tends to $0$.

(c) *(The frame.)* $\mathcal F^*$ has no kernel, and its point $r$ has the type $\tau^*$ under the valuation true at $r,p,d,l$.

**Corollary.** (1) $P_n(\varphi^*)\to1$: $\varphi^*\in ML^{as}$ (and it is in $ML^{d}$ and in every $ML^{as}_A$).

(2) $\varphi^*\notin ML^r\oplus\kappa$, since $\mathcal F^*$ validates $ML^r\oplus\kappa$ and refutes $\varphi^*$. So among the formulae of depth 3 with one variable $ML^{as}$ is strictly larger than $ML^r\oplus\kappa$: the kernel formula is not the only new axiom there.

(3) Every finite frame with a central point on which some point has the type $\tau^*$ under some valuation is absent. So $\varphi^*\in\Lambda$.

Not decided: whether $\varphi^*\in L$. Since $\varphi^*\in ML^{as}$ by (1), Conjecture 4.5 of Goranko ($L=ML^{as}$) requires it.

## Proof of (a)

A point of type $d_1$ has the colour $1$ and only successors of colour $0$: no arrow inside $D$, and no arrow from $D$ to a point of colour $1$. $r$ has a successor of 2-type $B'$ (colour $1$) and one of 2-type $A$ (colour $0$); so $P\ne\emptyset$, $r$ has the type $g_1$, $r\notin D$, and $D$ has no arrow to $r$ or into $P$. A point $p\in P$ has the 2-type $B'$: it sees a point of type $d_1$, so $D\ne\emptyset$ and $p$ has the type $g_1$ (colour $1$, sees colours $1$ and $0$), $p\notin D$; and $p$ sees no point of type $g_1$, so it has no arrow to $r$ and none into $P$. If $r\to r$, then $r\in P$ would have no arrow to $r$; so $r\not\to r$ and $r\notin P$. A successor of $r$ in $D$ would have the colour $1$ and only successors of colour $0$, which is not the 2-type $B'$; so $r$ has no arrow into $D$. This is (a1) and (a2). (a3): both $A$ and $B'$ contain $d_1$. (a4): a successor $v\notin P$ of $r$ has the colour $0$ and the 2-type $A$, so it has an arrow to a point $q$ of type $g_1$. $q$ has the colour $1$, so it receives no arrow from $D$; $q\notin D$. If $q\ne r$ and $q\notin P$, then $r\not\to q$ (the successors of $r$ of colour $1$ are the points of $P$), and no point of $P$ has an arrow to $q$; so $q\in W$. **Q.E.D.**

## Proof of (b)

**The first moment.** If some point has the type $\tau^*$ under some valuation, then by (a) the event $F(D,r,P)$ that (a1) to (a4) hold occurs for some disjoint $D$, $\{r\}$, $P$ with $|D|=s\ge1$, $|P|=m\ge1$. Fix such a triple; put $V$ for the set of the $n'=n-s-m-1$ other points, $a=1-2^{-s}$, $b_w=1-2^{-1-m-w}$ and $\rho=2^{-s-m}$.

(a1), (a2) and "$P\subseteq$ successors of $r$" prescribe $I=s^2+2s+1+sm+2m+m^2$ arrows inside $D\cup P\cup\{r\}$. The arrows from $D\cup P\cup\{r\}$ to $V$ determine, for each $q\in V$, whether $r\to q$ and whether $q$ receives no arrow from $D\cup P$ (probability $\rho$), independently; let $k$ be the number of the successors of $r$ in $V$ and $w=|W|$. So $k$ is binomial with $n'$ trials and probability $\frac12$, and given $k$, $w$ is binomial with $n'-k$ trials and probability $\rho$. Given all these arrows, (a3) and (a4) say that each of the $k$ successors $v\in V$ of $r$ has an arrow into $D$ and one into $\{r\}\cup P\cup W$ ($v\notin W$); these concern the arrows from $v$, which are fair coins. (The condition (a3) for the points of $P$ is dropped.) Hence

$$P(F(D,r,P))\le2^{-I}\,E\big[(a\,b_w)^k\big],\qquad P(\tau^*\text{ realised})\le\sum_{s,m\ge1}\binom ns(n-s)\binom{n-s-1}m\,2^{-I}\,E\big[(a\,b_w)^k\big].\tag{1}$$

**Two bounds for $E[(ab_w)^k]$.** Put $\beta=1-2^{-s-1}$. First, $(ab_w)^k\le a^k$ and $E[a^k]=\beta^{n'}$. Second, let $\varepsilon=0.01$, $k_0=(\frac12-\varepsilon)n'$. $P(k<k_0)\le e^{-2\varepsilon^2n'}$. For $k\ge k_0$: $b_w^k\le\exp(-k_02^{-1-m-w})$, which increases with $w$, and $w$ is dominated by a binomial variable $w^*$ with $\lceil(\frac12+\varepsilon)n'\rceil$ trials and probability $\rho$, independent of $k$. So

$$E\big[(ab_w)^k\big]\le e^{-2\varepsilon^2n'}+\beta^{n'}\,\Phi,\qquad\Phi=E\big[\exp(-k_02^{-1-m-w^*})\big]\le P(w^*\ge x)+\exp(-k_02^{-1-m-x})\ \text{ for every }x.\tag{2}$$

**The sum.** The estimates that follow are for large $n$ (some of them only for $s$ in the thousands; the numerical evaluation in the Check section covers the sizes before that). Put $u=n2^{-s}$, $\theta=u/s$, and $e^*_s=\binom ns(n-s)2^{-s^2-2s-1}\beta^{n-s-1}$. Then $\binom ns(n-s)\binom{n-s-1}m2^{-I}\beta^{n'}\le e^*_s\cdot u^m2^{-m^2-m}/m!$ (as $n^m2^{-sm}=u^m$ and $\beta^{-m}\le2^m$), and $e^*_s\le\frac12e_s(n)$ with the $e_s$ of Theorem 209; by Theorem 209(c), for $s\ge\frac12\log n$,

$$e^*_s\le c_0\,\theta\sqrt s\,e^{s\,g(\theta)},\qquad g(\theta)=1+\ln\frac\theta2-\frac\theta2\le0 .$$

Also $\sum_{m\ge1}u^m2^{-m^2}\le q(u):=(\log u+3)2^{(\log u)^2/4}$ for $u\ge2$ (the terms are $2^{m\log u-m^2}$), and $\le2$ for $u<2$. The right side of (1) is at most $\Sigma_0+\sum_s\Sigma_s$, where $\Sigma_0$ collects the terms with $e^{-2\varepsilon^2n'}$ and $\Sigma_s=e^*_s\sum_m(u^m2^{-m^2-m}/m!)\min(1,\Phi)$.

- *$\Sigma_0$.* The number of triples times $2^{-I}$ is at most $n^{s+m+1}2^{-s^2-m^2}\le2^{(\log n)^2}$ for each $(s,m)$ ; for $s+m\le n/2$, $n'\ge n/2-1$. If $s+m>n/2$, then $I\ge s^2+sm+m^2\ge3n^2/16$, and there are at most $n3^n$ triples in all, so these terms sum to at most $2^{-n^2/8}$ for large $n$. So $\Sigma_0\le n^22^{(\log n)^2}e^{-\varepsilon^2n/2}+2^{-n^2/8}\to0$.
- *$s<\frac12\log n$.* $e^*_s\le n^{s+1}\exp(-(n-s-1)2^{-s-1})\le n^{\log n}e^{-\sqrt n/3}$ and $q(u)\le q(n)$: these $\Sigma_s$ sum to $o(1)$.
- *$s\ge\frac12\log n$, $\theta\ge8$.* $g(\theta)\le-\theta/5$, so $e^*_s\le c_0\theta\sqrt se^{-u/5}$, and $q(u)\le e^{u/10}$ for large $u$ ($u\ge8s\ge4\log n$): $\Sigma_s\le e^{-u/20}$ for large $n$. As $s$ decreases by $1$, $u$ at least doubles; so these $\Sigma_s$ sum to $o(1)$.
- *$\theta\le\frac12$.* $g(\theta)\le g(\frac12)<-0.63$ and $u\le s$: $\Sigma_s\le c_0\sqrt s\,e^{-0.63s}q(s)$, and these $s$ are at least $\log n-\log\log n-1$: sum $o(1)$.
- *$\frac12<\theta<8$.* At most four values of $s$, all at least $\log n-\log\log n-4$. Put $M_0=\lceil2\log(8s)\rceil$.
  - $m>M_0$: $\sum_{m>M_0}u^m2^{-m^2}\le\sum_{m>M_0}2^{-m^2/2}\le2(8s)^{-2\log(8s)}$, and $e^*_s\le8c_0\sqrt s$: $o(1)$.
  - $m\le M_0$ and $\theta\ge3.9$: $g(\theta)\le g(3.9)<-0.28$, and $\sum_{m\le M_0}u^m\le(8s)^{M_0+1}=2^{O(\log^2s)}$: $o(1)$.
  - $m\le M_0$ and $\theta<3.9$: use (2) with $x=s-m-3\log s$. Then $k_02^{-1-m-x}\ge\frac n5s^32^{-s}=\frac u5s^3\ge s^3/10$. And $w^*$ has a mean of at most $\mu_0:=0.51\,u2^{-m}\le0.255\,\theta s<0.995s$, while $x=s(1-O(\log s/s))>\mu_0$; by Chernoff's bound $P(w^*\ge x)\le\exp(-x\ln(x/\mu_0)+x-\mu_0)=\exp(-s\,\psi(\theta)+o(s))$ with $\psi(\theta)=-\ln(0.255\,\theta)-1+0.255\,\theta\ge0$. So the term is at most

    $$c_0\theta\sqrt s\,(8s)^m\Big(e^{s(g(\theta)-\psi(\theta))+o(s)}+e^{s\,g(\theta)-s^3/10}\Big),\qquad g(\theta)-\psi(\theta)=2+2\ln\theta+\ln0.1275-0.755\,\theta\le-0.11$$

    (the maximum is at $\theta=2/0.755$). With $(8s)^{M_0}=2^{O(\log^2s)}$ the sum over $m\le M_0$ is $o(1)$.

So the right side of (1) tends to $0$. **Q.E.D.**

## Proof of (c) and of the corollary

(c) A kernel is a non-empty set without arrows inside it into which every point outside it has an arrow. A kernel of $\mathcal F^*$ cannot contain $x$ or $l$ (loops), so $l$, whose only successors are $x$ and $l$, has no arrow into it. Under the valuation: $x$ has the colour $0$ and sees all points: $g_0$; $r$ sees $x$ and $p$, $p$ sees $x$ and $d$, $l$ sees $x$ and $l$: all $g_1$; $d$ sees only $x$: $d_1$. So $x$ has the 2-type $A$ and $p$ the 2-type $(1,\{g_0,d_1\})=B'$, and $r$, whose successors are $x$ and $p$, has the type $\tau^*$.

(1) A frame validates $\varphi^*$ iff no point has the type $\tau^*$ under any valuation; (b). (2) $\mathcal F^*$ has a central point, so it validates $ML^r$; it has no kernel, so it validates $\kappa$ (Proposition 205(b)); and $\varphi^*$ fails at $r$. (3) If a random frame has a partition onto such a frame, it has a point of type $\tau^*$ under the valuation pulled back (types are preserved by p-morphisms); by (b) the probability of a partition tends to $0$. **Q.E.D.**

## Remarks

- **Why this type is impossible and $T_2$ is only critical.** $T_2=(1,\{A,B\})$ and $\tau^*=(1,\{A,B'\})$ force the same core: a set $D$ without arrows inside it and a point $r$ without arrows to or from it, all of whose successors see $D$; the expected number of such pairs is of order $\sqrt s\,e^{s\,g(\theta)}$, large only for $\theta=n2^{-s}/s$ near $2$ ([Theorem 213](213-the-critical-type-at-the-critical-sizes.md)). For $T_2$ the successor of colour $1$ can be $r$ itself, with a loop (as in $K_5$). For $\tau^*$ it is a point $p$ that sees no point of type $g_1$, while the $n/2$ successors of $r$ of colour $0$ must each see one. The points of type $g_1$ are $r$, $P$ and points that neither $D$ nor $r$ nor $P$ sees: about $u/4$ points, and $u/4$ would have to be at least $\log n\approx s$, that is $\theta\ge4$, where $g(4)<-0.3$. Between the two requirements the best exponent is $-0.11$ (at $\theta\approx2.65$, by a large deviation of $|W|$).
- **What this decides.** Proposition 206 left open whether $\kappa$ is the only new axiom of $ML^{as}$ among the formulae of depth 3 with one variable; Theorem 209 showed that it is not for $ML^{d}$. It is not for $ML^{as}$ either. The frame $\mathcal F^*$ is absent already by the sparse-frame theorem ([Theorem 17](017-sparse-frames.md)); what is new is that one formula with one variable expresses the absence of every frame that realises $\tau^*$.
- **How many frames.** With at most six points, 13,472 classes realise $\tau^*$, all absent by the classifier: 11,623 have a kernel, 1,849 do not (6 with five points, the smallest; none with fewer), and of those 917 are axiom frames (statuses SPARSE and MERGED, which have no absent proper image; 4 with five points and 913 with six) and 932 have an absent proper image. By the Jankov lemma of Proposition 203, $\chi_{\mathcal F}$ is derivable from $\varphi^*$ over $ML^r$ for each of them. So the single formula $\varphi^*$ yields at least 917 of the independent axioms $\chi_{\mathcal F}$, and presumably infinitely many.
- **Conjecture 4.5.** Whether $\varphi^*$ is derivable from $ML^r$ and the $\chi_{\mathcal F}$ of the absent frames is not clear to us. It is valid on every finite frame with a central point of $L$ (corollary (3)), so it is in $L$ if $L$ is complete for these frames (Proposition 203(d)). No finite frame with a central point of $L$ refutes $\varphi^*$, and a refutation of $\varphi^*$ in an infinite model need not descend to a finite p-morphic image (the type of depth 3 is preserved by the map onto a quotient only if the quotient respects types of every depth). This is a concrete instance of the question whether formulae other than the $\chi_{\mathcal F}$ matter.
- **Small sizes.** At the sizes that can be searched $\tau^*$ occurs in about a tenth of the random frames, and this does not fall yet: 9.0% at 10 points, 10.7% at 12, 11.1% at 14, 11.9% at 16, 12.2% at 20 (the referee's exhaustive search over all valuations, 3,000 to 40,000 frames each; $T_2$: 72% to 92%). This is below the bound (1), which is $0.37$ to $0.39$ there and still $0.07$ at $n=10^5$; the decay, like $n^{-0.16}$, shows only at very large $n$. So (b) is not something a simulation can support.
- **Other types.** On the frames with at most six points without a kernel there are 115 3-types whose 1-types are $g_0,g_1,d_1$ (with both orders of the colours: 230); 42 of them occur on frames that are not absent. Of the other 73, the four of $K_5$ are treated in Theorems 207 to 214 and $\tau^*$ here; the rest are not examined. In small random frames (14 and 18 points, all valuations) each of the 115 occurs at least once, the rarest being those that contain $B'$.

## Check

- [`scripts/thm215_check.py`](../scripts/thm215_check.py) (standard library; about ten seconds): (c); (a) by brute force for every valuation and point of type $\tau^*$ on all 65,536 frames with 4 points (72 cases) and on random frames with 5 to 7 points (37 cases); the sum (1) evaluated approximately ($w$ as a Poisson variable, the average over $k$ as $((1+ab_w)/2)^n$, $n$ for $n'$ and $n^m/m!$ for the binomial): $2^{-2.8}$ at $n=2^{16}$, $2^{-5.0}$ at $2^{20}$, $2^{-10.7}$ at $2^{60}$, $2^{-31.3}$ at $2^{200}$, $2^{-65.0}$ at $2^{400}$, the largest term always at $m=1$ (a rate of about $n^{-0.16}$, in agreement with the exponent $-0.11s$); small random frames (samples too small for the frequencies; see the remark "Small sizes").
- Scratch programs (Java, with the classifier; not kept): the counts of the remark "How many frames" (every class with at most six points that realises $\tau^*$ is absent by an older rule, as (3) requires); no unsettled seven-point class realises $\tau^*$; the counts of the remark "Other types".
- Checked by a second AI session, not reviewed by a person. Verdict: correct, with corrections of wording only (made): an equality that is an inequality, a bound for the terms with $s+m>n/2$, the reason given for "Conjecture 4.5 requires it", the description of the numerical evaluation, and the remark on small sizes, whose samples were too small. The referee checked every step of (a) and confirmed it by brute force on all frames with 4 points (72 cases) and all $2^{25}$ frames with 5 points (280,140 cases, no violation); recounted the prescribed arrows; tested the conditional probability $E[(ab_w)^k]$ by Monte Carlo; checked each case of the sum (the maximum of $g-\psi$ is $-0.1112$ at $\theta=2.649$; Theorem 209(c) numerically for $n$ up to $2^{100}$); evaluated (1) with the exact sum over $w$: $2^{-2.83}$, $2^{-4.97}$, $2^{-10.67}$, $2^{-31.31}$, $2^{-65.01}$ at $n=2^{16},2^{20},2^{60},2^{200},2^{400}$, and at sizes with $\theta=2$, $2.65$, $4$ (slowest at $2.65$); recomputed the counts of the remark "How many frames" with its own class on the classifier; and ran the exhaustive search quoted under "Small sizes". Not rechecked: the remark "Other types".
