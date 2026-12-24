# Lemma 154: A forced subset of a given region, with its whole leaf

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This is the second stage of the proof of [Theorem 155](155-frame-40699-with-a-leaf.md). There a configuration of four sets $R,Q,T,D$ has been found, and a cluster $V$ has to be chosen *inside* the region $D$ (the points that receive no arrow from $T$), so that every point outside $T$ sends an arrow into $V$ and $V$ has a leaf: a set $X$ into which $V$ sends no arrow and every other point sends one. $V$ is not determined by the rest of the configuration; the lemma shows that, given the region, some subset works with probability near $1$. It is a relative of [Lemma 84](084-covering-general-constant.md) (a covering subset of a set of $KL$ points), with two differences: the region has only about $1.42L$ points, not $KL$ with $K$ large, and the subset must also have a leaf, which costs a large deviation (the leaf is taken to be the *whole* set of the outside points that receive no arrow from $V$, and its size is prescribed, as in [Theorem 138](138-core-with-leaf.md)).

Throughout $L=\log_2n$; "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants.

**Lemma 154.** Let $p=\tfrac12$. Put $x:=\lceil L+2\log_2L\rceil$, let $v$ be the smallest integer with $\nu:=n2^{-v}\le x/\sqrt2$, and let $m$ be an integer with $1.42L\le m\le2L$. Let $D$, $T$, $O$ be disjoint sets of points of the random frame with $|D|=m$, $|T|\le2L$ and $|O|\ge n-6L$, and suppose that

- (i) the arrows that end in $D\cup O$ and begin outside $T$ are present independently, each with probability $\frac12$;
- (ii) the arrows from $T$ to $O$ are independent of those in (i); for different points $o\in O$ the families of arrows from $T$ to $o$ are independent; and $P(\text{no arrow }t\to o)\le\frac12$ for all $t\in T$, $o\in O$.

For a set $V\subseteq D$ of $v$ points let $X_V$ be the set of the points of $O$ that receive no arrow from $V$, and let $H_V$ be the event that

- (A) every point outside $T$ sends an arrow into $V$;
- (B) $|X_V|=x$;
- (C) every point outside $V$ sends an arrow into $X_V$.

Let $N$ be the number of sets $V$ for which $H_V$ holds. Then $P(N=0)\le\varepsilon_n$, where $\varepsilon_n\to0$ depends only on $n$ (not on the sets or on the distribution in (ii) beyond what is stated).

*Proof.* **The probability of one set.** The three requirements concern different arrows: (A) the arrows that end in $V$ (from points outside $T$; family (i), as $V\subseteq D$); (B) the arrows from $V$ to $O$ (family (i), as $V\cap T=\emptyset$); (C), once $X_V$ is fixed, the arrows into $X_V$ from points outside $V$, which for points outside $V\cup T$ belong to family (i) but begin outside $V$, and for points of $T$ belong to family (ii). So, with $p_v:=2^{-v}$,

$$
\alpha:=P(A)=(1-p_v)^{n-|T|},\qquad P(X_V=X)=p_v^{\,x}(1-p_v)^{|O|-x}\ \text{ for each $x$-set }X\subseteq O,\qquad \beta:=P(B)=\binom{|O|}x p_v^{\,x}(1-p_v)^{|O|-x}.
$$

Given $X_V=X$ and (A), (C) fails only if some point misses $X$: a point outside $V\cup T$ with probability $2^{-x}$, a point $t\in T$ with probability at most $2^{-x}$ by (ii) (the events "no arrow $t\to o$" for $o\in X$ are independent and independent of $X_V$). With $\delta:=(n+2L)2^{-x}\le2L^{-2}$ (as $2^{-x}\le L^{-2}/n$):

$$
(1-\delta)\,\alpha\beta\le P(H_V)\le\alpha\beta,\qquad (1-\delta)\binom mv\alpha\beta\le E[N]\le\binom mv\alpha\beta . \tag{1}
$$

**Step 1: $\binom mv\alpha\beta\ge L^{-C_1}e^{0.1L}$.** Since $x/(2\sqrt2)<\nu\le x/\sqrt2$, $v=L-\log_2\nu$ lies in $[L-\log_2x+\frac12,\,L-\log_2x+\frac32)$; so for large $n$, $0.71L+1\le v\le\lfloor L\rfloor-1$.

- $\binom mv$ increases with $m$, so $\binom mv\ge\binom{m_0}v$ with $m_0=\lceil1.42L\rceil$. Since $m_0/2\le v\le\lfloor L\rfloor$ and $k\mapsto\binom{m_0}k$ decreases for $k\ge m_0/2$, $\binom{m_0}v\ge\binom{m_0}{\lfloor L\rfloor}\ge\frac1{m_0+1}\exp\big(\lfloor L\rfloor\,h(m_0/\lfloor L\rfloor)\big)$ with $h(s)=s\ln s-(s-1)\ln(s-1)$ (the entropy bound for binomial coefficients). $h$ increases ($h'(s)=\ln\frac s{s-1}>0$) and $m_0/\lfloor L\rfloor\ge1.42$, so $\binom mv\ge L^{-C_1}e^{h(1.42)L}$, $h(1.42)=0.86229$.
- $(1-p_v)^{n}\ge e^{-\nu}(1-\nu p_v)\ge\frac12e^{-\nu}$, so $\alpha\ge\frac12e^{-\nu}$ and, since $\big((|O|-x)/n\big)^{x}\ge(1-7L/n)^{x}\ge\frac12$, $\beta\ge\frac14\,\nu^{x}e^{-\nu}/x!$. With $x!\le e\sqrt x\,(x/e)^{x}$ and $\theta:=\nu/x\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$,
  $$
  \alpha\beta\ge\frac{\nu^{x}e^{-2\nu}}{8\,x!}\ge\frac1{8e\sqrt x}\exp\big(x\,\Phi(\theta)\big),\qquad\Phi(\theta)=1+\ln\theta-2\theta .
  $$
  $\Phi$ is concave, $\Phi(\frac1{2\sqrt2})=-0.74683$ and $\Phi(\frac1{\sqrt2})=-0.760787$, so $\Phi(\theta)\ge-0.76079$; and $x\le L+2\log_2L+1$. (This is the function $\Phi_2$ of [Lemma 46](046-frame-215-first-moment.md).)

So $\binom mv\alpha\beta\ge L^{-C_1}\exp\big((0.86228-0.76079)L\big)\ge L^{-C_1}e^{0.1014L}$, and by (1) $E[N]\ge\frac12L^{-C_1}e^{0.1014L}$.

**Step 2: $E[N^{2}]\le(1+o(1))E[N]^{2}$.** Group the ordered pairs $(V,V')$ by $i=|V'\setminus V|$; there are $\binom mv\binom vi\binom{m-v}i$ of them for each $i$. Let $w_i=\binom vi\binom{m-v}i/\binom mv$ (hypergeometric probabilities, $\sum_iw_i=1$) and $P_i$ the largest value of $P(H_V\wedge H_{V'})$ over the pairs with $|V'\setminus V|=i$. By (1),

$$
\frac{E[N^{2}]}{E[N]^{2}}\le\frac1{(1-\delta)^{2}}\sum_{i=0}^{v}w_i\,\frac{P_i}{(\alpha\beta)^{2}} .
$$

- *$i=0$*: $w_0P_0/(\alpha\beta)^{2}\le1/\big(\binom mv\alpha\beta\big)$.
- *$1\le i<i_0:=\lceil3\log_2L\rceil$*: $P_i\le P(H_V)\le\alpha\beta$, so the term is at most $\binom vi\binom{m-v}i/\big(\binom mv\alpha\beta\big)\le(2L)^{2i}/\big(\binom mv\alpha\beta\big)$. These terms add up to at most $i_0(2L)^{2i_0}L^{C_1}e^{-0.1014L}=e^{O(\log^{2}L)-0.1014L}\to0$.
- *$i\ge i_0$*: drop (C) for both sets. (A) and (A$'$) concern the arrows into $V\cup V'\subseteq D$, (B) and (B$'$) the arrows from $V\cup V'$ to $O$; so $P(H_V\wedge H_{V'})\le P(A\wedge A')\,P(B\wedge B')$. Write $g=2^{-i}$ and $\lambda=\nu g\le L\cdot L^{-3}=L^{-2}$.

  *The covering part.* A point misses $V$ with probability $p_v$, $V'$ with probability $p_v$, and both with probability $2^{-|V\cup V'|}=p_vg$. So
  $$
  \frac{P(A\wedge A')}{\alpha^{2}}=\Big(\frac{1-2p_v+p_vg}{(1-p_v)^{2}}\Big)^{n-|T|}\le\exp\Big(\frac{np_vg}{(1-p_v)^{2}}\Big)\le e^{2\lambda}\le1+3L^{-2}.
  $$
  *The leaf part.* Independently for each $o\in O$: $o\in X_V\cap X_{V'}$ with probability $p_vg$ (no arrow from $V\cup V'$), $o\in X_V\setminus X_{V'}$ with probability $p_v(1-g)$ (none from $V$, one from $V'\setminus V$), $o\in X_{V'}\setminus X_V$ likewise, and $o$ in neither with probability $p_0:=1-2p_v+p_vg$. With $\bar o=|O|$ and $a=|X_V\cap X_{V'}|$,
  $$
  P(B\wedge B')=\sum_{a=0}^{x}\frac{\bar o!}{a!\,((x-a)!)^{2}\,(\bar o-2x+a)!}\,(p_vg)^{a}\big(p_v(1-g)\big)^{2(x-a)}p_0^{\,\bar o-2x+a}.
  $$
  Divide the $a$-th term by $\beta^{2}=\binom{\bar o}x^{2}p_v^{2x}(1-p_v)^{2(\bar o-x)}$. The multinomial coefficient divided by $\binom{\bar o}x^{2}$ is $\frac{(x!)^{2}}{a!((x-a)!)^{2}}\cdot\frac{((\bar o-x)!)^{2}}{\bar o!\,(\bar o-2x+a)!}\le\frac{x^{2a}}{a!}\cdot(\bar o-x)^{-a}$ (the second factor is $\prod_{j<x-a}(\bar o-x-j)/\prod_{j<x}(\bar o-j)$; pair the first $x-a$ factors of the denominator with those of the numerator). The powers give $g^{a}p_v^{-a}(1-g)^{2(x-a)}\le g^{a}p_v^{-a}$. And $p_0/(1-p_v)^{2}\le1+2p_vg$, so $p_0^{\,\bar o-2x+a}\le(1-p_v)^{2(\bar o-2x+a)}e^{2\bar op_vg}$, while $(1-p_v)^{2(\bar o-2x+a)-2(\bar o-x)}\le(1-p_v)^{-2x}\le1+3xp_v$. Hence, since $g/(p_v(\bar o-x))\le(1+o(1))\lambda/\nu^{2}$ and $x^{2}/\nu^{2}<8$,
  $$
  \frac{P(B\wedge B')}{\beta^{2}}\le e^{2\lambda}(1+3xp_v)\sum_{a\ge0}\frac{(9\lambda)^{a}}{a!}\le(1+3L^{-2})(1+3xp_v)\,e^{9L^{-2}}\le1+C_2L^{-2}.
  $$
  So $P_i/(\alpha\beta)^{2}\le1+C_3L^{-2}$ for $i\ge i_0$, and these terms add up to at most $1+C_3L^{-2}$.

Altogether $E[N^{2}]/E[N]^{2}\le(1-\delta)^{-2}\big(1+C_3L^{-2}+e^{O(\log^{2}L)-0.1014L}\big)=1+O(L^{-2})$. By Chebyshev's inequality $P(N=0)\le E[N^{2}]/E[N]^{2}-1=:\varepsilon_n\to0$; no bound used anything about the sets beyond $|D|=m\in[1.42L,2L]$, $|T|\le2L$, $|O|\in[n-6L,n]$ and (i), (ii). **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full.
- **Why the leaf is the whole region of $V$ and has a prescribed size.** If $X$ could be any subset of the points that receive no arrow from $V$, each $V$ would be counted with many leaves. With $X=X_V$ the leaf is determined by $V$. A leaf of fewer than about $L$ points is missed by some point (requirement (C)); $x=\lceil L+2\log_2L\rceil$ makes (C) hold with probability $1-O(L^{-2})$, so that only (A) and (B) matter in the second moment. The price is the large deviation (B): the expected size of $X_V$ is $\nu\approx\frac12x$, and the factor $\nu^{x}e^{-2\nu}/x!$ (with (A)) is about $e^{-0.69L}$ to $e^{-0.76L}$. This is paid for by the $\binom mv\ge e^{0.862L}$ choices of $V$ in a region of $m\ge1.42L$ points; $h(s)$ exceeds $0.761$ from $s\approx1.34$ on.
- **Why the second moment is easy here.** Two random $v$-subsets of $D$ differ in about $v(1-v/m)\approx0.3L$ points, so they are almost independent: the covering events correlate through $e^{\nu2^{-i}}$ and the leaves through about $\lambda(\kappa-1)^{2}$ with $\kappa=x/\nu$ (the exact sum above). Pairs that differ in fewer than $3\log_2L$ points are so few ($w_i\le(2L)^{2i}/\binom mv$) that the trivial bound $P(H_V\wedge H_{V'})\le P(H_V)$ suffices.
- **The exact ratio.** `scripts/thm155_two_stage.py cheb` evaluates $\sum_iw_i\min\big(P(A\wedge A')P(B\wedge B')/(\alpha\beta)^{2},\,1/(\alpha\beta)\big)/(1-\delta)^{2}$ exactly (the leaf part summed over $a$), with the sizes of Theorem 155 ($m=\lceil1.42L\rceil$). Smallest and largest value over four positions of $n$ per period: $L_0=64$: $1.32$, $41.9$; $L_0=128$: $1.00009$, $1.0055$; $L_0=256$: $1.00002$, $1.00003$; $L_0=512$: both below $1.00001$ (output `two-stage-cheb.txt`). At the eight positions $L=64,64.25,\dots,128.75$ checked one by one, the value exceeds $1+1/E[N]$ (with the lower bound (1) for $E[N]$) by less than $0.009$, and by less than $1.3\cdot10^{-4}$ at the four positions with $L\ge128$ (`cheb-vs-EN.txt`): the pairs $V\ne V'$ contribute almost exactly $E[N]^{2}$ already at moderate $L$, and the bound is governed by $E[N]$ itself (the crude bound for $1\le i<i_0$ in the proof takes effect only for much larger $L$). $E[N]\ge1$ at all sizes from $L\approx114.5$ on and $E[N]\ge20$ from $L\approx147.8$ on (see Theorem 155).
- **Use elsewhere.** The lemma needs only the independence structure (i), (ii) and the sizes. It applies whenever a configuration that is determined by one of its sets leaves a region $D$ of at least $1.42L$ fresh points (fresh: no arrow ending in $D$ or in the outside points has been looked at, except from a small set $T$), and the cluster to be chosen inside $D$ must be reached by all but $T$ and have a leaf. The constant $1.42$ can be lowered to about $1.34$ at the price of a smaller exponent.

- **Precisions from the check.** The threshold for stage 2 is $h(s)>0.76079$ from $s\approx1.341$ on (not $1.36$; corrected above). The bound $\varepsilon_n$ of the statement is the uniform one, $\varepsilon_n=(1-\delta)^{-2}\big(1+C_3L^{-2}+e^{O(\log^2L)-0.1014L}\big)-1$, which depends only on $L$, not on $m$, $|T|$, $|O|$. In the remark on $\lambda(\kappa-1)^2$ the letter $\kappa$ means $x/\nu$, not a core. The written bound for the pairs with $1\le i<3\log_2L$ takes effect only for $L$ in the thousands; the statement is asymptotic.
- Checked by a second AI session, not reviewed by a person. It found no error: it checked the hypergeometric weights, the independence of the requirements (A), (B) on arrows into $D$ and into $O$, the covering ratio, the multinomial bound for the leaves, the small-overlap pairs, the conditioning (the arrows from $T$ into $O$ enter only per point and only lower the probabilities used) and the uniformity in the core.
- *Corrected in December 2026* (found by the referee of the self-contained Theorem 155): $\Phi(1/\sqrt2)=-0.760787$, so the bound is $-0.76079$, not $-0.76078$, and the exponent of $E[N]$ is $0.86228-0.76079=0.10149$, stated now as $0.1014$ (before $0.1015$). Nothing else changes.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the hypergeometric weights (they sum to $1$), the disjointness of (A), (B), (C), the covering ratio, the multinomial bound for $(B\wedge B')$ and the far-pair ratio $1+O(L^{-2})$, and the pairs with $1\le i<3\log_2L$ bounded by their number. The exponent is $0.86228-0.76079=0.10149$. ($\delta:=(n+2L)2^{-x}$ overcounts, harmlessly.)
- *Lean: verified (24 December 2026), in the form Theorem 155 uses*, in the Lean project [`lean/`](../../lean), `Modal.Random.S154` (`Maths/Statements/S154.lean`, `Maths/Random/S154*.lean`): at p = 1/2 under the uniform measure, with fixed sizes (m ≈ 1.5L, x one larger than here at most), uniformly over D, T and O with |O| ≥ n − 6L; the general hypotheses (i) and (ii) are not formalised. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
