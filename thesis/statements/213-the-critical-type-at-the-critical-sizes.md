# Theorem 213: At the critical sizes random frames almost surely realise $T_2$; a formula of depth 3 with one variable without a limiting probability

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. Answers the question left open in [Theorem 209](209-a-critical-type.md). [Index and notation](README.md).*

Let $p=\frac12$; a random frame $\mathcal G$ has $n$ points and each of the $n^2$ arrows independently with probability $\frac12$. Logarithms are to base 2. $T_2=(1,\{A,B\})$ with $A=(0,\{g_0,g_1,d_1\})$, $B=(1,\{g_0,g_1\})$ is the 3-type of Theorem 209 (the type of the point $y_1$ of $K_5$), and $\varphi_{T_2}$ the formula of depth 3 with one variable that holds at a point iff it does not have the type $T_2$. Put

$$n^*_s=\Big\lceil\Big(2+\sqrt{\tfrac{2\ln s}s}\Big)\,s\,2^s\Big\rceil .$$

**Theorem 213.** Along the sizes $n^*_s$ the probability that $\mathcal G$ has a valuation and a point of type $T_2$ tends to $1$; it is $1-O(s^{-1/4})$.

**Corollary.** (a) $P_n(\varphi_{T_2})\to0$ along the sizes $n^*_s$ and $P_n(\varphi_{T_2})\to1$ along the sizes $n_k=\lceil2.8k2^k\rceil$ and outside a set of sizes of density $0$ (Theorem 209). So $\varphi_{T_2}$ has no limiting probability: the zero-one law, and convergence, fail for a formula of modal depth 3 with one variable.

(b) $\varphi_{T_2}\in ML^{d}\setminus ML^{as}$. So none of the formulae "not $t$", "not $T_2$", "not $T_3$", "not $T_4$" of the four 3-types of $K_5$ is in $ML^{as}$ (Theorems [207](207-the-type-t-in-random-frames.md), [211](211-the-types-of-the-central-point.md)), and exactly one of them is in $ML^{d}$.

## The configuration

A *pair* $\tau=(D,r)$ is a set $D$ of $s$ points and a point $r\notin D$. $E_\tau$ is the event:

- ($A$) no point of $D$ has an arrow to a point of $D$;
- ($R$) there is no arrow between $r$ and $D$, in either direction;
- ($L$) $r\to r$;
- ($B$) there is no point $v\notin D\cup\{r\}$ such that $r\to v$ and $v$ has no arrow into $D$.

Let $U$ be the set of the points outside $D$ that receive no arrow from $D$ (so $r\in U$), $U'=\{r\}\cup(U\setminus\{v:r\to v\})$, and $T'$ the set of the points outside $D\cup U'$. $G_\tau$ is the event: (g1) every point outside $D$ has an arrow into $U'$; (g2) every point has an arrow into $T'$.

**Lemma 1.** *On $E_\tau\cap G_\tau$ the point $r$ has the type $T_2$ under the valuation true exactly on $D\cup U'$.*

*Proof.* The points of $T'$ have the colour $0$ and arrows into $T'$ and $U'$: type $g_0$. The points of $U'$ have the colour $1$ and such arrows: $g_1$ (for $r$: the loop, and (g2)). A point of $D$ has the colour $1$; it has no arrow into $D$ or into $U'\subseteq U$, and it has one into $T'$: $d_1$. The successors of $r$: $r$ itself, and points $v\notin D\cup\{r\}$ ($R$); such a $v$ is not in $U'$, so it is in $T'$. So $r$ has successors of the types $g_1$ ($r$) and $g_0$ (one exists by (g2)) only: the 2-type of $r$ is $B$. A successor $v\ne r$ has the colour $0$ and arrows into $D$ ($B$), into $U'$ and into $T'$: 2-type $A$. So $r$ has the colour $1$ and its successors have exactly the 2-types $A$ and $B$. **Q.E.D.**

## Proof of the theorem

Let $n=n^*_s$, $u=n2^{-s}$, $\theta=u/s$, $\delta=\sqrt{2\ln s/s}$; so $2+\delta\le\theta\le2+\delta+2^{-s}$. Put $\beta=1-2^{-s-1}$. Let $Y$ be the number of pairs with $E_\tau$ and $Y^*\le Y$ the number of those with $E_\tau\cap G_\tau$. As in Theorem 207, $P(Y^*>0)\ge E[Y]^2P(G_\tau\mid E_\tau)^2/E[Y^2]$.

**The first moment.** $A$, $R$, $L$ concern $s^2+2s+1$ arrows, and $B$, for each of the $n-s-1$ points $v\notin D\cup\{r\}$, the arrow $r\to v$ and the $s$ arrows from $v$ into $D$; all different. So $P(E_\tau)=2^{-s^2-2s-1}\beta^{n-s-1}$ and

$$E[Y]=\binom ns(n-s)2^{-s^2-2s-1}\beta^{n-s-1}\ \ge\ (1-o(1))\,\frac{(e\theta)^s}{\sqrt{2\pi s}}\cdot\frac{u^2}{2n}\cdot e^{-u/2}=(1-o(1))\,\frac{\theta\sqrt s}{2\sqrt{2\pi}}\,e^{s\,g(\theta)},\qquad g(\theta)=1+\ln\frac\theta2-\frac\theta2$$

($\binom ns\ge(1-s^2/n)n^s/s!$, Stirling, $\beta^n\ge(1-o(1))e^{-u/2}$, and $n=\theta s2^s$). As $\ln(1+x)\ge x-x^2/2$: $g(2+\delta)\ge-\delta^2/8$, so $s\,g(\theta)\ge-\frac14\ln s-o(1)$ and

$$E[Y]\ge(1-o(1))\,\frac{s^{1/4}}{\sqrt{2\pi}}\to\infty .$$

**The second moment.** Let $\tau,\tau'$ be pairs with $|D\cap D'|=i$. If $r\in D'$, then $L$ contradicts $A'$; so $P(E_\tau\cap E_{\tau'})=0$ unless $r\notin D'$ and $r'\notin D$. Assume this, and put $W=D\cup D'\cup\{r,r'\}$.

*A general bound.* The arrows prescribed by $A,A',R,R',L,L'$ have both ends in $W$; their number is $2s^2-i^2+4s+2$ if $r\ne r'$ and $2s^2-i^2+4s-2i+1$ if $r=r'$. The conditions of $B,B'$ for $v\notin W$ concern other arrows, and as in Theorem 207 ($r,r'$ in the place of $w,w'$) such a $v$ violates neither with a probability $\gamma_i\le\beta^2(1+2^{-2s+i})$, $\gamma_i\ge\beta^2$. So

$$\frac{P(E_\tau\cap E_{\tau'})}{P(E_\tau)^2}\le\lambda\,2^{i^2}\exp\big(u2^{-(s-i)}\big)\beta^{-4s-4},\qquad\lambda=1\ (r\ne r'),\quad\lambda=2^{2i+1}\ (r=r').$$

*$i\le i_0:=s-\lceil2\log s\rceil$.* Then $u2^{-(s-i)}\le u/s^2$. Given $D,D'$, $r=r'$ has probability at most $1/(n-s)$. With $\pi_i=P(|D\cap D'|=i)$ for independent uniform sets, $\pi_0\le1$ and $\pi_i2^{i^2}\le u^{-i}$ for $1\le i\le i_0$ (Theorem 207; this uses $2^i\le2^s/s^2$ only):

$$\sum_{i\le i_0}\pi_i2^{i^2}E[\lambda]\le1+\frac2u+\sum_{i\ge0}\Big(\frac4u\Big)^i\frac2{n-s}=1+O\Big(\frac1s\Big),$$

and the factor $\exp(u/s^2)\beta^{-4s-4}$ is $1+O(1/s)$ as well.

*$i>i_0$.* Write $i=s-l$, $0\le l<\lceil2\log s\rceil$. Fix $\tau$ and let $\Sigma=\sum_{\tau'}P(E_\tau\cap E_{\tau'})/P(E_\tau)$ over the $\tau'$ with $|D\cap D'|>i_0$; these pairs contribute $\Sigma/E[Y]$ to $E[Y^2]/E[Y]^2$. Drop $B'$, and the conditions of $B$ for $v\in D'\cup\{r'\}$. Then $P(E_\tau\cap E_{\tau'})/P(E_\tau)\le\beta^{-s-1}2^{-N}$, where $N$ is the number of the arrows prescribed by $A',R',L'$ and not by $A,R,L$: $N=s^2-i^2+2l=2sl-l^2+2l$ if $r'=r$, and $N=s^2-i^2+2s+1$ if $r'\ne r$. There are at most $(sn)^l/l!$ sets $D'$ for a given $l$, and $(sn)^l2^{-2sl+l^2}\le b^l$ with $b=2s^3u^2/n\to0$ (as $2^l\le2s^2$). So

$$\Sigma\le\beta^{-s-1}\Big(\sum_{l\ge0}b^l2^{-2l}+n2^{-2s-1}\sum_{l\ge0}b^l\Big)=1+o(1),$$

the term $1$ being $\tau'=\tau$. Hence

$$\frac{E[Y^2]}{E[Y]^2}\le1+O\Big(\frac1s\Big)+\frac{1+o(1)}{E[Y]}=1+O(s^{-1/4}).$$

**The conditions $G$, given $E$.** Condition on $E_\tau$. For each $v\notin D\cup\{r\}$ the arrow $r\to v$ and the $s$ arrows from $v$ into $D$ are uniform on the $2^{s+1}-1$ combinations other than "$r\to v$ and none into $D$", independently; all other arrows that are not fixed are independent fair coins.

- *$|U'|$.* A point $v\notin D\cup\{r\}$ is in $U'$ iff no point of $D$ has an arrow to it and $r\not\to v$: probability $q=2^{-s}\cdot\frac{2^s}{2^{s+1}-1}$, independently. So $|U'|-1$ is binomial with mean $\mu=(n-s-1)q$, and $s+\frac12\delta s-1\le\mu\le s(1+\delta)$ for large $s$; note $\frac12\delta s=\sqrt{s\ln s/2}$. By Chernoff's bound $P(X\le\mu-x)\le e^{-x^2/(2\mu)}$ with $x=\frac12\delta s-2\log s-1$: here $x^2=\frac12s\ln s\,(1-\eta)^2$ with $\eta=O(\log s/\sqrt{s\ln s})$, so $x^2/(2\mu)\ge\frac14\ln s\,(1-\eta)^2/(1+\delta)=\frac14\ln s-o(1)$. Hence $|U'|\ge s+2\log s$ (even $+1$) outside an event of probability $(1+o(1))s^{-1/4}$.
- *(g1).* $r\in U'$ has its loop. For $v\notin D$, $v\ne r$, the arrows from $v$ to the points of $U'$ are fair coins given $U'$ (which depends on the arrows from $D$ and from $r$). So (g1) fails with probability at most $n2^{-s-2\log s}=u/s^2$ when $|U'|\ge s+2\log s$.
- *(g2).* As in Theorem 211: at most $n2^{-n/2}+0.51^{\,n-s-2u}+s2^{-(n-s-1)}$ when $|U|\le2u$, which fails with probability $e^{-u/3}(1+o(1))$.

So $P(\neg G_\tau\mid E_\tau)=O(s^{-1/4})$, and $P(Y^*>0)\ge(1-O(s^{-1/4}))^2/(1+O(s^{-1/4}))=1-O(s^{-1/4})$. **Q.E.D.**

*Proof of the corollary.* (a) A frame validates $\varphi_{T_2}$ iff no point has the type $T_2$ under any valuation. (b) $ML^{d}$ by Theorem 209(d); not $ML^{as}$ by (a). **Q.E.D.**

## Remarks

- **Why the shift $\sqrt{2\ln s/s}$.** At $\theta=2$ exactly the expected number of pairs is about $0.4\sqrt s$ ($\sqrt s/\sqrt{2\pi}$), the largest possible, but $U'$ has $s$ points on average, and the $n/2$ successors of $r$ must all have an arrow into it, which needs $|U'|\ge s+\log s$: at $\theta=2$ this holds with a probability of about $\frac12$ (a heuristic). A little above $2$ the set $U'$ is larger by $\frac12\delta s$, many standard deviations ($\sqrt s$) if $\delta\sqrt s\to\infty$, while the expected number of pairs falls to $s^{1/2}e^{-\delta^2s/8}$. With $\delta^2s=2\ln s$ both errors are about $s^{-1/4}$. This is very slow: the bounds of the proof give a probability above $\frac12$ only for $s$ of about $10^4$, that is, $n$ of about $2^{10000}$.
- **The second moment is easy here**, unlike the first: two pairs with the same $r$ and nearly the same set, or the same set and another point, are rare, and exchanging $r$ with a point of $D$ is impossible because of the loop. The whole difficulty of $T_2$ is that the expected number is at most about $\sqrt s$, and that only in the window.
- **Oscillation.** $P_n(\varphi_{T_2})$ is close to $1$ for most $n$ and falls to $0$ near $n=2s2^s$, once for each $s$. The widths of these windows are not determined here: Theorem 209 shows probability $\to1$ outside $|\theta-2|<8\sqrt{\ln s/s}$, and this theorem probability $\to0$ at one point of each window.
- **Earlier examples of non-convergence, and depth.** Le Bars (2002) gave a modal formula whose validity on random frames has no limiting probability, and the oscillating frames of this work give formulae $\chi_{\mathcal F}$ without a limit ([Corollary 74](074-oscillating-at-half.md)); the $\chi_{\mathcal F}$ use several variables (we have not seen Le Bars's formula). $\varphi_{T_2}$ has one variable and depth 3. Depth 3 is least possible: a formula of modal depth at most 2, in any number of variables, has the limit $1$ if it is in $ML^r$ ($ML^r\subseteq ML^{as}$, [Proposition 203](203-between-two-logics.md)) and the limit $0$ otherwise, because a refutation on a finite frame with a central point can be copied onto an anchor frame, which is present ([Proposition 205](205-depth-two.md)(a), for every $p$). So the zero-one law holds for the formulae of depth at most 2 and fails at depth 3 already with one variable (at $p=\frac12$).
- **Frames.** By the corollary of Theorem 209 a frame that realises $T_2$ is not present. Whether one of them is not absent (it would then have no limiting probability) is the question of a finite frame of $ML^{as}$ that refutes $\varphi_{T_2}$; the frame with sixteen points read off from the configuration of this proof is one: [Theorem 214](214-an-oscillating-frame-for-the-critical-type.md).
- **Parametrised.** (*Added 30 December 2026:* [Theorem 247](247-the-two-block-criterion-at-margin-zero.md) does the window argument of this theorem for the schemes of Theorems 240, 242 and 245 at a tangent zero, with the order $k^a$ decided exactly: 652 more types realised in windows around $\theta^*k2^k$, among them $\tau_\gamma=(1,\{X,\Gamma\})$, a sibling of $T_2$ with order $\sqrt k$. Without an upper bound at polylogarithmic precision, membership of their formulae in $ML^d$ is open, unlike $T_2$'s.)

## Check

- [`scripts/thm213_check.py`](../scripts/thm213_check.py) (standard library): Lemma 1 on all pairs with $E$ and $G$ in random frames with 9, 11 and 14 points and $s=1,2$ (89 pairs; types computed from the definition); for $s=20,\dots,10^6$ the size $n^*_s$, $E[Y]$ in its asymptotic form (for example $4.21$ at $s=10^4$, against $s^{1/4}/\sqrt{2\pi}=3.99$), the bound for $E[Y^2]/E[Y]^2-1$, the bound for $P(\neg G\mid E)$ (its main term, the one for $|U'|$, with the deviation $\frac12\delta s-2\log s$), and the resulting lower bound for the probability: $0.18$ at $s=10^3$, $0.55$ at $10^4$, $0.76$ at $10^5$, $0.86$ at $10^6$. Nothing can be simulated at such sizes. (At small sizes $T_2$ is realised in most frames anyway: 94 of 100 with 18 points, by the exhaustive search of the referee of Theorem 209; the bound of Theorem 209 is above 1 for all $n$ below about $2^{39}$.)
- Checked by a second AI session, not reviewed by a person. Verdict: correct, minor corrections (made: a constant in a remark, $0.4\sqrt s$ for $0.8\sqrt s$; an unsupported clause about Le Bars's formula; wording of the Check section); no gap in the theorem or the corollary. The referee re-derived every step, in particular the count of the correlated pairs (none missing: the exchange of $r$ with a point of $D$ has probability exactly $0$ because of the loop; with exact $\pi_i$ the range $i\le i_0$ contributes $1+1.4\cdot10^{-13}$ at $s=50$ and $\Sigma-1$ is $7\cdot10^{-9}$). Its own numbers: $E[Y]$ with the true ceiling and exact powers, $1.1988$, $1.6119$, $2.5341$, $4.2093$, $7.2524$ for $s=20,10^2,10^3,10^4,10^5$, equal to the script's to all printed digits; a Monte Carlo of the mean of $Y$ at 8, 12 and 16 points; Lemma 1 on 720 pairs with $E$ and $G$ in frames with 8 to 30 points; $n^*_s\in W$ and the bound of Theorem 209(b) at $n^*_s$ is about $2E[Y]$, as it must be; the remark on depth follows from Proposition 205(a) for every $p$. Not checked: Le Bars's paper.
- *Lean: verified (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S213.S213_realised`, `S213_no_limit`, `S213_MLd`, `S213_notMem_MLas` (`Maths/Statements/S213.lean`, `Maths/Random/S213*.lean`), at p = 1/2, the limit only. **Not verified:** the rate 1 − O(s^(−1/4)), the sizes ⌈2.8k2^k⌉ (only density 0). No error found. Only the standard axioms; the Lean statement was read by the author.
