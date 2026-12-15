# Theorem 207: Random frames almost surely realise the type $t$; a formula of depth 3 with one variable that is valid on every known finite frame of $ML^{as}$ and not in $ML^{as}$

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. Makes the observation of [Proposition 206](206-one-variable-depth-three.md)(d) a theorem. [Index and notation](README.md).*

Let $p=\frac12$. A random frame $\mathcal G$ has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $\frac12$. Logarithms are to base 2. The 1-types $g_0,g_1,d_1$ and the 3-type $t$ are as in Proposition 206: under a valuation of one variable (colour $1$ where it is true), $g_c$ is "colour $c$, sees both colours", $d_1$ is "colour $1$, sees only colour $0$", and a point $w$ has the type $t$ if it has the colour $1$, has a successor, and every successor of $w$ has the colour $0$ and the 1-types of its successors are exactly $g_0,g_1,d_1$. $\varphi_t$ is the formula of depth 3 in one variable that holds at a point iff the point does not have the type $t$.

**Theorem 207.** The probability that $\mathcal G$ has a valuation and a point with the type $t$ tends to $1$.

**Corollary.** $P_n(\varphi_t)\to0$; so $\varphi_t\notin ML^{as}$, and $\varphi_t$ belongs to none of the logics $ML^{d}$, $ML^{as}_A$. By Proposition 206(d), $\varphi_t$ is valid on every anchor frame, and on every frame with a central point and at most six points that is not absent. Hence: if $ML^{as}$ has the finite frame property ($ML^{as}=\Lambda$, [Proposition 203](203-between-two-logics.md)), there is a finite frame with a central point that is not absent, has at least seven points, is not an anchor frame, and has a valuation and a point with the type $t$.

## The configuration

For a set $S$ of points and $w\in S$ let $D_{S,w}$ be the event:

- ($A_S$) no point of $S$ has an arrow to a point of $S$ (loops included);
- ($B_{S,w}$) there is no point $v\notin S$ such that $w\to v$ and $v$ has no arrow into $S$.

Let $U$ be the set of the points outside $S$ that receive no arrow from $S$, and $T$ the set of the other points outside $S$. Let $G_{S,w}$ be the event:

- (g1) every point outside $S$ has an arrow into $U$;
- (g2) every point has an arrow into $T$.

**Lemma 1.** *On $D_{S,w}\cap G_{S,w}$ the point $w$ has the type $t$ under the valuation that is true exactly on $S\cup U$.*

*Proof.* A point of $T$ has the colour $0$, an arrow into $T$ (g2) and an arrow into $U$ (g1): type $g_0$. A point of $S$ has the colour $1$; its successors lie in $T$ (not in $S$ by $A_S$, not in $U$ by the definition of $U$), and it has one (g2): type $d_1$. A point of $U$ has the colour $1$, an arrow into $U$ (g1) and into $T$ (g2): type $g_1$. The successors of $w$ lie in $T$; there is one; and such a successor $v$ has the colour $0$, an arrow into $T$ (g2), into $U$ (g1) and into $S$ ($B_{S,w}$), so the 1-types of its successors are exactly $g_0,g_1,d_1$. **Q.E.D.**

## Proof of the theorem

**Parameters.** Let $k$ be the largest integer with $n2^{-k}\ge2.6k$, and $u=n2^{-k}$, $\theta=u/k$. Then $\theta\ge2.6$, and $n2^{-(k+1)}<2.6(k+1)$ gives $\theta<5.2(k+1)/k\le5.3$ for $k\ge52$. As $n\to\infty$, $k\to\infty$, $k\le\log n$ and $u\le5.3k$. Put $\beta=1-2^{-k-1}$ and $M=\binom nk2^{-k^2}$.

Let $Y$ be the number of pairs $(S,w)$, $|S|=k$, $w\in S$, for which $D_{S,w}$ holds, and $Y^*$ the number of those for which $D_{S,w}\cap G_{S,w}$ holds. By Lemma 1 it suffices to show $P(Y^*>0)\to1$. Since $Y^*\le Y$, the Cauchy-Schwarz inequality gives

$$P(Y^*>0)\ \ge\ \frac{E[Y^*]^2}{E[Y^{*2}]}\ \ge\ \frac{E[Y]^2}{E[Y^2]}\cdot P(G_{S,w}\mid D_{S,w})^2$$

(the conditional probability is the same for every pair). So it suffices to show (1) $E[Y^2]\le(1+o(1))E[Y]^2$ and (2) $P(G_{S,w}\mid D_{S,w})\to1$.

**The first moment.** $A_S$ concerns the $k^2$ arrows inside $S$. For $v\notin S$ the condition of $B_{S,w}$ concerns the arrow $w\to v$ and the $k$ arrows from $v$ into $S$ and fails with probability $2^{-k-1}$; for different $v$ these are different arrows, none inside $S$. So $P(D_{S,w})=2^{-k^2}\beta^{n-k}$ and $E[Y]=kM\beta^{n-k}$. Now $\binom nk\ge(n-k)^k/k!$ and $k!\le e\sqrt k(k/e)^k$, so $M\ge(1-k/n)^k(e\theta)^k/(e\sqrt k)$; and $\beta^{n-k}\ge\exp(-(n-k)2^{-k-1}(1+2^{-k}))\ge e^{-u/2}(1-o(1))$. Hence

$$\frac{E[Y]}k=M\beta^{n-k}\ \ge\ (1-o(1))\frac{\exp\big(k(1+\ln\theta-\theta/2)\big)}{e\sqrt k}\ \ge\ (1-o(1))\frac{e^{0.017k}}{e\sqrt k}\ \to\infty ,$$

because $f(\theta)=1+\ln\theta-\theta/2$ is concave with $f(2.6)>0.65$ and $f(5.3)>0.017$.

**The second moment.** Let $(S,w)$, $(S',w')$ be two pairs with $|S\cap S'|=i$. If $S$ and $S'$ are chosen independently and uniformly among the $k$-sets, $|S\cap S'|=i$ has the probability $\pi_i=\binom ki\binom{n-k}{k-i}/\binom nk$, and $\pi_i\le\binom ki(k/n)^i$ (a given $i$-set lies in $S'$ with probability at most $(k/n)^i$). So $E[Y^2]/E[Y]^2\le\sum_{i=0}^k\pi_i\rho_i$, where $\rho_i$ is the largest value of $P(D_{S,w}\cap D_{S',w'})/P(D_{S,w})^2$ over the pairs with $|S\cap S'|=i$. Put $i_0=k-\lceil2\log k\rceil$.

*A bound for every $i$.* Drop from $B_{S,w}$ and $B_{S',w'}$ the conditions for the points $v\in S\cup S'$. What is left concerns, for each of the $n-2k+i$ points $v\notin S\cup S'$, the arrows $w\to v$, $w'\to v$ and the arrows from $v$ into $S\cup S'$; these are independent of the arrows inside $S$ and inside $S'$, of which $2k^2-i^2$ must be absent. The point $v$ violates neither condition with probability $\gamma_i=1-2^{-k}+2^{-2k+i-2}$ if $w\ne w'$ (each violation has probability $2^{-k-1}$, both together $\frac14\cdot2^{-(2k-i)}$) and $1-2^{-k}+2^{-2k+i-1}$ if $w=w'$ (the violation of at least one has probability $\frac12(2\cdot2^{-k}-2^{-(2k-i)})$). In both cases $\gamma_i\le\beta^2+2^{-2k+i-1}$, so $\gamma_i/\beta^2\le1+2^{-2k+i}$ ($\beta^2\ge\frac12$); and $\gamma_i\ge\beta^2$, as $\beta^2=1-2^{-k}+2^{-2k-2}$. Hence

$$\rho_i\le\frac{2^{-2k^2+i^2}\gamma_i^{\,n-2k+i}}{2^{-2k^2}\beta^{2(n-k)}}\le2^{i^2}\Big(\frac{\gamma_i}{\beta^2}\Big)^{n}\beta^{-2k}\le2^{i^2}\exp\big(u2^{-(k-i)}\big)\,(1+o(1)),$$

as $n2^{-2k+i}=u2^{-(k-i)}$ and $\beta^{-2k}\le\exp(2k2^{-k})$.

*$i\le i_0$.* Then $u2^{-(k-i)}\le u/k^2\le5.3/k$, so $\rho_i\le(1+o(1))2^{i^2}$ uniformly. $\pi_0\le1$, and for $1\le i\le i_0$, $\pi_i2^{i^2}\le\binom ki(k2^i/n)^i\le(k^22^i/n)^i\le(2^k/n)^i=u^{-i}$, because $2^i\le2^k/k^2$. So $\sum_{i\le i_0}\pi_i\rho_i\le(1+o(1))(1+2/u)=1+o(1)$.

*$i>i_0$.* Write $i=k-l$, $0\le l<\lceil2\log k\rceil$. Drop $B_{S',w'}$ altogether and the conditions of $B_{S,w}$ for $v\in S'$: $P(D_{S,w}\cap D_{S',w'})\le2^{-2k^2+i^2}\beta^{n-2k+i}$, so $\rho_i\le2^{i^2}\beta^{-n}$. With $\pi_i\le\binom kl n^l/(l!\binom nk)$ and $2^{i^2}=2^{k^2}2^{-2kl+l^2}$:

$$\pi_i\rho_i\le\frac{\beta^{-n}}M\cdot\binom kl\frac{(n2^{-2k})^l2^{l^2}}{l!}\le\frac{\beta^{-n}}M\Big(k\cdot\frac{u^2}n\cdot2k^2\Big)^l ,$$

using $2^l\le2k^2$. The bracket tends to $0$ (it is at most $57k^5/n$ and $k\le\log n$), so $\sum_{i>i_0}\pi_i\rho_i\le(1+o(1))\beta^{-n}/M=(1+o(1))\,k\beta^{-k}/E[Y]\to0$ by the first moment.

Together $E[Y^2]/E[Y]^2\le1+o(1)$, which is (1).

**The conditions $G$, given $D$.** Fix $(S,w)$ and condition on $D_{S,w}$. The event $D_{S,w}$ is the intersection of $A_S$ and of one event for each $v\notin S$, about the arrows $w\to v$ and $v\to S$; so under the condition the arrows not inside $S$ are still independent between different $v$, and all arrows other than those inside $S$, from $w$ to the outside and from the outside into $S$ are fair coins.

- *$|U|$.* A point $v\notin S$ lies in $U$ iff no point of $S$ has an arrow to it. Then in particular $w\not\to v$ and the condition of $B_{S,w}$ for $v$ holds; so $P(v\in U\mid D_{S,w})=2^{-k}/\beta\ge2^{-k}$, independently for different $v$. So $|U|$ dominates a binomial variable with mean $(n-k)2^{-k}\ge2.59k$, and $P(|U|<1.2k)\le e^{-0.37k}$ (Chernoff: $P(X\le(1-\delta)\mu)\le e^{-\delta^2\mu/2}$ with $\delta=0.536$). In the same way $|U|\le2u$ and so $|T|\ge n/2$ outside an event of probability $e^{-u/3}(1+o(1))$ (the mean of $|U|$ is $(n-k)2^{-k}/\beta$).
- *(g1).* The arrows from the points outside $S$ to the points of $U$ are neither inside $S$, nor from $w$, nor into $S$: they are fair coins, also given $U$ (which depends on the arrows from $S$ only). So given $|U|\ge1.2k$, (g1) fails with probability at most $n2^{-1.2k}=u2^{-0.2k}\to0$.
- *(g2).* For $v\notin S$ the arrows from $v$ into $T$ are fair coins given $T$: $v$ has none with probability $2^{-|T|}$. A point $s\in S$ has all its arrows to the outside into $T$; for $s\ne w$ they are fair coins, and for $w$ each arrow $w\to v$ is absent with probability at most $1/(2\beta)\le0.51$ under the condition, independently. So (g2) fails for some point outside $S$ with probability at most $n2^{-n/2}$ given $|T|\ge n/2$, and for some point of $S$ with probability at most $k\,0.51^{\,n-k}$ (this needs nothing about $T$).

So $P(\neg G_{S,w}\mid D_{S,w})\le P(|U|<1.2k)+P(|T|<n/2)+u2^{-0.2k}+n2^{-n/2}+k\,0.51^{\,n-k}\to0$, which is (2). **Q.E.D.**

*Proof of the corollary.* A frame on which some point has the type $t$ under some valuation refutes $\varphi_t$; so $P_n(\varphi_t)\to0$, and $\varphi_t$ is in no logic of formulae that are valid with probability tending to $1$ along some infinite set of sizes. The rest is Proposition 206(d) with the definition of $\Lambda$. **Q.E.D.**

## Remarks

- **What is proved and what is not.** The theorem removes the condition "if the observation holds" from Proposition 206(d): $\varphi_t$ is not in $ML^{as}$. It does not decide whether $ML^{as}$ has the finite frame property. That now depends only on whether some finite frame with a central point that is not absent realises $t$. Such a frame must have at least seven points and cannot be an anchor frame. (*Added 11 December 2026:* [Theorem 208](208-a-frame-that-realises-t.md) gives one: the frame $\mathcal F_t$ is present and $t$ is realised on a present image of it with seven points.)
- **Where a frame might come from.** In the configuration of the proof the points fall into $w$, the rest of $S$, $U$ and $T$, and further by their arrows to and from $w$ and into $S\setminus\{w\}$. With $u\ge2.6k$ the classes inside $U$ and $T$ have more than $(1+\varepsilon)\log n$ points or linearly many (the classes $\{w\}$ and $S\setminus\{w\}$ are small, and the arrows to them are part of the description of the classes), so one expects that for suitable $(S,w)$ every point has an arrow into each class it should; the classes would then be a p-morphism onto a frame with ten non-central points (Proposition 206, remarks). That frame is the natural candidate. Proving that it is present needs a count of pairs $(S,w)$ with all these further conditions, which is a stronger statement than the theorem.
- **Other $p$.** The proof uses $p=\frac12$ in the numbers only. For general $p$ the first moment is of order $\exp(k(1+\ln\theta-p\theta))$ with $u=nq^k=\theta k$, and $|U|$ has mean $u$, which must exceed $\log_{1/q}n\approx k$ by a factor; so $\theta>1$ and $1+\ln\theta>p\theta$ must hold for $\theta$ in an interval of ratio $1/q$. We have not worked out the range of $p$.
- **Why the pairs are counted with the conditions $G$ folded in.** The number of pairs with $D$ is a power of $n$, and $G$ fails for a given pair with a probability that is only a smaller power of $n$; so a union bound over the pairs with $D$ is not available for all $n$ (it fails when $\theta$ is near $2.6$, and $\theta$ ranges over an interval of ratio 2), and neither is a fixed $w$ (for a fixed $w$ the expected number of sets $S$ tends to $0$). The inequality $P(Y^*>0)\ge E[Y^*]^2/E[Y^{*2}]$ with $Y^*\le Y$ avoids both.

## Check

- [`scripts/thm207_check.py`](../scripts/thm207_check.py) (standard library): for $n=2^{20},\dots,2^{1000}$ the values of $k$, $\theta$, $E[Y]$ and the two parts of the bound on $E[Y^2]/E[Y]^2-1$ for $i\ge1$, summed term by term with the inequalities of the proof (the term $i=0$ is at most $\beta^{-2k}$, printed as "slack" with the cruder bound of the text) (for $n=2^{60}$: $k=52$, $\theta=4.92$, $E[Y]=2^{11.5}$, the parts $2^{-47.6}$ and $2^{-5.8}$; for $n=2^{1000}$: $2^{-979}$ and $2^{-491}$); the function $f$ on $[2.6,5.3]$; and Lemma 1 on 215 configurations found in small random frames. The search of [`scripts/prop206_check.py`](../scripts/prop206_check.py) finds $t$ in 20 of 20 random frames with 150 points.
- Checked by a second AI session, not reviewed by a person. Verdict: correct; minor corrections (made), none a gap. The referee recomputed $P(D)$, $\gamma_i$ in both cases, the two ranges of the overlap and the conditional law given $D$, and confirmed that every way two pairs can overlap is covered. Its own numbers: the bound on $E[Y^2]/E[Y]^2-1$ with exact $\pi_i$, $\gamma_i$ is $1.9\cdot10^{-2}$ at $n=2^{60}$, $10^{-24}$ at $2^{100}$ and $10^{-148}$ at $2^{1000}$ (the constants need $k\ge52$; for $n\le2^{20}$ the bounds are weak). Its simulation, with its own enumeration of the pairs: the sample mean of $Y$ agrees with the formula ($4.74$ against $4.76$ at $n=64$, $k=3$; $44.4$ against $46.9$ at $n=1024$, $k=6$), the sample ratio $E[Y^2]/E[Y]^2$ falls from $1.71$ to $1.05$, $Y^*>0$ in 81% of the frames at $n=64$, 93% at 256 and all at 512 and 1,024, and in about 6,000 pairs with $D$ and $G$ the point $w$ had the type $t$ every time.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S207.S207_realised`, `S207_notMem_MLas`, `S207_notMem_MLd`, `S207_notMem_MLasA` (`Maths/Statements/S207.lean`, `Maths/Random/S207*.lean`), at p = 1/2, the limit only; P(D) = 2^(−k²)β^(n−k) exactly; Chebyshev instead of Chernoff. **Not formalised:** the parts of the corollary resting on Proposition 206(d). No error found. Only the standard axioms; the Lean statement was read by the author.
