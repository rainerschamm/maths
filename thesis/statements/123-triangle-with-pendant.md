# Theorem 123: A triangle of absent arrows with a hosted point (classes 20839933, 20840189, 20840317)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

The three classes have all loops, and five absent arrows: 43, 53, 54, 12 and one more. Write $a=y_3$, $b=y_4$, $c=y_5$, $t=y_2$, $v=y_1$, and $X,Y,W,T,V$ for their clusters. The arrows $b\to a$, $c\to a$, $c\to b$ are absent (a triangle that is not a cycle), $v\to t$ is absent, and $t$ has no arrow to one point of the triangle:

| Case | Class | the fifth absent arrow | by [Lemma 38](038-set-equations.md) a partition is a cover with |
|---|---|---|---|
| A | 20839933 | 25: $t\to c$ | $Z(X)=Y\cup W$, $Z(Y)=W$, $Z(W)=T$ |
| B | 20840189 | 24: $t\to b$ | $Z(X)=Y\cup W$, $Z(Y)=W\cup T$, $Z(W)=\emptyset$ |
| C | 20840317 | 23: $t\to a$ | $Z(X)=Y\cup W\cup T$, $Z(Y)=W$, $Z(W)=\emptyset$ |

and $Z(T)=V$, $Z(V)=Z(A)=\emptyset$ in all three.

**Theorem 123.** For $p=\tfrac12$, the classes 20839933, 20840189 and 20840317 are present.

The proof is a second moment of the kind of [Theorem 121](121-three-cycle-with-pendant.md). Three sets, $X$, $Y$, $W$, have about $L$ points; $T$ has $0.9L$, so that $V=Z(T)$ is large. Unlike in Theorems 79 and 121, no single set determines the others; that is not needed, because the triangle cannot be mapped onto itself in any other way than the identity, and for the configurations close to a given one the count of the arrows that cost (as in Theorem 121) is enough.

Throughout $L=\log_2n$, $M=L+1$; "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants. Some letters are used twice, with the meaning clear from the place: $A$, $B$, $C$ are the cases, and in step 2 $A$ and $B$ are numbers of new points and in step 3 $A$ is the central cluster; $W$ is a cluster and $W''$, $W$ in the last line are numbers of configurations; $a$ is a point of the frame and, in step 2, the sum of the cells. For a size $k$ write $u(k)=n2^{-k}$.

### Sizes and configurations

Let $k_T=\lfloor0.9L\rfloor$ and choose $k_X,k_Y,k_W$ as follows ("the integer for the bound $\beta$" means the smallest integer $k$ with $u(k)\le\beta L$; then $\frac12\beta L<u(k)\le\beta L$):

| Case | $k_X$ | $k_Y$ | $k_W$ |
|---|---|---|---|
| A | the integer for $2.05$ | the integer for $\sqrt2$ | $k_X$ |
| B | the integer for $\sqrt2$ | the integer for $1.9\sqrt2$ | $k_X$ |
| C | the integer for $2.9\sqrt2$ | the integer for $\sqrt2$ | $k_Y$ |

Write $\xi=u(k_X)$, $\eta=u(k_Y)$, $\varpi=u(k_W)$. In every case the three sizes lie between $L-\log_2L-3$ and $L$, $k_T\le M$, and $2^{-k_X},2^{-k_Y},2^{-k_W}\le5L/n$.

A **configuration** is a tuple $\omega=(X,Y,W,T)$ of disjoint sets with these sizes; $\mathcal U$ is their union, and $O$ the set of the other points. Let $J$ be the set that $T$ sends no arrow into: $J=W$, $Y$, $X$ in cases A, B, C. $G_\omega$ is the event that

- (f) there is no arrow from $Y$ to $X$, from $W$ to $X$, from $W$ to $Y$, or from $T$ to $J$;
- (d) for each of the sets $P=X,Y,W$: every point outside $\mathcal N(P)$ sends an arrow into $P$, where $\mathcal N(P)$ is the union of the sets with a forbidden pair into $P$. So $\mathcal N(X)=Y\cup W$, $\mathcal N(Y)=W$, $\mathcal N(W)=\emptyset$, with $T$ added to $\mathcal N(J)$.

All these arrows end in $X$, $Y$ or $W$, and sorting them by the set in which they end gives

$$
\pi:=P(G_\omega)=2^{-F}\prod_{P\in\{X,Y,W\}}(1-2^{-|P|})^{\,n-|\mathcal N(P)|},\qquad F=k_X(k_Y+k_W)+k_Yk_W+k_T|J| .
$$

Let $W''$ be the number of configurations for which $G_\omega$ holds; $E[W'']=N\pi$ with $N=\dfrac{n!}{k_X!\,k_Y!\,k_W!\,k_T!\,(n-|\mathcal U|)!}$.

**$X$, $Y$, $W$ determine $T$.** If $G_\omega$ holds, then $Z(P)=\mathcal N(P)$ for $P=X,Y,W$, by (f) and (d). So $T=Z(J)\setminus(X\cup Y\cup W)$.

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{0.9L}$, $e^{L}$, $e^{0.4L}$ in cases A, B, C, for large $n$.

$N\ge\frac12n^{|\mathcal U|}/(k_X!k_Y!k_W!k_T!)$ and $(1-x)^{n}\ge\frac12e^{-nx}$ for $x\le5L/n$, so

$$
E[W'']\ge C_0\,\frac{n^{k_X+k_Y+k_W+k_T}\,2^{-F}}{k_X!\,k_Y!\,k_W!\,k_T!}\;e^{-\xi-\eta-\varpi}.
$$

The powers are regrouped with $n^{k}2^{-k_Pk}=u(k_P)^{k}$. Below $\phi(z)=1-z+\ln z\le0$; a factor $\dfrac{u^{m}e^{-u}}{m!}$ with $m$ within $O(\log L)$ of $\mu L$ and $u=z\mu L$ is at least $L^{-C_1}e^{\mu L\phi(z)}$ (as in Theorem 79), and a binomial or multinomial coefficient whose parts are within $O(\log L)$ of $\mu_iL$ is at least $L^{-C_1}$ times the exponential of $L$ times its entropy expression.

*Case A* ($k_W=k_X$, so $\varpi=\xi$ and $n^{k_X}2^{-k_Yk_W}=\eta^{k_W}$):

$$
E[W'']\ge C_0\cdot\frac{\xi^{k_Y+k_W}e^{-\xi}}{(k_Y+k_W)!}\binom{k_Y+k_W}{k_Y}\cdot\frac{\eta^{k_W}e^{-\eta}}{k_W!}\cdot\frac{\xi^{k_T}e^{-\xi}}{k_T!}.
$$

With $\xi=\xi'L$, $\xi'\in(1.025,2.05]$: the first and the last factor give the exponent $g_A(\xi')=2.9-2\xi'+2\ln\frac{\xi'}2+0.9\ln\frac{\xi'}{0.9}$, which is concave with $g_A(1.025)=-0.370$ and $g_A(2.05)=-0.410$; the binomial coefficient gives $2\ln2=1.386$; the middle factor at least $\phi(\eta/L)\ge-0.068$ (since $\eta/L\in(\frac1{\sqrt2},\sqrt2]$ and $k_W=L-O(\log L)$). Total: at least $1.386-0.410-0.068=0.908$.

*Case B* ($k_W=k_X$, $\varpi=\xi$; $n^{k_Y+k_W}2^{-k_X(k_Y+k_W)}=\xi^{k_Y+k_W}$ and $n^{k_X+k_T}2^{-k_Y(k_W+k_T)}=\eta^{k_W+k_T}$):

$$
E[W'']\ge C_0\cdot\frac{\xi^{k_Y+k_W}e^{-\xi}}{(k_Y+k_W)!}\binom{k_Y+k_W}{k_Y}\cdot\frac{\eta^{k_W+k_T}e^{-\eta}}{(k_W+k_T)!}\binom{k_W+k_T}{k_W}\cdot e^{-\xi}.
$$

With $\xi'\in(\frac1{\sqrt2},\sqrt2]$: the first factor and $e^{-\xi}$ give $g_B(\xi')=2-2\xi'+2\ln\frac{\xi'}2$, concave, $-1.494$ and $-1.522$ at the ends; the binomial coefficients give $2\ln2+(1.9\ln1.9-0.9\ln0.9)=1.386+1.314$; the factor with $\eta$ gives $1.9\,\phi(z)\ge-0.129$, $z=\eta/(1.9L)\in(\frac1{\sqrt2},\sqrt2]$. Total: at least $2.700-1.522-0.129=1.049$.

*Case C* ($k_Y=k_W$, $\eta=\varpi$; $n^{k_Y+k_W+k_T}2^{-k_X(k_Y+k_W+k_T)}=\xi^{k_Y+k_W+k_T}$ and $n^{k_X}2^{-k_Yk_W}=n^{k_X-k_W}\eta^{k_W}$, where $n^{k_X-k_W}=(\varpi/\xi)^{L}$ and $k_W!/k_X!\ge1$):

$$
E[W'']\ge C_0\cdot\frac{\xi^{m}e^{-\xi}}{m!}\cdot\frac{m!}{k_Y!\,k_W!\,k_T!}\cdot\frac{\eta^{k_W}e^{-\eta}}{k_W!}\cdot\Big(\frac{\varpi}{\xi}\Big)^{L}e^{-\varpi},\qquad m=k_Y+k_W+k_T .
$$

With $z=\xi/(2.9L)$ and $o=\varpi/L=\eta/L$, both in $(\frac1{\sqrt2},\sqrt2]$: the exponent is $2.9\,\phi(z)+(2.9\ln2.9-0.9\ln0.9)+\phi(o)+\ln o-\ln(2.9z)-o$. The multinomial term is $3.182$; $2.9\phi(z)-\ln(2.9z)$ is decreasing in $z$ on the interval and equals $-1.607$ at $z=\sqrt2$; $\phi(o)+\ln o-o=1-2o+2\ln o$ is at least $-1.135$. Total: at least $3.182-1.607-1.135=0.440$.

### Step 2: the second moment of $W''$

$E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$; the pairs with $\omega'=\omega$ contribute $E[W'']$. Number the sets $X,Y,W,T$ by $0,1,2,3$, write $C_i$ and $C'_i$ for set $i$ of $\omega$ and of $\omega'$, $k_i$ for their size, and $x_{ik}=|C_i\cap C'_k|$ for the cells of [Lemma 122](122-coinciding-arrows-triangle.md). Call a pair with $\omega'\ne\omega$

- **close** if $x_{00}$, $x_{11}$ and $x_{22}$ are all larger than $\frac78M$;
- **far** otherwise.

We show that the far pairs contribute at most $(1+o(1))E[W'']^{2}$ and the close pairs at most $n^{-1/2}E[W'']$.

#### The far pairs

This is the argument for the far pairs in Theorem 79 (as restated in Theorem 121), with Lemma 122 in place of Lemma 80.

- *One pair.* Keep the forbidden arrows of both configurations, $2F-\Lambda$ arrows, and for every point $y\notin\mathcal U\cup\mathcal U'$ its requirements for $\omega$ and for $\omega'$ (an arrow into each of the three sets). With $e_0$ the probability of the three requirements, $\pi\ge2^{-F}e_0^{\,n}$; the sum for $P(\neg E_y\wedge\neg E'_y)$ has nine terms, each at most $\frac{5L}n2^{-(|P'|-|P\cap P'|)}$; and $|\mathcal U\cup\mathcal U'|\le8M$. A *large overlap* is $|P\cap P'|>|P'|-2\log_2L$ for some $P\in\{X,Y,W\}$, $P'\in\{X',Y',W'\}$. Then
$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta,\qquad\Delta\le\begin{cases}e^{C_4/L}&\text{without a large overlap}\\ e^{C_4L}&\text{always.}\end{cases}
$$
- *Counting.* For a fixed $\omega$, the number of $\omega'$ with given numbers in the 16 cells, of sum $a$, is at most $(1+o(1))\,N\,(M^{2}/n)^{a}$ (all sets have at most $M$ points).
- *Summing.* If $a=0$: $\Lambda=0$, no large overlap; these pairs contribute at most $(1+o(1))E[W'']^{2}$. If $a\ge1$ and $\Lambda\le\frac34Ma$: at most $2E[W'']^{2}(2M^{2}n^{-1/4})^{a}\Delta$ for each pattern of cells, and a large overlap has more than $L/3$ points, all counted in $a$. If $\Lambda\le Ma-\frac1{16}M^{2}$: at most $2E[W'']^{2}(2M^{2})^{4M}2^{-M^{2}/16}e^{C_4L}\le E[W'']^{2}n^{-L/17}$. With at most $(a+1)^{16}$ patterns for a given $a$, the far pairs with $a\ge1$ contribute $o(E[W'']^{2})$.

#### The close pairs

Let the pair be close. For $i=0,1,2$ put $O_i=C'_i\cap C_i$ (the *old* points of $C'_i$), $N_i=C'_i\setminus C_i$ (its *new* points) and $\nu_i=|N_i|$, $\nu=\nu_0+\nu_1+\nu_2$. Since $k_i\le L$,

$$
\nu_i<\tfrac18M,\qquad|O_i|>\tfrac78M .
$$

A new point is of *kind a* if it lies in $O$ and of *kind u* if it lies in $\mathcal U$; let $A$ and $B$ be their numbers, $\nu=A+B$.

**$\nu\ge1$.** If $\nu=0$ then $X'=X$, $Y'=Y$, $W'=W$, and since these determine the fourth set, $G_\omega\wedge G_{\omega'}$ is impossible for $\omega'\ne\omega$.

**The arrows that cost.** If $G_{\omega'}$ holds, there is no arrow from $C'_1$ to $C'_0$, from $C'_2$ to $C'_0$, or from $C'_2$ to $C'_1$. Each set $C'_i$ occurs in two of these three pairs. For a new point $z\in N_i$ and one of the two pairs, with $C'_p$ the other set of the pair, call the arrows between $z$ and the points of $O_p$, in the direction of the pair, a *family* of $z$; it has more than $\frac78M$ arrows. A family is *free* if none of its arrows is forbidden for $\omega$.

*Every new point of kind a has two free families, and every new point of kind u at least one.* The forbidden arrows of $\omega$ join points of $\mathcal U$, which gives the first statement. For the second, recall that the forbidden arrows of $\omega$ are: from $Y$ and $W$ into $X$; from $W$ into $Y$; from $T$ into $J$.

- $z\in N_0$ (in $X'$, not in $X$). The family of the pair $C'_1\to C'_0$ consists of the arrows from $O_1\subseteq Y$ to $z$. An arrow from $Y$ is forbidden only if it ends in $X$. Free.
- $z\in N_1$ (in $Y'$, not in $Y$). The family of $C'_2\to C'_1$ consists of the arrows from $O_2\subseteq W$ to $z$; they are forbidden only if $z\in X$ (as $z\notin Y$). If $z\in X$, take the family of $C'_1\to C'_0$, the arrows from $z$ to $O_0\subseteq X$: arrows inside $X$ are not forbidden.
- $z\in N_2$ (in $W'$, not in $W$). The family of $C'_2\to C'_0$ consists of the arrows from $z$ to $O_0\subseteq X$; they are forbidden only if $z\in Y$, or $z\in T$ and $J=X$. The family of $C'_2\to C'_1$ consists of the arrows from $z$ to $O_1\subseteq Y$; they are forbidden only if $z\in T$ and $J=Y$ (as $z\notin W$). If $z\in Y$ the second family is free; if $z\in T$, the second is free when $J=X$ and the first when $J\ne X$; otherwise the first is free.

Choose for every new point of kind a its two families and for every new point of kind u one free family; the arrows in them are the *cost arrows*. They are distinct (each has exactly one new point at one end and an old point at the other, and determines the pair), they begin in $U:=\mathcal U\cup X'\cup Y'\cup W'$, none is forbidden for $\omega$, and there are more than

$$
\tfrac78M\,(2A+B)
$$

of them.

**One pair.** Let $G^{-U}_\omega$ be $G_\omega$ without the requirements (d) of the points of $U$; $U$ has at most $7M$ points, so $P(G^{-U}_\omega)\le(1+o(1))\pi$. This event says nothing about an arrow that begins in $U$, unless it is forbidden for $\omega$. So

$$
P(G_\omega\wedge G_{\omega'})\le P\big(G^{-U}_\omega\text{ and no cost arrow is present}\big)\le(1+o(1))\,\pi\,2^{-\frac78M(2A+B)} .
$$

The right side does not depend on $T'$, and for fixed $X',Y',W'$ the events $G_{\omega'}$ with different $T'$ exclude each other. So the sum over $T'$ satisfies the same bound.

**Counting and summing.** Fix $\omega$ and the numbers of new points of each kind in each of the three sets (six numbers). The old points $O_i\subseteq C_i$ can be chosen in at most $\prod\binom{k_i}{\nu_i}\le M^{\nu}$ ways, the new points of kind a in at most $n^{A}$ ways and those of kind u in at most $(4M)^{B}$ ways. So these pairs contribute at most

$$
(1+o(1))\,\pi\,M^{\nu}n^{A}(4M)^{B}\,2^{-\frac78M(2A+B)}\le2\pi\,\big(4M^{2}n^{-3/4}\big)^{A}\big(4M^{2}n^{-7/8}\big)^{B}\le2\pi\,\big(4M^{2}n^{-3/4}\big)^{\nu},
$$

because $n\,2^{-\frac74M}\le n^{-3/4}$ and $2^{-\frac78M}\le n^{-7/8}$. There are at most $(\nu+1)^{6}$ choices of the six numbers with a given $\nu\ge1$. Summing over $\nu$ and then over $\omega$: the close pairs contribute at most $n^{-1/2}E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Step 3: given a good configuration, the rest works with probability near 1

As step 3 of Theorem 121. Fix $\omega$ and condition on $G_\omega$, which involves only arrows that end in $X$, $Y$ or $W$.

- Every point of $\mathcal U$ sends an arrow into $T$, except with probability $4M\,2^{-k_T}\le8Mn^{-0.9}$.
- Let $V$ be the set of points of $O$ that send no arrow into $T$, and $A$ the set of the others. $|V|\ge n^{0.09}$ and $|A|\ge n/2$ outside an event of probability $e^{-n^{0.05}}$.
- No arrow that ends in $O$ has been looked at. So every point sends an arrow into $V$ and into $A$, except with probability $2n\,2^{-n^{0.09}}$.

Then $X,Y,W,T,V,A$ are disjoint, non-empty and cover all points, and by Lemma 38 they form a partition: $Z(P)=\mathcal N(P)$ for $P=X,Y,W$ by (f) and (d), which are the equations of the table; $Z(T)=V$ by the first two items; $Z(V)=Z(A)=\emptyset$ by the third.

With $W$ the number of configurations for which $G_\omega$ holds and the three items succeed, $E[W]\ge(1-\varepsilon_n)E[W'']$; since $E[W'']\to\infty$, $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$, and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full, except the far pairs, which are those of Theorem 79 with the numbers of this proof (the bound for one pair is derived as in step 1 of the proof of [Lemma 48](048-frame-215-few-common.md)). Lemma 122 is complete.
- **The set $W$ in cases B and C.** There $Z(W)=\emptyset$: every point must send an arrow into $W$. A set of $L-\log_2L$ points is missed by about $L$ points, and by none with probability $e^{-\varpi}$, between $n^{-2}$ and $n^{-1}$. The number of ways of dividing $Z(X)$ and $Z(Y)$ outweighs this. Making $W$ larger would help $W$ but cost more elsewhere: the points of $W$ send no arrows into $X$ and $Y$.
- **The exact expected number.** $\ln E[W'']=\ln(N\pi)$ from the formulas above, over the sizes with $L_0\le L<L_0+10$ evaluated on both sides of every jump of the sizes (between jumps it is concave in $L$); smallest and largest value:

| $L_0$ | 20 | 40 | 80 | 160 | 320 | 640 |
|---|---|---|---|---|---|---|
| case A | 1.2, 19.6 | 18.3, 40.7 | 54.9, 84.8 | 130.5, 174.0 | 284.0, 353.7 | 593.7, 715.3 |
| case B | 2.6, 25.2 | 22.0, 49.7 | 63.0, 100.5 | 147.5, 203.6 | 319.1, 411.8 | 664.8, 830.0 |
| case C | −6.7, 22.9 | 2.5, 47.6 | 23.1, 98.2 | 66.5, 201.1 | 155.8, 408.5 | 336.9, 824.9 |

  So the expected number exceeds $1$ at all sizes from about $L=18.2$ (A), $L=17.6$ (B) and $L=35.2$ (C). The smallest values are $0.93L$, $1.04L$, $0.53L$ at $L\approx640$, in line with the bounds $0.908$, $1.049$, $0.440$ of step 1 (for case B the bound is approached from below because of the factors $L^{-C_1}$). The bounds for the pairs take effect much later. Nothing was simulated.
- **These sizes are not those of the largest expected number.** `scripts/triangle_pendant_expected.py` sums over all sizes, with $T$ near $L$, and finds a larger expected number: $e^{1.08L}$ to $e^{1.30L}$ near $L=320$, against $e^{0.89L}$ to $e^{1.1L}$ here in case A. The sizes here are chosen so that $V$ is large and the configuration has four sets.
- **The classifier.** `CentralFrames.trianglePendant` recognises the three classes (status MOMENT).
- Checked by a second AI session, not reviewed by a person. It found no error or gap in any of the three cases. It verified each regrouping of step 1 and recomputed the table to the printed digit; for the close pairs it went through every position of a new point for each $J$ and confirmed the free family named in the proof, and tested by brute force about 34,000 close pairs with $M=24$ to $64$ (new points from $O$, $T$ and the other sets): the named families were free, the cost arrows distinct and more than $\frac78M(2A+B)$, in every pair. No absence rule of the classifier holds for any of the three classes.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the free family named for each position of a new point is right for each $J$; each cost arrow has exactly one new and one old end, which fixes the new point, the pair and the direction; the sum over $T'$ is over disjoint events and the sum over $(X',Y',W')$ is a union bound; that no cluster determines the others is harmless. A brute-force test on 10,927 close pairs agreed. **A remark is misleading:** in cases A, B and C the bounds of step 1 are not sharp (the worst ends of the two factors are not attained together): the true rates at the worst positions tend to about $0.976$, $1.09$ and $0.575$, above the bounds $0.908$, $1.049$ and $0.440$; "approached from below because of the factors $L^{-C_1}$" is not the reason.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S123`, `S123A_chi`, `S123B_chi`, `S123C_chi` (`Maths/Statements/S123.lean`, `Maths/Random/S123*.lean`): all three classes present at p = 1/2, limit only; far pairs by Lemma 122 with a second moment for a general constant; first moments bounded analytically (0.8L, 0.9L, 0.3L). By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
