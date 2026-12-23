# Theorem 121: A cycle of three absent arrows with a hosted point (class 25017853)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 25017853 has the absent arrows 12, 25, 35, 43, 54; all loops are present. Write $r=y_3$, $q'=y_4$, $s=y_5$, $t=y_2$, $w=y_1$. The absent arrows are $q'\to r$, $s\to q'$, $r\to s$ (a cycle), $t\to s$ and $w\to t$. So

$$
N_r=\{q'\},\qquad N_{q'}=\{s\},\qquad N_s=\{r,t\},\qquad N_t=\{w\},\qquad N_w=\emptyset,
$$

and by [Lemma 38](038-set-equations.md), with $R,Q,S,T,V$ the clusters of $r,q',s,t,w$, a partition is a cover with

$$
Z(R)=Q,\qquad Z(Q)=S,\qquad Z(S)=R\cup T,\qquad Z(T)=V,\qquad Z(V)=Z(A)=\emptyset .
$$

This is the pattern of frame 46973 in [Theorem 79](079-mutual-pair-frames-present.md) ($Z(R)=Q$, $Z(Q)=R\cup T$, $Z(T)=V$) with a cycle of three sets in place of the mutual pair. As there, the set $R$ determines everything, the three sets of the cycle have about $L$ points, and the number of ways of dividing $Z(S)$ into $R$ and $T$ makes the expected number large. As in [Theorem 118](118-mutual-pair-and-typed-points.md), $T$ is given fewer than $L$ points, so that $V=Z(T)$ is large and needs no attention.

**Theorem 121.** For $p=\tfrac12$, class 25017853 is present.

Throughout $L=\log_2n$, $M=L+1$; the letters $r,q,s,t$ also denote the sizes of $R,Q,S,T$; "for large $n$" is understood, and $C_0,C_1,\dots$ are absolute constants.

### Sizes and configurations

Let $r$ be the smallest integer with $\rho:=n2^{-r}\le\sqrt2\,L$, and

$$
q=r,\qquad s=r-1,\qquad t=\lfloor0.9L\rfloor,\qquad\sigma:=n2^{-s}=2\rho .
$$

So $\frac L{\sqrt2}<\rho\le\sqrt2L$, $\sqrt2L<\sigma\le2\sqrt2L$, the sizes $r,q,s$ lie between $L-\log_2L-2$ and $L$, all four sizes are at most $M$, and $2^{-r},2^{-q},2^{-s}\le3L/n$.

A **configuration** is a tuple $\omega=(R,Q,S,T)$ of disjoint sets with these sizes; $\mathcal U$ is their union, $u=r+q+s+t$, and $O$ is the set of the other points. $G_\omega$ is the event that

- (f) there is no arrow from $Q$ to $R$, from $S$ to $Q$, from $R$ to $S$, or from $T$ to $S$;
- (d1) every point outside $Q$ sends an arrow into $R$;
- (d2) every point outside $S$ sends an arrow into $Q$;
- (d3) every point outside $R\cup T$ sends an arrow into $S$.

All these arrows end in $R$, $Q$ or $S$. Sorting them by the set in which they end shows that the requirements concern disjoint sets of arrows, and

$$
\pi:=P(G_\omega)=2^{-F}(1-2^{-r})^{n-q}(1-2^{-q})^{n-s}(1-2^{-s})^{n-r-t},\qquad F=rq+qs+s(r+t).
$$

Let $W''$ be the number of configurations for which $G_\omega$ holds. $E[W'']=N\pi$ with $N=\dfrac{n!}{r!\,q!\,s!\,t!\,(n-u)!}$.

**$R$ determines the configuration.** If $G_\omega$ holds, then $Q=Z(R)$ by (f) and (d1), $S=Z(Q)$ by (f) and (d2), and $R\cup T=Z(S)$ by (f) and (d3), so $T=Z(S)\setminus R$.

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{0.99L}$ for large $n$.

$N\ge\frac12n^{u}/(r!q!s!t!)$, and $(1-x)^{n}\ge\frac12e^{-nx}$ for $x\le3L/n$. Since $n^{q}2^{-rq}=\rho^{q}$, $n^{s}2^{-qs}=\rho^{s}$ and $n^{r+t}2^{-s(r+t)}=\sigma^{r+t}$,

$$
E[W'']\ge C_0\cdot\frac{\rho^{q}e^{-\rho}}{q!}\cdot\frac{\rho^{s}e^{-\rho}}{s!}\cdot\frac{\sigma^{r+t}e^{-\sigma}}{(r+t)!}\cdot\binom{r+t}r .
$$

Write $\rho=\rho'L$, $\rho'\in(\frac1{\sqrt2},\sqrt2]$. As in Theorem 79 (each of $q$, $s$ differs from $L$, and $r+t$ from $1.9L$, by at most $\log_2L+3$, and the ratios $\rho/q$, $\rho/s$, $\sigma/(r+t)$ are bounded and bounded away from $0$):

- each of the first two factors is at least $L^{-C_1}\exp\big(L\,(1-\rho'+\ln\rho')\big)$;
- the third is at least $L^{-C_1}\exp\big(L\,h(2\rho')\big)$ with $h(\zeta)=1.9-\zeta+1.9\ln\frac\zeta{1.9}$;
- $\binom{r+t}r\ge L^{-C_1}\exp\big(L\,(1.9\ln1.9-0.9\ln0.9)\big)=L^{-C_1}e^{1.314L}$.

The function $2(1-\rho'+\ln\rho')+h(2\rho')$ is concave; at the ends of the interval it is $-0.107-0.075=-0.182$ and $-0.135-0.172=-0.307$. So the exponents add up to at least $1.314-0.307=1.007$; the margin over $0.99$ absorbs the factors $L^{-C_1}$.

### Step 2: the second moment of $W''$

$E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$. The pairs with $\omega'=\omega$ contribute $E[W'']$. With the cells $x_{XY'}=|X\cap Y'|$ of [Lemma 120](120-coinciding-arrows-three-cycle.md), call a pair with $\omega'\ne\omega$

- **close** if $x_{RR'}>\frac34M$, or $x_{QR'}>\frac34M$, or $x_{SR'}>\frac34M$;
- **far** otherwise.

(At most one of the three holds, since $|R'|\le M$.) We show that the far pairs contribute at most $(1+o(1))E[W'']^{2}$ and the close pairs at most $n^{-1/5}E[W'']$.

#### The far pairs

This is the argument for the far pairs in Theorem 79, with Lemma 120 in place of Lemma 80.

- *One pair.* Keep of $G_\omega\wedge G_{\omega'}$ the forbidden arrows of both configurations, $2F-\Lambda$ arrows, and for every point $y\notin\mathcal U\cup\mathcal U'$ its requirements for $\omega$ (event $E_y$: an arrow into each of $R,Q,S$) and for $\omega'$ (event $E'_y$). With $e_0=P(E_y)$, $\pi\ge2^{-F}e_0^{\,n}$, and $P(\neg E_y\wedge\neg E'_y)\le\sum_{X,X'}2^{-|X\cup X'|}$ over the nine pairs $X\in\{R,Q,S\}$, $X'\in\{R',Q',S'\}$; each term is at most $\frac{3L}n2^{-(|X'|-|X\cap X'|)}$. Say that the pair has a *large overlap* if $|X\cap X'|>|X'|-2\log_2L$ for some such $X,X'$. Then, as there (the term $C_3L^{2}/n^{2}$ of Theorem 79 does not occur, since all requirements are for arrows that leave $y$; and $|\mathcal U\cup\mathcal U'|\le8M$),
$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta,\qquad\Delta\le\begin{cases}e^{C_4/L}&\text{without a large overlap}\\ e^{C_4L}&\text{always.}\end{cases}
$$
- *Counting.* For a fixed $\omega$, the number of $\omega'$ with given numbers in the 16 cells, of sum $a$, is at most $(1+o(1))\,N\,(M^{2}/n)^{a}$.
- *Summing.* If $a=0$ then $\Lambda=0$ and there is no large overlap: these pairs contribute at most $(1+o(1))E[W'']^{2}$. If $a\ge1$ and $\Lambda\le\frac34Ma$, the pairs with this pattern contribute at most $2E[W'']^{2}(2M^{2}n^{-1/4})^{a}\Delta$, and a large overlap has more than $L/3$ points, all counted in $a$. If $\Lambda\le Ma-\frac18M^{2}$, they contribute at most $2E[W'']^{2}(2M^{2})^{4M}2^{-M^{2}/8}e^{C_4L}\le E[W'']^{2}n^{-L/9}$, since $2^{M}/n=2$ and $a\le4M$. There are at most $(a+1)^{16}$ patterns with a given $a$ and at most $(4M+1)^{16}$ in all. So the far pairs with $a\ge1$ contribute $o(E[W'']^{2})$.

#### The close pairs

Number the sets of the cycle $C_0=R$, $C_1=Q$, $C_2=S$, and likewise $C'_0=R'$, $C'_1=Q'$, $C'_2=S'$; indices are taken modulo $3$. The forbidden pairs of the cycle are $C_{i+1}\to C_i$, and the fourth forbidden pair is $T\to C_2$. The sizes are $c_0=c_1=r$, $c_2=r-1$, for both configurations.

Let the pair be close, and let $k\in\{0,1,2\}$ be the number with $|C_k\cap R'|>\frac34M$ ($k=0$: $\omega'$ is near $\omega$; $k=1,2$: near $\omega$ turned by $k$ steps, $C'_i$ near $C_{i+k}$). For $i=0,1,2$ put

$$
O_i=C'_i\cap C_{i+k}\quad(\text{the \emph{old} points of }C'_i),\qquad N_i=C'_i\setminus C_{i+k}\quad(\text{its \emph{new} points}),\qquad\nu_i=|N_i|,\qquad\nu=\nu_0+\nu_1+\nu_2 .
$$

So $\nu_0<\frac14M$. Divide the new points into three kinds:

- kind a: the new points in $O$;
- kind e: the points of $N_{-k}\cap T$, that is, the points of $T$ in the set of $\omega'$ that is near $R$ ($R'$ for $k=0$, $S'$ for $k=1$, $Q'$ for $k=2$);
- kind b: the other new points in $\mathcal U$.

Let $a_i,b_i,e_i$ be their numbers in $N_i$ ($e_i=0$ for $i\not\equiv-k$), and $A,B,E$ the totals; $\nu=A+B+E$.

**$\nu\ge1$.** If $k=0$ and $\nu_0=0$ then $R'=R$, and since $R$ determines the configuration, $G_\omega\wedge G_{\omega'}$ is impossible for $\omega'\ne\omega$; these pairs contribute nothing, and in the others $\nu_0\ge1$. If $k=1$: $|C'_1|=r>r-1=|C_2|$, so $\nu_1\ge1$. If $k=2$: $|C'_0|=r>|C_2|$, so $\nu_0\ge1$.

**The arrows that cost.** If $G_{\omega'}$ holds, there is no arrow from $C'_{i+1}$ to $C'_i$, for $i=0,1,2$. Consider those of these arrows that have a new point as their first or last point, with two exceptions:

- (x1) the arrows from a point of kind e into $O_{2-k}$ (the old points of the set of $\omega'$ that is near $S$);
- (x2) the arrows from a point of kind b to a point of kind b.

Call the others the *cost arrows*. They are distinct arrows (the sets $C'_i$ are disjoint), and they begin in $U:=\mathcal U\cup R'\cup Q'\cup S'$.

*No cost arrow is forbidden for $\omega$.* The forbidden arrows of $\omega$ are those from $C_{j+1}$ to $C_j$ and those from $T$ to $C_2=S$; they join points of $\mathcal U$. Let $x\to y$ be an arrow from $C'_{i+1}$ to $C'_i$ with a new point at one end.

- *$x$ new, $y$ old.* Then $y\in C_{i+k}$. An arrow into $C_{i+k}$ is forbidden only if it begins in $C_{i+k+1}$, or if it begins in $T$ and $C_{i+k}=S$. The first is not the case, because $x\in N_{i+1}$ is not in $C_{i+1+k}$. The second means $i\equiv2-k$ and $x\in N_{i+1}\cap T=N_{-k}\cap T$: this is exception (x1).
- *$x$ old, $y$ new.* Then $x\in C_{i+1+k}$, and an arrow that begins in $C_{i+1+k}$ is forbidden only if it ends in $C_{i+k}$; but $y\in N_i$ is not in $C_{i+k}$.
- *Both new.* If one of them is of kind a, it is not in $\mathcal U$. If $x$ is of kind e, then $x\in T$ and $i+1\equiv-k$, so $y\in N_{2-k}$ is not in $C_2=S$, and the arrows from $T$ are forbidden only into $S$. If $y$ is of kind e, then $y\in T$, and no forbidden arrow ends in $T$. What remains is exception (x2).

*Their number.* The arrows from $C'_{i+1}$ to $C'_i$ with a new point at one end number $\nu_{i+1}(c_i-\nu_i)+(c_{i+1}-\nu_{i+1})\nu_i+\nu_{i+1}\nu_i=\nu_{i+1}c_i+c_{i+1}\nu_i-\nu_{i+1}\nu_i$. Summing over $i$, with $c_i\ge r-1$, and taking off the exceptions, the number of cost arrows is at least

$$
\kappa:=2(r-1)\,\nu-X-Y-E\,(r-\nu_{2-k}),\qquad X=\sum_i\nu_i\nu_{i+1},\quad Y=\sum_ib_ib_{i+1}.
$$

**One pair.** Let $G^{-U}_\omega$ be the event defined like $G_\omega$ but without the requirements (d1) to (d3) of the points of $U$. $U$ has at most $7M$ points and each dropped requirement has probability at least $1-3L/n$, so $P(G^{-U}_\omega)\le(1+o(1))\pi$. The event $G^{-U}_\omega$ says nothing about an arrow that begins in $U$, unless it is forbidden for $\omega$. So the cost arrows are independent of it, and

$$
P(G_\omega\wedge G_{\omega'})\le P\big(G^{-U}_\omega\text{ and no cost arrow is present}\big)\le(1+o(1))\,\pi\,2^{-\kappa}.
$$

The right side does not depend on $T'$, and for fixed $R',Q',S'$ the events $G_{\omega'}$ with different $T'$ exclude each other ($T'=Z(S')\setminus R'$). So the sum of $P(G_\omega\wedge G_{\omega'})$ over $T'$ is at most $(1+o(1))\pi2^{-\kappa}$ as well.

**Counting.** Fix $\omega$, $k$ and the numbers $a_i,b_i,e_i$. The set $O_i$ is a subset of $C_{i+k}$ with $c_i-\nu_i$ points: at most $\binom{c_{i+k}}{c_{i+k}-c_i+\nu_i}\le M^{\,\nu_i+c_{i+k}-c_i}$ choices (none if $c_{i+k}-c_i+\nu_i<0$), and $\sum_i(c_{i+k}-c_i)=0$; so the old points can be chosen in at most $M^{\nu}$ ways. The new points of kind a in at most $n^{A}$ ways, those of kinds b and e in at most $(4M)^{B+E}$ ways. So the close pairs with these numbers contribute, for a fixed $\omega$, at most

$$
(1+o(1))\,\pi\;M^{\nu}\,n^{A}\,(4M)^{B+E}\,2^{-\kappa}. \tag{1}
$$

**The exponent.** We claim

$$
X+Y-E\,\nu_{2-k}\le\tfrac34M\,(A+2B+E). \tag{2}
$$

First, $b_0\le\nu_0<\frac14M$ and $b_1b_2\le\frac12M(b_1+b_2)$, so $Y\le b_0(b_1+b_2)+b_1b_2\le\frac34M(b_1+b_2)\le\frac34MB$. For the rest, in the same way $\nu_1\nu_2\le\frac12M(\nu_1+\nu_2)$, and:

- $k=0$ (the points of kind e are in $N_0$): $X\le\nu_0(\nu_1+\nu_2)+\nu_1\nu_2\le\frac34M(\nu_1+\nu_2)\le\frac34M(A+B)$.
- $k=1$ (kind e in $N_2$, and $\nu_{2-k}=\nu_1$): $X-E\nu_1=\nu_0(\nu_1+\nu_2)+\nu_1(\nu_2-E)\le\frac14M(\nu_1+\nu_2)+\frac12M(\nu_1+\nu_2-E)\le\frac34M(A+B+E)$.
- $k=2$ (kind e in $N_1$, and $\nu_{2-k}=\nu_0$): $X-E\nu_0=\nu_0(\nu_1-E+\nu_2)+\nu_1\nu_2\le\frac34M(\nu_1+\nu_2)\le\frac34M(A+B+E)$.

This proves (2). Now $L-\log_2L-2\le r-1$ and $r\le L$. The logarithm to base 2 of the product in (1), without $\pi$, is

$$
\nu\log_2M+AL+(B+E)\log_2(4M)-2(r-1)\nu+X+Y+E\,(r-\nu_{2-k})
\le-\big(L-C_5\log_2L\big)(A+2B+E)+\tfrac34M(A+2B+E),
$$

which is at most $-(\frac14L-C_6\log_2L)\,\nu$. So (1) is at most $2\pi\,(L^{C_6}n^{-1/4})^{\nu}$. There are $3$ values of $k$ and at most $(\nu+1)^{7}$ choices of the numbers $a_i,b_i,e_i$ with a given $\nu$, and $\nu\ge1$. Summing over $\nu$ and then over $\omega$: the close pairs contribute at most $n^{-1/5}E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Step 3: given a good configuration, the rest works with probability near 1

Fix $\omega=(R,Q,S,T)$ and condition on $G_\omega$. This involves only arrows that end in $R$, $Q$ or $S$.

- Every point of $\mathcal U$ sends an arrow into $T$ (these arrows end in $T$), except with probability $4M\,2^{-t}\le8Mn^{-0.9}$.
- Look at the arrows from $O$ to $T$. Let $V$ be the set of points of $O$ that send none, and $A$ the set of the others. $|V|$ is binomial with mean at least $\frac12n2^{-t}\ge\frac12n^{0.1}$; so $|V|\ge n^{0.09}$ and $|A|\ge n/2$ outside an event of probability $e^{-n^{0.05}}$.
- The points of $V$ and of $A$ were selected by their own arrows to $T$. No arrow that ends in $O$ has been looked at. So every point sends an arrow into $V$ and into $A$, except with probability $2n\,2^{-n^{0.09}}$.

Then the sets $R,Q,S,T,V,A$ are disjoint, non-empty and cover all points, and by Lemma 38 they form a partition: $Z(R)=Q$, $Z(Q)=S$ and $Z(S)=R\cup T$ by (f) and (d1) to (d3); $Z(T)=V$ by the first two items; $Z(V)=Z(A)=\emptyset$ by the third.

So with $W$ the number of configurations for which $G_\omega$ holds and these three items succeed, $E[W]\ge(1-\varepsilon_n)E[W'']$. Since $E[W'']\to\infty$ by step 1, $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$, and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full, except the far pairs: the bound for one pair, the counting and the summing are those of Theorem 79 (the bound for one pair is derived as in step 1 of the proof of [Lemma 48](048-frame-215-few-common.md)) and are only restated here with the numbers of this proof. Lemma 120 is complete.
- **The close pairs are simpler than in Theorem 79.** There the nearly equal and the swapped pairs are treated one after the other, with sums over the possible second sets. Here one count of arrows covers the three kinds of close pairs. It uses that $R$ determines the configuration in two places only: to exclude $R'=R$, and to sum over $T'$.
- **Why $T$ is small.** With $|T|=0.9L$ the set $V=Z(T)$ has about $n^{0.1}$ points and receives an arrow from every point without further conditions. With $|T|$ near $L$, as in Theorem 79, $V$ would be a fifth set of about $L$ points with a prescribed size, and the count would be longer; the expected number would be only a little larger. (An earlier note in six-point-frames.md said that all four small clusters of this class are forced to about $\log_2n$ points. That holds for $R$, $Q$, $S$, not for $T$.)
- **The exact expected number.** $\ln E[W'']=\ln(N\pi)$ from the formulas above, over the sizes with $L_0\le L<L_0+10$ evaluated on both sides of every jump of the sizes (between jumps it is concave in $L$): its smallest value is $-0.1$, $17.5$, $55.1$, $132.8$, $290.9$, $610.1$ for $L_0=20,40,80,160,320,640$ and its largest $25.2$, $49.7$, $100.5$, $203.6$, $411.8$, $830.0$. So $E[W'']>1$ at all sizes from about $L=21$, and the smallest value is $0.952L$ at $L\approx641$. The bounds for the pairs take effect much later ($n^{-L/9}$ for the far pairs; $L^{C_6}n^{-1/4}$ for the close ones). Nothing was simulated.
- **The classifier.** `CentralFrames.threeCyclePendant` recognises the class (status MOMENT).
- Checked by a second AI session, not reviewed by a person. It found no error or gap. For the close pairs it went through every case of "no cost arrow is forbidden" for each $k$, and tested by brute force 188,569 close pairs with $M=8$ to $13$ (new points from $O$, from $T$ and from the other sets): no cost arrow was forbidden for $\omega$, the number of cost arrows was at least $\kappa$, and (2) held, in every pair; (2) was also checked exhaustively for $M=4$ to $9$. It recomputed the expected number with the exact formula and got the same figures. No absence rule of the classifier holds for the class.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct. Close pairs: the case analysis for the cost arrows is complete (the exceptions (x1), (x2) are exactly the arrows that can be forbidden for $\omega$); they are distinct, begin in $U$ and are independent of $G^{-U}$; inequality (2) holds for $k=0,1,2$; a brute-force test on 35,703 close pairs found no forbidden or repeated cost arrow and the count at least $\kappa$ in every pair. The sum over $(R',Q',S')$ is a plain union bound; only the sum over $T'$ uses disjoint events ($T'=Z(S')\setminus R'$). Every pair is far or close with a unique $k$.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S121`, `S121_chi` (`Maths/Statements/S121.lean`, `Maths/Random/S121*.lean`): class 25017853 present at p = 1/2, limit only; inequality (2) proved exactly; the first moment bounded analytically instead of evaluated numerically. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
