# Theorem 79: Frames 46973 and 40699 are present

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

The two frames have the same core: two points $r,q'$ with loops and no arrows between them, and a third point $t$ with a loop and no arrow to $q'$. In both, $N_r=\{q'\}$ and $N_{q'}=\{r,t\}$. They differ in the fourth point $w$.

| Frame | absent arrows | $r$ | $q'$ | $t$ | $w$ | the fourth absent arrow | $N_t$ | $N_w$ |
|---|---|---|---|---|---|---|---|---|
| 46973 (type A) | 12 24 34 43 | $y_3$ | $y_4$ | $y_2$ | $y_1$ | $w\to t$ | $\{w\}$ | $\emptyset$ |
| 40699 (type B) | 13 31 42 43 | $y_1$ | $y_3$ | $y_4$ | $y_2$ | $t\to w$ | $\emptyset$ | $\{t\}$ |

By [Lemma 38](038-set-equations.md), with $R,Q,T,V$ the clusters of $r,q',t,w$, a partition is a cover with

$$
Z(R)=Q,\qquad Z(Q)=R\cup T,\qquad\text{and}\qquad\begin{cases}Z(T)=V,\ \ Z(V)=\emptyset&\text{(type A)}\\ Z(T)=\emptyset,\ \ Z(V)=T&\text{(type B),}\end{cases}
$$

and $Z(A)=\emptyset$ for the central cluster.

**Theorem 79.** Let $p=\tfrac12$. For each of the frames 46973 and 40699, the probability that a random frame of size $n$ has a partition tends to $1$.

**The idea.** There is no independent set here to organise the count, as in all earlier second-moment proofs. What takes its place is that *the set $R$ determines everything*: $Q$ is the set of points that send no arrow into $R$; then $T$ is what remains of $Z(Q)$; then $V$ is determined by $T$. So the count is of the sets $R$. The sets $R$ and $Q$ have no arrows between them in either direction, which has probability about $n^{-2L}$ for sets of $L$ points; there are about $n^{2L}/(L!)^{2}$ pairs of sets, and the factor $\binom{|R|+|T|}{|R|}\approx4^{L}=n^{2}$, the number of ways in which $Z(Q)$ can be divided into $R$ and $T$, makes the expected number large.

Two sets $R$, $R'$ interfere in three ways, which are treated separately:

- *far*: they share at most three quarters of their points, and $R'$ shares at most three quarters with $Q$. Then the forbidden arrows of the two configurations coincide so rarely that the two events are nearly independent ([Lemma 80](080-coinciding-arrows-mutual-pair.md));
- *near*: $R'$ is almost $R$. Then $Q'$ has to be almost $Q$, and each point of $R'$ outside $R$ has to be cut off from almost all of $Q$ in both directions;
- *swapped*: $R'$ is almost $Q$. Then $Q'$ has to lie almost inside $R$, and each point of $R'$ outside $Q$ has to be cut off from it.

Throughout, $q=\tfrac12$ and $L=\log_2n$; the letter $q$ is otherwise used for the size of $Q$. "For large $n$" is understood, and $C_0,C_1,\dots$ are absolute constants.

### Sizes and configurations

Let $r$ be the smallest integer with $\rho:=n2^{-r}\le\sqrt2\,L$, and put $q=r-1$, $\varsigma:=n2^{-q}=2\rho$. Let $t$ be the smallest integer with $\tau:=n2^{-t}\le\sqrt2\,L$ (type A), respectively $\tau\le L/\sqrt2$ (type B). Let $v=\lceil L\rceil$, $\nu:=n2^{-v}$. So

$$
\frac L{\sqrt2}<\rho\le\sqrt2L,\qquad\sqrt2L<\varsigma\le2\sqrt2L,\qquad\tfrac12<\nu\le1,\qquad\tau\in\begin{cases}(\frac L{\sqrt2},\sqrt2L]&\text{(A)}\\ (\frac L{2\sqrt2},\frac L{\sqrt2}]&\text{(B).}\end{cases}
$$

All four sizes lie between $L-\log_2L-2$ and $M:=L+1$, and each of $2^{-r},2^{-q},2^{-t},2^{-v}$ is at most $3L/n$.

A **configuration** is a tuple $\omega=(R,Q,T,V)$ of disjoint sets with these sizes; $\mathcal U$ is their union, $s=r+q+t+v$, and $O$ is the set of the other $n-s$ points. Let $G_\omega$ be the event that

- (f) there is no arrow from $R$ to $Q$, from $Q$ to $R$, or from $T$ to $Q$; and none from $V$ to $T$ (type A), respectively none from $T$ to $V$ (type B);
- (d1) every point outside $Q$ sends an arrow into $R$;
- (d2) every point outside $R\cup T$ sends an arrow into $Q$;
- (d3) every point outside $V$ sends an arrow into $T$ (type A); every point sends an arrow into $T$ (type B);
- (d4) every point sends an arrow into $V$ (type A); every point outside $T$ sends an arrow into $V$ (type B);
- (d5) (type B only) every point of $O$ receives an arrow from $T$.

Let $W$ be the number of configurations for which $G_\omega$ holds.

**The probability of one configuration.** Sort the arrows by the class in which they end. The arrows that end in $R$ are subject to (f) for those that begin in $Q$ and to (d1) for the others, and nothing else; similarly for $Q$, $T$ and $V$; and (d5) concerns arrows that end in $O$. So the requirements concern disjoint sets of arrows, and exactly

$$
\pi:=P(G_\omega)=2^{-F}\cdot\begin{cases}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}(1-2^{-t})^{n-v}(1-2^{-v})^{n}&\text{(A)}\\ (1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}(1-2^{-t})^{n}(1-2^{-v})^{n-t}(1-2^{-t})^{n-s}&\text{(B),}\end{cases}
$$

where $F=2rq+tq+tv$ is the number of forbidden arrows. $E[W]=N\pi$ with $N=\dfrac{n!}{r!\,q!\,t!\,v!\,(n-s)!}$.

**$R$ determines the configuration.** If $G_\omega$ holds, then $Q=Z(R)$ by (f) and (d1); $R\cup T=Z(Q)$ by (f) and (d2), so $T=Z(Q)\setminus R$; and $V=Z(T)$ by (f) and (d3) in type A, while in type B $V$ is the set of points outside $R\cup Q\cup T$ that receive no arrow from $T$, by (f) and (d5). So at most one configuration with a given first set has $G_\omega$.

**A good configuration gives a partition.** With probability tending to $1$ every point has more than $n/4$ successors, and then every point sends an arrow into $A:=O$, since $|\mathcal U|\le4M$. If $G_\omega$ holds, (f) and (d1) to (d4) give the equations above. So it suffices to show $P(W=0)\to0$.

### Step 1: the expected number

**Claim.** $E[W]\ge e^{1.1L}$ for type A and $E[W]\ge e^{0.4L}$ for type B, for large $n$.

*Proof.* $N\ge\frac12n^{s}/(r!q!t!v!)$, and $(1-x)^{n}\ge\frac12e^{-nx}$ for $x\le3L/n$. Since $n^{q}2^{-rq}=\rho^{q}$, $n^{r}2^{-rq}=\varsigma^{r}$, $n^{t}2^{-tq}=\varsigma^{t}$ and $n^{v}2^{-tv}=\tau^{v}$,

$$
E[W]\ge C_0\cdot\frac{\rho^{q}e^{-\rho}}{q!}\cdot\frac{\varsigma^{r+t}e^{-\varsigma}}{(r+t)!}\binom{r+t}r\cdot\frac{\tau^{v}e^{-j\tau}}{v!},\qquad j=1\ \text{(A)},\ \ j=2\ \text{(B)}.
$$

Write $\rho=\rho'L$, $\varsigma=\zeta L$, $\tau=\tau'L$. With $k!\le e\sqrt k\,(k/e)^{k}$, and since $q$, $v$ differ from $L$ and $r+t$ from $2L$ by at most $2\log_2L+4$:

- $\dfrac{\rho^{q}e^{-\rho}}{q!}\ge L^{-C_1}\exp\big(L\,(1-\rho'+\ln\rho')\big)$, and $1-\rho'+\ln\rho'\ge-0.068$ for $\rho'\in(\frac1{\sqrt2},\sqrt2]$ (the function is concave; its values at the ends are $-0.054$ and $-0.068$);
- $\dfrac{\varsigma^{r+t}e^{-\varsigma}}{(r+t)!}\ge L^{-C_1}\exp\big(L\,(2-\zeta+2\ln\tfrac\zeta2)\big)$, and $2-\zeta+2\ln\frac\zeta2\ge-0.136$ for $\zeta\in(\sqrt2,2\sqrt2]$ (values $-0.107$ and $-0.135$ at the ends);
- $\dbinom{r+t}r\ge L^{-C_1}4^{L}$, because $r$ and $t$ differ by at most $1$ and $r+t\ge2L-2\log_2L-4$;
- $\dfrac{\tau^{v}e^{-j\tau}}{v!}\ge L^{-C_1}\exp\big(L\,(1+\ln\tau'-j\tau')\big)$; for type A this exponent is at least $-0.068$, and for type B it is $\Phi_2(\tau')\ge-0.761$ on $(\frac1{2\sqrt2},\frac1{\sqrt2}]$, as in [Lemma 46](046-frame-215-first-moment.md). (Here $(e\tau/v)^{v}\ge C_0(e\tau')^{L}$ whether or not $e\tau'\ge1$, because $L\le v\le L+1$.)

The exponents add up to at least $2\ln2-0.068-0.136-0.068=1.114$ for type A and $2\ln2-0.068-0.136-0.761=0.421$ for type B. **Q.E.D.**

### Step 2: the second moment

$E[W^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$. The pairs with $\omega'=\omega$ contribute $E[W]$. A pair with $\omega'\ne\omega$ and $R'=R$ has $P(G_\omega\wedge G_{\omega'})=0$, because $R$ determines the configuration. So only pairs with $R'\ne R$ remain.

The same fact is used once more below. For a fixed set $R'$ the events $G_{\omega'}$, over the configurations $\omega'$ with first set $R'$, exclude each other. So for any event $H$, the sum of $P(H\wedge G_{\omega'})$ over these $\omega'$ is the probability that $H$ holds and $R'$ is the first set of a good configuration; and on that event the second set of the configuration is $Z(R')$. This is why, for the near and the swapped pairs, it is enough to sum over the sets $R'$ and over the possible sets $Q'=Z(R')$, and $T'$, $V'$ need not be mentioned. Use the cells $x_{XY'}=|X\cap Y'|$ of [Lemma 80](080-coinciding-arrows-mutual-pair.md) and call the pair

- **near** if $x_{RR'}>\frac34M$;
- **swapped** if $x_{QR'}>\frac34M$;
- **far** otherwise.

(Near and swapped exclude each other, since $x_{RR'}+x_{QR'}\le|R'|\le M$.) We show that the far pairs contribute at most $(1+o(1))E[W]^{2}$ and the near and the swapped pairs at most $C_2L^{3}n^{-1}E[W]$ each. Then $E[W^{2}]\le(1+o(1))E[W]^{2}+(1+o(1))E[W]$, and with step 1 Chebyshev's inequality gives $P(W=0)\to0$.

#### The far pairs

*One pair.* Keep of $G_\omega\wedge G_{\omega'}$ only the forbidden arrows of both configurations and, for every point $y\notin\mathcal U\cup\mathcal U'$, its requirements for $\omega$ (event $E_y$) and for $\omega'$ (event $E'_y$): to send an arrow into each of the four sets, and in type B to receive one from $T$. The forbidden arrows of the two configurations are $2F-\Lambda$ arrows, in the notation of Lemma 80. With $e_0=P(E_y)$ (a product of four, respectively five, factors $1-2^{-|X|}$) the formula for $\pi$ shows $\pi\ge2^{-F}e_0^{\,n}$. As in the proof of [Lemma 48](048-frame-215-few-common.md),

$$
P(E_y\wedge E'_y)\le e_0^{2}\big(1+4P(\neg E_y\wedge\neg E'_y)\big),\qquad P(\neg E_y\wedge\neg E'_y)\le\sum_{X,X'}2^{-|X\cup X'|}+\frac{C_3L^{2}}{n^{2}},
$$

where the sum is over the pairs of sets into which $y$ has to send an arrow (and, in type B, the pair $T,T'$ from which it has to receive one), and the last term covers failures in opposite directions. Since $n2^{-|X|}\le3L$, each term of the sum is at most $\frac{3L}n2^{-(|X'|-|X\cap X'|)}$. Say that the pair of configurations has a *large overlap* if $|X\cap X'|>|X'|-2\log_2L$ for some $X\in\{R,Q,T,V\}$ and $X'\in\{R',Q',T',V'\}$. Then

$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta,\qquad\Delta\le\begin{cases}e^{C_4/L}&\text{without a large overlap}\\ e^{C_4L}&\text{always.}\end{cases} \tag{1}
$$

*Counting.* Fix $\omega$. The number of $\omega'$ with given numbers in the $16$ cells, of sum $a$, is at most $(1+o(1))\,N\,(M^{2}/n)^{a}$: the points of $\omega'$ that lie in classes of $\omega$ can be chosen in at most $\prod M^{x_{XY'}}=M^{a}$ ways, the other $s-a$ points in at most $n^{s-a}/\prod_{Y'}(|Y'|-x_{\cdot Y'})!$ ways, and $|Y'|!/(|Y'|-k)!\le M^{k}$.

*Summing.* Let a far pair have cells of sum $a$.

- If $a=0$ then $\Lambda=0$ and there is no large overlap. These pairs contribute at most $(1+o(1))N^{2}\pi^{2}=(1+o(1))E[W]^{2}$.
- If $a\ge1$ and the first alternative of Lemma 80 holds, $\Lambda\le\frac34Ma$: the pairs with this pattern contribute at most
  $$
  2\,E[W]^{2}\Big(\frac{M^{2}}n\Big)^{a}2^{\frac34Ma}\,\Delta\le2\,E[W]^{2}\,\big(2M^{2}n^{-1/4}\big)^{a}\,\Delta .
  $$
  A large overlap has more than $L/3$ points, all counted in $a$; then $e^{C_4L}(2M^{2}n^{-1/4})^{a}\le n^{-L/20}$.
- If the second alternative holds, $\Lambda\le Ma-\frac18M^{2}$: since $2^{M}/n=2$ and $a\le4M$, the pairs with this pattern contribute at most
  $$
  2\,E[W]^{2}\,(2M^{2})^{4M}\,2^{-M^{2}/8}\,e^{C_4L}\le E[W]^{2}\,n^{-L/9}.
  $$

There are at most $(a+1)^{16}$ patterns with a given $a$ and at most $(4M+1)^{16}$ in all. So the far pairs with $a\ge1$ contribute at most

$$
E[W]^{2}\Big(3\sum_{a\ge1}(a+1)^{16}\big(2M^{2}n^{-1/4}\big)^{a}+2\,(4M+1)^{16}\,n^{-L/20}\Big)=o\big(E[W]^{2}\big).
$$

#### A device for the near and the swapped pairs

Fix $\omega$ and a set $U$ of at most $5M$ points. Let $G^{-U}_\omega$ be the event defined like $G_\omega$, but without the requirements (d1) to (d5) of the points of $U$ (that is, without asking these points to send arrows into the four sets or, in (d5), to receive one). By the product formula each dropped requirement had probability at least $1-3L/n$, and there are at most $25M$ of them, so

$$
P(G^{-U}_\omega)\le(1+o(1))\,\pi . \tag{2}
$$

The event $G^{-U}_\omega$ says nothing about an arrow that begins and ends in $U$, unless it is a forbidden arrow of $\omega$. So any event about such arrows, none of them forbidden for $\omega$, is independent of $G^{-U}_\omega$.

#### The near pairs

Let $\omega'\ne\omega$ with $x_{RR'}>\frac34M$. Put $M_1=R\setminus R'$, $M'=R'\setminus R$, $m=|M_1|=|M'|$; then $1\le m<r-\frac34M<L/4$. Put $K=Q\cap Q'$ and $J'=Q'\setminus Q$, and $j=|J'|$, so $|K|=q-j$. If $G_{\omega'}$ holds, there are no arrows between $R'$ and $Q'$. In particular:

- (N1) there are no arrows between $K$ and $M'$, in either direction;
- (N2) there are no arrows between $J'$ and $R\cap R'$, and none between $J'\cap O$ and $M'$.

Take $U=R\cup Q\cup M'\cup J'$. Which of these arrows are forbidden for $\omega$? An arrow from $K\subseteq Q$ to a point $z\in M'$ is forbidden only if $z\in R$, which is not the case. An arrow from $z\in M'$ to $K$ is forbidden only if $z\in T$ (as $z\notin R$). Arrows between $J'$ and $R$ are forbidden only for points of $Q$, and $J'\cap Q=\emptyset$. Arrows at points of $O$ are never forbidden. So, given $G^{-U}_\omega$, the probability of (N1) and (N2) is at most

$$
\prod_{z\in M'}\gamma_z\cdot\prod_{y\in J'}\gamma'_y,\qquad\gamma_z=\begin{cases}2^{-(q-j)}&z\in T\\4^{-(q-j)}&z\notin T,\end{cases}\qquad\gamma'_y=\begin{cases}4^{-r}&y\in O\\4^{-(r-m)}&y\notin O.\end{cases}
$$

Now sum over the possible sets $R'$, that is over $M_1$ and $M'$, and over the possible sets $Q'$, that is over $K$ and $J'$:

- $M_1$: at most $\binom rm\le L^{m}$ choices;
- $M'$: the sum of $\prod\gamma_z$ over all $m$-sets is at most $\frac1{m!}\big(t\,2^{-(q-j)}+n\,4^{-(q-j)}\big)^{m}\le\frac1{m!}\Big(\dfrac{4^{j}\cdot13L^{2}}n\Big)^{m}$, because $t\varsigma+\varsigma^{2}\le13L^{2}$;
- $K$: $\binom qj\le L^{j}$ choices;
- $J'$: the sum of $\prod\gamma'_y$ over all $j$-sets is at most $\frac1{j!}\big(n4^{-r}+4M\cdot4^{-(r-m)}\big)^{j}\le\frac1{j!}\Big(\dfrac{2\rho^{2}}n\Big)^{j}$, because $4M\cdot4^{m}\le n$ for $m<L/4$.

With (2), the near pairs with a given $\omega$ and a given $m$ have total probability at most

$$
(1+o(1))\,\pi\,\frac{L^{m}}{m!}\Big(\frac{13L^{2}}n\Big)^{m}\sum_{j\ge0}\frac1{j!}\Big(\frac{L\cdot2\rho^{2}\cdot4^{m}}n\Big)^{j}\le2\pi\Big(\frac{13L^{3}}n\Big)^{m},
$$

because $4^{m}<\sqrt n$ and so the sum over $j$ is at most $\exp(4L^{3}/\sqrt n)=1+o(1)$. Summing over $m\ge1$ and over $\omega$: the near pairs contribute at most $27L^{3}n^{-1}E[W]$.

#### The swapped pairs

Let $x_{QR'}>\frac34M$. Put $Q_0=Q\cap R'$, $M'=R'\setminus Q$ and $m'=|M'|=r-|Q_0|$. Since $|R'|=r>q=|Q|$, we have $1\le m'<L/4$. Put $K=Q'\cap R$, $J'=Q'\setminus R$, $j=|J'|$, so $|K|=q-j$; note that $Q'$ is disjoint from $Q_0\subseteq R'$. If $G_{\omega'}$ holds, there are no arrows between $R'$ and $Q'$. In particular:

- (W1) there are no arrows between $K$ and $M'$;
- (W2) every point of $J'\cap T$ receives no arrow from $Q_0$; there are no arrows between $J'\cap(Q\cup V)$ and $Q_0$; and none between $J'\cap O$ and $R'$.

Take $U=R\cup Q\cup M'\cup J'$. None of these arrows is forbidden for $\omega$: an arrow between $K\subseteq R$ and $z\in M'$ would need $z\in Q$, but $M'\cap Q=\emptyset$; arrows from $Q$ to $T$, inside $Q$, and between $Q$ and $V$ are not forbidden; and arrows at points of $O$ never are. So, given $G^{-U}_\omega$, the probability of (W1) and (W2) is at most $4^{-m'(q-j)}\prod_{y\in J'}\gamma''_y$ with

$$
\gamma''_y=2^{-(r-m')}\ (y\in T),\qquad4^{-(r-m')}\ (y\in Q\cup V),\qquad4^{-r}\ (y\in O).
$$

Sum over the possible sets $R'$ ($Q_0$ and $M'$) and $Q'$ ($K$ and $J'$):

- $Q_0$: a subset of $Q$ with $r-m'=q-(m'-1)$ points: at most $L^{m'-1}$ choices;
- $M'$: at most $n^{m'}/m'!$ choices;
- $K$: a subset of $R$ with $q-j=r-(j+1)$ points: at most $L^{j+1}$ choices;
- $J'$: the sum of $\prod\gamma''_y$ over all $j$-sets is at most $\frac1{j!}\big(t2^{-(r-m')}+2M4^{-(r-m')}+n4^{-r}\big)^{j}\le\frac1{j!}\Big(\dfrac{3L^{2}2^{m'}}n\Big)^{j}$.

So the swapped pairs with a given $\omega$ and a given $m'$ have total probability at most

$$
(1+o(1))\,\pi\,L^{m'}\frac{(n4^{-q})^{m'}}{m'!}\sum_{j\ge0}\frac1{j!}\Big(\frac{L\cdot3L^{2}\cdot8^{m'}}n\Big)^{j}\le2\pi\Big(\frac{8L^{3}}n\Big)^{m'},
$$

because $n4^{-q}=\varsigma^{2}/n\le8L^{2}/n$ and $8^{m'}<n^{3/4}$. Summing over $m'\ge1$ and $\omega$: the swapped pairs contribute at most $17L^{3}n^{-1}E[W]$. **Q.E.D.**

## Remarks and checks

**How fully this is written out.** In full, except for the bound (1) for one far pair, which is derived as in step 1 of the proof of [Lemma 48](048-frame-215-few-common.md) (with four or five requirements for an outside point), and the routine lower bounds for the Poisson probabilities in step 1.

**It has not been reviewed by a person.** With this theorem every five-point frame is classified at $p=\tfrac12$. That statement rests on a chain of unreviewed proofs, of which this is the newest.

**Why three regimes.** Lemma 80 fails when $R'$ is close to $R$ or to $Q$: then almost all forbidden arrows can coincide, and counting them gives nothing. But in those cases the configuration $\omega'$ is nearly determined by $\omega$, and a direct argument is easy: the points in which $R'$ differs have to be cut off from a set of about $L$ points that is already fixed.

**Numbers.** With the sizes of the proof, the smallest value of $\ln E[W]$ over the positions of $n$ is, at $L\approx40,80,160,320,640$: for frame 46973, $18$, $59$, $145$, $320$, $673$; for frame 40699, $-9$, $4.1$, $34$, $98$, $230$ (`scripts/mutual_pair_frames.py`). At $L=640$ this is $1.05L$ and $0.36L$: the rates $1.1L$ and $0.4L$ of step 1 are reached only for still larger $n$, because of the factors $L^{-C_1}$. So frame 46973 should have partitions from about $n=2^{25}$ on and frame 40699 from about $2^{75}$ on. Neither can be simulated.

**Other values of $p$** are not treated. For frame 40699 the last factor is the exponent $\Phi_2$ of frame 215, and the frame can be expected to oscillate for large $p$, like frame 215.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for $p=\frac12$ at every $n\to\infty$, both types. Checked: the frames, $\pi$ exact, the exponents $1.114$ and $0.421$; the far pairs; the device $G^{-U}$; the near and swapped pairs (on 80,000 random pairs the arrows of (N1), (N2), (W1), (W2) are distinct, lie inside $U$, are never forbidden for $\omega$, and their number equals the exponent used; the constants $13$ and $3$ are safe, the true ones are $10.9$ and $2.42$); no multiple counting, since $R$ determines the configuration; a planted test gave 200 of 200 for each type. `CentralFrames.mutualPair` tests exactly the hypotheses. (The letter $q$ stands for $\frac12$, for $|Q|$ and, primed, for a point of the frame.)
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S079`, `S079_46973`, `S079_40699` (`Maths/Statements/S079.lean`, `Maths/Random/S079*.lean`), at p = 1/2, the limit only; type A works with type B's window for |T| and (d5), so type A's own window and first moment were not needed (not checked). No error found. Only the standard axioms; the Lean statement was read by the author.
