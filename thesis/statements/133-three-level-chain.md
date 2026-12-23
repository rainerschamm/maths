# Theorem 133: A seed, its class, a third level of about $L$ points and a small fourth set

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

In frame 15831 ([Theorem 125](125-frame-15831-second-moment.md)) the seed $S$ determines its class $C$ and the small set $T=Z(C)$. In the four frames here the chain has one more level: $T=Z(C)$ must have about $L$ points, and it determines a fourth, small set $Y$ of about $2\log_2L$ points, either as $Y=Z(T)$ or as the set of the points that receive no arrow from $T$. The proof is that of Theorem 125 with a configuration $(S,C,T,Y)$. What is new is the lemma on coinciding forbidden arrows, since $T$ is now as large as $S$ and $C$, and the choice of sizes, since $|T|$ must be close to the expected size $n2^{-|C|}$ of $Z(C)$ and $|C|$ can only be chosen up to a factor $2$ in $n2^{-|C|}$.

**The frames.** $\mathcal F$ has central point $x$ and exactly five non-central points $s,c,t,u,w$, and its absent arrows are exactly

- $s\to s$, $c\to s$, $t\to c$, $w\to u$, and
- either (variant $\alpha$) $u\to t$, or (variant $\beta$) $t\to u$, and
- in either variant, possibly $u\to u$.

So $N_s=\{s,c\}$, $N_c=\{t\}$, $N_w=N_x=\emptyset$, and

| variant | $N_t$ | $N_u$ |
|---|---|---|
| $\alpha$, $u$ without loop | $\{u\}$ | $\{u,w\}$ |
| $\alpha$, $u$ with loop | $\{u\}$ | $\{w\}$ |
| $\beta$, $u$ without loop | $\emptyset$ | $\{t,u,w\}$ |
| $\beta$, $u$ with loop | $\emptyset$ | $\{t,w\}$ |

By [Lemma 38](038-set-equations.md), with clusters $S,C,T,Y=P_u,P_w,A=P_x$, a partition is a cover with $S$ independent, $Z(S)=S\cup C$, $Z(C)=T$, $Z(P_w)=Z(A)=\emptyset$, and

- variant $\alpha$: $Z(T)=Y$, $Z(Y)=P_w\cup Y$ ($u$ without loop) or $Z(Y)=P_w$ ($u$ with loop);
- variant $\beta$: $Z(T)=\emptyset$, $Z(Y)=P_w\cup T\cup Y$ ($u$ without loop) or $Z(Y)=P_w\cup T$ ($u$ with loop).

**Theorem 133.** For $p=\tfrac12$, the four frames are present (the three open classes 8255407, 16119727, 16242685, and 16244605, which was already present).

They are the six-point classes

| class | absent arrows | variant | $s,c,t,u,w$ | status before |
|---|---|---|---|---|
| 8255407 | 15 22 32 43 54 55 | $\alpha$, $u$ without loop | $y_2,y_3,y_4,y_5,y_1$ | open |
| 16244605 | 12 23 34 45 55 | $\alpha$, $u$ with loop | $y_5,y_4,y_3,y_2,y_1$ | present (MOMENT) |
| 16119727 | 15 22 32 43 45 55 | $\beta$, $u$ without loop | $y_2,y_3,y_4,y_5,y_1$ | open |
| 16242685 | 12 32 34 45 55 | $\beta$, $u$ with loop | $y_5,y_4,y_3,y_2,y_1$ | open |

Throughout $L=\log_2n$, $M=L+1$; "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants; $\lambda=2\ln2$.

### Sizes and configurations

Let $k$ be the smallest integer with $U:=n2^{-k}\le2\sqrt2\,L$ and $y=\lceil2\log_2L\rceil$, as in Theorem 125. Let $t$ be the smallest integer with

$$
\tau:=n2^{-t}\le2y\ \ (\text{variant }\alpha),\qquad \tau\le y\ \ (\text{variant }\beta),
$$

and $c$ the smallest integer with $\mu:=n2^{-c}\le\lambda t$. So

$$
\sqrt2L<U\le2\sqrt2L,\qquad y<\tau\le2y\ (\alpha),\quad\tfrac y2<\tau\le y\ (\beta),\qquad \tfrac\lambda2t<\mu\le\lambda t,
$$

and $L-\log_2(2\sqrt2L)\le k\le L$, $L-\log_2(2L)-1\le c\le L$, $L-\log_2(2y)\le t\le L$; also $2^{-k},2^{-c},2^{-t}\le3L/n$ and $2^{-y}\le L^{-2}$.

A **configuration** is a quadruple $\omega=(S,C,T,Y)$ of disjoint sets of sizes $k,c,t,y$; $\mathcal U$ is their union and $O$ the set of the other points. Its forbidden pairs are

| variant | forbidden pairs |
|---|---|
| $\alpha$ | $S\to S$, $C\to S$, $T\to C$, $Y\to T$, and $Y\to Y$ if $u$ has no loop |
| $\beta$ | $S\to S$, $C\to S$, $T\to C$, $T\to Y$, and $Y\to Y$ if $u$ has no loop |

with forbidden arrows as in Theorem 125 (loops included for $S\to S$ and $Y\to Y$); $F$ is their number. $G_\omega$ is the event that

- (f) no forbidden arrow is present;
- (d1) every point outside $S\cup C$ sends an arrow into $S$;
- (d2) every point outside $T$ sends an arrow into $C$;
- (d3) variant $\alpha$: every point outside $Y$ sends an arrow into $T$; variant $\beta$: every point sends an arrow into $T$;
- (d4) variant $\alpha$: every point of $S\cup C\cup T$ sends an arrow into $Y$; variant $\beta$: every point of $S\cup C$ sends an arrow into $Y$; in both variants, if $u$ has a loop, also every point of $Y$ sends an arrow into $Y$;
- (d5) variant $\beta$ only: every point of $O$ receives an arrow from $T$.

**Disjointness.** Sort the arrows by the set in which they end. Into $S$: the forbidden arrows from $S\cup C$ and the arrows of (d1), which begin outside $S\cup C$. Into $C$: the forbidden arrows from $T$ and those of (d2), which begin outside $T$. Into $T$: in variant $\alpha$ the forbidden arrows from $Y$ and those of (d3), which begin outside $Y$; in variant $\beta$ no forbidden arrow ends in $T$. Into $Y$: the forbidden arrows (from $Y$ if $u$ has no loop, and from $T$ in variant $\beta$) and those of (d4), which begin in $S\cup C\cup T$ ($\alpha$) or $S\cup C$ ($\beta$), together with $Y$ exactly when $u$ has a loop and $Y\to Y$ is not forbidden. Into $O$: only (d5). So the requirements concern disjoint sets of arrows, and with $\varepsilon_Y=1$ if $u$ has a loop and $0$ otherwise,

$$
\begin{aligned}
\pi_\alpha&=2^{-F}(1-2^{-k})^{n-k-c}(1-2^{-c})^{n-t}(1-2^{-t})^{n-y}(1-2^{-y})^{k+c+t+\varepsilon_Yy},\\
\pi_\beta&=2^{-F}(1-2^{-k})^{n-k-c}(1-2^{-c})^{n-t}(1-2^{-t})^{n}(1-2^{-t})^{n-k-c-t-y}(1-2^{-y})^{k+c+\varepsilon_Yy}.
\end{aligned}
$$

$W''$ is the number of configurations for which $G_\omega$ holds; $E[W'']=N\pi$ with $N=\dfrac{n!}{k!\,c!\,t!\,y!\,(n-|\mathcal U|)!}$.

**$S$ determines the configuration.** If $G_\omega$ holds: $C=Z(S)\setminus S$ by (f) and (d1); $T=Z(C)$ by (f) and (d2); in variant $\alpha$, $Y=Z(T)$ by (f) and (d3); in variant $\beta$, $Y$ is the set of the points outside $S\cup C\cup T$ that receive no arrow from $T$, by (f) and (d5).

### Step 1: the expected number

**Claim.** $E[W'']\ge\exp\big(1.19L-C_1\log^2L\big)$ (with $1.191=\Phi_1(2\sqrt2)-0.0597$).

$N\ge\frac12n^{k+c+t+y}/(k!\,c!\,t!\,y!)$, and $n^{k}2^{-k^2}=U^k$, $n^c2^{-ck}=U^c$, $n^t2^{-tc}=\mu^t$, $n^y2^{-yt}=\tau^y$. With $(1-x)^n\ge\frac12e^{-nx}$ for $x\le3L/n$, $(1-2^{-y})^{3L+y}\ge\frac12$ and $2^{-y^2}$ for the possible forbidden pair $Y\to Y$:

$$
E[W'']\ge C_0\cdot\frac{U^k}{k!}\cdot\frac{U^ce^{-U}}{c!}\cdot\frac{\mu^te^{-\mu}}{t!}\cdot\frac{\tau^ye^{-\theta\tau}}{y!}\cdot2^{-y^2},\qquad\theta=1\ (\alpha),\ \theta=2\ (\beta).
$$

- $U^k/k!\ge L^{-C}(e\gamma)^L$ with $U=\gamma L$, $\gamma\in(\sqrt2,2\sqrt2]$, as in Theorem 125.
- $U^c/c!\ge(eU/c)^c/(e\sqrt c)\ge(e\gamma)^c/(e\sqrt L)$ since $c\le L$, and $(e\gamma)^c\ge(e\gamma)^L(e\gamma)^{-(L-c)}\ge L^{-C}(e\gamma)^L$ since $L-c\le\log_2(4L)$.
- $\mu^te^{-\mu}/t!\ge(\mu/t)^te^{t-\mu}/(e\sqrt t)=e^{-tf(\mu/t)}/(e\sqrt t)$ with $f(z)=z-1-\ln z$. Since $\mu/t\in(\lambda/2,\lambda]$ and $f$ is convex with $f(\lambda/2)=f(\lambda)=\lambda-1-\ln\lambda=0.0597$, this is at least $e^{-0.0597L}/(e\sqrt L)$.
- $\tau^ye^{-\theta\tau}/y!\ge(\tau/y)^ye^{y-\theta\tau}/(e\sqrt y)$. Variant $\alpha$: $\tau/y\in(1,2]$ and $ze^{1-z}\ge2/e$ there, so this is at least $(2/e)^y/(e\sqrt y)$. Variant $\beta$: $\tau/y\in(\frac12,1]$ and $e^{y-2\tau}\ge e^{-y}$, so it is at least $(2e)^{-y}/(e\sqrt y)$. Both are at least $L^{-C}$.
- $2^{-y^2}\ge e^{-C\log^2L}$.

So $E[W'']\ge\exp\big(L(\Phi_1(\gamma)-0.0597)-C_1\log^2L\big)$ with $\Phi_1(\gamma)=2+2\ln\gamma-\gamma\ge1.25$ on $(\sqrt2,2\sqrt2]$, as in Theorem 125.

**Exact values** (`scripts/thm132_133_expected.py`, variants `B2-alpha`, `B2-alpha-looped`, `B2-beta`, `B2-gamma` (= $\beta$ with loop); $n=2^L$; grid $0.002$ in $L$ over $L_0\le L<L_0+10$; min and max of $\ln E[W'']$):

| $L_0$ | 40 | 80 | 160 | 320 | 640 | 960 |
|---|---|---|---|---|---|---|
| $\alpha$ (8255407) | $-68.0$ / $-41.7$ | $-45.5$ / $-16.0$ | $5.1$ / $54.5$ | $150.5$ / $229.9$ | $481.6$ / $621.4$ | $836.9$ / $1035.5$ |
| $\alpha$, loop (16244605) | $26.2$ / $49.2$ | $71.7$ / $101.1$ | $161.0$ / $210.4$ | $350.8$ / $430.3$ | $731.8$ / $871.6$ | $1114.2$ / $1312.8$ |
| $\beta$ (16119727) | $-76.6$ / $-49.3$ | $-54.8$ / $-25.1$ | $-5.6$ / $44.0$ | $138.4$ / $218.2$ | $468.0$ / $608.2$ | $822.7$ / $1021.6$ |
| $\beta$, loop (16242685) | $18.3$ / $40.9$ | $62.4$ / $92.1$ | $150.3$ / $200.0$ | $338.7$ / $418.5$ | $718.3$ / $858.5$ | $1100.0$ / $1298.9$ |

On a grid of $0.01$ for $20\le L\le1000$ the expected number is below $1$ for the last time at $L=155.8$ ($\alpha$), $183.0$ ($\beta$), $24.1$ ($\beta$ with loop), and never ($\alpha$ with loop). The limit of $\ln E[W'']/L$ is at least $1.19$; at $L=960$ the smallest ratio is $0.86$ to $1.16$. The factor $2^{-y^2}$ is what makes the variants without loop at $u$ so much smaller.

### Step 2: the second moment of $W''$

For two configurations write $x_{XY'}=|X\cap Y'|$ for the sixteen cells ($X\in\{S,C,T,Y\}$, $Y'\in\{S',C',T',Y'\}$), $a$ for their sum, $i=x_{SS'}$, and $\Lambda$ for the number of arrows forbidden for both. Call the nine cells with $X\in\{S,C,T\}$ and $Y'\in\{S',C',T'\}$ the *large cells*, $a_L$ their sum, and the seven cells in the row of $Y$ or the column of $Y'$ the *small cells*; each small cell is at most $y$. Every row sum and column sum is at most $L<M$. A pair with $\omega'\ne\omega$ is **close** if $i>\frac34M$ and **far** otherwise.

#### A lemma on coinciding forbidden arrows

**Lemma.** If $i\le\frac34M$, then $\Lambda\le\frac9{10}Ma_L+16\,y\,a$; so $\Lambda\le\frac{10}{11}Ma$ for large $n$.

*Proof.* $\Lambda$ is the sum of the products $x_{XX'}x_{YY'}$ over the pairs of a forbidden pair $X\to Y$ of $\omega$ and a forbidden pair $X'\to Y'$ of $\omega'$ (as in Theorem 125, for $S\to S$ and $Y\to Y$ this counts ordered pairs of points, loops included). There are at most five forbidden pairs, so at most $25$ products. A product in which a forbidden pair involves $Y$ (or $Y'$) contains a cell of the row of $Y$ (or the column of $Y'$), that is, a small cell.

*The products of large cells.* They come from the pairs of forbidden pairs from $\{S\to S,C\to S,T\to C\}$:

$$
\Lambda_0=i^2+i\,x_{SC'}+i\,x_{CS'}+i\,x_{CC'}+x_{SC'}x_{ST'}+x_{SC'}x_{CT'}+x_{CS'}x_{TS'}+x_{CS'}x_{TC'}+x_{CC'}x_{TT'}
$$

(from $(S\to S,S'\to S')$, $(S\to S,C'\to S')$, $(C\to S,S'\to S')$, $(C\to S,C'\to S')$, $(S\to S,T'\to C')$, $(C\to S,T'\to C')$, $(T\to C,S'\to S')$, $(T\to C,C'\to S')$, $(T\to C,T'\to C')$). Split each of the last eight products as $\frac1{10}+\frac9{10}$ of itself. Then, as one checks by expanding,

$$
\begin{aligned}
Ma_L-\Lambda_0={}&i\Big(M-i-\tfrac{x_{SC'}+x_{CC'}+x_{CS'}}{10}\Big)+x_{SC'}\Big(M-\tfrac9{10}i-\tfrac{x_{ST'}+x_{CT'}}{10}\Big)+x_{CS'}\Big(M-\tfrac9{10}i-\tfrac{x_{TS'}+x_{TC'}}{10}\Big)\\
&+x_{CC'}\Big(M-\tfrac9{10}i-\tfrac{x_{TT'}}{10}\Big)+(x_{ST'}+x_{CT'})\Big(M-\tfrac9{10}x_{SC'}\Big)+(x_{TS'}+x_{TC'})\Big(M-\tfrac9{10}x_{CS'}\Big)+x_{TT'}\Big(M-\tfrac9{10}x_{CC'}\Big).
\end{aligned}
$$

Every bracket is at least $\frac1{10}M$:

- first bracket: $x_{SC'}+x_{CC'}\le|C'|\le M$ (column of $C'$) and $x_{CS'}\le|S'|-i\le M-i$ (column of $S'$), so the subtracted amount is at most $i+\frac M{10}+\frac{M-i}{10}=\frac9{10}i+\frac M5\le\frac{27}{40}M+\frac8{40}M=\frac78M$;
- second and third: $x_{ST'}+x_{CT'}\le M$ (column of $T'$), $x_{TS'}+x_{TC'}\le M$ (row of $T$), so at least $M-\frac{27}{40}M-\frac M{10}>\frac15M$;
- fourth: at least $M-\frac{27}{40}M-\frac M{10}$;
- the last three: each cell is at most $M$, so at least $\frac1{10}M$.

So $\Lambda_0\le\frac9{10}Ma_L$.

*The other products.* Each contains a small cell, at most $y$, and its other factor is a cell (possibly the same one); so it is at most $y$ times a cell, at most $ya$. There are at most $25-9=16$ of them, so their sum is at most $16ya$.

Together $\Lambda\le\frac9{10}Ma_L+16ya\le(\frac9{10}M+16y)a\le\frac{10}{11}Ma$ as soon as $16y\le\frac{M}{110}$, which holds for large $n$ since $y=O(\log L)$. **Q.E.D.**

#### The far pairs

As in Theorem 125, with these changes.

- *The events $E_v$.* For $v\notin\mathcal U\cup\mathcal U'$, $E_v$ is the event that $v$ sends an arrow into $S$, into $C$ and into $T$, and in variant $\beta$ also that $v$ receives an arrow from $T$. These are the requirements of $v$ in (d1), (d2), (d3), (d5). The arrows concerned join $v$ to $\mathcal U$; for different $v$ they are different, and none of them is forbidden for $\omega$ or $\omega'$ (forbidden arrows join two points of $\mathcal U\cup\mathcal U'$). Let $e_0=P(E_v)$: $e_0=(1-2^{-k})(1-2^{-c})(1-2^{-t})$ in variant $\alpha$, and $e_0=(1-2^{-k})(1-2^{-c})(1-2^{-t})^2$ in variant $\beta$. As $e_0\ge\frac12$, $P(E_v\wedge E'_v)\le e_0^2(1+4P(\neg E_v\wedge\neg E'_v))$ as there.
- *$P(\neg E_v\wedge\neg E'_v)$* is at most the sum, over a failing requirement of $\omega$ (no arrow from $v$ into $X$, $X\in\{S,C,T\}$, or no arrow from $T$ to $v$) and a failing requirement of $\omega'$, of the probability that both fail. These are at most $4\times4=16$ terms. Each is $2^{-|X|}2^{-(|X'|-|X\cap X'|)}$ or smaller (when one requirement is an arrow into $X$ and the other an arrow out of $X'$, the arrows are different and the term is $2^{-|X|-|X'|}$), and $2^{-|X|}\le3L/n$ for $X\in\{S,C,T\}$. Define a *large overlap* as in Theorem 125: $|X\cap X'|>|X'|-2\log_2L$ for some $X\in\{S,C,T\}$, $X'\in\{S',C',T'\}$. Then
$$
\prod_vP(E_v\wedge E'_v)\le e_0^{\,2(n-|\mathcal U\cup\mathcal U'|)}\Delta,\qquad\Delta\le e^{192/L}\text{ without a large overlap},\qquad\Delta\le e^{192L}\text{ always}.
$$
- *Lower bound for $\pi$.* Every factor of $\pi$ is at least the corresponding power of $e_0$ or of $(1-2^{-y})$, and the exponents of $(1-2^{-y})$ add up to at most $3L+y$; so $\pi\ge2^{-F}e_0^{\,n}(1-2^{-y})^{3L+y}\ge(1-4/L)\,2^{-F}e_0^{\,n}$. With $|\mathcal U\cup\mathcal U'|\le8M$, (1) of Theorem 125 holds: $P(G_\omega\wedge G_{\omega'})\le(1+o(1))\pi^22^{\Lambda}\Delta$.
- *Counting.* As there, with four sets: the number of $\omega'$ with given cells of sum $a$ is at most $(1+o(1))N(M^2/n)^a$. There are at most $(a+1)^{16}$ patterns of cells with a given $a$, and at most $(4M)^{16}$ in all.
- *Summing.* The pairs with $a=0$ have $\Lambda=0$ and no large overlap (as $k,c,t>2\log_2L$) and give at most $(1+o(1))E[W'']^2$. For $a\ge1$ the lemma gives $2^\Lambda\le(2n)^{10a/11}$, so the pairs with given cells give at most $2E[W'']^2(2M^2n^{-1/11})^a\Delta$. A large overlap has more than $L-4\log_2L>L/3$ points, all counted in $a$, and then $e^{192L}(2M^2n^{-1/11})^a\le n^{-L/40}$. So the far pairs with $a\ge1$ give
$$
E[W'']^2\Big(3\sum_{a\ge1}(a+1)^{16}(2M^2n^{-1/11})^a+2(4M)^{16}n^{-L/40}\Big)=o(E[W'']^2).
$$

#### The close pairs

As in Theorem 125, with these changes.

- A new point of $S'$ is of kind a if it lies in $O$ and of kind u if it lies in $C\cup T\cup Y$; the kind-u points can be chosen in at most $(3M)^B$ ways.
- *The cost arrows* are the same: for every new point $z$ the $i$ arrows from $O_S=S\cap S'$ to $z$, and for $z$ of kind a also the $i$ arrows from $z$ to $O_S$. None is forbidden for $\omega$: an arrow forbidden for $\omega$ that begins in $S$ ends in $S$, and $z\notin S$; and forbidden arrows join two points of $\mathcal U$, while a point of kind a is not in $\mathcal U$.
- *One pair.* Let $U_0=\mathcal U\cup S'$ and let $G^-_\omega$ be (f) together with the requirements (d1), (d2), (d3), (d5) of the points outside $U_0$ (that is, (d4) and all requirements of points of $U_0$ are dropped). The dropped factor of $\pi$ is at most $(1-3L/n)^{-4|U_0|}(1-2^{-y})^{-(3L+y)}=1+o(1)$, so $P(G^-_\omega)\le(1+o(1))\pi$. Every arrow involved in $G^-_\omega$ is forbidden for $\omega$ or has an end point outside $U_0$ (the arrows of (d5) go from $T$ to a point outside $U_0$). The cost arrows join two points of $U_0$ and are not forbidden for $\omega$; so they are independent of $G^-_\omega$, and $P(G_\omega\wedge G_{\omega'})\le(1+o(1))\pi2^{-i(2A+B)}$.
- For a fixed $S'$ the events $G_{\omega'}$ over the configurations $\omega'$ with first set $S'$ exclude each other, because $S'$ determines the configuration. The counting is as there, with $(3M)^B$: the close pairs with given $m\ge1$ give at most $2\pi(m+1)(3M^2n^{-1/2})^m$, and all close pairs at most $n^{-1/3}E[W'']$.

So $E[W''^2]\le(1+o(1))E[W'']^2+(1+o(1))E[W'']$.

### Step 3: a good configuration gives a partition, with probability near 1

Fix $\omega$ and condition on $G_\omega$. This involves only arrows that end in $\mathcal U$ and, in variant $\beta$, the arrows from $T$ to $O$ (requirement (d5)). In particular no arrow from $O\cup S\cup C\cup Y$ to $O$ has been looked at, and in variant $\alpha$ no arrow into $O$ at all.

Look at the arrows from $O$ to $Y$. Let $P_w$ be the set of the points of $O$ that send none, and $A=O\setminus P_w$. A point of $O$ lies in $P_w$ with probability $2^{-y}\in(\frac12L^{-2},L^{-2}]$, independently; so $|P_w|\ge n/(4L^2)$ and $|A|\ge n/2$ outside an event of probability $e^{-n^{1/2}}$. These sets were selected by arrows that leave their points. No arrow into them from $O\cup S\cup C\cup Y$ has been looked at, and in variant $\alpha$ none from $T$ either. So every point of $O\cup S\cup C\cup Y$ (and in variant $\alpha$ every point) sends an arrow into $P_w$ and into $A$, except with probability $2n\,2^{-n/(4L^2)}$. In variant $\beta$, $G_\omega$ constrains the arrows from $T$ to $O$ only through (d5), and $P_w$, $A$ are decided by the arrows from $O$ to $Y$, which are other arrows. Given $G_\omega$ and $P_w$, the sets of arrows from $T$ to the different points $v\in O$ are independent, each conditioned only to be non-empty; so for a fixed point $\tau\in T$ and $v\in O$ the arrow $\tau\to v$ is absent with probability $(2^{t-1}-1)/(2^{t}-1)<\frac12$, independently for different $v$. Hence a given point of $T$ sends no arrow into $P_w$ (into $A$) with probability at most $2^{-|P_w|}$ ($2^{-|A|}$), and the bound $2n\,2^{-n/(4L^2)}$ covers the points of $T$ as well.

The sets $S,C,T,Y,P_w,A$ are disjoint, non-empty and cover all points. By Lemma 38 they form a partition:

- $Z(S)=S\cup C$: (f) and (d1).
- $Z(C)=T$: (f) and (d2).
- $Z(T)$: variant $\alpha$: $Z(T)=Y$ by (f) and (d3). Variant $\beta$: $Z(T)=\emptyset$ by (d3).
- $Z(Y)$: the points of $O$ are in it exactly if they lie in $P_w$. Variant $\alpha$: the points of $S\cup C\cup T$ are not in it by (d4); the points of $Y$ are in it by (f) if $u$ has no loop, and not in it by (d4) if $u$ has a loop. So $Z(Y)=P_w\cup Y$ or $P_w$. Variant $\beta$: the points of $S\cup C$ are not in it by (d4); the points of $T$ are in it by (f); the points of $Y$ are in it by (f) if $u$ has no loop, and not by (d4) if it has one. So $Z(Y)=P_w\cup T\cup Y$ or $P_w\cup T$.
- $Z(P_w)=Z(A)=\emptyset$: shown above.

These are the sets of the frame. With $W$ the number of configurations for which $G_\omega$ holds and this succeeds, $E[W]\ge(1-\varepsilon_n)E[W'']$; since $E[W'']\to\infty$ by step 1, $E[W^2]\le E[W''^2]\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^2$, and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** The lemma, the sizes, the event, step 1 and step 3 are written in full. The far and close pairs follow [Theorem 125](125-frame-15831-second-moment.md) line by line; the changes (four sets, sixteen cells, the requirement (d5) of variant $\beta$, the constants $192$, $10/11$, $(3M)^B$) are listed above.
- **Why the size of $C$ costs $0.06L$.** $T=Z(C)$ must have $t\approx L-\log_2\log_2L$ points, since $Y$ (variant $\alpha$: $Z(T)$; variant $\beta$: the points with no arrow from $T$) has about $n2^{-t}$ points and must be small; and $|Z(C)|$ is about $\mu=n2^{-c}$, which can only be placed in a window of ratio $2$ by the choice of the integer $c$. The window $(\lambda t/2,\lambda t]$ balances the two ends; the price is the Poisson factor $e^{-tf(\mu/t)}$, at most $e^{-0.0597L}$. In Theorem 125, where $T$ is small, the same mismatch costs only $L^{-C}$.
- **Why the far pairs need a new lemma.** In Theorem 125 the cells of $T$ are small, and the lemma there gives $\frac45$. Here $T$ is large, and the worst case is the pair with $C'=C$, $T'=T$ and $|S\cap S'|=\frac34M$: then $\Lambda_0/(Ma_L)=(i^2+ic+ct)/(M(i+c+t))\to\frac{2.3125}{2.75}=0.841$. The lemma's $\frac9{10}$ has some room above it. The term $16ya$ is crude; it makes the lemma hold only for very large $n$ ($M\ge1760y$), which is enough for the theorem.
- **Brute-force check of the lemma** (`scripts/lemma133_check.py`): for each variant and $(L,y,n)=(12,2,60),(40,3,200),(40,6,140)$, 3000 random pairs of configurations (with near-diagonal pairs $C'=C$, $T'=T$ and pairs whose sets are permuted blocks of the first configuration). In all of them $\Lambda$ counted arrow by arrow equals the sum of the products of cells, the bracket identity holds, $\Lambda_0\le\frac9{10}Ma_L$ (largest ratio found $0.82$) and $\Lambda\le\frac9{10}Ma_L+16ya$. A random search over cell matrices with row and column sums at most $M$ and $i\le\frac34M$ (`scripts/lam_opt.py`, a local search, not a proof) found $0.837$ as the largest value of $\Lambda_0/(Ma_L)$, at the near-diagonal pair.
- **The first-moment values in `six-point-bounds.txt`** (removed in December 2026, in git history) for 8255407 and 16119727 are small ($\log_{10}$ about $1.5$ and $2.7$ at $L=24$). That bound is an upper bound over all sizes and lies far above $E[W'']$ for the sizes used here ($10^{-26}$ at $L=24$), so the two are consistent, but the bound says nothing about presence; the theorem is asymptotic. With the sizes chosen here the expected number of configurations passes $1$ only near $L=156$ and $L=183$.
- **The predicate.** `CentralFrames.seedThreeLevelChain` recognises the four frames. Among all frames with at most six points it holds exactly for 8255407, 16119727, 16242685 (open) and 16244605 (MOMENT) (a scratch run of the time, `predicates-run.txt`, not kept); none is absent, oscillating or almost absent by any rule.
- Checked by a second AI session, not reviewed by a person. It re-derived every step and found one gap, now closed: in variant $\beta$ the arrows from $T$ into $P_w$ and $A$ do not follow from (d5) alone (the paragraph on them in step 3 was rewritten as it suggested). It verified the lemma by hand and numerically (4000 pairs arrow by arrow; a hill-climb over the cells found at most $0.841$, the near-diagonal pair, against the bound $0.9$), recomputed the expected numbers, and found no absence rule of the classifier that holds for the three classes.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the lemma (nine products of large cells, the identity with $\frac1{10}+\frac9{10}$, the seven bracket bounds, the at most 16 remaining products each at most $ya$) was derived again and tested on about 21,000 pairs; far and close pairs follow Theorem 125, in variant $\beta$ with (d5) ending outside $U_0$. The final bound $\frac{10}{11}Ma$ needs $M\ge1760y$, as the text says.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S133`, `S133_chi`, `S133_six` (`Maths/Statements/S133.lean`, `Maths/Random/S133*.lean`): all four classes are present at p = 1/2 (limit only), through a general form covering both variants; other size windows, a cruder bound for the far pairs instead of the lemma on coinciding forbidden arrows, step 3 by a global event; the exact π_α, π_β and first-moment exponent and the remarks not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
