# Theorem 143: Frame 215 with a complete point and a thin anchor that has one absent arrow to frame 215

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Frame 30207 is frame 215 with a complete point $K$. Here a point $y$ is added that has $K$ as host and exactly one absent arrow to or from one of the three clusters $S,C,P$ of frame 215. Eleven such six-point classes were open; the notes on them ([six-point-frames.md](../six-point-frames.md), "The largest remaining group") judged them unlikely, because with the usual single-point anchor $P_y=\{v\}$ every point of $S$, $C$ and $P$ must have the prescribed arrow to $v$, at a cost of a factor $1/n$ per cluster of about $L$ points.

The construction here uses a **thin anchor**: $P_y=Y$ is a set of $r=\lceil\log_2L\rceil+1$ points, and the host cluster is $P_K=Z(Y)$ minus the configuration, about $n/(4L)$ points. Then a point of $S$, $C$ or $P$ sends an arrow into $Y$ with probability $1-2^{-r}\ge1-1/(2L)$, so the arrows from the clusters of frame 215 to $y$ cost only a constant factor. The one absent arrow between $y$ and a cluster $X\in\{S,C,P\}$ costs $2^{-r|X|}$, and it is paid for by the $\binom nr$ choices of $Y$: the factor is $(n2^{-|X|})^{r}/r!$, where $n2^{-|X|}$ is one of the numbers $U,\mu,\nu$ of [Theorem 45](045-frame-215-present.md), between $\frac12$ and $3L$. So the expected number of configurations is that of frame 215, $e^{\Theta(L)}$, times a factor $e^{-O(\log^{2}L)}$. Every configuration is determined by the cluster $S$, and the second moment of [Theorem 45](045-frame-215-present.md) goes through with the set $Y$ added. (With two absent arrows between $y$ and frame 215 the cost would be $2^{-r(|X|+|X'|)}$, about $n^{-r}$ times a power of $L$, which the choices of $Y$ cannot pay for; the classifier finds all those frames absent.)

## Statement

**Theorem 143.** Let $p=\tfrac12$. Let $\mathcal F$ have the central point $x$ and the non-central points $K,S,C,P,y$ such that

- (T1) among $K,S,C,P$ exactly the arrows $S\to S$, $C\to S$ and $C\to P$ are absent (so $S,C,P$ form frame 215 with $S,C,P$ in the roles of $y_3,y_2,y_1$ of [Lemma 29](029-frame-215-determined.md), and $K$ has all arrows to and from them);
- (T2) $K\not\to y$, and $y\to K$;
- (T3) among the six arrows between $y$ and $\{S,C,P\}$ ($S\to y$, $C\to y$, $P\to y$, $y\to S$, $y\to C$, $y\to P$) exactly one is absent;
- (T4) the loop at $y$ may be present or absent.

Then $\mathcal F$ is present.

By (T2) $K$ is a host for $y$. By [Lemma 38](038-set-equations.md), with $[\cdot]$ meaning "if the arrow is absent":

$$
N_S=\{S,C\}\cup\{y:[y\not\to S]\},\quad N_C=\{y:[y\not\to C]\},\quad N_P=\{C\}\cup\{y:[y\not\to P]\},
$$

$$
N_y=\{K\}\cup\{y:[y\not\to y]\}\cup\{t\in\{S,C,P\}:[t\not\to y]\},\qquad N_K=N_x=\emptyset .
$$

We call the six possibilities of (T3) the **cases** $Sy$, $Cy$, $Py$ (an arrow into $y$ absent) and $yS$, $yC$, $yP$ (an arrow from $y$ absent).

**Corollary 143.** The following twelve six-point classes are present at $p=\tfrac12$. The first eleven were open; 16121597 was already present (classifier status MOMENT).

| Class | absent arrows | $K$ | $S$ | $C$ | $P$ | $y$ | case | loop at $y$ |
|---|---|---|---|---|---|---|---|---|
| 8370167 | 14 32 35 54 55 | $y_1$ | $y_5$ | $y_3$ | $y_2$ | $y_4$ | $Sy$ | yes |
| 8108023 | 14 32 35 44 54 55 | $y_1$ | $y_5$ | $y_3$ | $y_2$ | $y_4$ | $Sy$ | no |
| 16056315 | 13 42 43 45 55 | $y_1$ | $y_5$ | $y_4$ | $y_2$ | $y_3$ | $Cy$ | yes |
| 16052207 | 15 33 42 43 45 55 | $y_1$ | $y_3$ | $y_4$ | $y_2$ | $y_5$ | $Cy$ | no |
| 16119805 | 12 32 43 45 55 | $y_1$ | $y_5$ | $y_4$ | $y_3$ | $y_2$ | $Py$ | yes |
| 16119741 | 12 22 32 43 45 55 | $y_1$ | $y_5$ | $y_4$ | $y_3$ | $y_2$ | $Py$ | no |
| 16121341 | 12 25 43 45 55 | $y_1$ | $y_5$ | $y_4$ | $y_3$ | $y_2$ | $yS$ | yes |
| 8109791 | 21 24 35 44 54 55 | $y_3$ | $y_4$ | $y_2$ | $y_1$ | $y_5$ | $yS$ | no |
| 16121597 | 12 24 43 45 55 | $y_1$ | $y_5$ | $y_4$ | $y_3$ | $y_2$ | $yC$ | yes |
| 8187887 | 15 33 42 43 54 55 | $y_1$ | $y_3$ | $y_4$ | $y_2$ | $y_5$ | $yC$ | no |
| 16121725 | 12 23 43 45 55 | $y_1$ | $y_5$ | $y_4$ | $y_3$ | $y_2$ | $yP$ | yes |
| 8371934 | 11 21 24 35 54 55 | $y_3$ | $y_1$ | $y_2$ | $y_4$ | $y_5$ | $yP$ | no |

*Proof.* The labellings are read off the absent arrows. The classifier rule `CentralFrames.thinAnchor215` accepts exactly these twelve classes among all frames with at most six points. **Q.E.D.**

## Proof

Throughout $q=\tfrac12$, $L=\log_2n$, and "for large $n$" is understood. For a set $X$ of points, $Z(X)$ is the set of points that send no arrow into $X$, and $T(X)$ the set of points that receive no arrow from $X$. "$u\to X$" means that $u$ sends an arrow into $X$, and "$X\to u$" that some point of $X$ sends one to $u$.

### 1. Sizes and configurations

Take $k,c,j$ as in [Theorem 45](045-frame-215-present.md): $U=nq^{k}\in(\sqrt2L,2\sqrt2L]$, $\mu=nq^{c}\in(L/(2\sqrt2),L/\sqrt2]$, $j=\lceil L\rceil$, $\nu=nq^{j}\in(\frac12,1]$. Put

$$
r=\lceil\log_2L\rceil+1,\qquad\text{so }\ \frac1{4L}<q^{r}\le\frac1{2L},
$$

and, for case $Sy$ only, let $D$ be the set of the $d=\lceil nr/(2L)\rceil$ points with the smallest labels, and $\lambda=dq^{k}$, so $r/\sqrt2<\lambda\le\sqrt2\,r+o(1)$.

A **configuration** is $\omega=(S,C,P,Y)$, disjoint sets of sizes $k,c,j,r$; in case $Sy$ we ask $Y\subseteq D$; in case $yS$, that every label in $Y$ is smaller than every label in $C$; in case $Cy$, that every label in $Y$ is smaller than every label in $P$. Write $U_\omega=S\cup C\cup P\cup Y$ and $O=V\setminus U_\omega$ ($V$ the set of all points). Let $E(S)$ be the set of the $k^{2}$ arrows inside $S$ (loops included).

**The absent arrows** $F_\omega$: all arrows of $C\times(S\cup P)$, and the **block** of the case,

| case | $Sy$ | $Cy$ | $Py$ | $yS$ | $yC$ | $yP$ |
|---|---|---|---|---|---|---|
| block | $S\times Y$ | $C\times Y$ | $P\times Y$ | $Y\times S$ | $Y\times C$ | $Y\times P$ |

and, if $y$ has no loop, all $r^{2}$ arrows of $Y\times Y$.

**The requirements** $I_\omega$ (each asks for at least one arrow to be present):

- (O) every $v\in O$: $v\to S$, $v\to C$, $v\to P$, $C\to v$; in case $Sy$, moreover $S\to v$ if $v\in D$; in case $Py$, moreover $P\to v$.
- (B) every point of $P$: $\to S$; every point of $S\cup C\cup P$: $\to C$; every point of $S\cup P$: $\to P$.
- (Y1) every point of $Y$ sends an arrow into each of $S$, $C$, $P$, except into the cluster of the block in cases $yS$, $yC$, $yP$.
- (Y2) the *hitting* requirement: every point of each cluster $t\in\{S,C,P\}$ with $t\to y$ sends an arrow into $Y$; if $y$ has a loop, every point of $Y$ does too.
- (Y3) in cases $Sy$, $Py$, $yP$, $yC$: $C\to u$ for every $u\in Y$.

$G_\omega$ is the event that the arrows of $F_\omega$ are absent and all requirements hold. $S$ is **good** if it is independent and $G_\omega$ holds for some configuration $\omega$ with first set $S$; $W$ is the number of good $k$-sets.

**(a) Structure.** Every requirement concerns arrows from the points of a cluster $A$ to a cluster $B$ such that $A\to B$ in $\mathcal F$ (here $O$ counts as one more cluster, with arrows to and from each of $S,C,P$, as the points of $O$ will lie in $P_x\cup P_K$) (for (O), $x\to S,C,P$ and $C\to x$, $C\to K$; for (Y3), $C\to y$), and every arrow of $F_\omega\cup E(S)$ joins clusters $A,B$ with $A\not\to B$. So no requirement involves an arrow of $F_\omega\cup E(S)$, and

$$
G_\omega=\{F_\omega\text{ absent}\}\cap I_\omega,\qquad I_\omega\ \text{increasing in the arrows outside }F_\omega\cup E(S). \tag{1}
$$

Every arrow of $F_\omega$ has an endpoint outside $S$ (no block lies in $S\times S$). $F_\omega$ and the requirements (B), (Y1)–(Y3) concern only arrows with both ends in $U_\omega$; the requirements (O) only arrows between $O$ and $S\cup C\cup P$. Each requirement in (O) fails with probability $q^{k}$, $q^{c}$ or $q^{j}$, at most $3L/n$.

**(b) A configuration is determined by $S$.** Suppose $S$ is independent and $G_\omega$ holds. Then:

- $Z(S)\setminus S$ is $C$, or $C\cup Y$ in case $yS$: the points of $O$, $P$ and (outside case $yS$) $Y$ send arrows into $S$; those of $C$ (and $Y$ in case $yS$) do not. In case $yS$, $Y$ is the set of the $r$ smallest labels of $Z(S)\setminus S$.
- Let $R$ be the set of points outside $Z(S)$ that receive no arrow from $C$. The points of $O$ receive one by (O). So $R=P$ if the points of $Y$ receive one or $Y\subseteq Z(S)$ (cases $Sy$, $Py$, $yP$, $yC$ by (Y3); case $yS$); $R=P\cup Y$ in case $Cy$, where $Y$ is the set of the $r$ smallest labels of $R$. (In case $Cy$, $C$ is determined by $S$ before $R$ is formed.)
- Case $Sy$: $Y$ is the set of points of $D\setminus(S\cup C\cup P)$ that receive no arrow from $S$ (by (O) the points of $O\cap D$ receive one). Case $Py$: $Y=T(P)\setminus(S\cup C\cup P)$ (by (O)). Case $yP$: $Y=Z(P)\setminus C$ (the points of $O$, $S$, $P$ send arrows into $P$ by (O) and (B)). Case $yC$: $Y=Z(C)$ (by (O), (B)).

So for each $S$ at most one $G_\omega$ holds, and $\mathbf 1[S\text{ good}]=\sum_{\omega\ni S}\mathbf 1[G_\omega]$, as in Theorem 45.

**(c) The probability of a configuration.** Conditionally on $S$ being independent, by (1) and Harris's inequality (all requirements are increasing in independent arrows),

$$
P(G_\omega\mid S\text{ indep.})=q^{|F_\omega|}\,P\big(I_\omega\mid F_\omega\cup E(S)\text{ absent}\big)\ \ge\ q^{|F_\omega|}\ \iota_\omega\prod_{v\in O}e(v),
$$

where $e(v)$ is the probability of the requirements (O) of $v$ (four of them, or five) and $\iota_\omega$ the product of the probabilities of the single requirements (B), (Y1)–(Y3). With $(1-x)\ge e^{-x-x^{2}}$: the requirements (B) give the factor $\iota_{45}\ge1-O(L^{2}/n)$ of Theorem 45; (Y1) and (Y3) give at least $(1-q^{k})^{4r}\ge1-o(1)$; (Y2) concerns at most $k+c+j+r\le3L+r+2$ points, each failing with probability $q^{r}\le1/(2L)$, and gives at least $e^{-1.6}$. So $\iota_\omega\ge e^{-2}$. The upper bound

$$
P(G_\omega\mid S\text{ indep.})\le q^{|F_\omega|}\prod_{v\in O}e(v) \tag{2}
$$

holds trivially. Both bounds depend on $\omega$ only through the sizes, except in case $Sy$ through $|D\cap U_\omega|\le4L$, which changes $\prod e(v)$ by a factor at most $(1-q^{k})^{-4L}=1+o(1)$.

### 2. The first moment

Let $\sigma=\sum_{\omega\ni S}P(G_\omega\mid S\text{ indep.})$ (the same for all $S$ up to a factor $1+o(1)$ in case $Sy$; take the smallest), so $E[W]\ge\binom nkq^{k^{2}}\sigma$. Compare with Theorem 45, where $E[W_{45}]=\binom nkq^{k^{2}}N_{45}\,q^{c(k+j)}e_0^{\,n-k-c-j}\iota_{45}$ with $N_{45}=\binom{n-k}c\binom{n-k-c}j$ and $e_0=(1-q^{k})(1-q^{c})^{2}(1-q^{j})$.

Let $N$ be the number of configurations with first set $S$. Here $|O|=n-k-c-j-r$, so the four requirements of (O) give at least $e_0^{\,n-k-c-j}$. Hence $E[W]\ge E[W_{45}]\cdot\Xi$ with

$$
\Xi=\frac{N}{N_{45}}\,q^{|\text{block}|}\cdot q^{r^{2}[\text{no loop}]}\cdot e^{-2}\cdot\Theta,
$$

where $\Theta$ is the fifth requirement of (O): $(1-q^{k})^{d}\ge e^{-\lambda(1+o(1))}\ge e^{-1.5r}$ in case $Sy$, $(1-q^{j})^{n}\ge e^{-1.01}$ in case $Py$, and $1$ otherwise. The first factor times the block:

| case | $N/N_{45}$ at least | block | product at least |
|---|---|---|---|
| $Sy$ | $\binom{d-4L}{r}$ | $q^{kr}$ | $(1-o(1))\lambda^{r}/r!\ge(0.7e)^{r}/(e\sqrt r)\ge1/(e\sqrt r)$ |
| $Py$, $yP$ | $\binom{n-4L}{r}$ | $q^{jr}$ | $(1-o(1))\nu^{r}/r!\ge2^{-r-1}/r!$ |
| $yC$ | $\binom{n-4L}{r}$ | $q^{cr}$ | $(1-o(1))\mu^{r}/r!\ge1/r!$ |
| $yS$ | $\frac{c!}{(c+r)!}(n-4L)^{r}$ | $q^{kr}$ | $\big(U/(2L)\big)^{r}/2\ge2^{-r/2-1}$ |
| $Cy$ | $\frac{j!}{(j+r)!}(n-4L)^{r}$ | $q^{cr}$ | $\big(\mu/(2L)\big)^{r}/2\ge6^{-r}/2$ |

(In case $yS$, $N=\binom{n-k}{c+r}\binom{n-k-c-r}{j}$, one configuration per $(c+r)$-set, and $N/N_{45}=\frac{c!}{(c+r)!}\cdot\frac{(n-k-c-j)!}{(n-k-c-j-r)!}$; in case $Cy$, $N=\binom{n-k}{c}\binom{n-k-c}{j+r}$, similarly. In case $Sy$, $N$ is a sum over $(C,P)$ of $\binom{|D\setminus(S\cup C\cup P)|}{r}$.) So in all cases, for large $n$,

$$
\Xi\ \ge\ e^{-(\ln2)r^{2}-r\ln r-4r}\ \ge\ e^{-\log_2^{2}L},\qquad E[W]\ \ge\ L^{-8}e^{0.49L-\log_2^{2}L}\to\infty
$$

by [Lemma 46](046-frame-215-first-moment.md); and $\sigma\ge n^{-5}$ as there, since $\binom nkq^{k^{2}}\le e^{U}\le n^{4.4}$.

**Numerical check** (`scripts/thm143_expected.py`, the lower bound of (c) summed exactly, natural logarithms; minimum (at both sides of every step of the sizes) and maximum over $n$ in $[L_0,L_0+1)$):

| class | case | loop | $L_0=64$ | $128$ | $256$ | $512$ | $1024$ | $E[W]>1$ from $L\approx$ |
|---|---|---|---|---|---|---|---|---|
| 8370167 | $Sy$ | yes | 5 to 24 | 33 to 66 | 93 to 152 | 215 to 327 | 463 to 680 | 53 |
| 8108023 | $Sy$ | no | $-40$ to $-11$ | $-23$ to 20 | 23 to 95 | 131 to 257 | 363 to 595 | 179 |
| 16119805 | $Py$ | yes | $-7$ to 15 | 19 to 55 | 76 to 139 | 196 to 312 | 441 to 662 | 77 |
| 16119741 | $Py$ | no | $-51$ to $-19$ | $-37$ to 11 | 7 to 83 | 112 to 243 | 341 to 578 | 212 |
| 16121341 | $yS$ | yes | 15 to 31 | 45 to 74 | 106 to 161 | 229 to 337 | 478 to 690 | 31 |
| 8109791 | $yS$ | no | $-29$ to $-5$ | $-11$ to 28 | 36 to 103 | 145 to 265 | 378 to 604 | 153 |
| 16056315 | $Cy$ | yes | 4 to 20 | 32 to 61 | 92 to 147 | 214 to 322 | 462 to 673 | 55 |
| 16052207 | $Cy$ | no | $-41$ to $-15$ | $-24$ to 17 | 22 to 91 | 130 to 252 | 362 to 589 | 180 |
| 16121725 | $yP$ | yes | $-6$ to 16 | 19 to 56 | 77 to 140 | 196 to 313 | 441 to 663 | 76 |
| 8371934 | $yP$ | no | $-51$ to $-18$ | $-37$ to 11 | 7 to 84 | 112 to 243 | 342 to 579 | 211 |
| 16121597 | $yC$ | yes | 27 to 43 | 63 to 92 | 132 to 188 | 265 to 373 | 525 to 736 | 22 |
| 8187887 | $yC$ | no | $-18$ to 6 | 7 to 45 | 63 to 127 | 181 to 299 | 425 to 647 | 97 |

The smallest value of $\ln E[W]/L$ over $2048\le L<4096$ is between $0.40$ and $0.50$ for the twelve classes, against $0.47$ to $0.69$ for frame 215 itself. The count is an honest one: each partition of this shape is counted once, through its cluster $S$.

### 3. Far pairs

**Lemma 143.a** (Lemma 48 with the set $Y$). There is $\varepsilon_n\to0$ such that for all $k$-sets $S,S'$ with $|S\cap S'|=i\le L/3$,

$$
\sum_{\omega\ni S,\ \omega'\ni S'}P(G_\omega\wedge G_{\omega'}\mid S,S'\text{ indep.})\le(1+\varepsilon_n)\,\sigma^{2}.
$$

*Proof.* Fix $\omega,\omega'$, write $U=U_\omega$, $U'=U_{\omega'}$, and let $\mathrm{Ov}=(U\cap U')\setminus(S\cap S')$, $a=|\mathrm{Ov}|$.

*Absent arrows.* Conditionally on $E(S)\cup E(S')$ being absent, $F_\omega\cup F_{\omega'}$ is absent with probability $q^{|F_\omega|+|F_{\omega'}|-\Lambda}$, where $\Lambda\le|F_\omega\cap F_{\omega'}|+|F_\omega\cap E(S')|+|F_{\omega'}\cap E(S)|$. Each arrow counted here has both ends in $U\cap U'$ and, by 1 (a), an end outside $S$ (if it is in $F_\omega$) or outside $S'$ (if in $F_{\omega'}$), hence an end in $\mathrm{Ov}$. The three sets are pairwise disjoint ($F_{\omega'}\cap E(S')=\emptyset$, $F_\omega\cap E(S)=\emptyset$, and an arrow of $E(S)\cap E(S')$ is in neither $F$). So

$$
\Lambda\le2a\,(i+a). \tag{3}
$$

For large $a$ a finer bound is needed. Split the arrows counted in $\Lambda$ into those with an end in $(Y\cup Y')\cap U\cap U'$ — at most $2r$ points, each the end of at most $2|U\cap U'|\le2(i+a)$ such arrows — and the others. An arrow of $F_\omega$ without an end in $Y$ lies in $C\times(S\cup P)$, and likewise for $\omega'$. So the others are counted exactly as in [Lemma 48](048-frame-215-few-common.md), with its overlaps $x_1,\dots,x_8$ between $S,C,P$ and $S',C',P'$, $A=x_1+x_3+x_5$, $B=x_2+x_4+x_8$:

$$
\Lambda\le iA+\min(A,c)\,B+4r\,(i+a),\qquad A+B\le a. \tag{4}
$$

*Outside points.* For $v\notin U\cup U'$ let $E_v$, $E'_v$ be its requirements (O) for $\omega$ and $\omega'$. They concern the arrows between $v$ and $S\cup C\cup P$, resp. $S'\cup C'\cup P'$; each single requirement fails with probability at most $3L/n$, and two failures of the same kind ("no arrow from $v$ into $X$ and into $X'$", or "no arrow from $X$ to $v$ and from $X'$ to $v$") have probability $q^{|X\cup X'|}$. This is the situation of step 1 of [Lemma 48](048-frame-215-few-common.md) (with five requirements per point instead of four in cases $Sy$, $Py$; the extra ones, "$S\to v$" and "$P\to v$", are of the second kind with $X\in\{S,P\}$), and gives $\prod_{v}P(E_v\wedge E'_v)\le\prod_vP(E_v)P(E'_v)\cdot\Delta$ with $\Delta\le\exp(C/L+o(1))$ if there is no *large overlap* ($|X\cap X'|>|X'|-2\log_2L$ for some $X\in\{S,C,P\}$, $X'\in\{S',C',P'\}$), and $\Delta\le e^{CL}$ always, for an absolute constant $C$. Since $|S\cap S'|\le L/3$ and $S,C,P$ have at least $L/2$ points, a large overlap needs $a\ge L/2-2\log_2L$.

*Pairs without any overlap* ($a=0$, so $U\cap U'=S\cap S'$). Keep all of $G_\omega$ and $G_{\omega'}$ except the requirements (O) of $\omega$ for the points of $U'\setminus U$ and of $\omega'$ for the points of $U\setminus U'$ (at most $4L$ points, five requirements each, a factor $(1-15L/n)^{-8L}=1+o(1)$). What is kept concerns: $F_\omega$ and the inside requirements of $\omega$ (arrows inside $U$); the same for $\omega'$ (inside $U'$); the requirements (O) of the points $v\notin U\cup U'$ (arrows between $v$ and $U\cup U'$). An arrow inside both $U$ and $U'$ lies inside $S\cap S'$, is fixed absent, and occurs in none of these events. So, given $S,S'$ independent, the only dependence is between $E_v$ and $E'_v$, and

$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,P(G_\omega)\,P(G_{\omega'})\,\Delta\le(1+o(1))\,e^{C/L}\,P(G_\omega)P(G_{\omega'})
$$

(conditional probabilities given $S$, $S'$ independent; the events kept for $\omega$ do not involve the arrows of $E(S')\setminus E(S)$, which join a point of $S'\setminus S\subseteq U'\setminus U$ to a point of $S'$, so their probability is the same given $S$ alone). Summed over these pairs: at most $(1+o(1))\sigma^{2}$.

*Pairs with $a\ge1$.* Drop all inside requirements. By (c), (2) and $\iota_\omega,\iota_{\omega'}\ge e^{-2}$,

$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,e^{4}\,P(G_\omega)P(G_{\omega'})\;q^{-\Lambda}\,\Delta .
$$

*Counting.* Describe the overlaps by the 15 numbers $|X\cap X'|$, $X\in\{S,C,P,Y\}$, $X'\in\{S',C',P',Y'\}$, $(X,X')\ne(S,S')$; their sum is $a$. The number of pairs $(\omega,\omega')$, with $\omega\ni S$ and $\omega'\ni S'$, with given overlaps is at most $(1+o(1))N^{2}(9L^{2}/n)^{a}$ (choose $\omega$ under its overlaps with $S'$, then $\omega'$ under the remaining ones; for a fixed $\omega$ the overlaps with $S'$ are already fixed, so the count must be of pairs): forcing one point of a set of $\omega'$ (at most $2L$ points) into a given set of at most $4L$ points divides the number of choices by at least $n/(9L^{2})$; for $Y'\subseteq D$ (case $Sy$) the factor is $r\cdot4L/(d-5L)\le9L^{2}/n$; in cases $yS$ and $Cy$ count the set $C'\cup Y'$, resp. $P'\cup Y'$, of size at most $2L$, which determines its two parts. Since $P(G_\omega)$ is the same for all $\omega$ up to $1+o(1)$, the pairs with given overlaps contribute at most $T\sigma^{2}$ with

$$
T\le2e^{4}\,(9L^{2}/n)^{a}\,q^{-\Lambda}\,\Delta .
$$

- $1\le a\le L/12$: no large overlap, and by (3) $q^{-\Lambda}\le2^{2a(L/3+L/12)}=n^{5a/6}$. So $T\le C'(9L^{2}n^{-1/6})^{a}$.
- $a>L/12$, $A\le L/2$: by (4), with $i+a\le L/3+|U'|\le4L$, $q^{-\Lambda}\le n^{A/3}\,2^{AB}\,2^{16rL}\le n^{A/3+B/2+16r}$, so $T\le2e^{4}(9L^{2})^{a}n^{-a/2+16r}e^{CL}\le n^{-L/40}$ for large $n$ (as $r=O(\log L)$).
- $A>L/2$: by (4), $q^{-\Lambda}\le n^{A/3}(n/\mu)^{B}n^{16r}\le n^{A/3+B+16r}$ ($c\le L$, $\mu\ge1$), so $T\le2e^{4}(9L^{2})^{a}n^{-2A/3+16r}e^{CL}\le n^{-L/4}$ for large $n$ ($a\le|U'|\le4L$).

There are at most $(a+1)^{15}$ overlap vectors with sum $a$, and at most $(4L+1)^{15}$ in all. So the pairs with $a\ge1$ contribute at most $\sigma^{2}\big(C'\sum_{a\ge1}(a+1)^{15}(9L^{2}n^{-1/6})^{a}+(4L+1)^{15}n^{-L/40}\big)=o(\sigma^{2})$. **Q.E.D.**

### 4. Near pairs

**Lemma 143.b** (Lemma 49 with the set $Y$). Let $S,S'$ be $k$-sets with $|S\cap S'|=k-m$, $1\le m\le L/4$. Then

$$
P(S\text{ good}\mid S,S'\text{ indep.})\le3\,(2m)^{m}(r+1)(9mL)^{r}\,\sigma .
$$

*Proof.* By (1) and Harris's inequality (an increasing event becomes less likely when more arrows are fixed absent), for every $\omega\ni S$,

$$
P(G_\omega\mid S,S'\text{ indep.})\le q^{|F_\omega|-|F_\omega\cap E(S')|}\,P\big(I_\omega\mid F_\omega\cup E(S)\text{ absent}\big)=P(G_\omega\mid S\text{ indep.})\;2^{|F_\omega\cap E(S')|}.
$$

Let $x_1=|C\cap S'|$, $x_2=|P\cap S'|$, $y_1=|Y\cap S'|$; these points lie in $S'\setminus S$, which has $m$ points. The arrows of $C\times(S\cup P)$ inside $S'$ number at most $x_1k$ (as in Lemma 49); those of the block inside $S'$ at most $y_1k$; those of $Y\times Y$ at most $y_1^{2}\le y_1r$. So $|F_\omega\cap E(S')|\le x_1k+y_1(k+r)$. The configurations with given $x_1,x_2,y_1$ are at most a fraction $(1+o(1))(mc/n)^{x_1}(mj/n)^{x_2}(3mL/n)^{y_1}$ of all (for $Y\subseteq D$: $mr/(d-5L)\le3mL/n$). With $2^{k}=n/U$ and $2^{r}\le4L$:

$$
P(S\text{ good}\mid S,S'\text{ indep.})\le(1+o(1))\,\sigma\sum_{x_1\le m}\Big(\frac{mc}{U}\Big)^{x_1}\sum_{x_2\ge0}\Big(\frac{mj}{n}\Big)^{x_2}\sum_{y_1\le r}\Big(\frac{3mL\,2^{r}}{U}\Big)^{y_1},
$$

and $3mL\,2^{r}/U\le12mL^{2}/(\sqrt2L)\le9mL$. (In case $yS$ the points of $C\cup Y$ are counted together and $c$ becomes $c+r$; still $m(c+r)/U\le m$, since $c+r<U$.) The first two sums are at most $(2m)^{m}$ and $1+o(1)$ (Lemma 49), the third at most $(r+1)(9mL)^{r}$. **Q.E.D.**

### 5. The second moment

Exactly as in the proof of [Theorem 45](045-frame-215-present.md), with $B_i=P(S,S'\text{ good}\mid S,S'\text{ indep.})$ and the same five ranges of $i=|S\cap S'|$ ([Lemma 47](047-pairs-of-independent-sets.md) is unchanged, since $k$ and $U$ are those of Theorem 45):

- $i\le L/3$: Lemma 143.a instead of Lemma 48; the terms add up to at most $(1+\varepsilon_n)(1+4L^{2}/\sqrt n)$.
- $L/3<i\le L/2$, and $L/2<i<k$ with $m=k-i>L/4$: $B_i\le1$ by 1 (b) (at most one configuration per set), and $\sigma\ge n^{-5}$; the bounds of Theorem 45 hold as written.
- $1\le m\le L/4$: by Lemma 143.b, $B_i\le3(2m)^{m}(r+1)(9mL)^{r}\sigma$; the term is at most $3(18mL^{3}n^{-3/4})^{m}(r+1)(9mL)^{r}/E[W]$, and $(9mL)^{r}\le(3L^{2})^{r}=e^{O(\log^{2}L)}$, so these terms add up to $o(1)$.
- $i=k$: $1/E[W]\to0$.

In case $Sy$, $\sigma$ depends on $S$ (through $|S\cap D|$) only by a factor $1+o(1)$, which is absorbed in every range. So $E[W^{2}]/E[W]^{2}\to1$ and $P(W=0)\to0$.

### 6. A good set gives a partition

**The event $\mathcal E$.** With probability tending to $1$:

- (E1) every point has more than $n/4$ successors;
- (E2) $|Z(Y')|\le2nq^{r}$ for every set $Y'$ of $r$ points;
- (E3) for every set $Y'$ of $r$ points and every point $w$, at least $nq^{r}/4$ points $z\notin Y'\cup\{w\}$ have $z\in Z(Y')$ and $w\to z$.

*Proof.* (E1) is Chernoff's bound. For (E2) and (E3) fix $Y'$ and $w$. The events $z\in Z(Y')$ ($z\notin Y'$) depend on disjoint sets of arrows and have probability $q^{r}$, so $|Z(Y')\setminus Y'|$ is binomial with mean at most $nq^{r}$; and the events "$z\in Z(Y')$ and $w\to z$" for $z\notin Y'\cup\{w\}$ depend on the disjoint sets $\{z\to u:u\in Y'\}\cup\{w\to z\}$ and have probability $q^{r+1}$, mean at least $nq^{r}/2-1$. By Chernoff's bounds each fails with probability at most $e^{-nq^{r}/20}\le e^{-n/(80L)}$; there are at most $n^{r+1}=e^{O(L\log L)}$ pairs $(Y',w)$. **Q.E.D.**

**The partition.** Suppose $\mathcal E$ holds and $S$ is good with configuration $\omega=(S,C,P,Y)$. Put

$$
P_K=Z(Y)\cap O,\qquad P_x=O\setminus Z(Y),\qquad P_S=S,\ P_C=C,\ P_P=P,\ P_y=Y .
$$

These sets are disjoint and cover $V$. $P_K$ and $P_x$ are non-empty, and every point $w$ sends an arrow into each: by (E3), $w$ has at least $nq^{r}/4\ge n/(16L)$ successors in $Z(Y)\setminus Y$, of which at most $|U_\omega|\le4L$ lie in $U_\omega$; by (E1) and (E2), $w$ has more than $n/4$ successors, of which at most $2nq^{r}+|U_\omega|\le n/L+4L$ lie outside $P_x$. Now check [Lemma 38](038-set-equations.md), $Z(P_t)=\bigcup_{c\in N_t}P_c$, for every $t$:

- $t=x,K$: $N_t=\emptyset$, and every point sends an arrow into $P_x$ and into $P_K$ (just shown).
- $t=S$: $S\subseteq Z(S)$ ($S$ independent), $C\subseteq Z(S)$ ($C\times S\subseteq F_\omega$), and in case $yS$ also $Y\subseteq Z(S)$ (block). The points of $O=P_K\cup P_x$ send arrows into $S$ by (O), those of $P$ by (B), those of $Y$ outside case $yS$ by (Y1). So $Z(S)=S\cup C\,(\cup Y)$, as $N_S$ requires.
- $t=C$: the points of $O$ send arrows into $C$ by (O), those of $S\cup C\cup P$ by (B), those of $Y$ outside case $yC$ by (Y1); in case $yC$, $Y\subseteq Z(C)$ (block). So $Z(C)=\emptyset$, or $Y$ in case $yC$.
- $t=P$: $C\subseteq Z(P)$ ($F_\omega$), and in case $yP$, $Y\subseteq Z(P)$ (block); the points of $O$ send arrows into $P$ by (O), those of $S\cup P$ by (B), those of $Y$ outside case $yP$ by (Y1). So $Z(P)=C\,(\cup Y)$.
- $t=y$: a point of $O$ lies in $Z(Y)$ exactly if it is in $P_K$, by definition. A point of the cluster of the block in cases $Sy$, $Cy$, $Py$ lies in $Z(Y)$ (block); if $y$ has no loop, $Y\subseteq Z(Y)$ ($Y\times Y\subseteq F_\omega$). Every other point of $U_\omega$ — of $S$, $C$, $P$ outside the cluster of the block, and of $Y$ if $y$ has a loop — sends an arrow into $Y$ by (Y2). So $Z(Y)=P_K\cup\bigcup\{P_t:t\in N_y\setminus\{K\}\}$, as $N_y$ requires.

So $(P_t)$ is an $\mathcal F$-partition. Since $P(W\ge1)\to1$ and $P(\mathcal E)\to1$, $\mathcal F$ is present. **Q.E.D.**

## Remarks

- **Why a thin anchor.** With a single point $v$ as $P_y$, the host cluster is $Z(v)$, about $n/2$ points, and every point of the clusters $t$ with $t\to y$ must send an arrow to $v$: a factor $2^{-|P_t|}$, about $1/n$, per cluster of about $L$ points. This is what the exponent model `scripts/anchored_tree_check.py` measures, and why it was negative for 8370167, 16056315, 16119805 and 16121725. With $|P_y|=r\approx\log_2L$ the same requirement costs a constant, and the host cluster $Z(Y)$ still has about $n/(4L)$ points, plenty for a cluster that only has to receive arrows. The idea is that of the frame-5 and frame-11 parts in [Lemma 101](101-three-joins-present.md), where the cluster of the hosted point is a set of about $L$ points; here a much smaller set suffices because the host cluster need not be small.
- **One absent arrow, not two.** The block between $Y$ and a cluster $X$ costs $2^{-r|X|}=(nq^{|X|})^{r}/n^{r}$, paid by the $\binom nr\approx n^{r}/r!$ choices of $Y$. A second block would cost another $n^{-r}$ times a power of $L$; that is consistent with the classifier, which finds every frame of this kind with two or more absent arrows between $y$ and $\{S,C,P\}$ absent (a survey by a scratch program, not kept: of the 128 patterns of absent arrows at $y$, exactly the 12 of the theorem and the two without such an arrow, 16121823 and 16121789, are not absent; the latter two are present by [Theorem 101](101-three-joins-present.md)).
- **Honest count.** The brief for this group warned that for frame 215 with an anchor the expected number can mislead (class 3382511). Here every configuration is determined by $S$ (1 (b)), so $E[W]$ is the expected number of seeds that admit a partition of this shape, and the second moment shows that it concentrates.
- **The sizes.** $n$ must be very large: $E[W]>1$ only from $L\approx22$ (16121597) to $L\approx212$ (16119741; $211$ for 8371934); for frame 215 itself, with the sizes of Theorem 45, from $L\approx46.0$. The constants in Lemmas 143.a and 143.b are not sharp.
- **Points for a referee.** The determination of the configuration by $S$ (1 (b)), in particular cases $yP$ and $yC$, where $Y$ is defined through $Z(P)$ and $Z(C)$, and the role of (Y3) in making $P$ the whole set $R$; the bounds (3) and (4) on $\Lambda$, which replace the computation of Lemma 48; the use of Harris's inequality in 1 (c) and Lemma 143.b, which needs that no requirement involves an arrow of $F_\omega\cup E(S)$ (1 (a)).
- Checked by a second AI session, not reviewed by a person. It found the proof correct in all six cases after one fix in the counting step of Lemma 143.a (the count of pairs of configurations with given overlaps, as now written; the bound is unchanged). It re-derived for each case that the configuration is determined by $S$ (so there is no hidden multiplicity, unlike class 3382511), checked the use of Harris's inequality, the bounds on $\Lambda$ in all three ranges, Lemma 143.b, the parts of Theorem 45 that are kept, and every Lemma 38 equation, confirmed the survey of the 128 patterns, recomputed the expected numbers, and evaluated every absence rule of the classifier for the twelve classes (none holds).

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct. $W$ is the number of good $k$-sets $S$, and $S$ determines $C$, then $P$, then $Y$ in all six cases, so there is no multiplicity. Every requirement into the thin cluster $Y$ is accounted for: those of the points of $S$, $C$, $P$ (and of $Y$ if $y$ has a loop) are in (Y2), at most $3L+r+2$ points at $2^{-r}\le1/(2L)$ each; points of $O$ have none, since $P_K$ and $P_x$ are defined by membership in $Z(Y)$; the arrows into $P_K$ come from (E3). The event $\mathcal E$ holds also for $w\in Y'$ and $w\in Z(Y')$. Lemma 143.a (bounds (3), (4); for $a=0$ the requirements (Y2) of constant probability are kept, with independence because arrows inside $S\cap S'$ occur in no requirement), Lemma 143.b (Harris's inequality in the right direction; the same bound holds for the merged count in case $Cy$, which the text does not mention) and the five ranges of section 5 check; tested on 60,000 pairs. In 1(a), $I_\omega$ does not involve the arrows of $F_\omega\cup E(S)$ at all, which is the fact (c) uses.
- *Lean: partly checked (24 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S143.lean`): all twelve classes of the table meet the hypotheses with the labelling and case given (`decide`); five of them are verified present at p = 1/2, but by Theorems 184 (8370167, 16121597, 16121725) and 187 (8187887, 8371934), not by the construction here. The theorem itself and the classes 8108023, 16056315, 16052207, 16119805, 16119741, 16121341, 8109791 are not verified; they need a further instance of the Lean pattern second moment. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: verified (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S143Full.lean`, theorems `S143`, `S143_full`, `S143_full_chi`; `Maths/Random/S143*.lean`): the theorem at p = 1/2 for every labelling, all six cases and either loop, and all twelve classes of the table. The proof deviates in one place: the thin anchor is not made determined by the seed set but confined to a set of at most t + ⌈L²⌉ points read off from it, so a seed set carries at most 2e^{δL} configurations and the second moment is run with that factor; a cap event, paid by Markov, keeps the set small. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
