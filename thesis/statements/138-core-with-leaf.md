# Theorem 138: A triangle or a 3-cycle of absent arrows, a cluster hit by all, and its leaf (classes 20839903, 20840159, 20840287, 20905943)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

The four classes have all loops and five absent arrows. In each, three points form a *core*: a triangle that is not a cycle (as in [Theorem 123](123-triangle-with-pendant.md)) or a cycle (as in [Theorem 121](121-three-cycle-with-pendant.md)); a fourth point $t$ misses one point of the core and a fifth point $v$, and nobody misses $t$. Compared with Theorems 121 and 123 the arrow between $t$ and the fifth point is turned round: there $v\not\to t$, so the cluster of $t$ could be small and the cluster of $v$ large; here $t\not\to v$, so every point must send an arrow into the cluster $T$ of $t$, and the cluster $V$ of $v$ is a *leaf* of $T$ in the sense of [Theorem 90](090-criterion-with-leaves.md).

| Case | Class | absent arrows | core | $t$, $v$ | by [Lemma 38](038-set-equations.md) a partition is a cover with |
|---|---|---|---|---|---|
| A | 20839903 | 21 25 43 53 54 | $x=y_3$, $y=y_4$, $w=y_5$ | $t=y_2$, $v=y_1$ | $Z(X)=Y\cup W$, $Z(Y)=W$, $Z(W)=T$ |
| B | 20840159 | 21 24 43 53 54 | as A | as A | $Z(X)=Y\cup W$, $Z(Y)=W\cup T$, $Z(W)=\emptyset$ |
| C | 20840287 | 21 23 43 53 54 | as A | as A | $Z(X)=Y\cup W\cup T$, $Z(Y)=W$, $Z(W)=\emptyset$ |
| D | 20905943 | 14 21 42 53 54 | $r=y_1$, $q=y_2$, $s=y_4$ | $t=y_5$, $v=y_3$ | $Z(R)=Q$, $Z(Q)=S$, $Z(S)=R\cup T$ |

and in all four $Z(T)=\emptyset$, $Z(V)=T$, $Z(A)=\emptyset$. In cases A to C the absent arrows are $y\to x$, $w\to x$, $w\to y$ (the triangle), $t\to v$ and $t\to j$, with $J=W$, $Y$, $X$ the cluster that $T$ sends no arrow into. In case D they are $q\to r$, $s\to q$, $r\to s$ (the cycle), $t\to s$ and $t\to v$.

**Theorem 138.** For $p=\tfrac12$, the classes 20839903, 20840159, 20840287 and 20905943 are present.

**The idea.** The clusters of the core and $T$ have about $L$ points; $T$ must receive an arrow from every point. The leaf $V$ must lie among the points that receive no arrow from $T$, and receive an arrow from every point outside $T$. If $V$ were chosen freely among those points, as the other clusters are, the expected number of configurations would be about $e^{1.0L}$ (at the best sizes), but most of it would come from the many choices of $V$ for one and the same core, and the core itself would be rare; the second moment would fail. So $V$ is taken to be the *whole* set of the points outside the other clusters that receive no arrow from $T$, and the configuration requires this set to have about $L$ points. Then the core determines $T$ and $V$, and the proof is that of Theorem 123 (cases A to C) or Theorem 121 (case D), with a fifth set and [Lemma 137](137-coinciding-arrows-core-with-leaf.md) in place of Lemmas 122 and 120. The expected number is about $e^{\ln2\cdot L}$ asymptotically; with the sizes below it is at least $e^{0.35L}$.

Throughout $L=\log_2n$, $M=L+1$; "for large $n$" is understood, and $C_0,C_1,\dots$ are absolute constants. For a size $k$ write $u(k)=n2^{-k}$.

### Sizes and configurations

Let $a$ be the smallest integer with $\xi:=u(a)\le\sqrt2\,L$; so $\frac L{\sqrt2}<\xi\le\sqrt2L$. Let

$$
b=a-1,\qquad t=a+1,\qquad v=\lceil L\rceil,\qquad\text{so}\quad u(b)=2\xi,\quad u(t)=\tfrac12\xi,\quad\psi:=u(v)\in(\tfrac12,1].
$$

The sizes are:

| Case | sizes |
|---|---|
| A | $|X|=|Y|=a$, $|W|=b$ |
| B | $|X|=|W|=a$, $|Y|=b$ |
| C | $|Y|=|W|=a$, $|X|=b$ |
| D | $|R|=|Q|=a$, $|S|=b$ |

and $|T|=t$, $|V|=v$ in all cases. (In each case the cluster incident with three forbidden pairs, $W$, $Y$, $X$, $S$, gets the size $b$.) The sizes $a,b,t$ lie between $L-\log_2L-2$ and $L$; all five are at most $M$.

A **configuration** is a tuple $\omega$ of five disjoint sets with these sizes: $(X,Y,W,T,V)$ in cases A to C, $(R,Q,S,T,V)$ in case D. $\mathcal U$ is their union and $O$ the set of the other points. The *forbidden pairs* are

- A to C: $Y\to X$, $W\to X$, $W\to Y$, $T\to J$, $T\to V$;
- D: $Q\to R$, $S\to Q$, $R\to S$, $T\to S$, $T\to V$;

and for each of the five sets $P$, $\mathcal N(P)$ is the union of the sets with a forbidden pair into $P$ (so $\mathcal N(T)=\emptyset$, $\mathcal N(V)=T$; in cases A to C $\mathcal N(X)=Y\cup W$, $\mathcal N(Y)=W$, $\mathcal N(W)=\emptyset$ with $T$ added to $\mathcal N(J)$; in case D $\mathcal N(R)=Q$, $\mathcal N(Q)=S$, $\mathcal N(S)=R\cup T$). $G_\omega$ is the event that

- (f) there is no arrow from $A$ to $B$ for any forbidden pair $A\to B$;
- (d) for each of the five sets $P$, every point outside $\mathcal N(P)$ sends an arrow into $P$;
- (m) every point of $O$ receives an arrow from $T$.

The arrows of (f) and (d) end in $\mathcal U$; sorted by the set in which they end, they are disjoint. The arrows of (m) begin in $T$ and end in $O$. So the three requirements concern disjoint sets of arrows, and

$$
\pi:=P(G_\omega)=2^{-F}\prod_{P}(1-2^{-|P|})^{\,n-|\mathcal N(P)|}\cdot(1-2^{-t})^{\,n-|\mathcal U|},\qquad F=\sum_{A\to B\text{ forbidden}}|A|\,|B| .
$$

In all four cases the sizes form the multiset $\{a,a,b,t,v\}$ and $F=a^{2}+2ab+bt+tv$ (case A: $a(a+b)+ab+tb+tv$; B: $a(b+a)+ba+tb+tv$; C: $b\cdot2a+a^{2}+tb+tv$; D: $a^{2}+ab+b(a+t)+tv$). Let $W''$ be the number of configurations for which $G_\omega$ holds; $E[W'']=N\pi$ with $N=\dfrac{n!}{a!^{2}\,b!\,t!\,v!\,(n-|\mathcal U|)!}$.

**The core determines the configuration.** Suppose $G_\omega$ holds. Then $Z(P)=\mathcal N(P)$ for each of the five sets, by (f) and (d). In cases A to C, $T=Z(J)\setminus(X\cup Y\cup W)$, so $X,Y,W$ determine $T$. In case D, $Q=Z(R)$, $S=Z(Q)$ and $T=Z(S)\setminus R$, so $R$ determines $Q,S,T$. Finally

$$
V=\{y\notin\text{core}\cup T:\ \text{no arrow from }T\text{ to }y\},
$$

because no point of $V$ receives an arrow from $T$ (f) and every point of $O$ receives one (m). So in cases A to C the triple $(X,Y,W)$, and in case D the set $R$, determines $\omega$.

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{0.35L}$ for large $n$.

$N\ge\frac12n^{|\mathcal U|}/(a!^{2}b!\,t!\,v!)$, and each factor $(1-2^{-k})^{n'}$ with $n'\le n$ is at least $\frac12e^{-u(k)}$. The factors of (d) and (m) give at least $2^{-6}e^{-5\xi-\psi}$: $\xi$ for each of the two sets of size $a$, $2\xi$ for the set of size $b$, $\frac12\xi$ for (d) of $T$ and $\frac12\xi$ for (m), and $\psi\le1$ for $V$. With $n^{a+b}2^{-a(a+b)}=\xi^{a+b}$, $n^{a+t}2^{-b(a+t)}=(2\xi)^{a+t}$ and $n^{v}2^{-tv}=(\xi/2)^{v}$, whose exponents add up to $|\mathcal U|$ and $F$,

$$
E[W'']\ge C_0\cdot\frac{\xi^{a+b}e^{-2\xi}}{(a+b)!}\binom{a+b}{a}\cdot\frac{(2\xi)^{a+t}e^{-2\xi}}{(a+t)!}\binom{a+t}{a}\cdot\frac{(\xi/2)^{v}e^{-\xi}}{v!}
$$

in all four cases. Write $\xi=xL$, $x\in(\frac1{\sqrt2},\sqrt2]$, and $\phi(z)=1-z+\ln z\le0$. As in Theorems 79, 121 and 123, a factor $u^{m}e^{-u}/m!$ with $m$ within $O(\log L)$ of $\mu L$ and $u=z\mu L$ is at least $L^{-C_1}e^{\mu L\phi(z)}$, and a binomial coefficient with both parts within $O(\log L)$ of $L$ is at least $L^{-C_1}e^{2L\ln2}$. Here $a+b$ and $a+t$ are within $2\log_2L+4$ of $2L$, and $v$ within $1$ of $L$. So:

- the first factor (with $u=\xi$, $\mu=2$, $z=\frac x2$, and the extra $e^{-\xi}$) and its binomial coefficient give the exponent $2\phi(\frac x2)-x+2\ln2=2\phi(x)$;
- the second ($u=2\xi$, $\mu=2$, $z=x$) and its binomial coefficient give $2\phi(x)+2\ln2$;
- the third ($u=\frac12\xi$, $\mu=1$, $z=\frac x2$, and the extra $e^{-\xi/2}$) gives $\phi(\frac x2)-\frac x2=\phi(x)-\ln2$.

The total is $\ln2+5\phi(x)$. $\phi$ is concave, $\phi(\frac1{\sqrt2})=-0.054$ and $\phi(\sqrt2)=-0.068$, so the total is at least $0.693-0.338=0.355$; the margin over $0.35$ absorbs the factors $L^{-C_1}$.

### Step 2: the second moment of $W''$

$E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$; the pairs with $\omega'=\omega$ contribute $E[W'']$. Use the cells $x_{AB'}$ of [Lemma 137](137-coinciding-arrows-core-with-leaf.md). Call a pair with $\omega'\ne\omega$ **close** if

- in cases A to C (numbering $X,Y,W,T,V$ by $0,\dots,4$): $x_{00}$, $x_{11}$ and $x_{22}$ are all larger than $\frac78M$;
- in case D: $x_{RR'}>\frac34M$, or $x_{QR'}>\frac34M$, or $x_{SR'}>\frac34M$;

and **far** otherwise. We show that the far pairs contribute at most $(1+o(1))E[W'']^{2}$ and the close pairs at most $n^{-1/5}E[W'']$.

#### The far pairs

This is the argument for the far pairs in Theorem 79, as restated in Theorems 121 and 123, with Lemma 137 in place of Lemmas 80, 120, 122. The changes come from the fifth set and from (m).

- *One pair.* Keep of $G_\omega\wedge G_{\omega'}$ the forbidden arrows of both configurations, $2F-\Lambda$ arrows, and for every point $y\notin\mathcal U\cup\mathcal U'$ its requirements for $\omega$ (event $E_y$: an arrow into each of the five sets, and an arrow from $T$ to $y$) and for $\omega'$ (event $E'_y$). These concern disjoint sets of arrows: each has exactly one end, $y$, outside $\mathcal U\cup\mathcal U'$, and the arrows of (d) leave $y$ while those of (m) enter it. With $e_0=P(E_y)$, $\pi\ge2^{-F}e_0^{\,n}$ (points of $\mathcal U$ have fewer requirements), and $P(E_y\wedge E'_y)\le e_0^{2}+P(\neg E_y\wedge\neg E'_y)$. The event $\neg E_y$ is the union of six failures: $y$ sends no arrow into $P$, for one of the five sets $P$, or $T$ sends no arrow to $y$. A failure for $\omega$ and one for $\omega'$ together have probability $2^{-|P\cup P'|}$ (two failures in the same direction, both about arrows from $y$ or both about arrows into $y$, whatever their kinds, with $P,P'$ the two sets; for (m) $P=T$, $P'=T'$), or at most $(5L/n)^{2}$ (two failures in opposite directions, which concern disjoint arrows). (Corrected in December 2026: this said "of the same kind" and "of different kinds", which is wrong when two sets of different kinds overlap; found by the referee of [Theorem 153](153-seed-with-two-reached-parts-and-leaves.md). The bound is unaffected, since a large overlap is defined over all pairs of sets.) Every set of size $k$ here has $u(k)\le3L$. Say that the pair has a *large overlap* if $|P\cap P'|>|P'|-2\log_2L$ for some sets $P$ of $\omega$ and $P'$ of $\omega'$. Then, since $|\mathcal U\cup\mathcal U'|\le10M$,
$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta,\qquad\Delta\le\begin{cases}e^{C_4/L}&\text{without a large overlap,}\\ e^{C_4L}&\text{always.}\end{cases}
$$
- *Counting.* For a fixed $\omega$, the number of $\omega'$ with given numbers in the $25$ cells, of sum $a$, is at most $(1+o(1))\,N\,(M^{2}/n)^{a}$.
- *Summing.* If $a=0$: $\Lambda=0$, no large overlap; these pairs contribute at most $(1+o(1))E[W'']^{2}$. If $a\ge1$ and $\Lambda\le\frac34Ma$: at most $2E[W'']^{2}(2M^{2}n^{-1/4})^{a}\Delta$ for each pattern of cells, and a large overlap has more than $L/3$ points, all counted in $a$. If $\Lambda\le Ma-\frac1{16}M^{2}$: at most $2E[W'']^{2}(2M^{2})^{5M}2^{-M^{2}/16}e^{C_4L}\le E[W'']^{2}n^{-L/17}$, since $2^{M}/n=2$ and $a\le5M$. With at most $(a+1)^{25}$ patterns for a given $a$, the far pairs with $a\ge1$ contribute $o(E[W'']^{2})$. By Lemma 137 every far pair falls under one of the last two cases.

#### The close pairs, cases A to C

This is the argument for the close pairs of Theorem 123, word for word, with the following changes; the reasons are given for each.

1. $\mathcal U$ now also contains $V$, and the forbidden arrows of $\omega$ now also include those from $T$ to $V$. The new points of $X',Y',W'$ (the points of $N_i=C'_i\setminus C_i$, $i=0,1,2$) are of *kind a* if they lie in $O$ and of *kind u* if they lie in $\mathcal U$; so a point of $V$ in $X'\cup Y'\cup W'$ is of kind u.
2. *$\nu\ge1$.* If $X'=X$, $Y'=Y$, $W'=W$, then $\omega'=\omega$, because the triple determines the configuration (above).
3. *Free families.* The families are defined as in Theorem 123: for a new point $z\in N_i$ and one of the two pairs among $C'_1\to C'_0$, $C'_2\to C'_0$, $C'_2\to C'_1$ that contain $C'_i$, the arrows between $z$ and the old points $O_p=C'_p\cap C_p$ of the other set, in the direction of the pair. The case analysis of Theorem 123 ("every new point of kind a has two free families, and every new point of kind u at least one") holds unchanged, because every arrow of a family joins $z$ to a point of $X\cup Y\cup W$, and the only new forbidden arrows (from $T$ to $V$) do not end in $X\cup Y\cup W$; the cases $z\in V$ fall under "otherwise" in each item ($z\in N_0$: arrows from $O_1\subseteq Y$, forbidden only into $X$; $z\in N_1$: arrows from $O_2\subseteq W$, forbidden only into $X\cup Y$; $z\in N_2$: arrows from $z$ into $O_0\subseteq X$, and $V$ has no forbidden arrows out).
4. *One pair.* Let $U=\mathcal U\cup X'\cup Y'\cup W'$, at most $8M$ points, and let $G^{-U}_\omega$ be $G_\omega$ without the requirements (d) **and (m)** of the points of $U$. Each dropped requirement has probability at least $1-5L/n$, so $P(G^{-U}_\omega)\le(1+o(1))\pi$. The event $G^{-U}_\omega$ says nothing about an arrow that begins in $U$ and ends in $U$, unless it is forbidden for $\omega$: (d) of a point outside $U$ concerns arrows that begin outside $U$, and (m) of a point outside $U$ concerns arrows that end outside $U$. Every cost arrow begins and ends in $U$ (it joins a new point of $X'\cup Y'\cup W'$ and an old point of $X\cup Y\cup W$) and is not forbidden for $\omega$. So, as there, $P(G_\omega\wedge G_{\omega'})\le(1+o(1))\pi\,2^{-\frac78M(2A+B)}$, and since for fixed $X',Y',W'$ the events $G_{\omega'}$ with different $T',V'$ exclude each other, the sum over $T',V'$ satisfies the same bound.
5. *Counting.* The new points of kind u lie in $\mathcal U$, which has at most $5M$ points: $(5M)^{B}$ instead of $(4M)^{B}$. The result is $2\pi(5M^{2}n^{-3/4})^{\nu}$, and the close pairs contribute at most $n^{-1/2}E[W'']$. The sizes $|X|,|Y|,|W|\le L$, so $\nu_i<\frac18M$ and $|O_i|>\frac78M$ as there.

#### The close pairs, case D

This is the argument for the close pairs of Theorem 121, with the following changes. Number the sets of the cycle $C_0=R$, $C_1=Q$, $C_2=S$, and $C'_i$ likewise; $c_0=c_1=a$, $c_2=a-1$, as there ($r=a$). Let $k$ be the number with $|C_k\cap R'|>\frac34M$, and define the old and new points, $\nu_i$ and $\nu$ as in Theorem 121.

1. *Kinds.* As in Theorem 121: kind a the new points in $O$; kind e the points of $N_{-k}\cap T$; kind b the other new points in $\mathcal U$, which now include the new points that lie in $V$.
2. *$\nu\ge1$.* As in Theorem 121: if $k=0$ and $\nu_0=0$ then $R'=R$, and $R$ determines the configuration; for $k=1,2$ the sizes force $\nu_1\ge1$, respectively $\nu_0\ge1$.
3. *The arrows that cost.* The arrows from $C'_{i+1}$ to $C'_i$ with a new point at one end, with **three** exceptions: (x1) and (x2) of Theorem 121, and
   - (x3) the arrows from a point of kind e to a point of kind b that lies in $V$.

   *No cost arrow is forbidden for $\omega$.* The forbidden arrows of $\omega$ are those of Theorem 121 and those from $T$ to $V$. The case analysis of Theorem 121 covers the first. An arrow from $T$ to $V$ that is an arrow from $C'_{i+1}$ to $C'_i$ with a new point at one end has both ends new (old points lie in $R\cup Q\cup S$): its end in $V$ is of kind b, and its first point, in $T$, is of kind e or of kind b. These are the exceptions (x3) and (x2).

   *Their number.* The exception (x3) removes at most $E\,b^{V}_{2-k}$ arrows, where $b^{V}_{2-k}\le\nu_{2-k}$ is the number of new points of $N_{2-k}$ in $V$ (the arrows from $N_{-k}=N_{(2-k)+1}$ go into $C'_{2-k}$). Together with (x1), which removes $E\,(c_{2-k}-\nu_{2-k})$, at most $E\,c_{2-k}\le E\,a$ arrows are removed for the points of kind e. So the number of cost arrows is at least
   $$
   \kappa:=2(a-1)\,\nu-X-Y-E\,a,\qquad X=\sum_i\nu_i\nu_{i+1},\quad Y=\sum_ib_ib_{i+1}.
   $$
4. *One pair.* $U=\mathcal U\cup R'\cup Q'\cup S'$, at most $8M$ points; $G^{-U}_\omega$ is $G_\omega$ without (d) and (m) of the points of $U$, with $P(G^{-U}_\omega)\le(1+o(1))\pi$. The cost arrows begin and end in $U$ and are not forbidden for $\omega$, so as in change 4 above $P(G_\omega\wedge G_{\omega'})\le(1+o(1))\pi\,2^{-\kappa}$, and the sum over $T',V'$ (determined by $R',Q',S'$) satisfies the same bound.
5. *Counting.* The old points as in Theorem 121 ($M^{\nu}$), the new points of kind a in at most $n^{A}$ ways, those of kinds b and e in at most $(5M)^{B+E}$ ways. So the close pairs with given $k$ and numbers $a_i,b_i,e_i$ contribute, for fixed $\omega$, at most $(1+o(1))\pi M^{\nu}n^{A}(5M)^{B+E}2^{-\kappa}$.
6. *The exponent.* Since $\nu_0<\frac14M$ and $\nu_1\nu_2\le\frac12M(\nu_1+\nu_2)$ (as $\nu_1+\nu_2\le2M$), $X\le\nu_0(\nu_1+\nu_2)+\nu_1\nu_2\le\frac34M\nu$ for every $k$; and $Y\le\frac34MB$ as in Theorem 121. So
   $$
   X+Y\le\tfrac34M\,(A+2B+E). \tag{2'}
   $$
   (This replaces (2) of Theorem 121, which had $-E\nu_{2-k}$ on the left; that term is not available here because of (x3), and it is not needed.) With $L-\log_2L-2\le a-1$ and $a\le L$, the logarithm to base 2 of the bound in 5, without $\pi$, is
   $$
   \nu\log_2M+AL+(B+E)\log_2(5M)-2(a-1)\nu+X+Y+Ea\ \le\ -\big(L-C_5\log_2L\big)(A+2B+E)+\tfrac34M(A+2B+E),
   $$
   because the coefficient of $A$ on the left is at most $L-2(a-1)+\log_2M\le-L+C_5\log_2L$, that of $B$ at most $-2(a-1)+\log_2(5M^{2})\le-2L+C_5\log_2L$, and that of $E$ at most $a-2(a-1)+\log_2(5M^{2})\le-L+C_5\log_2L$. This is at most $-(\frac14L-C_6\log_2L)\,\nu$, and the close pairs contribute at most $n^{-1/5}E[W'']$ as in Theorem 121.

So in all cases $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Step 3: the rest

Fix $\omega$ and condition on $G_\omega$. It involves only arrows that end in $\mathcal U$ and arrows from $T$ to $O$. Let $A:=O$. Every point outside $T$ sends an arrow into $A$, except with probability $n2^{-(n-5M)}$, since no arrow from a point outside $T$ into $O$ has been looked at; every point of $T$ sends an arrow into $A$: the arrows from $T$ to $O$ are conditioned only by (m), which is increasing in them, while "a given point of $T$ sends no arrow into $O$" is decreasing; by Harris's inequality its conditional probability is at most $2^{-|O|}$, so this fails for some point of $T$ with probability at most $t\,2^{-(n-5M)}$. Then the six sets of $\omega$ and $A$ are disjoint, non-empty and cover all points, and by Lemma 38 they form a partition: $Z(P)=\mathcal N(P)$ for the five sets of $\omega$ by (f) and (d), which are the equations of the table together with $Z(T)=\emptyset$ and $Z(V)=T$; and $Z(A)=\emptyset$.

With $W$ the number of configurations for which $G_\omega$ holds and every point sends an arrow into $A$, $E[W]\ge(1-\varepsilon_n)E[W'']$; since $E[W'']\to\infty$ by step 1, $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$, and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** Step 1, the expected number, step 3 and Lemma 137 in full. The far pairs are those of Theorem 79 with the numbers of this proof (the bound for one pair as in step 1 of the proof of [Lemma 48](048-frame-215-few-common.md)); the changes for the fifth set and for (m) are given. The close pairs are those of Theorems 123 and 121 with the listed changes; the new parts (the families of points of $V$, the requirement (m), the exception (x3) and the bound (2')) are written out.
- **Why $V$ must be the whole region.** Taking all subsets $V$ of the region $R(T)$ of the points that receive no arrow from $T$ as different configurations multiplies the count by about $e^{u(t)}$ but adds nothing to the probability that a partition exists. With $V$ free, the best sizes give $\ln E[W'']\approx1.0L$ (at $L=160$; `scripts/thm138_expected_all.py`), but the expected number of cores (the configurations without $V$, with the condition that $R(T)$ is hit by every point outside $T$) is only about $e^{0.3L}$ there (`scripts/thm138_core_bound.py`). The second moment of the free count is dominated by pairs with the same core and different $V$ ($\Lambda=Ma$ for $\omega'$ equal to $\omega$ outside $V$), which no lemma can exclude. With $V=R(T)$ the configuration is the core, and the count is that of the cores.
- **The asymptotic exponent.** For sizes $u(k_P)=\beta_PL$ the exponent of $E[W'']$ per $L$ is $5+\sum_P(d_P-1)\ln\beta_P-\sum_P\beta_P-\beta_T$, with $d_P$ the number of forbidden pairs at $P$ (the term $-\beta_T$ is (m)); its maximum is $\ln2$, at $\beta=2$ for the set with three pairs, $1$ for the other two core sets, $\frac12$ for $T$ and $\to0$ for $V$. The sizes above have $\beta=2x,x,x,\frac x2$ and lose $5|\phi(x)|\le0.34$ of it.
- **The exact expected number.** `scripts/thm138_expected.py` evaluates $\ln E[W'']=\ln(N\pi)$ from the formulas above over $L_0\le L<L_0+10$ on a grid of $0.002$. The four cases agree to the printed digit (the sizes are the same multiset, $F$ is the same, and the factors of (d) differ by $1+O(L^{2}/n)$); smallest and largest value:

| $L_0$ | 20 | 40 | 80 | 160 | 320 | 640 |
|---|---|---|---|---|---|---|
| all four cases | −20.6, 0.6 | −17.4, 11.9 | −7.1, 36.8 | 17.1, 89.3 | 69.7, 197.2 | 178.9, 415.9 |

  So $E[W'']>1$ at all sizes from about $L=105$ (the last $L$ with $\ln E[W'']\le0$ is about $104.2$); the smallest value per $L$ is $0.11$, $0.22$, $0.28$, $0.30$ at $L\approx160,320,640,1000$, approaching the bound $0.355$ of step 1 slowly (the factors $L^{-C_1}$). With the best sizes (all five optimised for each $n$) the expected number of cores exceeds $1$ from about $L=40$ (`scripts/thm138_core_bound.py`). The bounds for the pairs take effect much later. Nothing was simulated.
- **A test of the close pairs** (`scripts/thm138_close_pairs_check.py`, not a proof). Case D: about 46,000 random close pairs with $M=8$ to $32$, all three values of $k$, new points taken from $O$, $T$, $V$ and the other sets (about 25,000 with points of kind e, about 9,000 with a point of $V$ among the new points that the points of kind e send arrows to): no cost arrow was forbidden for $\omega$, the number of cost arrows was at least $\kappa$, and (2') held, in every pair. Without the exception (x3), 339 of 2,019 pairs (with $M=16$) had a forbidden cost arrow. Cases A to C: about 22,000 random close pairs with $M=24$ to $48$ and new points taken mostly from $\mathcal U$ (including $T$ and $V$): the families named in Theorem 123 were free, the cost arrows distinct and more than $\frac78M(2A+B)$, in every pair.
- **The predicate.** `CentralFrames.coreWithLeaf` (all loops; exactly five absent arrows $y\to x$, $w\to y$, $t\to v$ and either $w\to x$ with one arrow from $t$ to $x$, $y$ or $w$, or $x\to w$ and $t\to w$) accepts no class with four or five points and exactly the four classes 20839903, 20840159, 20840287, 20905943 with six (all OPEN before this theorem).
- Checked by a second AI session, not reviewed by a person. It found no error in the lemma or in the second moment, and one gap in step 3 (the arrows from $T$ into $A$ do not follow from (m) alone), now closed with Harris's inequality as it suggested. It tested the lemma by simulated annealing over the cells, checked the close pairs by brute force (16,526 pairs for cases A to C, 21,224 for case D; the exception (x3) is needed), recomputed the expected numbers, and found no absence rule of the classifier that holds for any of the four classes.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the changes to Theorem 123 (cases A to C) and to Theorem 121 (case D) carry through; in case D the exception (x3) is needed and sufficient. $V$ is exactly the set of points outside the core and $T$ with no arrow from $T$, its size requirement is paid in the first moment, and Harris's inequality in step 3 is used in the right direction. (The letters $a$, $A$, $E$, $X$, $Y$, $W$ each have two meanings.)
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S138`, `S138A_chi`–`S138D_chi` (`Maths/Statements/S138.lean`, `Maths/Random/S138*.lean`): all four classes present at p = 1/2, limit only, by the book's proof (far pairs by Lemma 137, close pairs by inequalities in the cells, first moment analytic with exponent 0.354L). By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
