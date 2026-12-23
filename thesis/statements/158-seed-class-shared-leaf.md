# Theorem 158: A seed, its class, and a common leaf of the class and of a reached set with its own leaf (class 16121695)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 16121695 has the absent arrows 21, 23, 43, 45, 55; the loops at $y_1,\dots,y_4$ are present. So $y_5$ has no loop, $y_4$ has no arrow to $y_5$ and none to $y_3$, $y_2$ has no arrow to $y_1$ and none to $y_3$, and every other arrow among the non-central points is present:

$$
N_{y_5}=\{y_4,y_5\},\qquad N_{y_4}=\emptyset,\qquad N_{y_3}=\{y_2,y_4\},\qquad N_{y_2}=\emptyset,\qquad N_{y_1}=\{y_2\}.
$$

Write $S,C,T,B,V$ for the clusters of $y_5,y_4,y_3,y_2,y_1$ and $A$ for the central cluster. By [Lemma 38](038-set-equations.md) a cover is a partition iff

$$
S\text{ independent},\quad Z(S)=S\cup C,\qquad Z(C)=\emptyset,\qquad Z(T)=B\cup C,\qquad Z(B)=\emptyset,\qquad Z(V)=B,\qquad Z(A)=\emptyset .
$$

So $S$ is a seed without a loop with class $C=Z(S)\setminus S$, which everybody reaches; $T$ lies in the *region* of $C$ (the points that receive no arrow from $C$); the points outside $C$ that miss $T$ form the set $B$, which everybody reaches; and $V$ is a leaf of $B$. $T$ is a common leaf of $C$ and $B$, in this sense: it lies in the region of $C$ and is a leaf of $B\cup C$ ($Z(T)=B\cup C$).

**Theorem 158.** For $p=\tfrac12$, class 16121695 is present.

**The idea.** Every set that can be determined by the seed gives a configuration whose expected number does not grow: if $T$ is the whole region of $C$, or a part of it chosen by a fixed rule, the leading exponent is at most $0$ at every size $n$ (see the remarks). The growth comes from the freedom of choosing $T$ among the subsets of the region. So the proof has two stages.

1. **Cores.** A core is a triple $(S,C,R)$: an independent set $S$, its class $C$, and the whole region $R$ of $C$, with the size of $R$ prescribed ($|R|=\lceil\frac32L\rceil$). The seed determines the core. The number of cores is shown to be concentrated by a second moment: far pairs of cores by [Lemma 156](156-coinciding-arrows-seed-class-region.md), close pairs by cost arrows.
2. **Completions.** Given a core, a completion is a $y$-subset $T$ of $R$ with $B=Z(T)\setminus C$ and $V$ the whole region of $B$; $T$ determines it. [Lemma 157](157-completions-inside-a-region.md) is a second moment over the subsets $T\subseteq R$ and shows that some completion exists with probability near $1$. The requirements of a completion use no arrow that the core has looked at, except arrows from $C$, which enter only through increasing events.

Throughout $L=\log_2n$, $M=L+1$ (so $2^{M}=2n$); "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants, and $o(1)$ is uniform in all configurations.

### What is used

Besides elementary inequalities ($\ln(1-x)\ge-x-x^{2}$ for $0\le x\le\frac12$; Chebyshev's inequality $P(W=0)\le E[W^{2}]/E[W]^{2}-1$; and $P(Y>0)\ge E[Y]^{2}/E[Y^{2}]$ for $Y\ge0$, by Cauchy–Schwarz), the proof uses only the following.

- **[Lemma 38](038-set-equations.md).** For a set $P$ of points of the random frame, $Z(P)$ is the set of points that send no arrow into $P$; for a point $t$ of the frame $\mathcal F$, $N_t$ is the set of points of $\mathcal F$ that have no arrow to $t$ (so $N_x=\emptyset$ for the central point $x$). *A cover $(P_t)$ of the random frame is an $\mathcal F$-partition if and only if $Z(P_t)=\bigcup_{c\in N_t}P_c$ for every point $t$ of $\mathcal F$.*
- **[Lemma 156](156-coinciding-arrows-seed-class-region.md).** For triples $\omega=(S,C,R)$ and $\omega'=(S',C',R')$ of pairwise disjoint sets, numbered $0,1,2$, with the forbidden pairs $0\to0$, $1\to0$, $1\to2$ (forbidden arrows: $u\to v$ with $u\in P$, $v\in Q$ for a forbidden pair $P\to Q$, loops included for $0\to0$), cells $x_{PQ}=|P\cap Q'|$, $h=\sum x_{PQ}$, $i=x_{00}$ and $\Lambda$ the number of arrows forbidden for both: *Suppose $|S|,|C|,|S'|,|C'|\le M$ ($R$ and $R'$ may have any size). Then $Mh-\Lambda=(M-i)(x_{00}+x_{01}+x_{10}+x_{11})+x_{02}(M-x_{01}-x_{11})+x_{20}(M-x_{10}-x_{11})+x_{22}(M-x_{11})+M(x_{12}+x_{21})$, every bracket is non-negative, so $\Lambda\le Mh$; and if $i\le\frac34M$, then $\Lambda\le\frac1{14}Mh$ or $\Lambda\le Mh-\frac1{16}M^{2}$.*
- **[Lemma 157](157-completions-inside-a-region.md).** With the sizes below, fix disjoint sets $S,C,R$ with $|S|=k$, $|C|=c$, $|R|=s$, and let $O$ be the set of the other $n_O=n-k-c-s$ points. A *completion* is a triple $\tau=(T,B,V)$ with $T\subseteq R$, $|T|=y$; $B\subseteq O$, $|B|=a$; $V\subseteq O\setminus B$, $|V|=m$. $H^-_\tau$ is the event that (h1) no point of $B$ sends an arrow into $T$, and every point outside $C\cup B$ sends an arrow into $T$; (h2) every point outside $C$ sends an arrow into $B$; (h3) no point of $B$ sends an arrow into $V$, and every point of $O\setminus(B\cup V)$ receives an arrow from $B$; (h4) every point outside $B\cup C$ sends an arrow into $V$. $Y$ is the number of completions $\tau$ for which $H^-_\tau$ holds. *For large $n$, uniformly in the choice of $S,C,R$: (a) $E[Y]\ge e^{0.12L}$; (b) $E[Y^{2}]\le(1+o(1))E[Y]^{2}$.* (The arrows of $H^-_\tau$ are arrows from points outside $C$ into $T\cup B\cup V$ and arrows from $B$ into $O$; this is visible from the definition.)
- **Harris's inequality.** For independent arrows, two increasing events $E,E'$ (closed under adding arrows) satisfy $P(E\wedge E')\ge P(E)P(E')$; an increasing and a decreasing event satisfy $P(E\wedge E')\le P(E)P(E')$.
- **Chernoff's bound** (in Hoeffding's form). For $X$ binomial with $N$ trials and probability $\frac12$, and $t\ge0$, $P(X\le\frac N2-t)\le e^{-2t^{2}/N}$.
- **Stirling's bound.** $j!\le e\sqrt j\,(j/e)^{j}$ for $j\ge1$.

### Sizes

Let $y$ be the smallest integer with $\nu:=n2^{-y}\le\sqrt2\,L$, and write $\nu=xL$, so $x\in(\frac1{\sqrt2},\sqrt2]$. Put

$$
k=y-1\ (U:=n2^{-k}=2\nu),\qquad a=y+1\ (\mu_2:=n2^{-a}=\tfrac12\nu),\qquad m=\lceil L\rceil\ (\mu_1:=n2^{-m}\in(\tfrac12,1]),\qquad s=\lceil\tfrac32L\rceil,
$$

and let $c$ be the smallest integer with $\mu_4:=n2^{-c}\le L$. Since $\mu_4/\nu$ is a power of $2$ and $\mu_4\in(\frac L2,L]$, $\mu_4=\nu$ if $x\le1$ and $\mu_4=\nu/2$ if $x>1$; write $\mu_4=\eta_4L$. From $U\in(\sqrt2L,2\sqrt2L]$, $\nu\in(\frac L{\sqrt2},\sqrt2L]$, $\mu_2\in(\frac L{2\sqrt2},\frac L{\sqrt2}]$, $\mu_4\in(\frac L2,L]$: the sizes $k,c,y,a$ lie between $L-\log_2L-2$ and $L$, $m\le M$, $s\le\frac32L+1\le2M$, and

$$
2^{-k}\le3L/n,\qquad2^{-y},\,2^{-a},\,2^{-c}\le2L/n\ (\text{indeed }2^{-c}\le L/n),\qquad2^{-m}\le1/n .
$$

In particular $k,c>2\log_2L$ for large $n$.

### Stage 1: cores

A **core** is a triple $\omega=(S,C,R)$ of disjoint sets of sizes $k,c,s$; $\mathcal U$ is their union ($|\mathcal U|=k+c+s\le4M$) and $O$ the set of the other $n-k-c-s$ points. The **forbidden pairs** are $S\to S$ (loops included), $C\to S$, $C\to R$; the *forbidden arrows* are the arrows $u\to v$ with $u\in P$, $v\in Q$ for a forbidden pair $P\to Q$; there are $F_1=k^{2}+ck+cs$ of them. $G_\omega$ is the event that

- (f) no forbidden arrow is present;
- (d0) every point outside $S\cup C$ sends an arrow into $S$;
- (d1) every point sends an arrow into $C$;
- (m) every point of $O$ receives an arrow from $C$.

**The probability.** The requirements concern disjoint sets of arrows: (f) arrows inside $\mathcal U$ that end in $S$ and begin in $S\cup C$, or begin in $C$ and end in $R$; (d0) arrows from $R\cup O$ into $S$ (so not those of (f), which begin in $S\cup C$); (d1) arrows into $C$ (none of (f) or (d0) ends in $C$); (m) arrows from $C$ to $O$ (none of the others begins in $C$ and ends in $O$). For a single point the requirements (d0), (d1), (m) are independent and have probabilities $1-2^{-k}$, $1-2^{-c}$, $1-2^{-c}$. So

$$
\pi_1:=P(G_\omega)=2^{-F_1}(1-2^{-k})^{\,n-k-c}\,(1-2^{-c})^{\,n}\,(1-2^{-c})^{\,n-k-c-s}
$$

exactly. Let $W''$ be the number of cores with $G_\omega$; the number of cores is $N_1=n!/(k!\,c!\,s!\,(n-k-c-s)!)$ and $E[W'']=N_1\pi_1$. With $K=k+c+s\le4M$,

$$
(1-o(1))\,\frac{n^{K}}{k!\,c!\,s!}\le N_1\le\frac{n^{K}}{k!\,c!\,s!}, \tag{0}
$$

since $n!/(n-K)!\ge(n-K)^{K}\ge n^{K}(1-K^{2}/n)$.

**$S$ determines the core.** Suppose $G_\omega$ holds. The points of $S\cup C$ send no arrow into $S$ by (f), and every other point sends one by (d0); so $Z(S)=S\cup C$ and $C=Z(S)\setminus S$. No point of $R$ receives an arrow from $C$ by (f), and every point of $O$ receives one by (m); so $R=\{w\notin S\cup C:\text{ no arrow from }C\text{ to }w\}$. Hence for a given set $S$ at most one core with first set $S$ has $G_\omega$.

**The requirements of a point.** Write $p_v$ for the probability of the requirements (d0), (d1), (m) that apply to the point $v$: $(1-2^{-c})$ for $v\in S\cup C$, $(1-2^{-k})(1-2^{-c})$ for $v\in R$, and

$$
e_1:=(1-2^{-k})(1-2^{-c})^{2}\quad\text{for }v\in O .
$$

So $\pi_1=2^{-F_1}\prod_vp_v$, every $p_v\ge e_1$, hence $\pi_1\ge2^{-F_1}e_1^{\,n}$; and $1-e_1\le2^{-k}+2\cdot2^{-c}\le5L/n\ (\le7L/n)$. In particular $e_1^{-r}\le(1-5L/n)^{-r}=1+o(1)$ for every $r\le16M$.

#### Step 1: the expected number of cores

**Claim.** $E[W'']\ge e^{0.20L}$ for large $n$.

By (0), $N_1\ge\frac12n^{k+c+s}/(k!\,c!\,s!)$, and $n^{k}2^{-k^{2}}=U^{k}$, $n^{c}2^{-ck}=U^{c}$, $n^{s}2^{-cs}=\mu_4^{s}$, whose exponents add up to $K$ and $F_1$. Each factor $(1-2^{-j})^{n'}$ of $\pi_1$ has $n'\le n$ and $2^{-j}\le3L/n$, so it is at least $e^{-n'2^{-j}-n'2^{-2j}}\ge\frac12e^{-n2^{-j}}$. So

$$
E[W'']\ge C_0\,\frac{U^{k}}{k!}\,\frac{U^{c}}{c!}\,\frac{\mu_4^{s}}{s!}\,e^{-U-2\mu_4}.
$$

By Stirling's bound, $\ln\frac{u^{j}}{j!}\ge j\big(1+\ln\frac uj\big)-\ln(e\sqrt j)$.

- Seed: $U/k\ge U/L=2x$ since $k\le L$, so $\ln\frac{U^{k}}{k!}\ge k(1+\ln2x)-C\log L\ge L(1+\ln2x)-C\log L$, since $1+\ln2x>1+\ln\sqrt2>0$ and $k\ge L-\log_2L-2$.
- Class: the same with $c$ in place of $k$ ($c\le L$, $c\ge L-\log_2L-2$): $\ln\frac{U^{c}}{c!}\ge L(1+\ln2x)-C\log L$.
- Region: $s\mapsto s(1+\ln(\mu_4/s))$ has derivative $\ln(\mu_4/s)<0$ for $s>\mu_4$, so it is decreasing there; since $\mu_4\le L<\frac32L\le s\le\frac32L+1$, $\ln\frac{\mu_4^{s}}{s!}\ge(\frac32L+1)\big(1+\ln\frac{\mu_4}{\frac32L+1}\big)-C\log L\ge\frac32L\big(1+\ln\frac{2\eta_4}3\big)-C\log L$.

So $\ln E[W'']\ge L\,T_1(x)-C_1\log L$ with

$$
T_1(x)=2(1+\ln2x)-2x+\tfrac32\big(1+\ln\tfrac{2\eta_4}3\big)-2\eta_4=\begin{cases}4.2781+3.5\ln x-4x,&x\le1\ (\eta_4=x),\\ 3.2384+3.5\ln x-3x,&x>1\ (\eta_4=x/2).\end{cases}
$$

Both branches are concave; at the ends of their intervals the values are $0.2367$, $0.2781$ ($x=\frac1{\sqrt2},1$) and $0.2384$, $0.2087$ ($x=1^{+},\sqrt2$). So $T_1\ge0.2087$, which proves the claim.

#### Step 2: the second moment of $W''$

$E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$; the pairs with $\omega'=\omega$ contribute $E[W'']$. Number the sets $S,C,R$ of $\omega$ by $0,1,2$ and those of $\omega'=(S',C',R')$ likewise. The nine *cells* are $x_{PQ}=|P\cap Q'|$; $h$ is their sum (so $h=|\mathcal U\cap\mathcal U'|\le4M$), $i=x_{00}=|S\cap S'|$, and $\Lambda$ is the number of arrows forbidden for both cores. A pair with $\omega'\ne\omega$ is **close** if $i>\frac34M$ and **far** if $i\le\frac34M$. The setting is that of Lemma 156, and $|S|=|S'|=k\le M$, $|C|=|C'|=c\le M$.

##### The far pairs

*One pair.* Keep of $G_\omega\wedge G_{\omega'}$ only:

- that no forbidden arrow of $\omega$ or of $\omega'$ is present: $2F_1-\Lambda$ arrows, all joining points of $\mathcal U\cup\mathcal U'$;
- for every point $v\notin\mathcal U\cup\mathcal U'$ its requirements for $\omega$ (event $E_v$: an arrow from $v$ into $S$, an arrow from $v$ into $C$, and an arrow from $C$ to $v$; since $v\in O$ these are (d0), (d1), (m) of $v$) and for $\omega'$ (event $E'_v$, the same with $S',C'$).

Every arrow of $E_v$ or $E'_v$ has exactly one end, $v$, outside $\mathcal U\cup\mathcal U'$; so these arrows differ from the forbidden ones and from those of $E_w,E'_w$ for $w\ne v$, and

$$
P(G_\omega\wedge G_{\omega'})\le2^{-(2F_1-\Lambda)}\prod_{v\notin\mathcal U\cup\mathcal U'}P(E_v\wedge E'_v). \tag{1}
$$

$P(E_v)=P(E'_v)=e_1$. With $\delta_v:=P(\neg E_v\wedge\neg E'_v)$,

$$
P(E_v\wedge E'_v)=1-2(1-e_1)+\delta_v=e_1^{2}-(1-e_1)^{2}+\delta_v\le e_1^{2}(1+2\delta_v)\le e_1^{2}e^{2\delta_v}
$$

(as $e_1^{-2}\le2$). The event $\neg E_v$ is the union of three failures: $f_S$ (no arrow from $v$ into $S$), $f_C$ (no arrow from $v$ into $C$), $g$ (no arrow from $C$ to $v$); likewise $f'_{S'}$, $f'_{C'}$, $g'$ for $\omega'$. So $\delta_v$ is at most the sum of the nine probabilities of a failure for $\omega$ together with one for $\omega'$:

- *same direction, arrows from $v$:* $f_X\wedge f'_{X'}$ ($X\in\{S,C\}$, $X'\in\{S',C'\}$) says that no arrow goes from $v$ into $X\cup X'$; probability $2^{-|X\cup X'|}$ (four terms);
- *same direction, arrows into $v$:* $g\wedge g'$ says that no arrow goes from $C\cup C'$ to $v$; probability $2^{-|C\cup C'|}$;
- *opposite directions:* $f_X\wedge g'$ and $g\wedge f'_{X'}$ concern disjoint sets of arrows (those from $v$ and those into $v$; $v\notin X\cup X'\cup C\cup C'$), so the probability is $2^{-|X|-c}\le(3L/n)(L/n)\le(3L/n)^{2}$ (four terms).

(Failures in the same direction have probability $2^{-|P\cup P'|}$ whatever sets $P,P'$ they are about, also when these are sets of different kinds that overlap; this is why the large overlap below is defined over all pairs of sets.) Each same-direction term is $2^{-|X|}\,2^{-(|X'|-|X\cap X'|)}\le\frac{3L}n\,2^{-(|X'|-|X\cap X'|)}$, with $X\in\{S,C\}$, $X'\in\{S',C'\}$ (for $g\wedge g'$, $X=C$, $X'=C'$). Say the pair has a **large overlap** if $|X\cap X'|>|X'|-2\log_2L$ for some $X\in\{S,C\}$, $X'\in\{S',C'\}$. ($R$ carries no requirement of the points outside $\mathcal U\cup\mathcal U'$, so it does not enter.) Without a large overlap each of the five same-direction terms is at most $3/(nL)$, and always at most $3L/n$. Summing over at most $n$ points $v$,

$$
\sum_v\delta_v\le\begin{cases}15/L+36L^{2}/n\le16/L&\text{without a large overlap,}\\ 15L+36L^{2}/n\le16L&\text{always,}\end{cases}
$$

so $\prod_vP(E_v\wedge E'_v)\le e_1^{\,2(n-|\mathcal U\cup\mathcal U'|)}\Delta$ with $\Delta:=e^{2\sum_v\delta_v}$, $\Delta\le e^{C_2/L}$ without a large overlap and $\Delta\le e^{C_2L}$ always ($C_2=32$). With (1), $\pi_1^{2}\ge2^{-2F_1}e_1^{2n}$ and $|\mathcal U\cup\mathcal U'|\le8M$:

$$
P(G_\omega\wedge G_{\omega'})\le e_1^{-2|\mathcal U\cup\mathcal U'|}\,2^{-(2F_1-\Lambda)}\,e_1^{2n}\,\Delta\le(1+o(1))\,\pi_1^{2}\,2^{\Lambda}\,\Delta . \tag{2}
$$


*Counting.* Fix $\omega$ and the nine cells. Write $h_Q=\sum_Px_{PQ}$ for the number of old points (points in $\mathcal U$) of the set $Q'$. The old points of $\omega'$ are chosen cell by cell, $P\cap Q'$ as a subset of $P$ of size $x_{PQ}$: at most $\prod_{P,Q}|P|^{x_{PQ}}\le(2M)^{h}$ ways, since every set of $\omega$ has at most $2M$ points. The new points of $S',C',R'$ are chosen as disjoint sets outside $\mathcal U$: at most

$$
\frac{n^{k-h_0}}{(k-h_0)!}\,\frac{n^{c-h_1}}{(c-h_1)!}\,\frac{n^{s-h_2}}{(s-h_2)!}\le\frac{n^{K-h}}{k!\,c!\,s!}\,M^{h_0}M^{h_1}(2M)^{h_2}\le\frac{n^{K}}{k!\,c!\,s!}\Big(\frac{2M}n\Big)^{h}
$$

ways, using $k!/(k-h_0)!\le k^{h_0}\le M^{h_0}$, $c!/(c-h_1)!\le M^{h_1}$, $s!/(s-h_2)!\le(2M)^{h_2}$. With (0) the number of $\omega'$ with the given cells is at most

$$
(1+o(1))\,N_1\Big(\frac{4M^{2}}n\Big)^{h}\le(1+o(1))\,N_1\Big(\frac{8M^{2}}n\Big)^{h},
$$

and for $h=0$ at most $N_1$. The number of *patterns* (vectors of nine cells) with a given $h$ is at most $(h+1)^{9}$, and at most $(4M+1)^{9}$ in all.

*Summing.* Multiply the number of $\omega$ ($N_1$), the number of $\omega'$ and the bound (2).

- $h=0$. Then $\Lambda=0$ (by Lemma 156, $\Lambda\le Mh$), and there is no large overlap (it would need $|X\cap X'|>|X'|-2\log_2L>0$, as $k,c>2\log_2L$). So these pairs contribute at most $N_1\cdot N_1\cdot(1+o(1))\pi_1^{2}e^{C_2/L}=(1+o(1))E[W'']^{2}$.
- $h\ge1$ and $\Lambda\le\frac1{14}Mh$. Then $2^{\Lambda}\le(2^{M})^{h/14}=(2n)^{h/14}$, and the pairs with a given pattern contribute at most
  $$
  N_1^{2}(1+o(1))\Big(\frac{8M^{2}}n\Big)^{h}(1+o(1))\pi_1^{2}(2n)^{h/14}\Delta\le2E[W'']^{2}\big(16M^{2}n^{-13/14}\big)^{h}\Delta .
  $$
  Without a large overlap $\Delta\le e^{C_2/L}\le2$, and the sum over $h\ge1$ and the patterns is at most $4E[W'']^{2}\sum_{h\ge1}(h+1)^{9}(16M^{2}n^{-13/14})^{h}=o(E[W'']^{2})$. A large overlap has $|X\cap X'|>|X'|-2\log_2L\ge L-3\log_2L-2>L/3$ points, all in $\mathcal U\cap\mathcal U'$, so $h>L/3$ and $\Delta\le e^{C_2L}<e^{3C_2h}$; then $(16M^{2}n^{-13/14})^{h}\Delta\le(16e^{3C_2}M^{2}n^{-13/14})^{h}\le n^{-h/2}$, and the sum over these patterns is at most $2E[W'']^{2}\sum_{h>L/3}(h+1)^{9}n^{-h/2}=o(E[W'']^{2})$.
- $h\ge1$ and $\Lambda\le Mh-\frac1{16}M^{2}$. Then $(8M^{2}/n)^{h}2^{\Lambda}\le(8M^{2}2^{M}/n)^{h}2^{-M^{2}/16}=(16M^{2})^{h}2^{-M^{2}/16}$, and with $h\le4M$ and $\Delta\le e^{C_2L}$ the pairs with a given pattern contribute at most
  $$
  2E[W'']^{2}(16M^{2})^{4M}2^{-M^{2}/16}e^{C_2L}\le E[W'']^{2}n^{-L/17},
  $$
  because the logarithm to base 2 of the left side over $E[W'']^{2}$ is $-\frac1{16}M^{2}+O(M\log M)\le-\frac1{17}L^{2}$. With at most $(4M+1)^{9}$ patterns these pairs contribute $o(E[W'']^{2})$.

By Lemma 156 (applicable since $|S|,|C|,|S'|,|C'|\le M$, whatever the size of $R,R'$) every far pair with $h\ge1$ falls under one of the last two cases. So the far pairs contribute at most $(1+o(1))E[W'']^{2}$.

##### The close pairs

Let $i>\frac34M$ and $\omega'\ne\omega$. Put $O_S=S\cap S'$ (the *old* points of $S'$), $N_S=S'\setminus S$ (its *new* points), $\ell=|N_S|=k-i<\frac14M$.

*$\ell\ge1$.* If $\ell=0$ then $S'=S$, and on $G_\omega\wedge G_{\omega'}$ we would have $\omega'=\omega$, because $S$ determines the core. So $P(G_\omega\wedge G_{\omega'})=0$ when $S'=S$, and we may assume $\ell\ge1$.

*Kinds.* A new point $z\in N_S$ is of **kind a** if it lies outside $S\cup C$ (in $R$ or in $O$) and of **kind u** if it lies in $C$; let $n_a$ and $n_u$ be their numbers, $n_a+n_u=\ell$.

*The cost arrows.* For every new point $z$ take the $i$ arrows from the points of $O_S$ to $z$; for every new point $z$ of kind a also the $i$ arrows from $z$ to the points of $O_S$. These are the **cost arrows**: $i(2n_a+n_u)$ different arrows (an arrow $o\to z$ begins in $S$, an arrow $z\to o$ does not), none of them a loop (as $z\notin S$), all joining two points of $S'$, so all absent if $G_{\omega'}$ holds ($S'$ is independent). None is forbidden for $\omega$: a forbidden arrow that begins in $S$ is of the pair $S\to S$ and ends in $S$, while $z\notin S$; a forbidden arrow that ends in $S$ begins in $S\cup C$, while a point of kind a is not there; and the forbidden arrows $C\to R$ begin in $C$, while a cost arrow begins in $S$ or at a point of kind a.

*One pair.* Let $U_0=\mathcal U\cup S'$ ($|U_0|\le5M$), and let $G^{-}_\omega$ be $G_\omega$ without the requirements (d0), (d1), (m) of the points of $U_0$. It consists of (f) and of the requirements of the points $v\notin U_0$ (all in $O$), which are independent, with probability $e_1$ each:

$$
P(G^{-}_\omega)=2^{-F_1}e_1^{\,n-|U_0|},\qquad\pi_1=P(G^{-}_\omega)\prod_{v\in U_0}p_v\ge P(G^{-}_\omega)\,e_1^{|U_0|},\qquad\text{so}\quad P(G^{-}_\omega)\le e_1^{-|U_0|}\pi_1=(1+o(1))\,\pi_1 .
$$

A requirement of a point $v\notin U_0$ concerns arrows from $v$ into $S\cup C$ and from $C$ to $v$; each of them has the end $v$ outside $U_0$. The cost arrows begin and end in $U_0$ and are not forbidden for $\omega$. So the cost arrows are disjoint from all the arrows that $G^{-}_\omega$ depends on. In particular, the cost arrows $z\to o$ are (d0)-arrows of $z$, and the cost arrows $o\to z$ with $z\in C$ are (d1)-arrows of $o$; they are free of $G^-_\omega$ only because $z\in S'\subseteq U_0$ and $o\in S\subseteq U_0$ have their requirements dropped.

$$
P(G_\omega\wedge G_{\omega'})\le P\big(G^{-}_\omega\wedge\text{no cost arrow is present}\big)=P(G^{-}_\omega)\,2^{-i(2n_a+n_u)}\le(1+o(1))\,\pi_1\,2^{-i(2n_a+n_u)} .
$$

The middle event depends only on $S'$. For a fixed $S'$ the events $G_{\omega'}$ over the cores $\omega'$ with first set $S'$ exclude each other ($S'$ determines the core), and each of them implies that no cost arrow is present; so the sum of $P(G_\omega\wedge G_{\omega'})$ over these $\omega'$ satisfies the same bound.

*Counting and summing.* Fix $\omega$, $n_a$ and $n_u$. The old points of $S'$ are chosen in $\binom k\ell\le M^{\ell}$ ways, the new points of kind a in at most $n^{n_a}$ ways, and those of kind u, which lie in $C$, in at most $c^{n_u}\le M^{n_u}$ ways. With $2^{-i}<2^{-\frac34M}=(2n)^{-3/4}\le n^{-3/4}$, the close pairs with these numbers contribute at most

$$
(1+o(1))\,\pi_1\,M^{\ell}n^{n_a}M^{n_u}n^{-\frac34(2n_a+n_u)}\le2\pi_1\big(Mn^{-1/2}\big)^{n_a}\big(M^{2}n^{-3/4}\big)^{n_u}\le2\pi_1\big(M^{2}n^{-1/2}\big)^{\ell}.
$$

There are $\ell+1$ choices of $(n_a,n_u)$ for a given $\ell\ge1$, so for a fixed $\omega$ the close pairs contribute at most $2\pi_1\sum_{\ell\ge1}(\ell+1)(M^{2}n^{-1/2})^{\ell}\le5\pi_1M^{2}n^{-1/2}\le\pi_1n^{-1/3}$; summed over $\omega$, at most $n^{-1/3}E[W'']$.

So

$$
E[W''^{2}]\le E[W'']+(1+o(1))E[W'']^{2}+n^{-1/3}E[W'']\le(1+o(1))E[W'']^{2}+(1+o(1))E[W''] .
$$

### Stage 2 and step 3: a core gives a partition, with probability near 1

Fix a core $\omega=(S,C,R)$ and condition on $G_\omega$. The event $G_\omega$ involves only arrows that end in $S$ or in $C$ and arrows that begin in $C$; on the arrows from $C$ to $O$ it is the increasing event (m), and these arrows occur in no other requirement of $G_\omega$. So $G_\omega=G^{\circ}_\omega\wedge\text{(m)}$ with $G^{\circ}_\omega$ independent of the arrows from $C$ to $O$.

*Completions.* With $O$ as above, let completions $\tau=(T,B,V)$, the events $H^-_\tau$ and the number $Y$ be as in Lemma 157 (with this $S,C,R$), and let $K_\tau$ be the event that every point of $C$ sends an arrow into $B$ and an arrow into $V$. Put $H_\tau=H^-_\tau\wedge K_\tau$ and $Y_K=\#\{\tau:H_\tau\}$.

- The arrows of $H^-_\tau$ (from points outside $C$ into $T\cup B\cup V$, with $T\subseteq R$ and $B,V\subseteq O$, and from $B$ into $O$) are disjoint from those of $G_\omega$ (into $S$, into $C$, out of $C$) and of $K_\tau$ (from $C$ to $B\cup V$). So $H^-_\tau$ is independent of $(G_\omega,K_\tau)$, and $H^-_\tau$ and $H^-_{\tau'}$ are jointly independent of $G_\omega$.
- $K_\tau$ is an increasing event in the arrows from $C$ to $O$, and so is (m). By Harris's inequality $P(K_\tau\mid G_\omega)=P(K_\tau\wedge\text{(m)})/P(\text{(m)})\ge P(K_\tau)\ge1-c(2^{-a}+2^{-m})\ge1-3L^{2}/n$.

Hence $E[Y_K\mid G_\omega]=\sum_\tau P(H^-_\tau)P(K_\tau\mid G_\omega)\ge(1-3L^{2}/n)E[Y]$ and $E[Y_K^{2}\mid G_\omega]\le E[Y^{2}\mid G_\omega]=E[Y^{2}]$, and by Lemma 157

$$
P(Y_K>0\mid G_\omega)\ge\frac{E[Y_K\mid G_\omega]^{2}}{E[Y_K^{2}\mid G_\omega]}\ge(1-o(1))\frac{E[Y]^{2}}{E[Y^{2}]}\ge1-\varepsilon_n,
$$

with $\varepsilon_n\to0$ not depending on $\omega$ (the bounds of Lemma 157 are uniform, and $E[Y]$, $E[Y^{2}]$ depend only on the sizes).

*The central cluster.* Let $E_A$ be the event that every point sends arrows to more than $n/4$ points of $O$. For a point outside $C$ these arrows end outside $S\cup C$ and do not begin in $C$, so they are not involved in $G_\omega$; their number is binomial with $|O|\ge n-4M$ trials, and by Chernoff's bound (with $t=|O|/2-n/4\ge n/4-2M$) it is at most $n/4$ with probability at most $e^{-2t^{2}/|O|}\le e^{-n/40}$. For a point of $C$ the event "at most $n/4$ arrows into $O$" is decreasing in the arrows from $C$ to $O$, so by Harris's inequality its conditional probability given (m), which equals that given $G_\omega$, is at most the unconditional one. So $P(\neg E_A\mid G_\omega)\le ne^{-n/40}$.

*The partition.* Suppose $G_\omega$, $E_A$ and $H_\tau$ hold for some completion $\tau=(T,B,V)$. Let $A$ be the set of the points outside $S\cup C\cup T\cup B\cup V$; it contains $(R\setminus T)\cup(O\setminus(B\cup V))$. The six sets are disjoint, non-empty and cover all points, and the equations of Lemma 38 hold:

- $S$ is independent and $Z(S)=S\cup C$: (f) and (d0);
- $Z(C)=\emptyset$: (d1);
- $Z(T)=B\cup C$: no point of $C$ sends an arrow into $T\subseteq R$ by (f), no point of $B$ by (h1), and every other point sends one by (h1);
- $Z(B)=\emptyset$: the points outside $C$ by (h2), the points of $C$ by $K_\tau$;
- $Z(V)=B$: no point of $B$ sends an arrow into $V$ by (h3), the points outside $B\cup C$ send one by (h4), the points of $C$ by $K_\tau$;
- $Z(A)=\emptyset$: by $E_A$, since $A$ contains all points of $O$ except at most $a+m\le2M<n/4$.

(The requirements (m) and the positive part of (h3) are not needed for the partition; (m) makes $S$ determine $R$, and the positive part of (h3) makes $B$ determine $V$; $T$ determines $B$ through (h1), which the partition needs anyway.)

*Conclusion.* Let $W$ be the number of cores $\omega$ for which $G_\omega$ and $E_A$ hold and $Y_K>0$. Then $E[W]\ge(1-\varepsilon_n-ne^{-n/40})E[W'']$, and $W\le W''$. Since $E[W'']\to\infty$ by step 1, step 2 gives

$$
E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n-ne^{-n/40})^{-2}E[W]^{2}=(1+o(1))E[W]^{2},
$$

and $P(W=0)\le E[W^{2}]/E[W]^{2}-1\to0$. If $W\ge1$ the random frame has a partition onto the frame. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full. The only things used from elsewhere are Lemma 38, [Lemma 156](156-coinciding-arrows-seed-class-region.md) (coinciding forbidden arrows), [Lemma 157](157-completions-inside-a-region.md) (stage 2), Harris's inequality, Chernoff's bound, Stirling's bound and Chebyshev's inequality, all quoted above.
- **Rewritten in December 2026 as a self-contained proof; stage 1 was previously given as changes to Theorem 153.** Step 2 of stage 1 was a list of changes to [Theorem 153](153-seed-with-two-reached-parts-and-leaves.md) (which itself follows [Theorems 125](125-frame-15831-second-moment.md) and [138](138-core-with-leaf.md)). Writing it out changed no claim. It uses the corrected statement about two failures (same direction: $2^{-|P\cup P'|}$; opposite directions: at most $(3L/n)^{2}$ here), not the sentence about failures "of different kinds" that Theorems 138 and 153 first had; it counts the old points of $\omega'$ in $(2M)^{h}$ ways (the earlier $(4M)^{h}$ was a weaker bound) and gets $(4M^{2}/n)^{h}\le(8M^{2}/n)^{h}$ (the weaker form keeps the later constants); and it gives the constant $C_2=32$ and the bound $1-e_1\le5L/n$ (stated before as $7L/n$, which also holds).
- **Why one stage does not work.** If $T$ is the whole region of $C$ (so that the seed determines everything), the leading exponent per $L$ of the expected number of configurations is
  $$\big(2(1+\ln\gamma)-\gamma\big)+\big(1+\ln\eta_4-2\eta_4\big)+\big(1+\ln x-x\big)+\big(1+\ln\eta_2-2\eta_2\big)\ \le\ 2\ln2-\ln2+0-\ln2=0,$$
  with equality only at $\gamma=2$, $\eta_4=\eta_2=\frac12$, $x=1$ (seed, region of $C$ of exactly $L$ points, the Poisson count of $Z(T)$, and the reached set $B$ with its leaf). With $T$ chosen inside a larger region by a fixed rule the exponent is lower still (at most $-0.003$ in an exploratory computation that is not kept). The binomial $\binom sy\approx e^{H(3/2)L}=e^{0.955L}$ for the choice of $T$ is what makes the count grow; it is paid for by the second moment over the subsets $T$ inside one core, which is cheap because those subsets are only $e^{O(L)}$ in number and each determines its completion.
- **The choice $s=\lceil\frac32L\rceil$.** The two exponents $T_1$ (cores) and $T_2$ (completions per core) trade off through $s=\sigma L$: $T_1$ contains $\sigma(1+\ln(\eta_4/\sigma))$ and $T_2$ contains $H(\sigma)$. With the best $\sigma$ at each position the smaller of the two is at least $0.174$ (`scripts/thm158_leading.py`, `scripts/thm158_leading2.py`); the fixed $\sigma=\frac32$ gives $\min(T_1,T_2)\ge0.126$, which is enough.
- **The exact expected numbers.** `scripts/thm158_expected.py` evaluates $\ln E[W'']$ and $\ln E[Y]$ exactly from the formulas for $\pi_1$, $\pi_2$ and the numbers of configurations (no approximation except floating point), over $L_0\le L<L_0+10$ on a grid of $0.002$ in $L$:

| $L_0$ | 40 | 80 | 160 | 320 | 640 | 1000 |
|---|---|---|---|---|---|---|
| $\ln E[W'']$ (min, max) | −13.5, −0.2 | −8.0, 10.3 | 5.8, 33.1 | 36.2, 80.7 | 100.0, 178.0 | 173.3, 288.7 |
| $\ln E[Y]$ (min, max) | −2.4, 7.3 | 2.4, 17.9 | 12.3, 38.8 | 32.1, 80.6 | 72.0, 164.2 | 117.0, 257.7 |

  Both exceed $0$ at all $L$ from $127.5$ on (the last $L$ in $[20,1000)$ with one of them $\le0$ is $127.494$). The smallest values per $L$ at $L_0=1000$ are $0.173$ and $0.117$, approaching the bounds $0.2087$ and $0.1263$ of step 1 and Lemma 157 (a). The bounds for the pairs take effect later. Nothing was simulated.
- **The predicate.** The classifier rule `CentralFrames.seedClassSharedLeaf` accepts a frame with six points if its non-central points can be labelled $s,c,t,b,v$ with exactly the absent arrows $s\to s$, $c\to s$, $c\to t$, $b\to t$, $b\to v$. Among all classes with four, five and six points it accepts exactly the class 16121695 (status OPEN before this theorem); see `predicates-run.txt`.
- **Relation to other frames.** The pattern "a free set chosen inside a fixed pool of about $\frac32L$ points, with a second moment over the subsets inside one core" may help with other classes in which a cluster lies in the region of a class and is not determined by the seed.
- **What a referee should look at hardest.** (i) The conditioning in step 3: that the arrows of $H^-_\tau$ are disjoint from those of $G_\omega$ and $K_\tau$, and the two uses of Harris's inequality (for $K_\tau$ and for the points of $C$ in $E_A$). (ii) The far pairs of Lemma 157: the formula $\Lambda=b(j+w)$, the bound (1) on $\sum_v\delta_v$, and the split at $b=L/2$. (iii) The close pairs of Lemma 157, which use only that $T'$ determines the completion and that $E[Y]$ grows exponentially while fewer than $e^{O(\log^2L)}$ sets $T'$ are close. (iv) Lemma 156 with an unbounded third set. (v) In stage 1: that the cost arrows of the close pairs are neither forbidden for $\omega$ nor involved in $G^-_\omega$ (in particular the forbidden pair $C\to R$, and that the cost arrows belong to requirements of points of $S'\cup S\subseteq U_0$, which are dropped), and the large-overlap case of the far pairs with $\Lambda\le\frac1{14}Mh$.
- Checked by a second AI session, not reviewed by a person. It found no mathematical error or gap: it checked the class and every Lemma 38 equation, stage 1 item by item against Theorem 153, the independence of the stage-2 events from the core event and the directions of monotonicity for Harris's inequality (there is no conditioning on a random core: $W$ is a sum over fixed configurations and the ratio $E[Y^2]/E[Y]^2$ depends only on the sizes), and recomputed the numbers (threshold $L\approx127.49$). No absence rule of the classifier holds for 16121695. Its precisions (the meaning of "common leaf", the factor absorbed in the conclusion, the exactness of $\pi_1$, the one-pair inequality, the factor $(2M)^{h}$ and the status of the value $-0.003$) are now in the text. The self-contained rewrite of December 2026 was checked separately (below).
- The rewrite was checked by a further AI session (not reviewed by a person): it confirmed that the proof is self-contained apart from the quoted Lemmas 38, 156 and 157, that the statement and all claims are unchanged, the sharper constants ($1-e_1\le5L/n$, the factor $(4M^2/n)^h$, $(3L/n)^2$ for failures in opposite directions), every step of stage 1 (exactness of $\pi_1$, $T_1\ge0.20874$ on a grid of $10^5$ points, the nine failure pairs, $C_2=32$, the three summation cases, the close pairs and their cost arrows) and stage 2 with step 3, and found no error.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct. The single sum works as claimed: the arrows of $H^-_\tau$ are disjoint from those of $G_\omega$ and $K_\tau$, so $Y$ is independent of $G_\omega$; $K_\tau$ and (m) are both increasing in the arrows $C\to O$, so Harris's inequality gives $P(K_\tau\mid G_\omega)\ge1-3L^2/n$; and Chebyshev's inequality on $W$ is valid, since $W\le W''$ pointwise gives $E[W^2]\le E[W''^2]\le(1+o(1))E[W'']^2$ while $E[W]\ge(1-o(1))E[W'']$. Stage 1 (far and close pairs, cost arrows inside $U_0$) and the exponents ($0.20874$, $0.12634$) were rechecked.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S158_frame`, `S158`, `S158_chi` (`Maths/Statements/S158.lean`, `Maths/Random/S158*.lean`): class 16121695 is present at p = 1/2 (limit only), so its χ is not in ML^as, with Lemma 157 as stage 2; s = ⌈8L/5⌉ instead of ⌈3L/2⌉, Harris once instead of twice, the second moment of Theorem 184 with far pairs by Lemma 156; the remarks not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
