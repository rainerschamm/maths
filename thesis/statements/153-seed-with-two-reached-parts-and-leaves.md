# Theorem 153: A seed without a loop whose class has two parts that everybody reaches, each with a leaf (class 16121311)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 16121311 has the absent arrows 21, 25, 43, 45, 55; the loops at $y_1,\dots,y_4$ are present. Write $s=y_5$, $c_1=y_2$, $c_2=y_4$, $v_1=y_1$, $v_2=y_3$. Then $s$ has no loop, $c_1$ and $c_2$ have no arrow to $s$, $c_1$ has no arrow to $v_1$, $c_2$ has no arrow to $v_2$, and every other arrow among the non-central points is present. So

$$
N_s=\{s,c_1,c_2\},\qquad N_{c_1}=N_{c_2}=\emptyset,\qquad N_{v_1}=\{c_1\},\qquad N_{v_2}=\{c_2\},
$$

and by [Lemma 38](038-set-equations.md), with $S,C_1,C_2,V_1,V_2$ the clusters of $s,c_1,c_2,v_1,v_2$ and $A$ the central cluster, a partition is a cover with

$$
S\text{ independent},\quad Z(S)=S\cup C_1\cup C_2,\qquad Z(C_1)=Z(C_2)=\emptyset,\qquad Z(V_1)=C_1,\qquad Z(V_2)=C_2,\qquad Z(A)=\emptyset .
$$

(The class is symmetric under $y_1\leftrightarrow y_3$, $y_2\leftrightarrow y_4$.)

**Theorem 153.** For $p=\tfrac12$, class 16121311 is present.

**The idea.** The class $C_1\cup C_2=Z(S)\setminus S$ of the seed is divided into two parts, and every point must send an arrow into each part. [Theorem 130](130-seed-with-a-split-class.md) divides a class in the same way, but there a part that nobody may miss has more than $L$ points, so that nobody misses it with probability near $1$. That is impossible here: $C_1$ must also have a *leaf* $V_1$ (a set into which $C_1$ sends no arrow and every other point sends one), so the set of the points that receive no arrow from $C_1$ must have at least about $L$ points, and that needs $|C_1|<L$. So the parts have about $L-\log_2L$ points, and the requirement that every point reaches both parts costs a factor $e^{-2\mu}$ (with $\mu\approx\frac12L$ the expected number of points that miss a part); the requirement that every point outside the leaf of a part receives an arrow from that part, which is added to make the seed determine the leaves, costs another $e^{-2\mu}$. Both are put into the probability of the configuration, $e^{-4\mu}$ in all, as in step 1. Two choices make the seed determine everything:

- the class is divided **by the order of the points**, as in Theorem 130 (no freedom is used in choosing the division);
- each leaf is the **whole** set of the remaining points that receive no arrow from its part, and its size is prescribed, as in [Theorem 138](138-core-with-leaf.md).

The expected number of configurations is still at least $e^{0.31L}$ (step 1). The second moment (step 2) has the pattern of [Theorem 125](125-frame-15831-second-moment.md): pairs of configurations are *far* or *close*; for the far ones the forbidden arrows of the two configurations coincide too rarely ([Lemma 152](152-coinciding-arrows-two-parts-two-leaves.md)), and for the close ones the new points of the second seed cost more than their number of choices. It is written out in full below; nothing is taken from Theorems 125, 130 or 138.

Throughout $L=\log_2n$, $M=L+1$ (so $2^{M}=2n$); "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants, and $o(1)$ is uniform in all configurations. The points of the random frame are numbered $1,\dots,n$; "$u$ precedes $w$" refers to this numbering.

### What is used

Besides elementary inequalities ($\ln(1-x)\ge-x-x^{2}$ for $0\le x\le\frac12$, and Chebyshev's inequality $P(W=0)\le E[W^{2}]/E[W]^{2}-1$), the proof uses only the following.

- **[Lemma 38](038-set-equations.md).** For a set $P$ of points of the random frame, $Z(P)$ is the set of points that send no arrow into $P$; for a point $t$ of the frame $\mathcal F$, $N_t$ is the set of points of $\mathcal F$ that have no arrow to $t$ (so $N_x=\emptyset$ for the central point $x$). *A cover $(P_t)$ of the random frame is an $\mathcal F$-partition if and only if $Z(P_t)=\bigcup_{c\in N_t}P_c$ for every point $t$ of $\mathcal F$.*
- **[Lemma 152](152-coinciding-arrows-two-parts-two-leaves.md).** For tuples $\omega=(S,C_1,C_2,V_1,V_2)$ and $\omega'=(S',C'_1,C'_2,V'_1,V'_2)$ of five pairwise disjoint sets each, numbered $0,\dots,4$ in this order, with the forbidden pairs $0\to0$, $1\to0$, $2\to0$, $1\to3$, $2\to4$ (forbidden arrows: $u\to w$ with $u\in P$, $w\in Q$ for a forbidden pair $P\to Q$, loops included for $0\to0$), cells $x_{PQ}=|P\cap Q'|$, $h=\sum x_{PQ}$, $i=x_{00}$ and $\Lambda$ the number of arrows forbidden for both: *Let all ten sets have at most $M$ points. If $i\le\frac34M$, then $\Lambda\le\frac34Mh$ or $\Lambda\le Mh-\frac1{16}M^{2}$.* (Its proof gives in fact $\Lambda\le\frac14Mh$ in the first case; only $\frac34$ is used here.)
- **Harris's inequality.** For independent arrows, two increasing events $E,E'$ (closed under adding arrows) satisfy $P(E\wedge E')\ge P(E)P(E')$, and so do finitely many; an increasing and a decreasing event satisfy $P(E\wedge E')\le P(E)P(E')$.
- **Stirling's bound.** $j!\le e\sqrt j\,(j/e)^{j}$ for $j\ge1$.

### Sizes and configurations

Let $k$ be the smallest integer with $U:=n2^{-k}\le3\sqrt2\,L$, $a$ the smallest integer with $\mu:=n2^{-a}\le L/\sqrt2$, and $m=\lceil L\rceil$, so $\psi:=n2^{-m}\in(\frac12,1]$. Write $U=\gamma L$ and $\mu=\eta L$:

$$
\gamma\in\big(\tfrac3{\sqrt2},3\sqrt2\big],\qquad\eta\in\big(\tfrac1{2\sqrt2},\tfrac1{\sqrt2}\big],\qquad\frac\gamma\eta=2^{a-k}\in\{4,8\},
$$

the last because $\gamma/\eta$ is a power of $2$ in $(3,12)$. All three sizes lie between $L-\log_2(5L)$ and $M$; more precisely $k\le L$, $a\le L$, $a\ge L-\log_2L$, $L\le m<M$; and

$$
2^{-k}\le5L/n,\qquad2^{-a}\le L/n,\qquad2^{-m}\le1/n .
$$

In particular all three sizes are larger than $2\log_2L$ for large $n$.

A **configuration** is a tuple $\omega=(S,C_1,C_2,V_1,V_2)$ of disjoint sets of sizes $k,a,a,m,m$ such that

- (o) every point of $C_1$ precedes every point of $C_2$.

$\mathcal U$ is the union of the five sets, $K:=|\mathcal U|=k+2a+2m\le5M$, and $O$ is the set of the other points. The **forbidden pairs** are

$$
S\to S,\qquad C_1\to S,\qquad C_2\to S,\qquad C_1\to V_1,\qquad C_2\to V_2 ;
$$

the *forbidden arrows* are the arrows $u\to w$ with $u\in P$, $w\in Q$ for a forbidden pair $P\to Q$ (loops included for $S\to S$); there are $F=k^{2}+2ak+2am$ of them. $G_\omega$ is the event that

- (f) no forbidden arrow is present;
- (d0) every point of $O\cup V_1\cup V_2$ sends an arrow into $S$;
- (d1), (d2) every point sends an arrow into $C_1$, and every point sends an arrow into $C_2$;
- (d3) every point outside $C_1$ sends an arrow into $V_1$; (d4) every point outside $C_2$ sends an arrow into $V_2$;
- (m1) every point of $O\cup V_2$ receives an arrow from $C_1$; (m2) every point of $O\cup V_1$ receives an arrow from $C_2$.

Each of (d0) to (m2) is the conjunction of one *requirement* for each point that it names (for instance "$w$ receives an arrow from $C_1$" is the requirement (m1) of the point $w$).

**The probability.** The arrows of (f) join points of $\mathcal U$: they end in $S$ and begin in $S\cup C_1\cup C_2$, or go from $C_1$ to $V_1$, or from $C_2$ to $V_2$. Those of (d0) end in $S$ and begin outside $S\cup C_1\cup C_2$; those of (d1), (d2) end in $C_1$, $C_2$; those of (d3) end in $V_1$ and begin outside $C_1$; those of (d4) end in $V_2$ and begin outside $C_2$; those of (m1) and (m2) begin in $C_1$ or $C_2$ and end in $O\cup V_2$ or $O\cup V_1$. So the arrows of (f) occur in no other requirement, and the groups (d0) to (m2) are disjoint, with two exceptions: the arrows from $C_1$ to $V_2$ occur in (d4) (for the points of $C_1$) and in (m1) (for the points of $V_2$), and the arrows from $C_2$ to $V_1$ occur in (d3) and in (m2). So $P(G_\omega)$ is $2^{-F}$ times the probability that all the requirements (d0) to (m2) hold. Every single requirement is an increasing event. By Harris's inequality, therefore,

$$
\pi:=P(G_\omega)\ \ge\ \pi_0:=2^{-F}(1-2^{-k})^{\,n-k-2a}\,(1-2^{-a})^{\,2n}\,(1-2^{-m})^{\,2(n-a)}\,(1-2^{-a})^{\,2(n-k-2a-m)},
$$

$2^{-F}$ times the product of the probabilities of the single requirements ($n-k-2a$ points for (d0); $n$ each for (d1), (d2); $n-a$ each for (d3), (d4); $|O\cup V_2|=|O\cup V_1|=n-k-2a-m$ each for (m1), (m2)). The probability $\pi$ is the same for all configurations. **In what follows $\pi$ is never bounded above by a product formula: every upper bound for a probability keeps only (f) and requirements of points outside all the sets concerned, which are independent, and compares with $\pi$ through the lower bound (1) below.**

Let $W''$ be the number of configurations for which $G_\omega$ holds. Because of (o), the division of the set $C_1\cup C_2$ is fixed once the set is chosen (the first $a$ of its points form $C_1$), so the number of configurations is

$$
N_o=\frac{n!}{k!\,(2a)!\,m!^{2}\,(n-K)!},\qquad(1-o(1))\,\frac{n^{K}}{k!\,(2a)!\,m!^{2}}\le N_o\le\frac{n^{K}}{k!\,(2a)!\,m!^{2}}, \tag{0}
$$

since $n!/(n-K)!\ge(n-K)^{K}\ge n^{K}(1-K^{2}/n)$; and $E[W'']=N_o\pi$.

**$S$ determines the configuration.** Suppose $G_\omega$ holds. The points of $S\cup C_1\cup C_2$ send no arrow into $S$ by (f), and every other point sends one by (d0); so $C_1\cup C_2=Z(S)\setminus S$. By (o), $C_1$ consists of the first $a$ points of this set and $C_2$ of the others. By (f), no point of $V_1$ receives an arrow from $C_1$, and by (m1) every point of $V_2\cup O$ receives one; likewise for $C_2$ with (m2). So

$$
V_1=\{w\notin S\cup C_1\cup C_2:\ \text{no arrow from }C_1\text{ to }w\},\qquad V_2=\{w\notin S\cup C_1\cup C_2:\ \text{no arrow from }C_2\text{ to }w\}.
$$

So $S$ determines $\omega$: for a given set $S$ at most one configuration with first set $S$ has $G_\omega$.

**The requirements of a point.** A point $v\in O$ has seven requirements: an arrow from $v$ into each of $S,C_1,C_2,V_1,V_2$ ((d0) to (d4)), an arrow from $C_1$ to $v$ (m1) and an arrow from $C_2$ to $v$ (m2). They concern seven disjoint sets of arrows, so together they have the probability

$$
e_0:=(1-2^{-k})(1-2^{-a})^{4}(1-2^{-m})^{2}.
$$

A point of $\mathcal U$ has a subset of these seven requirements (a point of $S$ only (d1) to (d4); of $C_1$ only (d1), (d2), (d4); of $C_2$ only (d1), (d2), (d3); of $V_1$ all except (m1); of $V_2$ all except (m2)), so the product of the factors of $\pi_0$ that belong to it is at least $e_0$. Hence

$$
\pi\ge\pi_0\ge2^{-F}e_0^{\,n},\qquad1-e_0\le2^{-k}+4\cdot2^{-a}+2\cdot2^{-m}\le10L/n. \tag{1}
$$

In particular $e_0^{-2}\le2$, and $e_0^{-r}\le(1-10L/n)^{-r}=1+o(1)$ for every $r\le20M$.

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{0.31L}$ for large $n$.

By (0), $N_o\ge\frac12n^{K}/(k!\,(2a)!\,m!^{2})$, and $n^{k}2^{-k^{2}}=U^{k}$, $n^{2a}2^{-2ak}=U^{2a}$, $n^{2m}2^{-2am}=\mu^{2m}$, whose exponents add up to $K$ and $F$. Each factor $(1-2^{-j})^{n'}$ in $\pi_0$ has $n'\le2n$ and $2^{-j}\le5L/n$, so it is at least $e^{-n'2^{-j}-n'2^{-2j}}\ge\frac12e^{-n'2^{-j}}$, and $n'2^{-j}$ is at most $U$ for (d0), $2\mu$ for (d1) with (d2), $2\psi$ for (d3) with (d4), and $2\mu$ for (m1) with (m2). So, with $E[W'']=N_o\pi\ge N_o\pi_0$,

$$
E[W'']\ \ge\ C_0\cdot\frac{U^{k}}{k!}\cdot\frac{U^{2a}}{(2a)!}\cdot\Big(\frac{\mu^{m}}{m!}\Big)^{2}\cdot e^{-U-4\mu-2\psi} .
$$

By Stirling's bound, $\ln\frac{u^{j}}{j!}\ge j\,\big(1+\ln\frac uj\big)-\ln(e\sqrt j)$.

- Seed: $\ln(U^{k}/k!)\ge k\,(1+\ln\frac Uk)-\ln(e\sqrt k)\ge k\,(1+\ln\gamma)-C\log L$, since $k\le L$; and $k\ge L-\log_2(5L)$, $1+\ln\gamma>0$, so this is at least $L(1+\ln\gamma)-C\log L$.
- Class: in the same way $\ln(U^{2a}/(2a)!)\ge2a\,(1+\ln\frac\gamma2)-C\log L\ge2L(1+\ln\frac\gamma2)-C\log L$, as $a\le L$, $a\ge L-\log_2L$ and $1+\ln\frac\gamma2>0$.
- Leaves: $\ln(\mu^{m}/m!)\ge m\,(1+\ln\frac{\mu}{m})-\ln(e\sqrt m)\ge L(1+\ln\eta)-C\log L$, as $L\le m\le L+1$ (so $m\ln\frac mL\le2$) and $|1+\ln\eta|<1$.

So

$$
\ln E[W'']\ \ge\ L\,T(\gamma,\eta)-C_1\log L,\qquad T(\gamma,\eta)=1+\ln\gamma-\gamma\;+\;2\big(1+\ln\tfrac\gamma2\big)\;+\;2\big(1+\ln\eta-2\eta\big).
$$

The three groups are the seed, its class of $2a$ points, and the two parts with their leaves (for each part: $\mu^{m}/m!$ for the leaf, $e^{-\mu}$ for (d1) and $e^{-\mu}$ for (m1)). On the set of the possible pairs, $\gamma\in(\frac3{\sqrt2},3\sqrt2]$ and $\gamma\in\{4\eta,8\eta\}$ with $\eta\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$, the smallest value of $T$ is $0.3167$ (at $\eta=0.530$, $\gamma=8\eta=3\sqrt2$; a grid of $10^{4}$ values of $\eta$, `scripts/thm153_expected.py` and the check in the remarks), and the largest $0.475$. So $\ln E[W'']\ge0.3167L-C_1\log L$, which proves the claim.

### Step 2: the second moment of $W''$

$E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$; the pairs with $\omega'=\omega$ contribute $E[W'']$. Number the sets $S,C_1,C_2,V_1,V_2$ of $\omega$ by $0,1,2,3,4$, and those of $\omega'=(S',C'_1,C'_2,V'_1,V'_2)$ likewise. The $25$ *cells* are $x_{PQ}=|P\cap Q'|$; $h$ is their sum (so $h=|\mathcal U\cap\mathcal U'|\le5M$), $i=x_{00}=|S\cap S'|$, and $\Lambda$ is the number of arrows that are forbidden for both configurations. A pair with $\omega'\ne\omega$ is **close** if $i>\frac34M$ and **far** if $i\le\frac34M$. The setting is that of Lemma 152, and all ten sets have at most $M$ points.

#### The far pairs

*One pair.* Keep of $G_\omega\wedge G_{\omega'}$ only:

- that no forbidden arrow of $\omega$ or of $\omega'$ is present: $2F-\Lambda$ arrows, all joining points of $\mathcal U\cup\mathcal U'$;
- for every point $v\notin\mathcal U\cup\mathcal U'$ its requirements for $\omega$ (event $E_v$: an arrow from $v$ into each of $S,C_1,C_2,V_1,V_2$, an arrow from $C_1$ to $v$ and an arrow from $C_2$ to $v$; since $v\in O$, these are the seven requirements (d0) to (d4), (m1), (m2) of $v$) and for $\omega'$ (event $E'_v$, the same with the sets of $\omega'$).

Every arrow of $E_v$ or $E'_v$ has exactly one end, $v$, outside $\mathcal U\cup\mathcal U'$; so these arrows differ from the forbidden ones and from those of $E_w,E'_w$ for $w\ne v$, and

$$
P(G_\omega\wedge G_{\omega'})\le2^{-(2F-\Lambda)}\prod_{v\notin\mathcal U\cup\mathcal U'}P(E_v\wedge E'_v). \tag{2}
$$

(The arrows from $C_1$ to $V_2$ and from $C_2$ to $V_1$, on which the requirements of $G_\omega$ overlap, belong to requirements of points of $\mathcal U$ and are not kept.) $P(E_v)=P(E'_v)=e_0$. With $\delta_v:=P(\neg E_v\wedge\neg E'_v)$,

$$
P(E_v\wedge E'_v)=1-2(1-e_0)+\delta_v=e_0^{2}-(1-e_0)^{2}+\delta_v\le e_0^{2}(1+2\delta_v)\le e_0^{2}e^{2\delta_v}
$$

(as $e_0^{-2}\le2$). The event $\neg E_v$ is the union of seven failures: $f_P$ (no arrow from $v$ into $P$) for each of the five sets $P$ of $\omega$, and $g_1$, $g_2$ (no arrow from $C_1$, respectively from $C_2$, to $v$); likewise $f'_{P'}$ for the five sets $P'$ of $\omega'$ and $g'_1,g'_2$. Each failure has probability at most $5L/n$, and $g_j$, $g'_j$ have probability $2^{-a}\le L/n$. So $\delta_v$ is at most the sum of the $49$ probabilities of a failure for $\omega$ together with one for $\omega'$:

- *same direction, arrows from $v$:* $f_P\wedge f'_{P'}$ says that no arrow goes from $v$ into $P\cup P'$; probability $2^{-|P\cup P'|}$ ($25$ terms);
- *same direction, arrows into $v$:* $g_j\wedge g'_{j'}$ says that no arrow goes from $C_j\cup C'_{j'}$ to $v$; probability $2^{-|C_j\cup C'_{j'}|}$ (four terms);
- *opposite directions:* $f_P\wedge g'_{j'}$ and $g_j\wedge f'_{P'}$ concern disjoint sets of arrows (those from $v$ and those into $v$; $v$ lies in none of the sets, so no loop is involved), so the probability is the product, at most $(5L/n)(L/n)\le(5L/n)^{2}$ ($20$ terms).

(Two failures in the same direction have probability $2^{-|P\cup P'|}$ whatever sets $P,P'$ they are about, also when these are sets of different kinds that overlap, for instance $S$ and $C'_1$; this is why the large overlap below is defined over all pairs of sets. Only failures in opposite directions concern disjoint arrows.) Each same-direction term is $2^{-|P|}\,2^{-(|P'|-|P\cap P'|)}\le\frac{5L}n\,2^{-(|P'|-|P\cap P'|)}$, with $P$ a set of $\omega$ and $P'$ a set of $\omega'$ (for $g_j\wedge g'_{j'}$: $P=C_j$, $P'=C'_{j'}$). Say the pair has a **large overlap** if

$$
|P\cap P'|>|P'|-2\log_2L\qquad\text{for some set }P\text{ of }\omega\text{ and some set }P'\text{ of }\omega'
$$

(any of the $25$ pairs of sets). Without a large overlap each of the $29$ same-direction terms is at most $\frac{5L}n\cdot L^{-2}=5/(nL)$, and always at most $5L/n$. Summing over at most $n$ points $v$,

$$
\sum_v\delta_v\le\begin{cases}145/L+500L^{2}/n\le146/L&\text{without a large overlap,}\\ 145L+500L^{2}/n\le146L&\text{always,}\end{cases}
$$

so $\prod_vP(E_v\wedge E'_v)\le e_0^{\,2(n-|\mathcal U\cup\mathcal U'|)}\Delta$ with $\Delta:=e^{2\sum_v\delta_v}$, and $\Delta\le e^{C_2/L}$ without a large overlap, $\Delta\le e^{C_2L}$ always ($C_2=292$). With (2), $\pi^{2}\ge2^{-2F}e_0^{2n}$ from (1), and $|\mathcal U\cup\mathcal U'|\le10M$:

$$
P(G_\omega\wedge G_{\omega'})\le e_0^{-2|\mathcal U\cup\mathcal U'|}\,2^{-(2F-\Lambda)}\,e_0^{2n}\,\Delta\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta . \tag{3}
$$

*Counting.* Fix $\omega$ and the $25$ cells. Write $h_Q=\sum_Px_{PQ}$ for the number of old points (points in $\mathcal U$) of the set $Q'$, and $h_C=h_1+h_2$. A configuration $\omega'$ with these cells is determined by the following choices.

- Its old points, cell by cell, $P\cap Q'$ as a subset of $P$ of size $x_{PQ}$: at most $\prod_{P,Q}|P|^{x_{PQ}}\le M^{h}$ ways, since every set of $\omega$ has at most $M$ points. This fixes the old points of each of the five sets of $\omega'$.
- The new points (points outside $\mathcal U$) of $S'$, as a set of $k-h_0$ points; the new points of $C'_1\cup C'_2$ together, as **one** set of $2a-h_C$ points; the new points of $V'_1$ and of $V'_2$, as sets of $m-h_3$ and $m-h_4$ points. These four sets are disjoint and lie outside $\mathcal U$: at most
  $$
  \frac{n^{k-h_0}}{(k-h_0)!}\cdot\frac{n^{2a-h_C}}{(2a-h_C)!}\cdot\frac{n^{m-h_3}}{(m-h_3)!}\cdot\frac{n^{m-h_4}}{(m-h_4)!}
  $$
  ways.

Indeed these choices fix $S'$, $V'_1$, $V'_2$ and the set $C'_1\cup C'_2$ (its old points and its new points), and by (o) the set $C'_1\cup C'_2$ fixes $C'_1$ (its first $a$ points) and $C'_2$. (Not every choice gives a configuration with the given cells, since the division by the order need not agree with the cells chosen for $C'_1$ and $C'_2$; so this is an overcount, which is all that is needed. If the new points of $C'_1$ and of $C'_2$ were chosen as two sets, the denominator would be $(a-h_1)!\,(a-h_2)!$, and the comparison with $N_o$, which has $(2a)!$, would lose a factor $\binom{2a}a$.) With $k!/(k-h_0)!\le k^{h_0}\le M^{h_0}$, $(2a)!/(2a-h_C)!\le(2a)^{h_C}\le(2M)^{h_C}$ and $m!/(m-h_j)!\le M^{h_j}$ for $j=3,4$, the number of $\omega'$ with the given cells is at most

$$
M^{h}\cdot\frac{n^{K-h}}{k!\,(2a)!\,m!^{2}}\,M^{h_0}(2M)^{h_C}M^{h_3+h_4}\le\frac{n^{K}}{k!\,(2a)!\,m!^{2}}\Big(\frac{2M^{2}}n\Big)^{h}\le(1+o(1))\,N_o\Big(\frac{2M^{2}}n\Big)^{h}
$$

by (0); and for $h=0$ at most $N_o$, the number of all configurations. The number of *patterns* (vectors of $25$ cells) with a given $h$ is at most $(h+1)^{25}$, and at most $(5M+1)^{25}$ in all.

*Summing.* Multiply the number of $\omega$ ($N_o$), the number of $\omega'$ and the bound (3). Write $E=E[W'']=N_o\pi$.

- $h=0$. Then $\mathcal U$ and $\mathcal U'$ are disjoint, and since a forbidden arrow of $\omega$ joins points of $\mathcal U$ and one of $\omega'$ points of $\mathcal U'$, $\Lambda=0$. There is no large overlap: it would need $|P\cap P'|>|P'|-2\log_2L>0$, as all sizes are larger than $2\log_2L$. So these pairs contribute at most $N_o\cdot N_o\cdot(1+o(1))\pi^{2}e^{C_2/L}=(1+o(1))E^{2}$.
- $h\ge1$ and $\Lambda\le\frac34Mh$. Then $2^{\Lambda}\le(2^{M})^{3h/4}=(2n)^{3h/4}$, and the pairs with a given pattern contribute at most
  $$
  N_o^{2}(1+o(1))\Big(\frac{2M^{2}}n\Big)^{h}(1+o(1))\,\pi^{2}(2n)^{3h/4}\Delta\le2E^{2}\big(2^{7/4}M^{2}n^{-1/4}\big)^{h}\Delta .
  $$
  Without a large overlap $\Delta\le e^{C_2/L}\le2$, and the sum over $h\ge1$ and the patterns is at most $4E^{2}\sum_{h\ge1}(h+1)^{25}(2^{7/4}M^{2}n^{-1/4})^{h}=o(E^{2})$. A large overlap has $|P\cap P'|>|P'|-2\log_2L\ge L-\log_2(5L)-2\log_2L>L/3$ points, all in $\mathcal U\cap\mathcal U'$, so $h>L/3$ and $\Delta\le e^{C_2L}<e^{3C_2h}$; then $(2^{7/4}M^{2}n^{-1/4})^{h}\Delta\le(2^{7/4}e^{3C_2}M^{2}n^{-1/4})^{h}\le n^{-h/5}$ for large $n$, and the sum over these patterns is at most $2E^{2}\sum_{h>L/3}(h+1)^{25}n^{-h/5}=o(E^{2})$.
- $h\ge1$ and $\Lambda\le Mh-\frac1{16}M^{2}$. Then $(2M^{2}/n)^{h}2^{\Lambda}\le(2M^{2}2^{M}/n)^{h}2^{-M^{2}/16}=(4M^{2})^{h}2^{-M^{2}/16}$, and with $h\le5M$ and $\Delta\le e^{C_2L}$ the pairs with a given pattern contribute at most
  $$
  2E^{2}(4M^{2})^{5M}2^{-M^{2}/16}e^{C_2L}\le E^{2}n^{-L/17},
  $$
  because the logarithm to base 2 of the left side over $E^{2}$ is $-\frac1{16}M^{2}+O(M\log M)\le-\frac1{17}L^{2}$. With at most $(5M+1)^{25}$ patterns these pairs contribute $o(E^{2})$.

By Lemma 152 (all ten sets have at most $M$ points, and $i\le\frac34M$) every far pair with $h\ge1$ falls under one of the last two cases. So the far pairs contribute at most $(1+o(1))E[W'']^{2}$.

#### The close pairs

Let $i>\frac34M$ and $\omega'\ne\omega$. Put $O_S=S\cap S'$ (the *old* points of $S'$), $N_S=S'\setminus S$ (its *new* points), $\ell=|N_S|=k-i<\frac14M$ (as $k\le L$).

*$\ell\ge1$.* If $\ell=0$ then $S'=S$, and on $G_\omega\wedge G_{\omega'}$ we would have $\omega'=\omega$, because $S$ determines the configuration. So $P(G_\omega\wedge G_{\omega'})=0$ when $S'=S$, and we may assume $\ell\ge1$.

*Kinds.* A new point $z\in N_S$ is of **kind a** if it lies outside $S\cup C_1\cup C_2$ (in $V_1$, in $V_2$ or in $O$) and of **kind u** if it lies in $C_1\cup C_2$; let $n_a$ and $n_u$ be their numbers, $n_a+n_u=\ell$.

*The cost arrows.* For every new point $z$ take the $i$ arrows from the points of $O_S$ to $z$; for every new point $z$ of kind a also the $i$ arrows from $z$ to the points of $O_S$. These are the **cost arrows**. They depend only on $S$, $C_1\cup C_2$ and $S'$. They are $i(2n_a+n_u)$ different arrows (an arrow $o\to z$ begins in $S$, an arrow $z\to o$ does not), none of them a loop (as $z\notin S$ and $O_S\subseteq S$), all joining two points of $S'$, so all absent if $G_{\omega'}$ holds ($S'\to S'$ is a forbidden pair of $\omega'$). None is forbidden for $\omega$:

- a cost arrow $o\to z$ begins in $S$; the only forbidden pair that begins in $S$ is $S\to S$, whose arrows end in $S$, while $z\notin S$;
- a cost arrow $z\to o$ with $z$ of kind a begins in $V_1\cup V_2\cup O$, and no forbidden pair begins in $V_1$, $V_2$ or $O$ (the forbidden arrows that end in $S$ begin in $S\cup C_1\cup C_2$, and those of the pairs $C_1\to V_1$, $C_2\to V_2$ begin in $C_1\cup C_2$).

(For a point $z$ of kind u the arrows $z\to o$ are forbidden for $\omega$, by $C_1\to S$ or $C_2\to S$; this is why they are not taken.)

*One pair.* Let $U_0=\mathcal U\cup S'$ ($|U_0|\le6M$), and let $G^{-}_\omega$ be $G_\omega$ without the requirements (d0) to (d4), (m1), (m2) of the points of $U_0$. It consists of (f) and of the seven requirements of each point $v\notin U_0$ (all these points are in $O$). A requirement of a point $v\notin U_0$ concerns arrows from $v$ into $\mathcal U$ or from $C_1\cup C_2$ to $v$; each of them has the end $v$ outside $U_0$ and the other end in $\mathcal U$. So the requirements of different points $v\notin U_0$ concern disjoint sets of arrows, disjoint from the forbidden ones; they are independent, with probability $e_0$ each, and by (1)

$$
P(G^{-}_\omega)=2^{-F}e_0^{\,n-|U_0|},\qquad\pi\ge2^{-F}e_0^{\,n}=P(G^{-}_\omega)\,e_0^{|U_0|},\qquad\text{so}\quad P(G^{-}_\omega)\le e_0^{-|U_0|}\pi=(1+o(1))\,\pi .
$$

(The arrows from $C_1$ to $V_2$ and from $C_2$ to $V_1$ belong to requirements of points of $\mathcal U\subseteq U_0$, so the overlap of (m1), (m2) with (d4), (d3) does not occur in $G^-_\omega$, and its probability is exactly the product.) The cost arrows begin and end in $U_0$ and are not forbidden for $\omega$. So they are disjoint from all the arrows that $G^{-}_\omega$ depends on. (Most cost arrows occur in requirements of $G_\omega$ (an arrow $o\to z$ with $z\in O$ occurs in none): an arrow $z\to o$ with $z$ of kind a is a (d0)-arrow of $z$; an arrow $o\to z$ is a (d1)- or (d2)-arrow of $o$ if $z\in C_1\cup C_2$, and a (d3)- or (d4)-arrow of $o$ if $z\in V_1\cup V_2$. They are free of $G^-_\omega$ only because $z\in S'\subseteq U_0$ and $o\in S\subseteq U_0$ have their requirements dropped. No cost arrow is an arrow of (m1) or (m2), since none begins in $C_1\cup C_2$.) Since $G_\omega$ implies $G^-_\omega$,

$$
P(G_\omega\wedge G_{\omega'})\le P\big(G^{-}_\omega\wedge\text{no cost arrow is present}\big)=P(G^{-}_\omega)\,2^{-i(2n_a+n_u)}\le(1+o(1))\,\pi\,2^{-i(2n_a+n_u)} .
$$

The middle event depends only on $\omega$ and $S'$. For a fixed $S'$ the events $G_{\omega'}$ over the configurations $\omega'$ with first set $S'$ exclude each other ($S'$ determines the configuration), and each of them implies that no cost arrow is present; so the sum of $P(G_\omega\wedge G_{\omega'})$ over these $\omega'$ is at most the probability of the middle event, and satisfies the same bound.

*Counting and summing.* Fix $\omega$, $n_a$ and $n_u$, with $\ell=n_a+n_u\ge1$. The set $S'$ is given by the $\ell$ points of $S$ that it leaves out, $\binom k\ell\le M^{\ell}$ ways; its new points of kind a, at most $n^{n_a}$ ways; and its new points of kind u, which lie in $C_1\cup C_2$, at most $(2a)^{n_u}\le(2M)^{n_u}$ ways. With $2^{-i}<2^{-\frac34M}=(2n)^{-3/4}\le n^{-3/4}$, the close pairs with these numbers contribute at most

$$
(1+o(1))\,\pi\,M^{\ell}n^{n_a}(2M)^{n_u}n^{-\frac34(2n_a+n_u)}\le2\pi\big(Mn^{-1/2}\big)^{n_a}\big(2M^{2}n^{-3/4}\big)^{n_u}\le2\pi\big(2M^{2}n^{-1/2}\big)^{\ell}.
$$

There are $\ell+1$ choices of $(n_a,n_u)$ for a given $\ell\ge1$, so for a fixed $\omega$ the close pairs contribute at most $2\pi\sum_{\ell\ge1}(\ell+1)(2M^{2}n^{-1/2})^{\ell}\le10\pi M^{2}n^{-1/2}\le\pi n^{-1/3}$; summed over $\omega$, at most $n^{-1/3}E[W'']$.

Every pair with $\omega'\ne\omega$ is far or close. So

$$
E[W''^{2}]\le E[W'']+(1+o(1))E[W'']^{2}+n^{-1/3}E[W'']\le(1+o(1))E[W'']^{2}+(1+o(1))E[W''] .
$$

### Step 3: a good configuration gives a partition, with probability near 1

Fix $\omega$ and condition on $G_\omega$. It involves only arrows that end in $\mathcal U$ and arrows from $C_1\cup C_2$ to $O\cup V_1\cup V_2$. Let $A:=O$; $|O|=n-K\ge n-5M$.

- A point outside $C_1\cup C_2$ sends an arrow into $O$ except with probability $2^{-|O|}$: no arrow from it into $O$ is involved in $G_\omega$.
- A point $x\in C_1$: condition also on all arrows except those from $C_1\cup C_2$ into $O$. Then $G_\omega$ is an increasing event in the arrows from $C_1\cup C_2$ into $O$ (they occur only in (m1) and (m2)), and "$x$ sends no arrow into $O$" is a decreasing event in them; by Harris's inequality its conditional probability is at most its unconditional probability $2^{-|O|}$. The same for $x\in C_2$.

So, given $G_\omega$, every point sends an arrow into $A$ except with probability $\varepsilon_n:=n2^{-(n-5M)}$. Then $S,C_1,C_2,V_1,V_2,A$ are disjoint, non-empty and cover all points, and by Lemma 38 they form a partition:

- $S$ is independent and $Z(S)=S\cup C_1\cup C_2$: (f) and (d0);
- $Z(C_1)=Z(C_2)=\emptyset$: (d1), (d2);
- $Z(V_1)=C_1$: no point of $C_1$ sends an arrow into $V_1$ by (f), and every other point sends one by (d3); likewise $Z(V_2)=C_2$ by (f) and (d4);
- $Z(A)=\emptyset$: above.

(The requirements (m1), (m2) are not needed for the partition; they make $S$ determine $V_1$ and $V_2$.) Let $W$ be the number of configurations for which $G_\omega$ holds and every point sends an arrow into $O$. Then $W\le W''$ and $E[W]\ge(1-\varepsilon_n)E[W'']$; since $E[W'']\to\infty$ by step 1, step 2 gives

$$
E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2},
$$

and $P(W=0)\le E[W^{2}]/E[W]^{2}-1\to0$. If $W\ge1$ the random frame has a partition onto the frame. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full. The only things used from elsewhere are Lemma 38, [Lemma 152](152-coinciding-arrows-two-parts-two-leaves.md) (coinciding forbidden arrows), Harris's inequality, Stirling's bound and Chebyshev's inequality, all quoted above.
- **Rewritten in December 2026 as a self-contained proof; step 2 was previously given as changes to Theorems 125 and 138.** The far pairs were given "in the form of Theorem 138" and the close pairs as five changes to [Theorem 125](125-frame-15831-second-moment.md); a reader had to follow Theorems 138, 123, 121 and 125. Writing step 2 out changed no claim. It uses the corrected statement about two failures (same direction: probability $2^{-|P\cup P'|}$ whatever the kinds of the sets; opposite directions: disjoint arrows, probability at most $(5L/n)^{2}$). As first written, the proof said that failures of different kinds always concern different arrows, which is false when the sets overlap; the bound was unaffected, since a large overlap is defined over all pairs of sets, and the same sentence in Theorem 138 has been corrected. The rewrite also gives the constants that were left implicit: the one-pair inequality with the factor $2$ (it was stated with $4$, which also holds), the $49$ pairs of failures and $C_2=292$, the bound (0) for $N_o$, $|U_0|\le6M$, and $n^{-h/5}$ in the case of a large overlap. Three earlier precisions from the first check are now in the text: the cost $e^{-2\mu}$ in the introduction is that of (d1) and (d2) only, and with (m1) and (m2) it is $e^{-4\mu}$, as in step 1; the column cited in the next remark is the column `lnE` of the output of `scripts/thm153_expected.py`; and the proof of Lemma 152 gives in fact $\Lambda\le\frac14Mh$ in its first case.
- **Why the class is divided by the order of the points.** If the division of $Z(S)\setminus S$ into $C_1$ and $C_2$ were free, the expected number would be multiplied by $\binom{2a}a\approx e^{1.39L}$ (the column `lnE` of the output of `scripts/thm153_expected.py`, which is $\ln(N\pi_0)$ with $N$ the number of configurations without (o); the table below gives $\ln(N_o\pi_0)$), but most of it would come from many divisions of one and the same class, each of which must separately satisfy (d1), (d2) and the requirements on the leaves; the second moment would then have to bound the pairs with the same seed and different divisions. With a fixed division the count is that of the seeds for which this one division works, which is still $e^{\Theta(L)}$: the number of seeds with a class of $2a$ points (exponent $1+\ln\gamma-\gamma+2(1+\ln\frac\gamma2)$, about $1.9$ at $\gamma=3$) exceeds the price of the two parts with their leaves ($2(2\eta-1-\ln\eta)\ge2\ln2$, attained at $\eta=\frac12$).
- **Why the leaves are whole regions.** As in Theorem 138: otherwise each configuration would be counted with all the subsets $V_1$ of the region that work. A leaf needs a region of at least $L$ points (otherwise some point misses all of it), while the region of $C_1$ has $\mu\approx\frac12L$ points on average; the factor $\mu^{m}e^{-\mu}/m!$ for a region of exactly $m=\lceil L\rceil$ points is the large deviation that pays for this. Taking $\mu\ge(1+\varepsilon)L$ instead, so that the region is large enough with probability near $1$, makes (d1) and (d2) cost $e^{-2\mu}\le e^{-2(1+\varepsilon)L}$; that works only at a part of the sizes $n$ (where $\mu/L$ can be taken in $[1.05,1.54]$), because $\mu$ moves in steps of a factor $2$.
- **The exact expected number.** `scripts/thm153_expected.py` evaluates $\ln(N_o\pi_0)\le\ln E[W'']$ from the formulas above over $L_0\le L<L_0+10$ on a grid of $0.002$ in $L$; smallest and largest value:

| $L_0$ | 40 | 80 | 160 | 320 | 640 | 1280 |
|---|---|---|---|---|---|---|
| $\ln(N_o\pi_0)$ | −19.2, −1.5 | −10.5, 13.1 | 10.8, 45.9 | 57.4, 118.4 | 154.5, 266.8 | 353.0, 567.0 |

  So $E[W'']>1$ at all sizes from about $L=121$ (the last $L$ with $\ln(N_o\pi_0)\le0$ is $121.004$, in a window of width $0.0015$ (from $L\approx121.0024$) between the step of $m$ at $L=121$ and that of $k$ at $L\approx121.0039$; a grid of $0.002$ misses it and gives $118.98$); the smallest value per $L$ is $0.07$, $0.18$, $0.24$, $0.28$ at $L\approx160,320,640,1280$, approaching the bound $0.3167$ of step 1 slowly. The bounds for the pairs take effect later, as in Theorems 125 and 138. Nothing was simulated.
- **The minimum of $T$.** `python3 -c` over $\eta=\frac1{2\sqrt2}(1+j/10^{4})$, $j=1,\dots,10^{4}$, and $\gamma\in\{4\eta,8\eta\}\cap(\frac3{\sqrt2},3\sqrt2]$: minimum $0.31679$ at $\eta=0.5303$, $\gamma=4.2426$; maximum $0.4747$. Along each branch $\gamma=4\eta$, $\gamma=8\eta$ the function $T$ is concave in $\eta$, so its minimum on an interval is at an end point, and the grid is enough.
- **A test of the lemma** (`scripts/thm153_lemma_check.py`, not a proof): $\Lambda$ counted arrow by arrow for $36{,}394$ pairs of explicit configurations with $i\le\frac34M$, $M=6$ to $24$ (random pairs, pairs with the five sets permuted, and pairs with up to $3M$ points replaced): the identity held in every pair (also in those with $i>\frac34M$), and one of the two bounds held in every pair.
- **The predicate.** The classifier rule `CentralFrames.seedTwoPartsTwoLeaves` accepts a frame if its non-central points can be labelled $s,c_1,c_2,v_1,v_2$ with exactly the absent arrows $s\to s$, $c_1\to s$, $c_2\to s$, $c_1\to v_1$, $c_2\to v_2$. Among all frames with four, five and six points it accepts exactly the class 16121311 (status OPEN before this theorem); see `predicates-run.txt`.
- **Relation to frame 215.** With one part and one leaf (absent arrows $s\to s$, $c\to s$, $c\to v$) the frame is frame 215 (`CentralFrames`: class 215 with four points, status MOMENT), present by [Theorem 45](045-frame-215-present.md). So class 16121311 is frame 215 with the pair (class point, leaf) doubled; the doubling forces both parts below $L$ points, which is why (d1), (d2) and the regions enter the configuration. With one part the exponent of step 1 would be $2+2\ln\gamma-\gamma+(1+\ln\eta-2\eta)$, at most $\ln2$; this is not used. Three or more parts are not tried.
- **What a referee should look at hardest.** (i) That (m1) and (m2) are compatible with the product formula (the two overlaps with (d3), (d4), handled by Harris's inequality, and that every upper bound uses only $\pi\ge\pi_0$ and requirements of points outside $\mathcal U\cup\mathcal U'$ or $U_0$: the bounds (2), (3) and $P(G^-_\omega)\le e_0^{-|U_0|}\pi$). (ii) The counting of $\omega'$ in the far pairs under the order condition (o): the new points of $C'_1\cup C'_2$ are chosen as one set, and the count is an overcount. (iii) The lemma (an arrow-by-arrow test, as for Lemma 137, would be the natural check). (iv) In the close pairs: that no cost arrow is forbidden for $\omega$ (in particular by $C_1\to V_1$, $C_2\to V_2$ when a new point lies in a leaf) and that the cost arrows, which are arrows of (d0) to (d4) of points of $S\cup S'$, are free of $G^-_\omega$. (v) The $49$ pairs of failures and the large-overlap case with $\Lambda\le\frac34Mh$.
- Checked by a second AI session, not reviewed by a person (this check was of the version with step 2 as lists of changes). Apart from the sentence about failures of different kinds (corrected; see the remark on the rewrite) it found no gap: it checked the class and every Lemma 38 equation, that $S$ determines the configuration and the count $N_o$, the overlaps of (m1), (m2) with (d3), (d4) (Harris), the first moment (minimum of $T$ is $0.3168$, the table to the digit, threshold $L\approx118.98$), the lemma (all 25 products, and a search for counterexamples), the far and close pairs and step 3. No absence rule of the classifier holds for 16121311.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person (also of the version with step 2 as lists of changes). Correct: the exponent ($0.31679$ at the worst end), the far pairs (the order condition only makes the count an overcount) and the close pairs. Unlike Theorems 155 and 158, the far and close pairs were then still given as lists of changes to Theorems 125 and 138; the referee reconstructed the argument from the listed items and it closes, but noted that writing it out would remove that dependence. That has now been done (the remark on the rewrite); the self-contained version was checked separately (last remark).
- The self-contained version was checked by a further AI session (not reviewed by a person). It found no error or gap: no claim and no number of the remarks changed; it recounted the 49 pairs of failures and the constant $C_2=292$, verified that the counting of $\omega'$ under (o) is a valid overcount (exhaustively for small sizes), tested the close-pair claims on 20,000 random close pairs (the cost arrows are distinct, not forbidden for $\omega$ even when $z$ lies in a leaf, not among the arrows of $G^-_\omega$, and none is an arrow of (m1) or (m2)), and confirmed that $P(G^-_\omega)=2^{-F}e_0^{n-|U_0|}$ holds exactly, since the overlapping arrows $C_1\to V_2$, $C_2\to V_1$ have both ends in $\mathcal U\subseteq U_0$. The minima in the table are the exact values on both sides of every step of the sizes (a grid of $0.002$ gives $-10.43$, $10.92$, $57.59$, $154.87$, $353.91$ at $L_0=80,\dots,1280$).
- *Lean: verified (24 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S153`, `S153_chi`, `S153_general` (`Maths/Statements/S153.lean`, `Maths/Random/S153*.lean`, on the pattern second-moment engine, with Lemma 152 from `Maths/Statements/S152.lean`): class 16121311 is present at p = 1/2 (limit only), so its χ is not in ML^as. The order condition (o) is replaced by prescribed loops at the points of C₁; other sizes, with first moment e^{L/20} instead of e^{0.31L}; a union bound instead of Harris; the pairs where Lemma 152 gives only its second alternative are counted with the close pairs instead of the far ones. The book's constants and the remarks are not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
