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

**The idea.** The class $C_1\cup C_2=Z(S)\setminus S$ of the seed is divided into two parts, and every point must send an arrow into each part. [Theorem 130](130-seed-with-a-split-class.md) divides a class in the same way, but there a part that nobody may miss has more than $L$ points, so that nobody misses it with probability near $1$. That is impossible here: $C_1$ must also have a *leaf* $V_1$ (a set into which $C_1$ sends no arrow and every other point sends one), so the set of the points that receive no arrow from $C_1$ must have at least about $L$ points, and that needs $|C_1|<L$. So the parts have about $L-\log_2L$ points, the requirement that every point reaches both parts costs a factor $e^{-2\mu}$ (with $\mu\approx\frac12L$ the expected number of points that miss a part), and it is put into the probability of the configuration. Two choices make the seed determine everything:

- the class is divided **by the order of the points**, as in Theorem 130 (no freedom is used in choosing the division);
- each leaf is the **whole** set of the remaining points that receive no arrow from its part, and its size is prescribed, as in [Theorem 138](138-core-with-leaf.md).

The expected number of configurations is still at least $e^{0.31L}$, and the proof is then that of [Theorem 125](125-frame-15831-second-moment.md), with five sets and the lemma on coinciding forbidden arrows below.

Throughout $L=\log_2n$, $M=L+1$; "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants. The points of the random frame are numbered $1,\dots,n$; "$u$ precedes $w$" refers to this numbering.

### Sizes and configurations

Let $k$ be the smallest integer with $U:=n2^{-k}\le3\sqrt2\,L$, $a$ the smallest integer with $\mu:=n2^{-a}\le L/\sqrt2$, and $m=\lceil L\rceil$, so $\psi:=n2^{-m}\in(\frac12,1]$. Write $U=\gamma L$ and $\mu=\eta L$:

$$
\gamma\in\big(\tfrac3{\sqrt2},3\sqrt2\big],\qquad\eta\in\big(\tfrac1{2\sqrt2},\tfrac1{\sqrt2}\big],\qquad\frac\gamma\eta=2^{a-k}\in\{4,8\},
$$

the last because $\gamma/\eta$ is a power of $2$ in $(3,12)$. All three sizes lie between $L-\log_2(5L)$ and $M$, and $2^{-k}\le5L/n$, $2^{-a}\le L/n$, $2^{-m}\le1/n$.

A **configuration** is a tuple $\omega=(S,C_1,C_2,V_1,V_2)$ of disjoint sets of sizes $k,a,a,m,m$ such that

- (o) every point of $C_1$ precedes every point of $C_2$.

$\mathcal U$ is the union of the five sets and $O$ the set of the other points. The **forbidden pairs** are

$$
S\to S,\qquad C_1\to S,\qquad C_2\to S,\qquad C_1\to V_1,\qquad C_2\to V_2,
$$

with the forbidden arrows defined as in Theorem 125 (loops included for $S\to S$); $F=k^{2}+2ak+2am$. $G_\omega$ is the event that

- (f) no forbidden arrow is present;
- (d0) every point of $O\cup V_1\cup V_2$ sends an arrow into $S$;
- (d1), (d2) every point sends an arrow into $C_1$, and every point sends an arrow into $C_2$;
- (d3) every point outside $C_1$ sends an arrow into $V_1$; (d4) every point outside $C_2$ sends an arrow into $V_2$;
- (m1) every point of $O\cup V_2$ receives an arrow from $C_1$; (m2) every point of $O\cup V_1$ receives an arrow from $C_2$.

**The probability.** The arrows of (f) join points of $\mathcal U$; those of (d0) to (d4) end in $S,C_1,C_2,V_1,V_2$; those of (m1) and (m2) begin in $C_1$ or $C_2$ and end in $O\cup V_2$ or $O\cup V_1$. These groups are disjoint, with two exceptions: the arrows from $C_1$ to $V_2$ occur in (d4) (for the points of $C_1$) and in (m1) (for the points of $V_2$), and the arrows from $C_2$ to $V_1$ occur in (d3) and in (m2). In both cases the two requirements are increasing events in the same independent arrows, and they involve no other arrow. By Harris's inequality, therefore,

$$
\pi:=P(G_\omega)\ \ge\ \pi_0:=2^{-F}(1-2^{-k})^{\,n-k-2a}\,(1-2^{-a})^{\,2n}\,(1-2^{-m})^{\,2(n-a)}\,(1-2^{-a})^{\,2(n-k-2a-m)},
$$

the product of the probabilities of the single requirements. Let $W''$ be the number of configurations for which $G_\omega$ holds. Because of (o), the division of the set $C_1\cup C_2$ is fixed once the set is chosen, so the number of configurations is

$$
N_o=\frac{n!}{k!\,(2a)!\,m!^{2}\,(n-|\mathcal U|)!},\qquad|\mathcal U|=k+2a+2m\le5M,
$$

and $E[W'']=N_o\pi$.

**$S$ determines the configuration.** Suppose $G_\omega$ holds. By (f) and (d0), $C_1\cup C_2=Z(S)\setminus S$; by (o), $C_1$ consists of the first $a$ points of this set and $C_2$ of the others. By (f), no point of $V_1$ receives an arrow from $C_1$, and by (m1) every point of $V_2\cup O$ receives one; so

$$
V_1=\{w\notin S\cup C_1\cup C_2:\ \text{no arrow from }C_1\text{ to }w\},\qquad V_2=\{w\notin S\cup C_1\cup C_2:\ \text{no arrow from }C_2\text{ to }w\}.
$$

So $S$ determines $\omega$: for a given set $S$ at most one configuration with first set $S$ has $G_\omega$.

**The other requirements.** Let $e_0=(1-2^{-k})(1-2^{-a})^{4}(1-2^{-m})^{2}$, the probability of the requirements of a point of $O$ (an arrow into each of the five sets, and an arrow from $C_1$ and from $C_2$). A point of $\mathcal U$ has a subset of these requirements (a point of $S$ only (d1) to (d4); of $C_1$ only (d1), (d2), (d4); of $V_1$ all except (m1)), so its factor in $\pi_0$ is at least $e_0$, and

$$
\pi\ge\pi_0\ge2^{-F}e_0^{\,n},\qquad1-e_0\le2^{-k}+4\cdot2^{-a}+2\cdot2^{-m}\le10L/n. \tag{1}
$$

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{0.31L}$ for large $n$.

$N_o\ge\frac12n^{|\mathcal U|}/(k!\,(2a)!\,m!^{2})$, and $n^{k}2^{-k^{2}}=U^{k}$, $n^{2a}2^{-2ak}=U^{2a}$, $n^{2m}2^{-2am}=\mu^{2m}$, whose exponents add up to $|\mathcal U|$ and $F$. Each factor $(1-2^{-j})^{n'}$ in $\pi_0$ with $n'\le2n$ and $2^{-j}\le5L/n$ is at least $\frac12e^{-n'2^{-j}}$. So

$$
E[W'']\ \ge\ C_0\cdot\frac{U^{k}}{k!}\cdot\frac{U^{2a}}{(2a)!}\cdot\Big(\frac{\mu^{m}}{m!}\Big)^{2}\cdot e^{-U-4\mu-2\psi} .
$$

With $j!\le e\sqrt j\,(j/e)^{j}$: $\ln(U^{k}/k!)\ge k\,(1+\ln\frac Uk)-\ln(e\sqrt k)\ge k\,(1+\ln\gamma)-C\log L$, since $k\le L$; and $k\ge L-\log_2(5L)$, $1+\ln\gamma>0$, so this is at least $L(1+\ln\gamma)-C\log L$. In the same way $\ln(U^{2a}/(2a)!)\ge2a\,(1+\ln\frac\gamma2)-C\log L\ge2L(1+\ln\frac\gamma2)-C\log L$ (as $a\le L$, $a\ge L-\log_2L$ and $1+\ln\frac\gamma2>0$), and $\ln(\mu^{m}/m!)\ge m\,(1+\ln\frac{\mu}{m})-\ln(e\sqrt m)\ge L(1+\ln\eta)-C\log L$ (as $L\le m\le L+1$ and $|1+\ln\eta|<1$). So

$$
\ln E[W'']\ \ge\ L\,T(\gamma,\eta)-C_1\log L,\qquad T(\gamma,\eta)=1+\ln\gamma-\gamma\;+\;2\big(1+\ln\tfrac\gamma2\big)\;+\;2\big(1+\ln\eta-2\eta\big).
$$

The three groups are the seed, its class of $2a$ points, and the two parts with their leaves (for each part: $\mu^{m}/m!$ for the leaf, $e^{-\mu}$ for (d1) and $e^{-\mu}$ for (m1)). On the set of the possible pairs, $\gamma\in(\frac3{\sqrt2},3\sqrt2]$ and $\gamma\in\{4\eta,8\eta\}$ with $\eta\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$, the smallest value of $T$ is $0.3167$ (at $\eta=0.530$, $\gamma=8\eta=3\sqrt2$; a grid of $10^{4}$ values of $\eta$, `scripts/thm153_expected.py` and the check in the remarks), and the largest $0.475$. So $\ln E[W'']\ge0.3167L-C_1\log L$, which proves the claim.

### Step 2: the second moment of $W''$

$E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$; the pairs with $\omega'=\omega$ contribute $E[W'']$. Number the sets $S,C_1,C_2,V_1,V_2$ of $\omega$ by $0,1,2,3,4$, and those of $\omega'$ likewise; the $25$ *cells* are $x_{PQ}=|P\cap Q'|$, $h$ is their sum (so $h=|\mathcal U\cap\mathcal U'|$), $i=x_{00}=|S\cap S'|$, and $\Lambda$ is the number of arrows that are forbidden for both configurations. A pair with $\omega'\ne\omega$ is **close** if $i>\frac34M$ and **far** otherwise.

#### A lemma on coinciding forbidden arrows

**Lemma 152.** Let all ten sets have at most $M$ points. If $i\le\frac34M$, then $\Lambda\le\frac34Mh$ or $\Lambda\le Mh-\frac1{16}M^{2}$. This is [Lemma 152](152-coinciding-arrows-two-parts-two-leaves.md), proved there.

#### The far pairs

This is the argument for the far pairs of Theorem 125, in the form of [Theorem 138](138-core-with-leaf.md) (which also has requirements of the kind (m)), with the following numbers.

- *One pair.* Keep of $G_\omega\wedge G_{\omega'}$ the forbidden arrows of both configurations ($2F-\Lambda$ arrows, all joining points of $\mathcal U\cup\mathcal U'$) and, for every point $v\notin\mathcal U\cup\mathcal U'$, its requirements for $\omega$ (event $E_v$: an arrow from $v$ into each of $S,C_1,C_2,V_1,V_2$, and an arrow from $C_1$ and one from $C_2$ to $v$) and for $\omega'$ (event $E'_v$). These concern disjoint sets of arrows (each has exactly one end, $v$, outside $\mathcal U\cup\mathcal U'$), and $P(E_v)=P(E'_v)=e_0$. As in Theorem 125, $P(E_v\wedge E'_v)\le e_0^{2}\,(1+4P(\neg E_v\wedge\neg E'_v))$. The event $\neg E_v$ is the union of seven failures ($v$ misses one of the five sets, or receives no arrow from $C_1$, or from $C_2$), each of probability at most $5L/n$. Two failures of the same kind, for $\omega$ and for $\omega'$, have probability $2^{-|P\cup P'|}$ with $P,P'$ the two sets; two failures in the same direction (both about arrows from $v$, or both about arrows into $v$) have probability $2^{-|P\cup P'|}$ whatever their kinds; two in opposite directions concern disjoint arrows and have probability at most $(5L/n)^{2}$. (As first written, this said that failures of different kinds always concern different arrows, which is false when the sets overlap; the bound is unaffected, since a large overlap is defined over all pairs of sets. The same sentence in Theorem 138 needs the same correction.) Say the pair has a *large overlap* if $|P\cap P'|>|P'|-2\log_2L$ for a set $P$ of $\omega$ and a set $P'$ of $\omega'$. Since $|\mathcal U\cup\mathcal U'|\le10M$ and by (1),
$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta,\qquad\Delta\le\begin{cases}e^{C_2/L}&\text{without a large overlap,}\\ e^{C_2L}&\text{always.}\end{cases}
$$
- *Counting.* Fix $\omega$ and the $25$ cells. The points of $\omega'$ in $\mathcal U$ can be chosen in at most $M^{h}$ ways. The new points of $S'$, of the set $C'_1\cup C'_2$, of $V'_1$ and of $V'_2$ are chosen as sets; by (o) the division of $C'_1\cup C'_2$ is then fixed. With $k!/(k-h_0)!\le M^{h_0}$, $(2a)!/(2a-h_C)!\le(2M)^{h_C}$ and so on ($h_0$, $h_C$ the numbers of old points of $S'$ and of $C'_1\cup C'_2$), the number of such $\omega'$ is at most $(1+o(1))\,N_o\,(2M^{2}/n)^{h}$, and for $h=0$ at most $N_o$.
- *Summing.* If $h=0$: $\Lambda=0$ and there is no large overlap (all sets have more than $2\log_2L$ points); these pairs contribute at most $(1+o(1))E[W'']^{2}$. If $h\ge1$ and $\Lambda\le\frac34Mh$: at most $2E[W'']^{2}(2^{7/4}M^{2}n^{-1/4})^{h}\Delta$ for each pattern of cells, since $2^{M}=2n$; a large overlap has more than $L-3\log_2L-3>L/3$ points, all counted in $h$, so $\Delta\le e^{C_2L}$ is absorbed. If $\Lambda\le Mh-\frac1{16}M^{2}$: at most $2E[W'']^{2}(4M^{2})^{5M}2^{-M^{2}/16}e^{C_2L}\le E[W'']^{2}n^{-L/17}$, since $h\le|\mathcal U|\le5M$. With at most $(h+1)^{25}\le(5M+1)^{25}$ patterns, the far pairs with $h\ge1$ contribute $o(E[W'']^{2})$. By the lemma every far pair falls under one of the last two cases.

#### The close pairs

This is the argument for the close pairs of Theorem 125, word for word, with these changes.

1. *Kinds.* $O_S=S'\cap S$, $N_S=S'\setminus S$, $m_S=|N_S|=k-i<\frac14M$. A new point is of *kind a* if it lies outside $S\cup C_1\cup C_2$ (in $V_1$, $V_2$ or $O$), and of *kind u* if it lies in $C_1\cup C_2$; $A$ and $B$ are their numbers.
2. *$m_S\ge1$.* If $S'=S$ then $\omega'=\omega$ on $G_\omega\wedge G_{\omega'}$, because $S$ determines the configuration.
3. *The cost arrows.* For every new point $z$ the $i$ arrows from $O_S$ to $z$, and for $z$ of kind a also the $i$ arrows from $z$ to $O_S$: $i(2A+B)$ different arrows, none a loop, all absent if $S'$ is independent. None is forbidden for $\omega$: a forbidden arrow that begins in $S$ ends in $S$, and $z\notin S$; a forbidden arrow that ends in $S$ begins in $S\cup C_1\cup C_2$, and a point of kind a is not there.
4. *One pair.* $U_0=\mathcal U\cup S'$, and $G^{-}_\omega$ is $G_\omega$ without any requirement (d0) to (d4), (m1), (m2) of the points of $U_0$. It consists of (f) and the requirements of the points $v\notin U_0$; these are independent, and each has probability $e_0$. So $P(G^{-}_\omega)=2^{-F}e_0^{\,n-|U_0|}\le e_0^{-|U_0|}\pi=(1+o(1))\pi$ by (1). A requirement of a point $v\notin U_0$ concerns arrows from $v$ into $\mathcal U$ or from $C_1\cup C_2$ to $v$; none of them begins and ends in $U_0$. The cost arrows begin and end in $U_0$ and are not forbidden for $\omega$. So they are independent of $G^{-}_\omega$, and $P(G_\omega\wedge G_{\omega'})\le(1+o(1))\pi\,2^{-i(2A+B)}$. For a fixed $S'$ the events $G_{\omega'}$ with first set $S'$ exclude each other (2.), so the sum over these $\omega'$ satisfies the same bound.
5. *Counting.* The old points in $\binom k{m_S}\le M^{m_S}$ ways, the new points of kind a in at most $n^{A}$ ways and those of kind u in at most $(2M)^{B}$ ways ($|C_1\cup C_2|=2a\le2M$). As in Theorem 125 the close pairs with given $A,B$ contribute at most $2\pi(2M^{2}n^{-1/2})^{m_S}$ for a fixed $\omega$, and all close pairs at most $n^{-1/3}E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Step 3: a good configuration gives a partition, with probability near 1

Fix $\omega$ and condition on $G_\omega$. It involves only arrows that end in $\mathcal U$ and arrows from $C_1\cup C_2$ to $O\cup V_1\cup V_2$. Let $A:=O$.

- A point outside $C_1\cup C_2$ sends an arrow into $O$ except with probability $2^{-|O|}$: no arrow from it into $O$ has been looked at.
- A point $x\in C_1$: condition on all arrows except those from $C_1\cup C_2$ into $O$. Then $G_\omega$ is an increasing event in these arrows (they occur only in (m1) and (m2)), and "$x$ sends no arrow into $O$" is decreasing; by Harris's inequality its conditional probability is at most $2^{-|O|}$. The same for $x\in C_2$.

So every point sends an arrow into $A$ except with probability $n2^{-(n-5M)}$. Then $S,C_1,C_2,V_1,V_2,A$ are disjoint, non-empty and cover all points, and by Lemma 38 they form a partition:

- $S$ is independent and $Z(S)=S\cup C_1\cup C_2$: (f) and (d0);
- $Z(C_1)=Z(C_2)=\emptyset$: (d1), (d2);
- $Z(V_1)=C_1$: no point of $C_1$ sends an arrow into $V_1$ by (f), and every other point sends one by (d3); likewise $Z(V_2)=C_2$ by (f) and (d4);
- $Z(A)=\emptyset$: above.

(The requirements (m1), (m2) are not needed for the partition; they make $S$ determine $V_1$ and $V_2$.) With $W$ the number of configurations for which $G_\omega$ holds and every point sends an arrow into $O$, $E[W]\ge(1-\varepsilon_n)E[W'']$; since $E[W'']\to\infty$ by step 1, $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$, and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** The configuration, the probability, step 1, the lemma and step 3 in full; the far pairs and the close pairs as lists of changes to Theorems 125 and 138, which have the same structure (a seed that determines the configuration; requirements on the points outside that are sorted by the set in which their arrows end or begin).
- **Why the class is divided by the order of the points.** If the division of $Z(S)\setminus S$ into $C_1$ and $C_2$ were free, the expected number would be multiplied by $\binom{2a}a\approx e^{1.39L}$ (the column "ln(N pi0)" of the table below), but most of it would come from many divisions of one and the same class, each of which must separately satisfy (d1), (d2) and the requirements on the leaves; the second moment would then have to bound the pairs with the same seed and different divisions. With a fixed division the count is that of the seeds for which this one division works, which is still $e^{\Theta(L)}$: the number of seeds with a class of $2a$ points (exponent $1+\ln\gamma-\gamma+2(1+\ln\frac\gamma2)$, about $1.9$ at $\gamma=3$) exceeds the price of the two parts with their leaves ($2(2\eta-1-\ln\eta)\ge2\ln2$, attained at $\eta=\frac12$).
- **Why the leaves are whole regions.** As in Theorem 138: otherwise each configuration would be counted with all the subsets $V_1$ of the region that work. A leaf needs a region of at least $L$ points (otherwise some point misses all of it), while the region of $C_1$ has $\mu\approx\frac12L$ points on average; the factor $\mu^{m}e^{-\mu}/m!$ for a region of exactly $m=\lceil L\rceil$ points is the large deviation that pays for this. Taking $\mu\ge(1+\varepsilon)L$ instead, so that the region is large enough with probability near $1$, makes (d1) and (d2) cost $e^{-2\mu}\le e^{-2(1+\varepsilon)L}$; that works only at a part of the sizes $n$ (where $\mu/L$ can be taken in $[1.05,1.54]$), because $\mu$ moves in steps of a factor $2$.
- **The exact expected number.** `scripts/thm153_expected.py` evaluates $\ln(N_o\pi_0)\le\ln E[W'']$ from the formulas above over $L_0\le L<L_0+10$ on a grid of $0.002$ in $L$; smallest and largest value:

| $L_0$ | 40 | 80 | 160 | 320 | 640 | 1280 |
|---|---|---|---|---|---|---|
| $\ln(N_o\pi_0)$ | −19.2, −1.5 | −10.5, 13.1 | 10.8, 45.9 | 57.4, 118.4 | 154.5, 266.8 | 353.0, 567.0 |

  So $E[W'']>1$ at all sizes from about $L=121$ (the last $L$ with $\ln(N_o\pi_0)\le0$ is $121.004$, in a window of width $0.0013$ between the step of $m$ at $L=121$ and that of $k$ at $L\approx121.0039$; a grid of $0.002$ misses it and gives $118.98$); the smallest value per $L$ is $0.07$, $0.18$, $0.24$, $0.28$ at $L\approx160,320,640,1280$, approaching the bound $0.3167$ of step 1 slowly. The bounds for the pairs take effect later, as in Theorems 125 and 138. Nothing was simulated.
- **The minimum of $T$.** `python3 -c` over $\eta=\frac1{2\sqrt2}(1+j/10^{4})$, $j=1,\dots,10^{4}$, and $\gamma\in\{4\eta,8\eta\}\cap(\frac3{\sqrt2},3\sqrt2]$: minimum $0.31679$ at $\eta=0.5303$, $\gamma=4.2426$; maximum $0.4747$. Along each branch $\gamma=4\eta$, $\gamma=8\eta$ the function $T$ is concave in $\eta$, so its minimum on an interval is at an end point, and the grid is enough.
- **A test of the lemma** (`scripts/thm153_lemma_check.py`, not a proof): $\Lambda$ counted arrow by arrow for $36{,}394$ pairs of explicit configurations with $i\le\frac34M$, $M=6$ to $24$ (random pairs, pairs with the five sets permuted, and pairs with up to $3M$ points replaced): the identity held in every pair (also in those with $i>\frac34M$), and one of the two bounds held in every pair.
- **The predicate.** The classifier rule `CentralFrames.seedTwoPartsTwoLeaves` accepts a frame if its non-central points can be labelled $s,c_1,c_2,v_1,v_2$ with exactly the absent arrows $s\to s$, $c_1\to s$, $c_2\to s$, $c_1\to v_1$, $c_2\to v_2$. Among all frames with four, five and six points it accepts exactly the class 16121311 (status OPEN before this theorem); see `predicates-run.txt`.
- **Relation to frame 215.** With one part and one leaf (absent arrows $s\to s$, $c\to s$, $c\to v$) the frame is frame 215 (`CentralFrames`: class 215 with four points, status MOMENT), present by [Theorem 45](045-frame-215-present.md). So class 16121311 is frame 215 with the pair (class point, leaf) doubled; the doubling forces both parts below $L$ points, which is why (d1), (d2) and the regions enter the configuration. With one part the exponent of step 1 would be $2+2\ln\gamma-\gamma+(1+\ln\eta-2\eta)$, at most $\ln2$; this is not used. Three or more parts are not tried.
- **What a referee should look at hardest.** (i) That (m1) and (m2) are compatible with the product formula (the two overlaps with (d3), (d4), handled by Harris's inequality, and that every upper bound uses only $\pi\ge\pi_0$ and requirements of points outside $\mathcal U$ or $U_0$). (ii) The counting of $\omega'$ in the far pairs under the order condition (o). (iii) The lemma (an arrow-by-arrow test, as for Lemma 137, would be the natural check).
- **Precisions from the check.** The cost $e^{-2\mu}$ in the introduction is that of (d1) and (d2) only; with (m1) and (m2) it is $e^{-4\mu}$, as in step 1. The column $\ln(N\pi_0)$ cited in a remark is the column `lnE` of the output of `scripts/thm153_expected.py`. The proof of Lemma 152 gives in fact $\Lambda\le\frac14Mh$ in its first case.
- Checked by a second AI session, not reviewed by a person. Apart from the sentence corrected above it found no gap: it checked the class and every Lemma 38 equation, that $S$ determines the configuration and the count $N_o$, the overlaps of (m1), (m2) with (d3), (d4) (Harris), the first moment (minimum of $T$ is $0.3168$, the table to the digit, threshold $L\approx118.98$), the lemma (all 25 products, and a search for counterexamples), the far and close pairs and step 3. No absence rule of the classifier holds for 16121311.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the exponent ($0.31679$ at the worst end), the far pairs (the order condition only makes the count an overcount) and the close pairs. Unlike Theorems 155 and 158, the far and close pairs are still given as lists of changes to Theorems 125 and 138; the referee reconstructed the argument from the listed items and it closes, but writing it out would remove that dependence.
