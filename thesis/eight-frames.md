# Eight more five-point frames

*Written in November 2026 as a follow-up to `anchored-frames.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

`anchored-frames.md` sorted the 40 open five-point frames and expected eight of them to be present. This note proves all eight present, by three theorems. 32 five-point frames remain open.

| Theorem | Frames | Method | Range of $p$ | Checked by |
|---|---|---|---|---|
| **J** | 40703 | a construction: the out-seed construction twice | every $p$ | the proof only (see the remark there) |
| **K** | 30639, 16239 | second moment, as for frame 215 | $p=\tfrac12$ | exact expected counts |
| **I** | 15163, 15227, 16187, 30167, 30205 | second moment over pairs (anchor, seed) | $p=\tfrac12$ | exact expected counts; simulation with an independent test |

Throughout, $q=1-p$, $L=\log_{1/q}n$, $Z(X)$ is the set of points that send no arrow into $X$, and "Lemma 1" is Lemma 1 of `seed-lemma.md`: a cover is a partition iff $Z(P_t)=\bigcup_{c\in N_t}P_c$ for every $t$, where $N_t$ is the set of points of the frame with no arrow to $t$.

## Theorem J: frame 40703

Frame 40703 has loops at all four non-central points; the absent arrows are $y_3\to y_1$, $y_4\to y_2$ and $y_4\to y_3$. So $N_{y_1}=\{y_3\}$, $N_{y_2}=N_{y_3}=\{y_4\}$, $N_{y_4}=\emptyset$. Writing $T,R,P_2,P_1$ for the clusters of $y_4,y_3,y_2,y_1$, a partition needs

$$
Z(T)=\emptyset,\qquad Z(R)=Z(P_2)=T,\qquad Z(P_1)=R .
$$

Without $y_1$ this is frame 319 (Theorem B): $T$ receives an arrow from everybody, and the points that receive no arrow from $T$ are divided between $R$ and $P_2$. The new requirement is that $R$, which receives an arrow from everybody outside $T$, must still leave at least $L$ points that receive no arrow from it. So $R$ has to be slightly smaller than a typical set with that property, and it has to be found inside a set of only $O(L)$ points.

**Lemma J1 (covering by a subset of a small set).** Let $K>e^{17/q}$. Let $D$ be a set of $d$ points, $KL\le d\le L^{2}$, and $M$ a set of at most $n$ points (which may contain $D$), and suppose the arrows from $M$ into $D$ are present independently with probability $p$. Let $\rho$ be the integer with $16L<nq^{\rho}\le16L/q$, and let $X$ be the number of $\rho$-subsets $R\subseteq D$ such that every point of $M$ sends an arrow into $R$. Then $P(X=0)\to0$.

*Proof.* $E[X]=\binom d\rho(1-q^{\rho})^{|M|}$. Since $\rho\ge L-\log_{1/q}(16L/q)$ and $d/\rho\ge K$, $\binom d\rho\ge K^{\rho}\ge L^{-C}e^{17L/q}$, while $(1-q^{\rho})^{|M|}\ge e^{-(16L/q)(1+o(1))}$. So $E[X]\to\infty$, and $\binom d\rho\ge e^{16.5L/q}$ for large $n$.

For two $\rho$-subsets with $i$ common points, a point sends arrows into both with probability $1-2q^{\rho}+q^{2\rho-i}$. As in Lemma 4 of `open-frames.md`,

$$
\frac{E[X^{2}]}{E[X]^{2}}=\sum_{i=0}^{\rho}w_i\,g_i^{|M|},\qquad g_i^{|M|}\le\exp\!\Big(\frac{n\,q^{2\rho-i}}{(1-q^{\rho})^{2}}\Big)=\exp\!\Big((1+o(1))\,\frac{(nq^{\rho})^{2}}{n}\,q^{-i}\Big),
$$

where the $w_i$ are hypergeometric probabilities. Write $m=\rho-i$, so $q^{-i}=q^{m}\,n/(nq^{\rho})$ and the exponent is $(1+o(1))\,nq^{\rho}\,q^{m}$.

- If $m\ge3\log_{1/q}L$, the exponent is at most $17L^{-2}/q$, so these terms add up to at most $1+o(1)$.
- If $1\le m<3\log_{1/q}L$, the exponent is at most $(1+o(1))\,16L$, since $nq^{\rho}q^{m}\le(16L/q)\,q$. And $w_i\le(\rho d)^{m}/\binom d\rho\le e^{O(\log^{2}L)}e^{-16.5L/q}$. These terms tend to $0$.
- If $m=0$, the term is $1/E[X]$.

So $E[X^{2}]/E[X]^{2}\to1$. **Q.E.D.**

**Theorem J.** For every fixed $0<p<1$, the probability that a random frame has a 40703-partition tends to $1$.

*Proof.* Fix $K>e^{17/q}$, and fix disjoint sets $\Pi_J$, $\Pi_D$, $\Pi_1$ of $\lfloor n/4\rfloor$ points each and a set $T_0$ as in the proof of Theorem 3 of `open-frames.md`.

*Stages 1 to 3* of that proof give a set $T=T_0\cup J$ into which every point sends an arrow, and the set $D$ of points of $\Pi_D$ (outside a small set) that receive no arrow from $T$. With (K3) replaced by $\frac q8(1-q^{j})\,j\ln\frac1q\ge2K+4$, we get $|D|\ge(K+2)L$ outside an event of probability $n^{-c}$. Only arrows ending in $T_0$, arrows from $O(L)$ points into $\Pi_J$, and arrows leaving $T$ into $\Pi_D$ have been looked at.

*Stage 4.* Divide $D$, by the indices of its points, into $D_a$ with at least $KL$ points and $D_b$ with at least $\frac32L$. Put $P_2=D_b$. The arrows into $D$ from points outside $T$ are new. So every point outside $T$ sends an arrow into $P_2$, outside an event of probability $n^{-1/2}$; and by Lemma J1, applied to $D_a$ and the set $M$ of all points outside $T$, there is a set $R\subseteq D_a$ of $\rho$ points into which every point outside $T$ sends an arrow.

*Stage 5.* The choice of $R$ depended only on arrows ending in $D_a$. Look at the arrows from $R$ into $\Pi_1$ and let $P_1$ be the set of points of $\Pi_1$, outside the small set of stage 1, that receive none. Its size is binomial with mean at least $\frac18nq^{\rho}\ge2L$, so $|P_1|\ge\frac32L$ outside an event of probability $n^{-c}$. The arrows into $P_1$ from points outside $R$ are new, so every point outside $R$ sends an arrow into $P_1$, outside an event of probability $n^{-1/2}$.

*Stage 6.* Let $A$ be the rest. As in stage 5 of Theorem 3, every point sends an arrow into $A$.

*It is a partition.* $Z(T)=\emptyset$ by stage 2. No point of $T$ sends an arrow into $R\cup P_2\subseteq D$, and every other point sends one into $R$ and one into $P_2$ (stage 4): $Z(R)=Z(P_2)=T$. No point of $R$ sends an arrow into $P_1$ and every other point does (stage 5): $Z(P_1)=R$. $Z(A)=\emptyset$. By Lemma 1 this is a 40703-partition. **Q.E.D.**

**Remarks.**

- The same proof gives any frame with loops everywhere whose absent arrows form a tree directed away from a root: each point is missed by at most one other. Stage 5 is then repeated down the tree, with Lemma J1 at every point that itself misses others. Only the five-point case is claimed here.
- This theorem was not simulated. The construction needs $|T|$, $|R|$, $|P_1|$ and $|P_2|$ all near $\log_{1/q}n$ with $T$ and $R$ thinner than typical, and at sizes where an exhaustive search is possible such sets do not exist yet. The constants in the proof are large ($K>e^{34}$ for $p=\tfrac12$).

## Theorem K: frames 30639 and 16239

Both are of the kind of frame 215: one independent set determines the whole configuration, and the expected number of configurations grows like a small power of $n$.

| Frame | absent arrows | clusters, all determined by $S=P_4$ |
|---|---|---|
| 30639 | $y_2\to y_1$, $y_2\to y_3$, $y_3\to y_4$, $y_4\to y_4$ | $C=P_3=Z(S)\setminus S$; $B=P_2=Z(C)$; $P=P_1$ = the points outside $S\cup C\cup B$ that receive no arrow from $B$ |
| 16239 | $y_2\to y_1$, $y_2\to y_4$, $y_4\to y_3$, $y_4\to y_4$ | $C=P_2=Z(S)\setminus S$; $Q=P_3$ = the points outside $S\cup C$ that receive no arrow from $S$; $P=P_1$ = the points outside $S\cup C\cup Q$ that receive no arrow from $C$ |

**Theorem K.** For $p=\tfrac12$, frames 30639 and 16239 are present.

The proof follows that of Theorem 3 of `frame-215.md` step by step. We give the configurations, the sizes, the expected number, and the one place where the argument differs: the count of coincidences in the analogue of Lemma 6.

### The configurations

*Frame 30639.* For disjoint sets $S,C,B,P$ of sizes $k,c,b,j$ and the rest $O$, let $G_\omega$ be the event:

- no arrow from $C$ to $S$, from $B$ to $C$, or from $B$ to $P$;
- every point outside $S\cup C$ sends an arrow into $S$; every point outside $B$ sends an arrow into $C$; every point sends an arrow into $B$; every point outside $B$ sends an arrow into $P$;
- every point of $O$ receives an arrow from $B$.

Then $Z(S)=S\cup C$, $Z(C)=B$, $Z(B)=\emptyset$, $Z(P)=B$, which are the sets $N_t$ of the frame; and $C$, $B$, $P$ are determined by $S$ as in the table.

*Frame 16239.* For disjoint sets $S,C,Q,P$ of sizes $k,c,r,j$:

- no arrow from $C$ to $S$, from $C$ to $P$, or from $S$ to $Q$;
- every point outside $S\cup C$ sends an arrow into $S$; every point sends an arrow into $C$; every point outside $C$ sends an arrow into $P$; every point outside $S$ sends an arrow into $Q$;
- every point of $P\cup O$ receives an arrow from $S$, and every point of $O$ receives an arrow from $C$.

Then $Z(S)=S\cup C$, $Z(C)=\emptyset$, $Z(P)=C$, $Z(Q)=S$.

In both cases $W$ is the number of independent $k$-sets $S$ for which $G_\omega$ holds for some choice of the other sets; that choice is unique. A good set gives a partition as soon as every point has more than $6L$ successors, with $A=O$.

### Sizes and the expected number ($q=\tfrac12$)

*Frame 30639.* Let $k$, $c$, $b$ be the smallest integers with $n2^{-k}\le2\sqrt2\,L$, $n2^{-c}\le\sqrt2\,L$, $n2^{-b}\le L/\sqrt2$, and $j=\lceil L\rceil$. Write $\gamma=n2^{-k}/L$, $\beta'=n2^{-c}/L$, $\beta=n2^{-b}/L$. As in Lemma 4 of `frame-215.md`,

$$
E[W]\ge L^{-C}\exp\Big(L\,\big[\Phi_1(\gamma)+(1+\ln\beta'-\beta')+\Phi_2(\beta)\big]\Big):
$$

the first term is the number of independent sets times the probability that $C$ has $c$ points; the second the probability that $B=Z(C)$ has $b$ points, where $\beta'L$ are expected; the third the probability that every point sends an arrow into $B$ and that $P$ has $j$ points. On the intervals $\gamma\in(\sqrt2,2\sqrt2]$, $\beta'\in(\frac1{\sqrt2},\sqrt2]$, $\beta\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$ the three terms are at least $1.251$, $-0.068$ and $-0.761$. So

$$
E[W]\ge L^{-C}e^{0.42L}.
$$

*Frame 16239.* Take $k$, $c$, $j$ as for frame 215 and $r=\lfloor n2^{-k}\rfloor$. The set $Q$ has a binomial number of points with mean about $n2^{-k}>\sqrt2L$, so it has exactly $r$ points with probability at least $c_0/\sqrt L$, and every point then sends an arrow into it with probability $1-o(1)$. So $E[W]\ge L^{-C}e^{0.49L}$, by Lemma 4 of `frame-215.md`.

All sets except $Q$ have at most $L+1$ points, $Q$ has at most $3L$, and every set that a point is required to send an arrow into, or to receive one from, has $n2^{-|X|}\le3L$.

`scripts/eight_frames_sizes.py` evaluates $E[W]$ for frame 30639 with these sizes: $\ln E[W]>0$ for all $L>69$, and $\ln E[W]\ge0.24L$ for $200\le L<1000$ (the limit $0.42$ is approached slowly, because of the factor $L^{-C}$).

### Two sets that share few points

**Lemma K1.** Let $\varepsilon=\frac1{100}$. For independent $k$-sets $S,S'$ with $|S\cap S'|=i\le\varepsilon L$, the probability that both are good is at most $(1+o(1))\,\sigma^{2}$, where $\sigma$ is the probability that one is.

*Proof.* Steps 1 to 3 of the proof of Lemma 6 of `frame-215.md` apply unchanged: for two configurations $\omega,\omega'$, keep the absent arrows and the requirements of the points outside all eight sets; then

$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi_0^{2}\,q^{-\Lambda}\,\Delta ,
$$

where $\Lambda$ is the number of arrows required absent by both, or by one and lying inside the independent set of the other, and $\Delta\le e^{C/L}$ unless two of the sets nearly coincide, and $\Delta\le e^{CL}$ always. Write $x_{XY'}=|X\cap Y'|$ and let $a$ be the sum of all these numbers except $x_{SS'}=i$. The number of pairs with given overlaps is at most $(1+o(1))N_\omega^{2}(9L^{2}/n)^{a}$.

What is new is the bound for $\Lambda$. An arrow $u\to w$ is counted in $\Lambda$ if $u\in X\cap X'$, $w\in Y\cap Y'$, where $X\to Y$ is a pair of clusters with no arrows in $\omega$ (or $X=Y=S$) and likewise $X'\to Y'$ in $\omega'$.

*Frame 30639.* The pairs without arrows are $C\to S$, $B\to C$, $B\to P$ and $S\to S$. Going through all combinations,

$$
\Lambda=i\,(x_{CC'}+x_{CS'}+x_{SC'})+x_{BB'}(x_{CC'}+x_{CP'}+x_{PC'}+x_{PP'})+(x_{BC'}+x_{BS'})(x_{CS'}+x_{PS'})+(x_{CB'}+x_{SB'})(x_{SC'}+x_{SP'}).
$$

Let $a_{\rm s}=x_{BB'}+x_{BC'}+x_{BS'}+x_{CB'}+x_{SB'}$ (overlaps that involve $B$ or $B'$) and $a_{\rm t}$ the sum of the eight overlaps in the second factors. These are different overlaps, so $a_{\rm s}+a_{\rm t}\le a$. In each of the three products the first factor is at most $L$ (it counts points of $B$, or of $B'$), and the second is at most $2L+1$ (points of $C\cup P$, of $S'$, or of $S$). So the products together are at most $\min\big(L\,a_{\rm t},(2L+1)\,a_{\rm s}\big)\le\frac23(L+1)\,a$.

*Frame 16239.* The pairs are $C\to S$, $C\to P$, $S\to Q$ and $S\to S$, and

$$
\Lambda=i\,(x_{CC'}+x_{CS'}+x_{SC'}+x_{QQ'}+x_{QS'}+x_{SQ'})+x_{CC'}(x_{PP'}+x_{PS'}+x_{SP'})+x_{CS'}(x_{PS'}+x_{PQ'}+x_{SQ'})+x_{SC'}(x_{SP'}+x_{QP'}+x_{QS'}).
$$

Let $a_{\rm s}=x_{CC'}+x_{CS'}+x_{SC'}$ and $a_{\rm t}$ the sum of the seven different overlaps in the second factors. Collecting by the second factor, each of those overlaps is multiplied by a number of points of $C$ or of $C'$, at most $L$; collecting by the first, each of $x_{CC'},x_{CS'},x_{SC'}$ is multiplied by at most $2L+1$. Again the products are at most $\frac23(L+1)\,a$.

In both frames the first term of $\Lambda$ is at most $i\,a\le\varepsilon La$. So $q^{-\Lambda}\le n^{(\frac23+2\varepsilon)a}$ for large $n$, and the pairs with overlaps summing to $a\ge1$ contribute at most

$$
\sigma^{2}\cdot2\,\big(9L^{2}\,n^{-\frac13+2\varepsilon}\big)^{a}\,\Delta .
$$

If two sets nearly coincide then $a\ge L/3$ (the pair $S,S'$ does not, since $i\le\varepsilon L$), and $e^{CL}$ is absorbed. Summing over the at most $(a+1)^{15}$ patterns with a given $a$ and over $a\ge1$ gives $o(\sigma^{2})$; the pairs with $a=0$ give $(1+o(1))\sigma^{2}$. **Q.E.D.**

The reason this works: an arrow counted in $\Lambda$ ends in a point that both configurations place in a cluster that is *missed*, and starts in a point that both place in a cluster that *misses*. In these frames (and in 215) every point of the first kind, apart from those of $S\cap S'$, gets such arrows only from points of clusters that are themselves never missed. So the points that pay and the points that gain are different, and a third of the cost is always left.

### The rest of the proof

- *$\varepsilon L<i\le L/2$.* At most one configuration belongs to a set $S$, so the probability that both sets are good is at most $1$. With Lemma 5 (a) of `frame-215.md` and $\sigma\ge n^{-C}$, each term of the second-moment sum is at most $(2L^{2}/\sqrt n)^{\varepsilon L}n^{2C}$.
- *$i>L/2$, $m=k-i\ge1$.* As in Lemma 7 of `frame-215.md`, conditioning on $S'$ being independent helps only through arrows that $\omega$ requires absent and that lie inside $S'$. Such an arrow starts or ends in one of the at most $m$ points of $S'\setminus S$ that belong to a cluster of $\omega$. Each such point gains a factor of at most $q^{-k}=n/U$ and costs a factor $3Lm/n$ in the number of configurations. So the probability that $S$ is good is at most $3(4m)^{m}\sigma$, and with Lemma 5 (b) the term is at most $3\,(72\,m\,L^{3}n^{-1/2})^{m}/E[W]$.
- *$i=k$.* The term is $1/E[W]$.

Hence $E[W^{2}]/E[W]^{2}\to1$ and $P(W=0)\to0$. **Q.E.D.**

**Simulation.** For frame 16239 a partition is as rare at accessible sizes as for frame 215: one frame in 200 at $n=40$, none of 84 with $n\ge160$ (`scripts/chain_frames_sim.py 16239`). As with 215, the proof says the probability tends to $1$ only for frames far larger than any that can be examined.

## Theorem I: an anchor with a seed without a loop

**Theorem I.** Let $p=\tfrac12$. Let $\mathcal F$ have the non-central points $y,h,s,c$ such that

- **(I1)** $h$ is a host for $y$;
- **(I2)** among $h,s,c$ the only absent arrows are $c\to s$ and the loop at $s$;
- **(I3)** $y$ has arrows to $s$ and to $c$.

Then $\mathcal F$ is present. The loop at $y$ and the arrows $s\to y$, $c\to y$ may be present or absent.

The five open frames of this kind are 15163, 15227, 16187, 30167 and 30205.

**The configuration.** The cluster of $y$ is a single point $v$, with a loop iff $y$ has one. Let $\mathrm{Pre}$ be the set of points that send an arrow to $v$ and $\mathrm{Zv}$ the rest. The *side* of $s$ is $\mathrm{Pre}$ if $s\to y$ and $\mathrm{Zv}$ otherwise; likewise for $c$. A configuration is $\omega=(v,S,C)$ with $|S|=k$, $|C|=c$, and $G_\omega$ is the event:

- (a) every point outside $S\cup C$ sends an arrow into $S$ (this includes $v$);
- (b) no arrow from $C$ to $S$;
- (c) every point of $S$ is on the side of $s$ and every point of $C$ on the side of $c$: $k+c$ arrows into $v$ with prescribed state;
- (d) every point sends an arrow into $C$.

Given an independent $S$ and $G_\omega$: $Z(S)=S\cup C$, $Z(C)=\emptyset$, and with $P_y=\{v\}$, $P_h=\mathrm{Zv}\setminus(S\cup C\cup\{v\})$, $A=\mathrm{Pre}\setminus(S\cup C)$ the conditions of Lemma 1 hold, provided every point sends an arrow into $P_h$ and into $A$. That holds for all configurations at once with probability tending to $1$, because every point has about $n/4$ successors in $\mathrm{Pre}$ and in $\mathrm{Zv}$ for every choice of $v$. Let $W$ be the number of configurations with $S$ independent, $v$ with the right loop, and $G_\omega$.

**Sizes.** $k$ is the smallest integer with $U=n2^{-k}\le2\sqrt2\,L$, and $c=\lceil L\rceil+1$, so $\mu=n2^{-c}\in(\frac14,\frac12]$.

**The expected number.** There are $n$ choices of $v$. The conditions are independent, so

$$
E[W]=\tfrac12\,n\binom{n-1}k2^{-k^{2}}\cdot2^{-k}\cdot\binom{n-1-k}{c}2^{-ck}(1-2^{-k})^{n-k-c}\cdot2^{-c}\cdot(1-2^{-c})^{n}\ \ge\ L^{-C}\,n\,\frac{(U/2)^{k}}{k!}\,\frac{(U/2)^{c}}{c!}\,e^{-U}.
$$

With $U=\gamma L$ and $k,c=L+O(\log L)$ this is $L^{-C}\exp\big(L\,[\ln2+\Phi_1(\gamma)-2\ln2]\big)$. Since $\Phi_1\ge1.251$ on $(\sqrt2,2\sqrt2]$,

$$
E[W]\ge L^{-C}e^{0.558L}=L^{-C}n^{0.805}.
$$

The three terms are: $\ln2$ for the choice of the anchor; $\Phi_1$ for the seed and its class, as in frame 215; and $-2\ln2$ because the roughly $2L$ points of $S\cup C$ must each be on a prescribed side of $v$.

`scripts/eight_frames_sizes.py` gives $\ln E[W]>0$ for all $L>14$ and $\ln E[W]\ge0.50L$ for $200\le L<1000$.

**The second moment.** Write $E[W^{2}]=\sum P(G_\omega\wedge G_{\omega'}\wedge S,S'\text{ independent})$ over pairs of configurations, and split by $i=|S\cap S'|$. Let $\sigma$ be the expected number of good configurations with a given independent set $S$, so $E[W]=\binom{n}{k}2^{-k^{2}}\sigma$ up to a factor $1+o(1)$, and $\sigma\ge n^{-C}$.

- *$i\le\varepsilon L$, $\varepsilon=\frac1{100}$.* Keep (b), (c) and, for points outside $S\cup S'\cup C\cup C'\cup\{v,v'\}$, (a) and (d). Let $A=|C\cap S'|+|C'\cap S|+|C\cap C'|$ and let $z$ be the number of coincidences among $v=v'$, $v\in S'\cup C'$, $v'\in S\cup C$. The arrows of (b) that are required twice or lie inside the other independent set number $iA$. The arrows of (c) that coincide with an arrow of (b) or (c) of the other configuration, or lie inside its independent set, all end in $v$ or $v'$ and start in a point of $(S\cup C)\cap(S'\cup C')$; there are at most $2(i+A)$ of them, and none if $z=0$. Each coincidence gains a factor $2$ (or makes the event impossible). The number of pairs with given $A$ and $z$ is at most $(1+o(1))N_\omega^{2}(2L^{2}/n)^{A}(3L/n)^{z}$. So such pairs contribute at most
  $$
  (1+o(1))\,\sigma^{2}\,\big(2L^{2}\,n^{-1}\,2^{i}\cdot4\big)^{A}\,\big(3L\,n^{-1}\,4^{i}\big)^{z}\,\Delta\le(1+o(1))\,\sigma^{2}\,\big(8L^{2}n^{-1+\varepsilon}\big)^{A}\big(3L\,n^{-1+2\varepsilon}\big)^{z}\Delta,
  $$
  with $\Delta$ as in Lemma K1 ($\Delta\le e^{CL}$ only if $A\ge L/3$). The sum over $(A,z)\ne(0,0)$ is $o(\sigma^{2})$. So this range contributes $(1+o(1))E[W]^{2}$.
- *$\varepsilon L<i\le L/2$.* A set $S$ has at most $n$ good configurations, so the conditional expectation of the product of the two numbers is at most $n^{2}$; with Lemma 5 (a) each term is at most $(2L^{2}/\sqrt n)^{\varepsilon L}n^{2+2C}$.
- *$i>L/2$, $m=k-i\ge1$.* As in Theorem K, given that $S$ and $S'$ are independent the expected number of good configurations of $S$ is at most $6(4m)^{m}\sigma$: a point of $C$ in $S'\setminus S$ gains at most $2\cdot2^{k}$ and costs $mc/n$; if $v\in S'\setminus S$, the $i$ arrows from $S\cap S'$ to $v$ are absent already, which gains at most $2^{k}$ and costs $m/n$. Bounding the number of good configurations of $S'$ by $n$, the term is at most $6n\,(144\,m\,L^{3}n^{-1/2})^{m}/E[W]$. For $m\ge2$ this is $O(L^{6})/E[W]$, and for $m=1$ it is $O(L^{3}n^{1/2})/E[W]$. Both tend to $0$ because $E[W]\ge L^{-C}n^{0.8}$.
- *$S=S'$.* The pairs with $\omega=\omega'$ give $E[W]$. If $\omega\ne\omega'$ then $C=C'$ and $v\ne v'$; given $G_\omega$, the $k+c$ arrows from $S\cup C$ to $v'$ have not been looked at, so there are on average at most $n2^{-k-c}=U\mu/n$ further good anchors. These pairs give $o(E[W])$.

Hence $E[W^{2}]\le(1+o(1))E[W]^{2}$ and $P(W=0)\to0$. **Q.E.D.**

**Simulation** (`scripts/anchor_seed_sim.py`: all independent sets $S$, all anchors $v$, and a direct test of the definition of a partition): number of frames with a partition, and mean number of partitions.

| Frame | $n=64$ | $n=128$ | $n=256$ |
|---|---|---|---|
| 30205 | 57 of 100; 0.99 | 37 of 50; 1.4 | 24 of 24; 4.2 |
| 30167 | 57 of 100; 0.86 | 40 of 50; 1.9 | 22 of 24; 3.6 |
| 16187 | 59 of 100; 1.2 | 39 of 50; 1.8 | 24 of 24; 4.0 |
| 15163 | 55 of 100; 1.0 | 38 of 50; 1.6 | 22 of 24; 3.3 |
| 15227 | 55 of 100; 0.90 | 36 of 50; 1.8 | 23 of 24; 2.5 |

For frame 30205 the exact expected number of pairs $(v,S)$, summed over all sizes, is $1.16$, $1.91$, $3.71$, $7.34$ at $n=64,\dots,512$, against observed means $1.01$, $1.66$, $3.20$, $6.50$ (the observed ones also require the conditions on the two large clusters); at $n=512$ all of 12 frames had a partition.

**Other values of $p$.** The exponent is $\ln\frac1q+\Phi_1(\gamma)+\ln\pi_s+\ln\pi_c$, where $\pi_s$ and $\pi_c$ are $p$ or $q$ according to the sides of $s$ and $c$. So for $p\ne\tfrac12$ the five frames differ from each other. Only $p=\tfrac12$ is claimed.

## What it covers, and what remains

`CentralFrames.outTree`, `determinedChain` and `anchorSeed` recognise the frames of Theorems J, K and I. The classifier gives 40703 the status SEED and the other seven the status MOMENT. No frame classified absent satisfies any of the three (a unit test).

Five-point frames now: 2943 absent, 69 present, **32 open**. By the sorting of `anchored-frames.md`, of the 32:

| Expectation | Frames |
|---|---|
| critical at $p=\tfrac12$ (exponent $0$) | 29951, 30191; and 13111, 13655, 13783, 14139, 14715, 15159, 15675, 15739, 15831, 30077, 30141 |
| absent (exponent $-\ln2$) | 4919, 5591, 7095, 13627, 13691, 30011, 30075 |
| absent or critical (two points with loops and no arrows between them) | 40699; 7607, 15671, 15799, 40375, 38845, 46973 |
| absent (a cluster would have to be a kernel) | 15677, 15741, 16189, 30139, 30171 |

All eight frames that the sorting expected to be present are now proved present. For the 32 nothing is proved: each was examined in one regime only. *(Added later: `absent-frames.md` proves eleven of the twelve "absent" ones absent, and shows that the twelfth, 30139, is present. So the sorting is not reliable in this direction.)*

## Reproducing

```sh
python3 scripts/eight_frames_sizes.py              # E[W] for the sizes of Theorems K and I
python3 scripts/anchor_seed_sim.py 30205           # Theorem I: 30205, 30167, 16187, 15163 or 15227
python3 scripts/chain_frames_sim.py 16239          # frame 16239 is rare at small sizes
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 5 | head -1
```
