# Frames 221 and 319 are present

*Written in November 2026 as a follow-up to `frame-215.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

After `critical-frames-proof.md` three 4-point frames were open: 215, 221 and 319. All three have a growing first-moment sum. `frame-215.md` found that frame 215 is present, but with a probability of only a few percent at every size that can be simulated. This note asks whether that is typical. It is not:

| Frame | Structure | Simulation ($p=\tfrac12$) | Status |
|---|---|---|---|
| 215 | one independent set determines the rest, up to a subset | $2$–$10\%$ of frames for $n=16,\dots,2048$ | **proved present** for $p=\tfrac12$ (`frame-215.md`, by a second-moment argument) |
| 221 | one independent set determines everything | $82\%$ at $n=64$, all of 2000 frames at $n=256$ | **proved present** for $p<1-1/e$, in particular $p=\tfrac12$ (Theorem 5) |
| 319 | one dominating set and two sets it misses | all of 200 frames at $n=48$ | **proved present** (Theorem 3) |

Frames 221 and 319 are the first frames proved present that are not covered by the anchor construction. In frame 319 all clusters have about $\log_{1/q}n$ points. In frame 221 two clusters have about $\log_{1/q}n$ points and one has a small power of $n$.

Throughout, random frames $\mathcal G$ have $n$ points and each arrow independently with probability $p$; $q=1-p$, $L=\log_{1/q}n$. For a set $S$ of points, $Z(S)$ is the set of points that send **no** arrow into $S$.

## Frame 221

Frame 221 has the arrows $y_1\to y_1$, $y_1\to y_3$, $y_2\to y_1$, $y_2\to y_2$, $y_3\to y_1$, $y_3\to y_2$. The absent ones are $y_1\to y_2$, $y_2\to y_3$ and the loop at $y_3$. ($y_1$ is a host for $y_2$.)

**Lemma 1.** $(A,P_1,P_2,P_3)$ is a 221-partition of $\mathcal G$ if and only if

- $P_3$ is a non-empty independent set,
- $P_2=Z(P_3)\setminus P_3$ and $P_1=Z(P_2)$, both non-empty, with $P_1$ disjoint from $P_2\cup P_3$,
- every point sends an arrow into $P_1$, and
- $A$ is the rest, non-empty, and every point sends an arrow into $A$.

*Proof.* Read off from the frame which clusters send arrows into which. Into $P_3$: $A$ and $P_1$ do, $P_2$ and $P_3$ do not; so $Z(P_3)=P_2\cup P_3$. Into $P_2$: $A$, $P_2$ and $P_3$ do, $P_1$ does not; so $Z(P_2)=P_1$. Into $P_1$ and into $A$: all four clusters do. And $P_3$ is independent because $y_3$ has no loop. These statements together are exactly the requirements of a partition, read once for each ordered pair of points of the frame. **Q.E.D.**

So the cluster of $y_3$ determines the whole partition, with no freedom left. The number of partitions equals the number of independent sets that pass the test, and the first-moment sum is the expected number of such sets.

**Simulation.** `OpenFrameSearch` goes through all independent sets of a random frame. It agrees with brute force on 3000 small frames. With 2000 random frames per size:

| $n$ | fraction with a 221-partition | mean number of partitions | first-moment sum (`FullSum`) |
|---|---|---|---|
| 16 | $0.162$ | $0.20$ | $0.18$ |
| 32 | $0.446$ | $0.65$ | $0.64$ |
| 64 | $0.820$ | $2.1$ | $2.1$ |
| 128 | $0.989$ | $6.8$ | $7.0$ |
| 256 | $1.000$ | $21.6$ | $21.5$ |

Here the first-moment sum tells the truth: it counts partitions, they are not bunched, and they exist.

### Theorem 5: frame 221 is present

*(Added later: Theorem F of `second-moment-theorem.md` extends this to all $p<0.9313$, and shows that for larger $p$ the probability of a 221-partition has no limit.)*

**Theorem 5.** Let $0<p<1-1/e$, that is $q>1/e$; this includes $p=\tfrac12$. Then the probability that a random frame of size $n$ has a 221-partition tends to $1$. Hence $\chi_{221}$ is almost surely **not** valid.

The first-moment sum is dominated by partitions in which $P_2$ is unusually small for its $P_3$. The proof ignores those. It uses independent sets $S$ that are slightly smaller, for which everything that $S$ forces has its typical size. For such a set the conditions of Lemma 1 hold with probability tending to $1$ (Lemma 7), so all that is needed is that such sets exist (Lemma 6), and that is the classical second-moment argument for independent sets.

**Constants.** Put $\theta_1=\frac12\big(1+\frac1{eq}\big)$ and $\theta_2=\frac12(1+\theta_1)$. Since $q>1/e$, we have $\frac1{eq}<\theta_1<\theta_2<1$, and $\vartheta:=eq\theta_1>1$. Let $k$ be the smallest integer with $n\,q^{k}\le\theta_1L$, and put $U=nq^{k}$. Then

$$
q\,\theta_1L<U\le\theta_1L,\qquad\tfrac12L\le k\le L
$$

for large $n$ (because $k=L-\log_{1/q}U$ and $1\le U\le L$).

**Lemma 6 (independent sets of size $k$ exist).** Let $I$ be the number of independent sets of size $k$. Then $E[I]\ge\vartheta^{L/2}/(6\sqrt L)\to\infty$, and $P(I\le\frac12E[I])\to0$.

*Proof.* $E[I]=\binom nkq^{k^{2}}$. Using $\binom nk\ge(n-k)^{k}/k!$, $k!\le e\sqrt k\,(k/e)^{k}$ and $n^{k}q^{k^{2}}=U^{k}$,

$$
E[I]\ge\Big(1-\frac kn\Big)^{k}\frac{1}{e\sqrt k}\Big(\frac{eU}{k}\Big)^{k}\ge\frac{\vartheta^{k}}{2e\sqrt k}\ge\frac{\vartheta^{L/2}}{6\sqrt L},
$$

because $eU/k\ge eq\theta_1L/L=\vartheta$ and $L/2\le k\le L$.

For the second moment, two $k$-sets that share $i$ points are both independent with probability $q^{2k^{2}-i^{2}}$. So

$$
\frac{E[I^{2}]}{E[I]^{2}}=\sum_{i=0}^{k}h_i\,q^{-i^{2}},\qquad h_i=\frac{\binom ki\binom{n-k}{k-i}}{\binom nk},
$$

where the $h_i$ are probabilities adding up to $1$. Hence $E[I^{2}]/E[I]^{2}-1\le\sum_{i\ge1}h_iq^{-i^{2}}$.

- For $1\le i\le L/2$: $h_i\le\binom ki\big(\frac{k}{n-k}\big)^{i}\le\big(\frac{2k^{2}}{n}\big)^{i}$ and $q^{-i^{2}}\le(\sqrt n)^{i}$. So $h_iq^{-i^{2}}\le(2L^{2}/\sqrt n)^{i}$, and these terms add up to at most $4L^{2}/\sqrt n$.
- For $L/2<i\le k$: put $m=k-i<L/2$. Then $h_iq^{-i^{2}}=\binom km\binom{n-k}{m}q^{m(2k-m)}/E[I]$, and
  $$
  \binom km\binom{n-k}{m}q^{m(2k-m)}\le\big(k\,n\,q^{2k}q^{-m}\big)^{m}=\Big(\frac{k\,U^{2}q^{-m}}{n}\Big)^{m}\le\Big(\frac{L^{3}}{\sqrt n}\Big)^{m}.
  $$
  This is $1$ for $m=0$ and at most $L^{3}/\sqrt n$ for $m\ge1$. So these terms add up to at most $(1+L^{4}/\sqrt n)/E[I]$.

Both bounds tend to $0$, and Chebyshev's inequality gives $P(I\le\frac12E[I])\le4\,(E[I^{2}]/E[I]^{2}-1)\to0$. **Q.E.D.**

**Lemma 7 (a given independent set works).** Let $S$ be a fixed set of $k$ points. Conditionally on $S$ being independent, the probability that $S$ is **not** the cluster $P_3$ of a 221-partition is at most $\varepsilon_n$, where $\varepsilon_n\to0$ depends only on $n$ and $q$.

*Proof.* Conditioning on $S$ being independent fixes the arrows inside $S$ and nothing else. We look at the other arrows in five steps; each step uses arrows that the earlier ones did not. Put $a=q\theta_1/8$.

*Step 1: the set $C$.* Look at the arrows from points outside $S$ into $S$, and let $C=Z(S)\setminus S$. Each of the $n-k$ points outside $S$ is in $C$ independently with probability $q^{k}$, so $|C|$ is binomial with mean $U'=(n-k)q^{k}\in[\frac12U,U]$. By Chernoff's bounds, outside an event of probability $e^{-U'/8}+e^{-(1-\theta_1)^{2}L/(12\theta_1)}$,

$$
aL\le\tfrac12U'\le|C|\le\theta_2L. \tag{1}
$$

In particular $C$ is non-empty, and $n^{-\theta_2}\le q^{|C|}\le n^{-a}$.

*Step 2: $S$ and $C$ point into $C$.* Look at the arrows from $S\cup C$ into $C$. A point sends none with probability $q^{|C|}$. So outside an event of probability $(k+|C|)\,q^{|C|}\le2L\,n^{-a}$, every point of $S\cup C$ sends an arrow into $C$.

*Step 3: the set $Q$.* Look at the arrows from the remaining points $R=\mathcal G\setminus(S\cup C)$ into $C$, and let $Q$ be the set of points of $R$ that send no arrow into $C$. With step 2, $Q=Z(C)$, and $Q$ is disjoint from $S\cup C$. Each point of $R$ is in $Q$ independently with probability $q^{|C|}$, and $|R|\ge n/2$, so by (1) the mean of $|Q|$ is between $\frac12n^{1-\theta_2}$ and $n^{1-a}$. By Chernoff's bounds, outside an event of probability $2e^{-n^{1-\theta_2}/16}$,

$$
\tfrac14\,n^{1-\theta_2}\le|Q|\le2\,n^{1-a}. \tag{2}
$$

*Step 4: everybody points into $Q$.* Look at the arrows from all points into $Q$. So far only arrows ending in $S$ or $C$ have been looked at, so these are new. A point sends no arrow into $Q$ with probability $q^{|Q|}$. Outside an event of probability $n\,q^{\,n^{1-\theta_2}/4}$, every point sends an arrow into $Q$.

*Step 5: the rest.* Let $A=R\setminus Q$. By (1) and (2), $|A|\ge n/2$ for large $n$. Look at the arrows from all points into $A$; they are new. Outside an event of probability $n\,q^{n/2}$, every point sends an arrow into $A$.

Outside the five exceptional events, $(A,Q,C,S)$ satisfies the conditions of Lemma 1: $S$ is independent; $C=Z(S)\setminus S$ and $Q=Z(C)$ are non-empty and $Q$ is disjoint from $S\cup C$; every point sends an arrow into $Q$ and into $A$. The sum of the five probabilities is $\varepsilon_n$, and every term tends to $0$. **Q.E.D.**

*Proof of Theorem 5.* Let $I$ be the number of independent $k$-sets and $B$ the number of those that are not the cluster $P_3$ of a 221-partition. By Lemma 7, $E[B]\le\varepsilon_nE[I]$, so $P(B\ge\frac12E[I])\le2\varepsilon_n$ by Markov's inequality. By Lemma 6, $P(I\le\frac12E[I])\to0$. Outside these two events $I>B$, so some independent $k$-set is the cluster $P_3$ of a 221-partition. **Q.E.D.**

**Remarks.**

- *What the partitions of the proof look like.* $P_3=S$ has about $L-\log_{1/q}L$ points. $P_2=C$ has about $U\approx\theta L$ points with $\theta<1$, fewer than $L$. $P_1=Q$ has about $n^{1-\theta}$ points, a small power of $n$. This fits `sparse-frames-proof.md`: $y_1$ is a host for $y_2$, so the cluster of $y_2$ may be small, and the host's cluster is then large.
- *Why the first-moment sum pointed elsewhere.* The sum is largest for somewhat smaller $S$ (about $L-\log_{1/q}2L$ points), of which there are more, combined with a set $C$ that happens to have only about $L$ points instead of the typical $2L$. Those configurations are more numerous, but each is individually unlikely, which is what makes a second-moment argument for them delicate. Counting the less numerous typical configurations avoids the problem.
- *The condition $q>1/e$.* It guarantees a size $k$ with $L/e<nq^{k}<L$, where independent sets exist and $C$ is typically small enough. For $q\le1/e$ the possible values of $nq^{k}$ are too far apart and may miss this window. Then one has to use sets $S$ for which $|C|$ must be smaller than typical; the argument should still work, since the probability of that is only a small power of $n$, but it is not written out.
- *Numerical check* ($p=\tfrac12$, so $\theta_1\approx0.87$). The probability $\sigma$ that a given independent $k$-set works, computed from the exact formula:

  | $n$ | $2^{12}$ | $2^{20}$ | $2^{30}$ | $2^{40}$ | $2^{60}$ | $2^{100}$ |
  |---|---|---|---|---|---|---|
  | $k$ | $9$ | $16$ | $26$ | $35$ | $55$ | $94$ |
  | $U/L$ | $0.67$ | $0.80$ | $0.53$ | $0.80$ | $0.53$ | $0.64$ |
  | $\log_{10}E[I]$ | $2.6$ | $6.0$ | $4.7$ | $12.7$ | $9.7$ | $23.7$ |
  | $\sigma$ | $0.42$ | $0.47$ | $0.97$ | $0.68$ | $0.9998$ | $0.9997$ |

  $\sigma$ tends to $1$ slowly when $U/L$ is close to $\theta_1$, because $|C|$ then has to stay below $L-\log_{1/q}L$ and its fluctuations are of order $\sqrt L$.

## Frame 319

Frame 319 has the arrows $y_1\to y_1,y_2,y_3$, $y_2\to y_1,y_2,y_3$ and $y_3\to y_3$. Only $y_3\to y_1$ and $y_3\to y_2$ are absent. The points $y_1$ and $y_2$ are interchangeable.

**Lemma 2.** $(A,P_1,P_2,T)$ is a 319-partition of $\mathcal G$, with $T$ the cluster of $y_3$, if and only if the four sets are non-empty, disjoint and cover $\mathcal G$, and

- (a) every point sends an arrow into $T$;
- (b) no point of $T$ sends an arrow into $P_1\cup P_2$;
- (c) every point outside $T$ sends an arrow into $P_1$ and an arrow into $P_2$;
- (d) every point sends an arrow into $A$.

*Proof.* Again read off the frame. Arrows into the cluster of $y_3$ are required from all four clusters: (a). Arrows into $P_1$ and into $P_2$ are required from $A$, $P_1$, $P_2$ and forbidden from $T$: (b) and (c). Arrows into $A$ are required from all: (d). **Q.E.D.**

**Why the first-moment sum grows exponentially, and why that is irrelevant.** Take $T$ to be two points. The points that receive no arrow from $T$ (a quarter of all points for $p=\tfrac12$) can be split between $P_1$ and $P_2$ in any way. Counting these splits gives the growth $\big((1-q^{2})(1+2q^{2})\big)^{n}=1.125^{n}$. But (a) then asks every point to send an arrow to one of two given points, which has probability $(1-q^{2})^{n}$. Such configurations almost never occur. The partitions that do occur have $|T|\approx L$.

**Simulation.** `OpenFrameSearch` goes through all sets $T$ of at most a given size that satisfy (a) and tries to split the points they miss. With no bound on $|T|$ it agrees with brute force on 3000 small frames. A partition that is found is always genuine; with a bound on $|T|$, "none found" is not conclusive, so the fractions for $n\ge24$ are lower bounds.

| $n$ | frames | bound on $\lvert T\rvert$ | partition found |
|---|---|---|---|
| 16 | 2000 | none | $13.4\%$ |
| 24 | 1000 | 6 | $33.7\%$ |
| 32 | 300 | 5 | $74.0\%$ |
| 48 | 200 | 5 | $100\%$ |
| 64 | 100 | 5 | $100\%$ |

### Theorem 3: frame 319 is present

**Theorem 3.** For every fixed $0<p<1$, the probability that a random frame of size $n$ has a 319-partition tends to $1$. Hence $\chi_{319}$ is almost surely **not** valid.

The proof builds a partition in five stages, each of which looks only at arrows that the earlier stages did not use. Only stage 2 is more than a union bound: it needs a small second-moment argument, Lemma 4.

**Constants.** Put $\kappa_j=\dfrac{\ln(1/q)}{\ln\big(1/(1-q^{j})\big)}$, so that $(1-q^{j})^{\kappa_jL}=1/n$. Fix an integer $j$, depending only on $q$, such that

$$
\text{(K1)}\quad j\Big(1-\frac{q}{(1-q^{j})^{2}}\Big)\ge\frac32,\qquad\text{(K2)}\quad\frac{j\,q^{j-1}}{(1-q^{j})^{2}}\le\frac12,\qquad\text{(K3)}\quad\frac q8\,(1-q^{j})\,j\ln\frac1q\ge4 .
$$

All three hold for large $j$. (For $p=\tfrac12$, $j=93$ works.)

**Lemma 4 (covering).** Let $R$ be a set of $r\le\frac34\,j\kappa_jL$ points and $\Pi$ a set of $N\ge n/4$ points disjoint from $R$. Suppose the arrows from $R$ to $\Pi$ are present independently with probability $p$. Let $X$ be the number of $j$-element subsets $J\subseteq\Pi$ such that every point of $R$ sends an arrow into $J$. Then $P(X=0)\le B\,n^{-1/2}$ for a constant $B$ depending only on $q$ and $j$.

*Proof.* A fixed $J$ receives an arrow from a fixed point with probability $1-q^{j}$, so $E[X]=\binom Nj(1-q^{j})^{r}$. Since $(1-q^{j})^{r}\ge(1-q^{j})^{\frac34j\kappa_jL}=n^{-3j/4}$ and $\binom Nj\ge(n/4j)^{j}$,

$$
E[X]\ge\frac{n^{j/4}}{(4j)^{j}}.
$$

If $|J\cap J'|=i$, a fixed point of $R$ sends arrows into both with probability $1-2q^{j}+q^{2j-i}$. Hence

$$
\frac{E[X^{2}]}{E[X]^{2}}=\sum_{i=0}^{j}w_i\,g_i^{\,r},\qquad w_i=\frac{\binom ji\binom{N-j}{j-i}}{\binom Nj},\qquad g_i=\frac{1-2q^{j}+q^{2j-i}}{(1-q^{j})^{2}} .
$$

The $w_i$ are probabilities that add up to $1$, and $g_0=1$. So $E[X^{2}]/E[X]^{2}-1\le\sum_{i\ge1}w_ig_i^{\,r}$.

- For $i=j$: $w_jg_j^{\,r}=\binom Nj^{-1}(1-q^{j})^{-r}=1/E[X]$.
- For $1\le i\le j-1$: first, $w_i\le\binom ji\big(\tfrac{j}{N-j}\big)^{i}\le A\,n^{-i}$ with $A=(16j)^{j}$. Second, $g_i=1+\dfrac{q^{2j}(q^{-i}-1)}{(1-q^{j})^{2}}\le\exp\!\Big(\dfrac{q^{2j-i}}{(1-q^{j})^{2}}\Big)$, and $r\le j\kappa_jL\le j\,q^{-j}\ln(1/q)\,L$ because $\ln\frac1{1-x}\ge x$. So

$$
g_i^{\,r}\le\exp\!\Big(\frac{j\,q^{j-i}}{(1-q^{j})^{2}}\,L\ln\frac1q\Big)=n^{e_i},\qquad e_i=\frac{j\,q^{j-i}}{(1-q^{j})^{2}} .
$$

Put $m=j-i\in[1,j-1]$ and $h(m)=i-e_i=j-m-\dfrac{j\,q^{m}}{(1-q^{j})^{2}}$. The function $h$ is concave in $m$, so on $[1,j-1]$ it is at least $\min(h(1),h(j-1))$. By (K1), $h(1)\ge\frac12$; by (K2), $h(j-1)\ge\frac12$. Hence $w_ig_i^{\,r}\le A\,n^{-1/2}$.

By Chebyshev's inequality, $P(X=0)\le E[X^{2}]/E[X]^{2}-1\le(j-1)A\,n^{-1/2}+(4j)^{j}n^{-j/4}$. **Q.E.D.**

*Proof of Theorem 3.* Fix three disjoint sets of points: $T_0$ with $t_0$ points, and $\Pi_J$, $\Pi_D$ with $\lfloor n/3\rfloor$ points each. Choose $t_0\ge1$ such that

$$
\rho:=n\,q^{t_0}\in\Big(\tfrac q2\,j\kappa_jL,\;\tfrac12\,j\kappa_jL\Big].
$$

This is possible for large $n$ because consecutive values of $nq^{t_0}$ differ by the factor $q$. Note $\rho=O(L)$.

**Stage 1 (the points $T_0$ misses).** Look at all arrows that end in $T_0$. Let $R=Z(T_0)$. Each of the $n$ points is in $R$ independently with probability $q^{t_0}$, so $|R|$ is binomial with mean $\rho$, and by Chernoff's bound $|R|\le\frac32\rho\le\frac34j\kappa_jL$ outside an event of probability $e^{-\rho/12}=n^{-c}$.

**Stage 2 (covering them).** Look at the arrows from $R$ to $\Pi=\Pi_J\setminus R$. They have not been looked at, and $|\Pi|\ge n/4$. By Lemma 4 there is, outside an event of probability $Bn^{-1/2}$, a $j$-set $J\subseteq\Pi$ into which every point of $R$ sends an arrow. Put $T=T_0\cup J$. Then **every point sends an arrow into $T$**: the points of $R$ into $J$, all others into $T_0$.

**Stage 3 (the points $T$ misses).** Look at the arrows from $T$ to $\Pi'=\Pi_D\setminus R$. These have not been looked at: stage 1 used arrows ending in $T_0$, stage 2 arrows starting in $R$, and $J\cap R=\emptyset$. Let $D$ be the set of points of $\Pi'$ that receive no arrow from $T$. Each point of $\Pi'$ is in $D$ independently with probability $q^{t_0+j}$, and $|\Pi'|\ge n/4$, so

$$
E|D|\ge\frac n4\,q^{t_0}q^{j}=\frac{\rho\,q^{j}}{4}\ge\frac q8\,j\,\kappa_jq^{j}\,L\ge\frac q8\,j\,(1-q^{j})\ln\frac1q\;L\ge4L,
$$

using $\kappa_jq^{j}\ge(1-q^{j})\ln\frac1q$ (from $\ln\frac1{1-x}\le\frac x{1-x}$) and (K3). Also $E|D|\le\rho$. By Chernoff's bounds, $3L\le|D|\le2\rho$ outside an event of probability $n^{-c}$.

**Stage 4 (splitting them).** Split $D$ into two parts $P_1$, $P_2$ of sizes $\lfloor|D|/2\rfloor$ and $\lceil|D|/2\rceil$; each has at least $\frac54L$ points for large $n$. Look at the arrows from points outside $T$ to $D$. The only arrows ending in $D$ that were looked at before are those starting in $T$ (stage 3). So each point outside $T$ sends no arrow into $P_1$ with probability $q^{|P_1|}\le n^{-5/4}$, and the same for $P_2$. Outside an event of probability $2n^{-1/4}$, **every point outside $T$ sends an arrow into $P_1$ and into $P_2$**.

**Stage 5 (the rest).** Let $A$ be the set of all remaining points. The sets $T$, $P_1$, $P_2$ together have $O(L)$ points. Outside an event of probability $ne^{-pn/8}$ every point of $\mathcal G$ has at least $pn/2$ successors, and then every point sends an arrow into $A$.

**The partition.** Outside the exceptional events, $(A,P_1,P_2,T)$ satisfies (a)–(d) of Lemma 2: (a) by stage 2, (b) by the definition of $D$, (c) by stage 4, (d) by stage 5. The total probability of the exceptional events tends to $0$. **Q.E.D.**

**Remarks.**

- *Why a construction works here.* In frame 319 no cluster has to be independent. The set $T$ only has to receive an arrow from everybody, and such sets are plentiful; the difficulty is to make $T$ a little smaller than a typical set with this property, so that enough points remain that $T$ misses. Stage 2 does this by choosing the last $j$ points of $T$ carefully. In frames 215 and 221 the cluster of $y_3$ is an independent set close to the largest possible size, which cannot be built step by step; there one needs a second-moment argument for the existence of the set itself (Lemma 6).
- *The bound is asymptotic.* The constant $j=93$ for $p=\tfrac12$ is far from what is needed in practice; the simulation shows partitions in every frame from $n=48$ on.
- *The first present frame beyond anchors.* The anchor construction (`four-point-frames.md`, Lemma 2) builds partitions from single points and large clusters. Here $T$, $P_1$ and $P_2$ all have between $L$ and a constant times $L$ points.

## Where the three frames stand

| | 215 | 221 | 319 |
|---|---|---|---|
| absent arrows among $y_1,y_2,y_3$ | 3 | 3 | 2 |
| host | no | yes | no |
| cluster of $y_3$ | independent, nearly maximal | independent, nearly maximal | receives arrows from all |
| expected number of reduced configurations | $\to\infty$ slowly, below $1$ up to $n\approx2^{18}$ | $\approx n^{1.9}$ | super-polynomial |
| is there a regime where a fixed candidate works with probability near $1$? | no | yes | yes |
| seen in simulation | rarely | from $n\approx100$ always | from $n\approx48$ always |
| proof of presence | second moment (`frame-215.md`, $p=\tfrac12$) | **Theorem 5** ($p<1-1/e$) | **Theorem 3** |

So all three are present, and frame 215 is the extreme case. The last row of the table is the real difference. For 221 and 319 one can choose the sizes so that everything forced by the first cluster is typical, and then existence follows from a simple count. For frame 215 this is impossible: its cluster $P_2$ must receive an arrow from every point, which needs about $L$ points, and at the same time miss at least $L$ points, which needs fewer than $L-\log_{1/q}L$. Any partition has to pay for this with an event whose probability is a negative power of $n$, and that is why its second moment is genuinely harder (`frame-215.md`).

With frame 215 settled in `frame-215.md`, the 4-point classification is complete for $p=\tfrac12$: 92 classes absent and 12 present.

The two proofs in this note are stated for general frames in `seed-lemma.md` (Theorems A and B there).

## Reproducing

```sh
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.OpenFrameSearch 221 128 2000 1     # type, n, trials, seed
java -cp target/classes com.corbalab.thesis.OpenFrameSearch 319 48 200 5 1     # type, n, trials, bound on |T|, seed
```
