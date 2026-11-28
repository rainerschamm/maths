# Theorem 64: An anchor with a seed without a loop

*Formerly Theorem I of eight-frames.md. Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Theorem 64.** Let $p=\tfrac12$. Let $\mathcal F$ have the non-central points $y,h,s,c$ such that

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

Given an independent $S$ and $G_\omega$: $Z(S)=S\cup C$, $Z(C)=\emptyset$, and with $P_y=\{v\}$, $P_h=\mathrm{Zv}\setminus(S\cup C\cup\{v\})$, $A=\mathrm{Pre}\setminus(S\cup C)$ the conditions of [Lemma 38](038-set-equations.md) hold, provided every point sends an arrow into $P_h$ and into $A$. That holds for all configurations at once with probability tending to $1$, because every point has about $n/4$ successors in $\mathrm{Pre}$ and in $\mathrm{Zv}$ for every choice of $v$. Let $W$ be the number of configurations with $S$ independent, $v$ with the right loop, and $G_\omega$.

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
  with $\Delta$ as in [Lemma 63](063-determined-few-common.md) ($\Delta\le e^{CL}$ only if $A\ge L/3$). The sum over $(A,z)\ne(0,0)$ is $o(\sigma^{2})$. So this range contributes $(1+o(1))E[W]^{2}$.
- *$\varepsilon L<i\le L/2$.* A set $S$ has at most $n$ good configurations, so the conditional expectation of the product of the two numbers is at most $n^{2}$; with [Lemma 47](047-pairs-of-independent-sets.md) (a) each term is at most $(2L^{2}/\sqrt n)^{\varepsilon L}n^{2+2C}$.
- *$i>L/2$, $m=k-i\ge1$.* As in [Theorem 62](062-frames-30639-16239-present.md), given that $S$ and $S'$ are independent the expected number of good configurations of $S$ is at most $6(4m)^{m}\sigma$: a point of $C$ in $S'\setminus S$ gains at most $2\cdot2^{k}$ and costs $mc/n$; if $v\in S'\setminus S$, the $i$ arrows from $S\cap S'$ to $v$ are absent already, which gains at most $2^{k}$ and costs $m/n$. Bounding the number of good configurations of $S'$ by $n$, the term is at most $6n\,(144\,m\,L^{3}n^{-1/2})^{m}/E[W]$. For $m\ge2$ this is $O(L^{6})/E[W]$, and for $m=1$ it is $O(L^{3}n^{1/2})/E[W]$. Both tend to $0$ because $E[W]\ge L^{-C}n^{0.8}$.
- *$S=S'$.* The pairs with $\omega=\omega'$ give $E[W]$. If $\omega\ne\omega'$ then $C=C'$ and $v\ne v'$; given $G_\omega$, the $k+c$ arrows from $S\cup C$ to $v'$ have not been looked at, so there are on average at most $n2^{-k-c}=U\mu/n$ further good anchors. These pairs give $o(E[W])$.

Hence $E[W^{2}]\le(1+o(1))E[W]^{2}$ and $P(W=0)\to0$. **Q.E.D.**

**How fully this is written out.** The configuration, the expected number and the case $S=S'$ are written out. The other three ranges of the second moment are given in outline: they follow [Lemma 63](063-determined-few-common.md) and [Theorem 62](062-frames-30639-16239-present.md), with the anchor as the new element, and the factor $\Delta$ is taken from there. Of the second-moment proofs in this collection this is the one with the most new structure that has not been written out in full.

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
