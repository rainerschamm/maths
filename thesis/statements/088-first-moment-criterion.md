# Theorem 88: A first-moment criterion for any frame

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Let $\mathcal F$ be a frame with a central point, and let $V$ be the set of all its points, the central one included; $M=|V|$. The criterion looks at every way of calling some points of $\mathcal F$ *small* and the others *large*, and asks that each way is either impossible or outweighed.

## Definitions

Let $S\subsetneq V$ (the small points; $S=\emptyset$ is allowed) and $G=V\setminus S$ (the large points). For $a\in G$ the *pattern* of $a$ is $\pi_a=\{t\in S:a\to t\}$, and $\Pi_S=\{\pi_a:a\in G\}$.

**Excluded.** $S$ is *excluded* if one of the following holds.

- (E1) There are $a,b\in G$, possibly equal, with $a\not\to b$.
- (E2) $S\notin\Pi_S$: no large point has arrows to all small points.
- (E3) There are $t\in S$ and $a\in G$ such that $S\setminus\{t\}\notin\Pi_S$, and $a\not\to t$ or $t\not\to a$.

**Forced points.** If $S$ is not excluded, let $R_S=\{t\in S:\ S\setminus\{t\}\notin\Pi_S\}$. Its points are called *forced*. Because (E3) fails, every large point has arrows to and from every forced point; so every pattern in $\Pi_S$ contains $R_S$.

**Crudely bounded.** $S$ is *crudely bounded* if it is not excluded and there are a set $U\subseteq S$ (the *pendants*) and a map $\alpha:U\to R_S$ with these properties:

- $\alpha$ is injective, $\alpha(u)\ne u$, and $u\not\to\alpha(u)$ or $\alpha(u)\not\to u$;
- no pendant returns to itself: $\alpha^{i}(u)\ne u$ whenever $\alpha^{i}(u)$ is defined, $i\ge1$;
- with $S'=S\setminus U$ and the form

$$
Q(\kappa)=\sum_{u\in S'}\kappa_u-\sum_{(c,u)}\kappa_c\kappa_u ,
$$

  where the second sum is over the ordered pairs $(c,u)\in S'\times S'$ with $c\not\to u$, except the pairs $(u,u)$ with $u\notin R_S$: for every set $H\subseteq S'$ that contains no forced point without a loop, the function

$$
f_H(\beta)=Q(\kappa),\qquad\kappa_u=\beta\ (u\in H),\quad\kappa_u=1\ (u\in R_S\cap S'\setminus H),\quad\kappa_u=0\ (\text{otherwise}),
$$

  satisfies $f_H(2)\le-1$, is non-increasing on $[2,\infty)$, and is not constant if $H\ne\emptyset$.

$f_H$ is a polynomial $-a_H\beta^{2}+c_H\beta+d_H$ with integers $a_H\ge0$, $c_H$, $d_H$ ($a_H$ is the number of pairs of the sum inside $H$). So the three conditions are: $f_H(2)\le-1$; $c_H\le4a_H$; and $a_H\ge1$ or $c_H\le-1$, if $H\ne\emptyset$.

**Sharply bounded.** $S$ is *sharply bounded* if it is not excluded and

- $S\setminus R_S\ne\emptyset$;
- every $u\in S\setminus R_S$ has at least two absent arrows to or from forced points: at least two ordered pairs among $(u,t)$, $(t,u)$, $t\in R_S$, are not arrows of $\mathcal F$;
- $R_S$ is a disjoint union of sets each of which is a *cycle of absent arrows*: a single point without a loop; or two points with no arrow between them in either direction; or $r\ge3$ points $t_1,\dots,t_r$ such that for each $i$ (with $t_{r+1}=t_1$) at least one of the arrows $t_i\to t_{i+1}$, $t_{i+1}\to t_i$ is absent.

## Statement

**Theorem 88.** Let $0<p<1$ and let $\mathcal F$ be a frame with a central point. Suppose that every $S\subsetneq V$ is excluded, crudely bounded or sharply bounded. Then there is a constant $C_{\mathcal F,p}$ with

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le\frac{(\log n)^{C_{\mathcal F,p}}}{n}
$$

for all large $n$. In particular $\mathcal F$ is absent, for every $p$.

The hypothesis is a finite condition on the arrows of $\mathcal F$; `CentralFrames.criterion` checks it.

## Proof

Write $\omega=\ln(1/q)$, so $n=e^{\omega L}$. All statements are for $n$ large enough, depending on $\mathcal F$ and $p$.

### 1. A gap in the sizes

Let $c_1=4e^{2}M\omega p^{-M}$ and

$$
B_0=\lceil3L\rceil,\qquad B_{j+1}=\lceil c_1LB_j\rceil\quad(0\le j\le M).
$$

All $B_j$ are at most a fixed power of $L$, and $B_{j+1}>B_j\ge\lceil3L\rceil$ for large $n$. A partition has $M$ clusters, and there are $M+1$ disjoint intervals $(B_j,B_{j+1}]$, $0\le j\le M$. So for every $\mathcal F$-partition there is a $j$ such that no cluster has its size in $(B_j,B_{j+1}]$. Put $b=B_j$, $B'=B_{j+1}$, and $S=\{t:|P_t|\le b\}$. Every cluster outside $S$ has more than $B'$ points, and $S\ne V$ because $n>Mb$.

For a pair $(j,S)$ a *configuration* is a family of disjoint non-empty sets $(P_t)_{t\in S}$ with $|P_t|\le b$. Let $\mathcal E(j,S,(P_t))$ be the event that there is an $\mathcal F$-partition whose clusters at the points of $S$ are the sets $P_t$ and whose other clusters have more than $B'$ points. Then

$$
P(\text{an }\mathcal F\text{-partition exists})\le\sum_{j=0}^{M}\ \sum_{S\subsetneq V}\ \sum_{(P_t)}P\big(\mathcal E(j,S,(P_t))\big). \tag{1}
$$

Fix $j$ and $S$, write $k_t=|P_t|$, $x_t=q^{k_t}$, and call the $N=n-\sum_tk_t\ge n-Mb$ points outside the sets $P_t$ the *outside points*. The number of configurations with given sizes is at most $\prod_{t\in S}\binom n{k_t}$, and the number of all configurations is at most $n^{Mb}$ (a set of at most $b$ points can be chosen in at most $n^{b}$ ways, and $|S|<M$).

### 2. Three necessary conditions

Suppose $\mathcal E(j,S,(P_t))$ occurs, with large clusters $P_a$, $a\in G$.

- (N1) For $c,u\in S$ with $c\not\to u$ there is no arrow from $P_c$ to $P_u$. This has probability $q^{k_ck_u}$, and for different ordered pairs $(c,u)$ the arrows concerned are different.
- (N2) For an outside point $z$ let $\pi(z)=\{t\in S:z\text{ has an arrow into }P_t\}$. If $z\in P_a$ then $\pi(z)=\pi_a$. So $\pi(z)\in\Pi_S$ for every outside point. The sets $\pi(z)$ are independent, $P(\pi(z)=\rho)=\prod_{t\in\rho}(1-x_t)\prod_{t\in S\setminus\rho}x_t$, and they are independent of the arrows of (N1).
- (N3) If $a\in G$, $t\in S$ and $a\not\to t$, then no point of $P_a$ has an arrow into $P_t$. If $t\not\to a$, then no point of $P_a$ receives an arrow from $P_t$. In both cases there are more than $B'$ outside points with that property. For one outside point the property has probability $x_t$, independently for different points.

### 3. Excluded sets

**(E1).** Let $\mathcal A$ be the event that there are sets $X,X'$ of $\lceil3L\rceil$ points each, equal or disjoint, with no arrow from $X$ to $X'$. With $m_0=\lceil3L\rceil$, $P(\mathcal A)\le n^{2m_0}q^{m_0^{2}}+n^{m_0}q^{m_0^{2}}\le2q^{m_0(m_0-2L)}\le2q^{3L^{2}}$. If $a,b\in G$ and $a\not\to b$, then $\mathcal E$ implies $\mathcal A$ (take subsets of $P_a$ and $P_b$, which have more than $B'\ge\lceil3L\rceil$ points). So all the events $\mathcal E(j,S,\cdot)$ with $S$ excluded by (E1) lie in the one event $\mathcal A$, and in (1) they contribute at most $2q^{3L^{2}}$ together.

**(E2).** If $S\notin\Pi_S$, then by (N2) no outside point has $\pi(z)=S$. That pattern has probability $\prod_t(1-x_t)\ge p^{M}$. So $P(\mathcal E)\le(1-p^{M})^{N}\le e^{-p^{M}n/2}$, and the sum over the at most $n^{Mb}$ configurations is at most $\exp(Mb\omega L-p^{M}n/2)$.

**Forced points have many points.** Let $\tau=4Mb\omega L\,p^{-M}$, and let $K_1$ be the least integer $k$ with $nq^{k}\le\tau$. Let $t\in S$ with $S\setminus\{t\}\notin\Pi_S$. By (N2) no outside point has the pattern $S\setminus\{t\}$, which has probability at least $p^{M-1}x_t$. So

$$
P(\mathcal E)\le(1-p^{M-1}x_t)^{N}\le\exp(-\tfrac12np^{M}x_t).
$$

If $k_t<K_1$ then $nx_t>\tau$ and $P(\mathcal E)\le e^{-2Mb\omega L}=n^{-2Mb}$. The configurations in which some such $t$ has $k_t<K_1$ are called *bad*; their total contribution is at most $n^{Mb}n^{-2Mb}=n^{-Mb}$. In the other configurations, the *good* ones,

$$
k_t\ge K_1\quad\text{and}\quad nx_t\le\tau\qquad\text{for every }t\text{ with }S\setminus\{t\}\notin\Pi_S . \tag{2}
$$

Note $K_1\ge L-\log_{1/q}\tau$, and $\tau$ is at most a fixed power of $L$.

**(E3).** Let $t$ and $a$ be as in (E3). The bad configurations are bounded as above, by (N2) alone. Take a good configuration; it is bounded by (N3) alone, so no independence between (N2) and (N3) is needed (whether a configuration is good depends only on its sizes). By (N3), $\mathcal E$ implies that more than $B'$ outside points have a property of probability $x_t$ each. So

$$
P(\mathcal E)\le\binom n{B'+1}x_t^{B'+1}\le\Big(\frac{e\,nx_t}{B'+1}\Big)^{B'+1}\le\Big(\frac{e\tau}{B'}\Big)^{B'}\le e^{-B'},
$$

because $B'\ge c_1Lb=e^{2}\tau$ (the third inequality uses $e\tau\le B'$, so that the base is at most $1$). And $e^{-B'}\le e^{-2Mb\omega L}=n^{-2Mb}$. So the good configurations contribute at most $n^{-Mb}$.

### 4. Sets that are not excluded

Now let $S$ be not excluded, $R=R_S$. Every pattern of $\Pi_S$ contains $R$, so by (N2) every outside point has arrows into all $P_t$, $t\in R$:

$$
P(\text{N2})\le\prod_{t\in R}(1-x_t)^{N}\le\exp\Big(-N\sum_{t\in R}x_t\Big)\le2\exp\Big(-n\sum_{t\in R}x_t\Big) \tag{3}
$$

in a good configuration, because then $(n-N)\sum_Rx_t\le Mb\cdot M\tau/n\to0$. The bad configurations contribute at most $n^{-Mb}$, as before. For the good ones we combine (3) with (N1) for a chosen set of pairs $(c,u)$.

### 5. Crudely bounded sets

Let $U$, $\alpha$, $S'$, $Q$ be as in the definition. We use (N1) for the pairs $(u,\alpha(u))$ or $(\alpha(u),u)$, one for each pendant, and for the pairs of the sum in $Q$. These are different ordered pairs: the pairs of $Q$ lie in $S'\times S'$, a pendant's pair contains the pendant, and two pendants $u,v$ cannot use the same pair, because that would need $\alpha(u)=v$ and $\alpha(v)=u$, a return. So for a good configuration $P(\mathcal E)$ is at most the product of the factors below, and the sum over the good configurations is at most

$$
2\sum_{(k_t)}\ \prod_{u\in S'}\binom n{k_u}\ \prod_{(c,u)\text{ in }Q}q^{k_ck_u}\ \prod_{u\in U}\binom n{k_u}x_{\alpha(u)}^{k_u}\ \prod_{t\in R}e^{-nx_t}. \tag{4}
$$

*Removing the pendants.* Because no pendant returns to itself, there is a pendant $w$ that is not $\alpha(u)$ for any other pendant $u$ (otherwise the injective map $\alpha$ would map $U$ onto itself and some pendant would return). Then $k_w$ occurs in (4) only in $\binom n{k_w}x_{\alpha(w)}^{k_w}$ and possibly in $e^{-nx_w}\le1$. Summing over $k_w\ge1$:

$$
\sum_{k_w}\binom n{k_w}x_{\alpha(w)}^{k_w}\le(1+x_{\alpha(w)})^{n}\le e^{nx_{\alpha(w)}} ,
$$

which cancels the factor $e^{-nx_{\alpha(w)}}$ of (4); this factor is used for no other pendant because $\alpha$ is injective. Remove $w$ from $U$ and repeat. (The terms of (4) are non-negative, so letting $k_w$ run over all $k\ge1$ instead of the good values only makes the sum larger.) What remains is

$$
2\sum_{(k_u)_{u\in S'}}\ \prod_{u\in S'}n^{k_u}\prod_{(c,u)\text{ in }Q}q^{k_ck_u}=2\sum_{(k_u)}q^{-L^{2}Q(\kappa)},\qquad\kappa_u=k_u/L, \tag{5}
$$

over $1\le k_u\le b$, with $k_u\ge K_1$ for $u\in R\cap S'$.

*The form on the box.* Let $\beta=b/L\ge3$ and $\varepsilon=\max(1-K_1/L,\,1/L)$; $\varepsilon\to0$. The point $\kappa$ lies in the box $\kappa_u\in[K_1/L,\beta]$ for $u\in R\cap S'$ and $\kappa_u\in[1/L,\beta]$ for the other $u\in S'$. As a function of one coordinate $\kappa_u$, the others fixed and non-negative, $Q$ is affine, unless $u$ is a forced point without a loop; then it is $\kappa_u(1-d)-\kappa_u^{2}$ with $d\ge0$, which decreases for $\kappa_u\ge\tfrac12$. ($K_1/L\ge\tfrac12$ for large $n$.) Starting from any point of the box where $Q$ is maximal, move the coordinates one at a time, the forced points without a loop down to $K_1/L$ and each other coordinate to an end of its interval where $Q$ is not smaller. So the maximum of $Q$ on the box is attained at a point $\kappa'$ where every forced point without a loop has $\kappa'_u=K_1/L$ and every other coordinate is at an end of its interval. Let $H$ be the set of $u$ with $\kappa'_u=\beta$, and let $\kappa^{*}$ be the point of the definition: $\beta$ on $H$, $1$ on $R\cap S'\setminus H$, $0$ elsewhere. Each coordinate of $\kappa'$ differs from that of $\kappa^{*}$ by at most $\varepsilon$, and $|\partial Q/\partial\kappa_u|\le1+2\sum_c\kappa_c$, where on the segment from $\kappa'$ to $\kappa^{*}$ all coordinates are at most $\max(\beta,1)$, and at most $1$ if $H=\emptyset$. So:

- if $H=\emptyset$, all coordinates are at most $1$ and $Q(\kappa')\le f_\emptyset+M\varepsilon(1+2M)\le-1+o(1)$ ($f_\emptyset$ does not depend on $\beta$);
- if $H\ne\emptyset$, then $Q(\kappa')\le f_H(\beta)+M\varepsilon(1+2M\beta)$. By the hypothesis $f_H(\beta)=f_H(2)+(c_H-4a_H)(\beta-2)-a_H(\beta-2)^{2}$ with $f_H(2)\le-1$, $c_H-4a_H\le0$, and $a_H\ge1$ or $c_H\le-1$. For $\beta\ge3$ this gives $f_H(\beta)\le-1-(\beta-2)\le-1-\beta/3$. So $Q(\kappa')\le-1-\beta/3+o(1)+o(\beta)$.

In both cases $Q\le-\tfrac12$ on the box, for large $n$. So (5) is at most $2b^{M}q^{L^{2}/2}$.

### 6. Sharply bounded sets

Let $R=\Gamma_1\cup\dots\cup\Gamma_l$ be the cycles of absent arrows. We use (N1) for the pairs of the cycles (for a point without a loop the pair $(t,t)$; for two points both pairs; for $r\ge3$ points one absent pair for each $i$) and, for every $u\in S\setminus R$, for two absent pairs between $u$ and forced points $t_u,t'_u$ (possibly $t_u=t'_u$, with both directions). These are different ordered pairs (the pairs of the cycles lie inside $R$, those of $u$ join $u$ to $R$). In a good configuration $k_{t}\ge K_1$ for $t\in R$, so the two pairs of $u$ give at most $q^{2K_1k_u}$. With (3), the sum over the good configurations is at most

$$
2\ \prod_{u\in S\setminus R}\Big(\sum_{k_u\ge1}\binom n{k_u}q^{2K_1k_u}\Big)\ \prod_{i=1}^{l}\Big(\sum_{(k_t)_{t\in\Gamma_i},\ k_t\ge K_1}\ \prod_{t\in\Gamma_i}\frac{n^{k_t}}{k_t!}e^{-nx_t}\cdot q^{\sum k_tk_{t'}}\Big),
$$

where the last exponent is the sum over the pairs of the cycle $\Gamma_i$.

*The points that are not forced.* $nq^{2K_1}\le\tau^{2}/n$ by the choice of $K_1$, so $\sum_{k\ge1}\binom nkq^{2K_1k}\le\sum_{k\ge1}(\tau^{2}/n)^{k}\le2\tau^{2}/n$.

*The cycles.* The sum for $\Gamma_i$ is at most the sum of [Lemma 87](087-cycles-of-absent-arrows.md) (which has no upper limit on the sizes) with $r=|\Gamma_i|$ and $A=K-K_1$, where $K=\lfloor L-\log_{1/q}L\rfloor$. Here $0\le A\le\log_{1/q}\tau+1\le c_0\log_{1/q}L$ for a constant $c_0$, because $\tau$ is at most a power of $L$ and $\tau\ge L/q$. So each cycle contributes at most a fixed power of $L$.

As $S\setminus R\ne\emptyset$, the sum over the good configurations is at most $L^{C}/n$ for a constant $C$.

### 7. Conclusion

In (1) there are $M+1$ values of $j$ and fewer than $2^{M}$ sets $S$. For each pair, the sum over the configurations is at most $n^{-Mb}$ (bad configurations) plus one of: $\exp(Mb\omega L-p^{M}n/2)$, $n^{-Mb}$, $2b^{M}q^{L^{2}/2}$, $L^{C}/n$; and the sets excluded by (E1) contribute $2q^{3L^{2}}$ in all. The largest of these is $L^{C}/n$. **Q.E.D.**

## Remarks

- **What each part means.** A cluster is *forced* when the points that send no arrow into it have nowhere to go, so that all but a few points must send an arrow into it; then it has at least about $L$ points. (E3) says that a large cluster cannot avoid a forced one. In the crude part, each small cluster with $k$ points can be chosen in $n^{k}$ ways, and each absent arrow between clusters with $k$ and $k'$ points costs $q^{kk'}$; the condition on $Q$ says that the cost wins by a factor $q^{L^{2}/2}$ whatever the sizes. A *pendant* is a cluster whose choices are exactly paid by the forcing of its anchor: summing $\binom nkq^{k k'}$ over $k$ gives $e^{nq^{k'}}$, and the anchor must be hit by all outside points, which has probability $e^{-nq^{k'}}$. In the sharp part the count and the cost cancel to leading order (Lemma 87), and the factor $1/n$ comes from a cluster that is not forced and has two absent arrows to forced clusters: each of its points costs $n\cdot q^{2K_1}\approx1/n$.
- **Why the sizes need a gap.** With a single threshold, a cluster just above it could be confined by a forced cluster (through an absent arrow) to a set of about $L$ points, and the count of the forced cluster would not be paid. With the gap, (E3) excludes this: a cluster with more than $B'$ points cannot be confined to the few points that a forced cluster misses.
- **The central point may be small.** $S$ ranges over all proper subsets of $V$. If the central point is in $S$, then (E2) excludes $S$ unless some large point has arrows to all small points.
- **What it settles.** For frames with at most five points the criterion holds for 2 (three points), 64 (four points) and 2570 (five points) classes; all of them were already known to be absent, by other theorems. For six points it holds for 281,807 of the 291,019 absent classes, and for **100 classes that no other theorem settles** (status CRITERION). Each of the 100 has exactly one point with a host, and between 6 and 11 absent arrows among the non-central points.
- **Example: class 1357295** (absent arrows 15 25 32 35 42 43 45 52 53 54 55). Of the 63 sets $S$, 48 are excluded by (E1), 7 by (E2) and 6 by (E3). $S=\{y_2,y_3,y_4,y_5\}$ (the central point and the host $y_1$ large) is sharply bounded: $R=\{y_2,y_3,y_4\}$ is one cycle of absent arrows (32, 43, 42), and $y_5$ has six absent arrows to and from it. $S=\{y_1,\dots,y_5\}$ is crudely bounded with the host $y_1$ as a pendant of $y_5$ (absent arrow 15).
- **What it does not settle.** For 235 of the six-point classes that remain unsettled, a numerical evaluation of the first-moment sum falls with $n$ ([six-point-frames.md](../six-point-frames.md)). In the cases looked at, the set $S$ with only the central point and the host large is not sharply bounded, because the forced points are not covered by cycles: one forced cluster has a single absent arrow to a cycle. Its choices are then paid by the forcing of its neighbour as for a pendant, the neighbour is no longer forced, and the count has to be redone with a cluster whose size is a Poisson variable. That is the next case to treat.
- **Consistency with the other theorems.** The criterion holds for no frame with at most six points that another theorem shows to be present or oscillating (604 classes); this is a test in `CentralFramesTest`. The second session also found no such frame among 400,000 random frames each with seven and eight points, of which about 89,000 and 72,000 satisfy a presence rule.
- **The central point is not used.** The proof nowhere uses that $\mathcal F$ has a central point; the theorem holds for any finite frame.
- **Every $p$.** The hypothesis does not involve $p$, so a frame that satisfies it is absent for every $p$. The classification in this repository is for $p=\tfrac12$.
- *Checked by a second AI session, not reviewed by a person.* That session recomputed the proof, wrote the criterion a second time from the statement (it agrees with `CentralFrames.criterionRule` on 666,000 sets $S$), and searched small random frames for partitions; it found no error and asked for the justifications that are now in sections 1, 3 and 5.
