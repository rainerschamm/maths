# Theorem 88: A first-moment criterion for any frame

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p (the sharp part with leaves depends on $p$; the classifier uses $p=\tfrac12$). First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Let $\mathcal F$ be a frame with a central point, and let $V$ be the set of all its points, the central one included; $M=|V|$. The criterion looks at every way of calling some points of $\mathcal F$ *small* and the others *large*, and asks that each way is either impossible or outweighed.

## Definitions

Let $S\subsetneq V$ (the small points; $S=\emptyset$ is allowed) and $G=V\setminus S$ (the large points). For $a\in G$ the *pattern* of $a$ is $\pi_a=\{t\in S:a\to t\}$. Let $G^{*}$ be the set of large points that every small point has an arrow to, $G^{*}=\{a\in G:\ t\to a\text{ for all }t\in S\}$, and $\Pi^{*}_S=\{\pi_a:a\in G^{*}\}$.

**Excluded.** $S$ is *excluded* if one of the following holds.

- (E1) There are $a,b\in G$, possibly equal, with $a\not\to b$.
- (E2) $S\notin\Pi^{*}_S$: no large point has arrows to all small points and from all small points.
- (E3) There are $t\in S$ and $a\in G$ such that $S\setminus\{t\}\notin\Pi^{*}_S$, and $a\not\to t$ or $t\not\to a$.

**Forced points.** If $S$ is not excluded, let $R_S=\{t\in S:\ S\setminus\{t\}\notin\Pi^{*}_S\}$. Its points are called *forced*. Because (E3) fails, every large point has arrows to and from every forced point; so the pattern of every large point contains $R_S$.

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

**Sharply bounded.** This part depends on $p$. $S$ is *sharply bounded* if it is not excluded and the following can be chosen.

- A set $R_0\subseteq R_S$, the *core*, that is a disjoint union of *cycles of absent arrows*: a single point without a loop; or two points with no arrow between them in either direction; or $r\ge3$ points $t_1,\dots,t_r$ such that for each $i$ (with $t_{r+1}=t_1$) at least one of the arrows $t_i\to t_{i+1}$, $t_{i+1}\to t_i$ is absent.
- For every point $u\in S\setminus R_0$ a *role*:
  - *leaf* of a core point $\alpha(u)$, with $u\not\to\alpha(u)$ or $\alpha(u)\not\to u$;
  - *pendant* of a forced point $\alpha(u)\notin R_0$, $\alpha(u)\ne u$, with $u\not\to\alpha(u)$ or $\alpha(u)\not\to u$; different pendants have different points $\alpha(u)$, and no pendant returns to itself under $\alpha$;
  - *paid*.

  For a leaf or pendant, one absent ordered pair between $u$ and $\alpha(u)$ is its *own pair*.
- A way of *giving* some of the other ordered pairs $(c,u)\in S\times S$ with $c\not\to u$, not both in $R_0$, each to one of its ends: a pair may be given to an end that is a leaf; or to an end that is paid, if the other end is forced (for a pair $(u,u)$: if $u$ is forced).

Let $d_u$ be the number of pairs given to a leaf $u$ and $e_u$ the number given to a paid point $u$. Every paid point must have $e_u\ge2$.

*Gains.* For a paid point $u$ let $i_u$ be the number of its *pins*: the forced points $t\ne u$ with $t\to u$. Its gain is

$$
\gamma_u=\min_{k\ge1}\Big(k\,(e_u-1)+i_u\log_{1/q}\frac1{1-q^{k}}\Big)\ \ge\ e_u-1 .
$$

*Costs.* For a core point $t$ let $\Theta_t=\sum q^{d_u}$ over the leaves $u$ of $t$ ($\Theta_t=0$ if it has none). A leaf $u$ is *capped* if $u$ is forced and some forced point is a pendant of $u$. A leaf $u$ is *tied* if $u$ is forced and $q^{\,d_u+m_u}\le\tfrac12$ with $d_u+m_u\ge1$, where $m_u$ is the number of pairs between $u$ and paid points that are given to those paid points. The cost of $t$ is

$$
\delta_t=\begin{cases}0&\text{if }t\text{ has no leaf,}\\[2pt] \log_{1/q}\dfrac1{1-\Theta_t}&\text{if }\Theta_t<1,\\[6pt] \log_{1/q}4&\text{if }t\text{ has exactly one leaf and it is capped,}\\[4pt] \log_{1/q}4-d_u&\text{if }t\text{ has exactly one leaf }u\text{ and it is tied,}\end{cases}
$$

the smallest of the lines that apply; if $t$ has a leaf and none applies, the choice is not allowed. The requirement is

$$
\sum_{t\in R_0}\delta_t\ <\ \sum_{u\text{ paid}}\gamma_u. \tag{S}
$$

If there are no leaves, the left side is $0$ and the condition does not depend on $p$; it then says that some point is paid. The simplest case is: $R_0=R_S$, and every point of $S\setminus R_S$ has two absent arrows to or from forced points.

## Statement

**Theorem 88.** Let $0<p<1$ and let $\mathcal F$ be a frame with a central point. Suppose that every $S\subsetneq V$ is excluded, crudely bounded or sharply bounded (for this $p$). Then there are constants $\varepsilon>0$ and $C$, depending on $\mathcal F$ and $p$, with

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le n^{-\varepsilon}(\log n)^{C}
$$

for all large $n$. In particular $\mathcal F$ is absent for this $p$; and for every $p$, if the sets $S$ that are not excluded or crudely bounded are sharply bounded without leaves.

The hypothesis is a finite condition on the arrows of $\mathcal F$; `CentralFrames.criterion` checks it for $p=\tfrac12$.

## Proof

Write $\omega=\ln(1/q)$, so $n=e^{\omega L}$. All statements are for $n$ large enough, depending on $\mathcal F$ and $p$.

### 1. A gap in the sizes

Let $c_1=4e^{2}M\omega p^{-2M}$ and

$$
B_0=\lceil3L\rceil,\qquad B_{j+1}=\lceil c_1LB_j\rceil\quad(0\le j\le M).
$$

All $B_j$ are at most a fixed power of $L$, and $B_{j+1}>B_j\ge\lceil3L\rceil$ for large $n$. A partition has $M$ clusters, and there are $M+1$ disjoint intervals $(B_j,B_{j+1}]$, $0\le j\le M$. So for every $\mathcal F$-partition there is a $j$ such that no cluster has its size in $(B_j,B_{j+1}]$. Put $b=B_j$, $B'=B_{j+1}$, and $S=\{t:|P_t|\le b\}$. Every cluster outside $S$ has more than $B'$ points, and $S\ne V$ because $n>Mb$.

For a pair $(j,S)$ a *configuration* is a family of disjoint non-empty sets $(P_t)_{t\in S}$ with $|P_t|\le b$. Let $\mathcal E(j,S,(P_t))$ be the event that there is an $\mathcal F$-partition whose clusters at the points of $S$ are the sets $P_t$ and whose other clusters have more than $B'$ points. Then

$$
P(\text{an }\mathcal F\text{-partition exists})\le\sum_{j=0}^{M}\ \sum_{S\subsetneq V}\ \sum_{(P_t)}P\big(\mathcal E(j,S,(P_t))\big). \tag{1}
$$

Fix $j$ and $S$, write $k_t=|P_t|$, $x_t=q^{k_t}$, and call the $N=n-\sum_tk_t\ge n-Mb$ points outside the sets $P_t$ the *outside points*. The number of configurations with given sizes is at most $\prod_{t\in S}\binom n{k_t}$, and the number of all configurations is at most $n^{Mb}$ (a set of at most $b$ points can be chosen in at most $n^{b}$ ways, and $|S|<M$).

### 2. Four necessary conditions

Suppose $\mathcal E(j,S,(P_t))$ occurs, with large clusters $P_a$, $a\in G$.

- (N1) For $c,u\in S$ with $c\not\to u$ there is no arrow from $P_c$ to $P_u$. This has probability $q^{k_ck_u}$, and for different ordered pairs $(c,u)$ the arrows concerned are different.
- (N2) For an outside point $z$ let $\pi(z)=\{t\in S:z\text{ has an arrow into }P_t\}$ and $\sigma(z)=\{t\in S:\text{some point of }P_t\text{ has an arrow to }z\}$. If $z\in P_a$ then $\pi(z)=\pi_a$, and $\sigma(z)\subseteq\{t:t\to a\}$. So for every outside point: $\pi(z)$ is the pattern of a large point; and if $\sigma(z)=S$, then $z$ lies in a cluster $P_a$ with $a\in G^{*}$, so $\pi(z)\in\Pi^{*}_S$. The pairs $(\pi(z),\sigma(z))$ are independent for different $z$; $\pi(z)$ and $\sigma(z)$ are independent of each other (arrows from $z$, arrows to $z$); $P(\pi(z)=\rho)=\prod_{t\in\rho}(1-x_t)\prod_{t\in S\setminus\rho}x_t$ and $P(\sigma(z)=S)=\prod_{t\in S}(1-x_t)\ge p^{M}$; and all of them are independent of the arrows of (N1) and (N4).
- (N3) If $a\in G$, $t\in S$ and $a\not\to t$, then no point of $P_a$ has an arrow into $P_t$. If $t\not\to a$, then no point of $P_a$ receives an arrow from $P_t$. In both cases there are more than $B'$ outside points with that property. For one outside point the property has probability $x_t$, independently for different points.
- (N4) For $t,u\in S$ with $t\to u$, every point of $P_t$ has an arrow into $P_u$. This has probability $(1-x_u)^{k_t}$; for different ordered pairs $(t,u)$ the arrows concerned are different, and they are different from those of (N1), which belong to pairs that are not arrows of $\mathcal F$.

### 3. Excluded sets

**(E1).** Let $\mathcal A$ be the event that there are sets $X,X'$ of $\lceil3L\rceil$ points each, equal or disjoint, with no arrow from $X$ to $X'$. With $m_0=\lceil3L\rceil$, $P(\mathcal A)\le n^{2m_0}q^{m_0^{2}}+n^{m_0}q^{m_0^{2}}\le2q^{m_0(m_0-2L)}\le2q^{3L^{2}}$. If $a,b\in G$ and $a\not\to b$, then $\mathcal E$ implies $\mathcal A$ (take subsets of $P_a$ and $P_b$, which have more than $B'\ge\lceil3L\rceil$ points). So all the events $\mathcal E(j,S,\cdot)$ with $S$ excluded by (E1) lie in the one event $\mathcal A$, and in (1) they contribute at most $2q^{3L^{2}}$ together.

**(E2).** If $S\notin\Pi^{*}_S$, then by (N2) no outside point has $\sigma(z)=S$ and $\pi(z)=S$. That has probability at least $p^{2M}$. So $P(\mathcal E)\le(1-p^{2M})^{N}\le e^{-p^{2M}n/2}$, and the sum over the at most $n^{Mb}$ configurations is at most $\exp(Mb\omega L-p^{2M}n/2)$.

**Forced points have many points.** Let $\tau=4Mb\omega L\,p^{-2M}$, and let $K_1$ be the least integer $k$ with $nq^{k}\le\tau$. Let $t\in S$ with $S\setminus\{t\}\notin\Pi^{*}_S$. By (N2) no outside point has $\sigma(z)=S$ and $\pi(z)=S\setminus\{t\}$, which has probability at least $p^{M}\cdot p^{M-1}x_t$. So

$$
P(\mathcal E)\le(1-p^{2M-1}x_t)^{N}\le\exp(-\tfrac12np^{2M}x_t).
$$

If $k_t<K_1$ then $nx_t>\tau$ and $P(\mathcal E)\le e^{-2Mb\omega L}=n^{-2Mb}$. The configurations in which some such $t$ has $k_t<K_1$ are called *bad*; their total contribution is at most $n^{Mb}n^{-2Mb}=n^{-Mb}$. In the other configurations, the *good* ones,

$$
k_t\ge K_1\quad\text{and}\quad nx_t\le\tau\qquad\text{for every }t\text{ with }S\setminus\{t\}\notin\Pi^{*}_S . \tag{2}
$$

Note $K_1\ge L-\log_{1/q}\tau$, and $\tau$ is at most a fixed power of $L$.

**(E3).** Let $t$ and $a$ be as in (E3). The bad configurations are bounded as above, by (N2) alone. Take a good configuration; it is bounded by (N3) alone, so no independence between (N2) and (N3) is needed (whether a configuration is good depends only on its sizes). By (N3), $\mathcal E$ implies that more than $B'$ outside points have a property of probability $x_t$ each. So

$$
P(\mathcal E)\le\binom n{B'+1}x_t^{B'+1}\le\Big(\frac{e\,nx_t}{B'+1}\Big)^{B'+1}\le\Big(\frac{e\tau}{B'}\Big)^{B'}\le e^{-B'},
$$

because $B'\ge c_1Lb=e^{2}\tau$ (the third inequality uses $e\tau\le B'$, so that the base is at most $1$). And $e^{-B'}\le e^{-2Mb\omega L}=n^{-2Mb}$. So the good configurations contribute at most $n^{-Mb}$.

### 4. Sets that are not excluded

Now let $S$ be not excluded, $R=R_S$. The pattern of every large point contains $R$ (because (E3) fails), so by (N2) every outside point has arrows into all $P_t$, $t\in R$:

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

Let the core $R_0=\Gamma_1\cup\dots\cup\Gamma_l$, the roles, the own pairs and the given pairs be as in the definition. We use (N1) for: the pairs of the cycles (for a point without a loop the pair $(t,t)$; for two points both pairs; for $r\ge3$ points one absent pair for each $i$); the own pairs; and the given pairs. These are different ordered pairs: the pairs of the cycles lie inside $R_0$, the others do not; an own pair is not given; and two pendants or leaves cannot have the same own pair: a leaf's own pair has one end in $R_0$ and the other end is the leaf itself; a pendant's has no end in $R_0$; and two pendants $u,v$ with the same pair would have $\alpha(u)=v$, $\alpha(v)=u$.

*Bounds for single configurations.* Take a good configuration, so $k_t\ge K_1$ for every forced $t$. Then:

- a pair given to a paid point $u$ has a forced other end $t$ (or is $(u,u)$ with $u$ forced), so its factor $q^{k_uk_t}$ is at most $q^{K_1k_u}$; the $e_u$ pairs of $u$ give at most $q^{e_uK_1k_u}$ (for the pairs whose other end is a tied leaf this bound is applied later, in the paragraph on tied leaves, where it comes out of the sum over the sizes of the leaf);
- by (N4), each pin $t$ of a paid point $u$ gives $(1-x_u)^{k_t}\le(1-q^{k_u})^{K_1}$; the $i_u$ pins give at most $(1-q^{k_u})^{i_uK_1}$;
- a pair given to a leaf $u$ has an other end with at least one point (or is $(u,u)$), so its factor is at most $q^{k_u}$; the $d_u$ pairs of $u$ give at most $q^{d_uk_u}$;
- the own pair of a leaf or pendant $u$ gives $x_{\alpha(u)}^{k_u}$;
- of the factors $e^{-nx_t}$ of (3) we keep those of the core points and of the points $\alpha(w)$, $w$ a pendant.

So for a good configuration $P(\mathcal E)$ is at most twice the product of

$$
\prod_{u\text{ paid}}q^{e_uK_1k_u}(1-q^{k_u})^{i_uK_1}\ \prod_{u\text{ leaf}}\big(q^{d_u}x_{\alpha(u)}\big)^{k_u}\ \prod_{w\text{ pendant}}x_{\alpha(w)}^{k_w}e^{-nx_{\alpha(w)}}\ \prod_{i=1}^{l}\Big(\prod_{t\in\Gamma_i}e^{-nx_t}\cdot q^{\sum k_tk_{t'}}\Big),
$$

where the last exponent is the sum over the pairs of the cycle $\Gamma_i$. We multiply by the number $\prod_u\binom n{k_u}$ of configurations with these sizes and sum over the sizes. The bounds above that need a good configuration ($k_t\ge K_1$ for the forced ends of the pairs given to paid points and for the pins, and the factor $2$ of (3)) have been applied to each term; after that the product no longer contains those sizes in these places. All terms are non-negative, so from here on the sizes of the points outside the core may run over all $k\ge1$ (for a capped leaf and its pendant, and for a tied leaf, we keep $k\ge K_1$).

*The pendants.* As in section 5: a pendant $w$ that is not $\alpha(u)$ for another pendant $u$ has its size only in $\binom n{k_w}x_{\alpha(w)}^{k_w}$, and $\sum_{k_w\ge1}\binom n{k_w}x_{\alpha(w)}^{k_w}\le e^{nx_{\alpha(w)}}$ cancels $e^{-nx_{\alpha(w)}}$. Remove $w$ and repeat. (The point $\alpha(w)$ may be paid, a leaf or a pendant; its own factors are not touched.) One exception: for a core point $t$ whose cost is taken from the third line of the definition (capped), with capped leaf $\ell$, we choose one forced pendant $w$ of $\ell$ and do not remove it here; pendants of $w$ are removed as described.

*A tied leaf comes first.* Let $t$ be a core point whose cost is taken from the last line of the definition, with the tied leaf $\ell$. For the pairs between $\ell$ and paid points that are given to those paid points we do **not** use the bound $q^{K_1k_u}$ of the list above, but keep the factors $q^{k_\ell k_u}$ themselves; let $m_{\ell u}$ be the number of these pairs between $\ell$ and the paid point $u$, so $\sum_um_{\ell u}=m_\ell$. Fix the sizes of all paid points. The factors that contain $k_\ell$ are then $\binom n{k_\ell}x_t^{k_\ell}$, the pairs given to $\ell$ (at most $q^{d_\ell k_\ell}$), and $\prod_uq^{m_{\ell u}k_uk_\ell}$; with

$$
\theta=q^{\,d_\ell+\sum_um_{\ell u}k_u}\ \le\ q^{\,d_\ell+m_\ell}\le\tfrac12
$$

and $y=nx_t$, the sum over $k_\ell\ge K_1$ is at most $\sum_{k\ge K_1}(\theta y)^{k}/k!=h_\theta(y)$, the function of [Lemma 89](089-capped-clusters-on-cycles.md). So $t$ is a tied index of that lemma, with a number $\theta$ that depends on the sizes of the paid points; the lemma is uniform in $\theta$, and the cycle of $t$ gets the factor $4^{K}\theta^{K_1}$ for $t$. Now

$$
\theta^{K_1}=q^{d_\ell K_1}\prod_uq^{m_{\ell u}K_1k_u}\le\tau^{d_\ell}n^{-d_\ell}\prod_uq^{m_{\ell u}K_1k_u},
$$

and the factors $q^{m_{\ell u}K_1k_u}$ are exactly the bounds that the list above gives for these pairs. So after the sum over $k_\ell$ and over the sizes of the cycle of $t$, the paid points have the same factors as if the bounds of the list had been used throughout, the cycle of $t$ has contributed at most $L^{C}$ times $4^{K}n^{-d_\ell}\le n^{\delta_t}$ for $t$ (and the factors of its other points), and nothing depends on $k_\ell$ any more. (A pendant of $\ell$ is removed before, as described; pins at $\ell$ use $k_\ell\ge K_1$, which is kept in the sum.) The sums over the paid points follow.

*The paid points.* Let $u$ be paid, $e=e_u\ge2$, $i=i_u$, and $\lambda_k=\log_{1/q}\frac1{1-q^{k}}$, so that $(1-q^{k})^{iK_1}=n^{-i\lambda_kK_1/L}\le n^{-i\lambda_k}\tau^{i\lambda_1}$ (as $L-K_1\le\log_{1/q}\tau$ and $\lambda_k\le\lambda_1$). With $nq^{eK_1}\le\tau^{e}/n^{e-1}$,

$$
\sum_{k\ge1}\binom nkq^{eK_1k}(1-q^{k})^{iK_1}\le\tau^{i\lambda_1}\sum_{k\ge1}\tau^{ek}\,n^{-(k(e-1)+i\lambda_k)} .
$$

Every exponent $k(e-1)+i\lambda_k$ is at least $\gamma_u$, and at least $k$. So the terms with $k\le\gamma_u+1$ are at most $\tau^{C}n^{-\gamma_u}$ each, and the later terms decrease geometrically from a term below $n^{-\gamma_u}$. The sum is at most $L^{C}n^{-\gamma_u}$.

*The leaves that are not treated as capped.* For a leaf $u$ of the core point $t$,

$$
\sum_{k\ge1}\binom nk\big(q^{d_u}x_t\big)^{k}\le(1+q^{d_u}x_t)^{n}\le\exp(q^{d_u}nx_t).
$$

The product over the leaves of $t$ is at most $\exp(\Theta_tnx_t)$. Together with the factor $e^{-nx_t}$ of $t$ this leaves $e^{-\rho_tnx_t}$ with $\rho_t=1-\Theta_t\in(0,1]$.

*A capped leaf.* Let $t$ be a core point with the single leaf $\ell$, capped, and $w$ the chosen forced pendant of $\ell$. The factors that contain $k_w$ or $k_\ell$ are $\binom n{k_w}x_\ell^{k_w}$, $e^{-nx_\ell}$, and $\binom n{k_\ell}(q^{d_\ell}x_t)^{k_\ell}\le\binom n{k_\ell}x_t^{k_\ell}$, with $k_w,k_\ell\ge K_1$. Write $v=nx_\ell$ and $y=nx_t\le\tau$ (the bounds for $h$ below are for $y\le\tau$, which is all that Lemma 89 needs, since $k_t\ge K_1$).

First the sum over $k_w$: $e^{-v}\sum_{k\ge K_1}\binom nkx_\ell^{k}\le e^{-v}\sum_{k\ge K_1}v^{k}/k!=:g(k_\ell)$. Always $g\le1$. If $v\le K_1/e^{2}$, the terms decrease by a factor $v/K_1\le\tfrac12$ at least, so $g\le2v^{K_1}/K_1!\le2(ev/K_1)^{K_1}$. Let $k^{*}$ be the least integer $k$ with $nq^{k}\le K_1/e^{2}$. For $k_\ell=k^{*}+j$, $j\ge0$, we get $v\le q^{j}K_1/e^{2}$ and

$$
g(k_\ell)\le2\,e^{-K_1}q^{jK_1}.
$$

Then the sum over $k_\ell$:

$$
h(y):=\sum_{k_\ell\ge K_1}\frac{y^{k_\ell}}{k_\ell!}\,g(k_\ell)\ \le\ \sum_{k\le k^{*}}\frac{y^{k}}{k!}+\frac{y^{k^{*}}}{k^{*}!}\sum_{j\ge1}2e^{-K_1}(yq^{K_1})^{j}\ \le\ 2\sum_{k\le k^{*}}\frac{y^{k}}{k!},
$$

because $yq^{K_1}\le\tau^{2}/n$. So $h(y)\le2e^{y}$; and for $y\ge k^{*}$ the terms $y^{k}/k!$ increase up to $k=k^{*}$, so $h(y)\le2(k^{*}+1)y^{k^{*}}/k^{*}!\le2(k^{*}+1)(ey/k^{*})^{k^{*}}$. This is condition (1) of [Lemma 89](089-capped-clusters-on-cycles.md). Finally $K<k^{*}\le K+c_2$ for a constant $c_2$: $nq^{K}\ge L>K_1/e^{2}$ gives $k^{*}>K$, and $nq^{K+c}<Lq^{c-1}\le K_1/e^{2}$ as soon as $q^{c-1}\le1/(2e^{2})$, because $K_1\ge L/2$. For the point $t$ the factor $e^{-nx_t}$ is thus replaced by $e^{-y}h(y)$: $t$ is a capped index of Lemma 89.

*The cycles.* What remains for the cycle $\Gamma_i$ is

$$
\sum_{(k_t)_{t\in\Gamma_i},\ k_t\ge K_1}\ \prod_{t\in\Gamma_i}\frac{n^{k_t}}{k_t!}\,\phi_t(nx_t)\cdot q^{\sum k_tk_{t'}},
$$

with $\phi_t(u)=e^{-\rho_tu}$ or, for a point with a capped leaf, $\phi_t(u)=e^{-u}h(u)$, or, for a point with a tied leaf, $\phi_t(u)=e^{-u}h_\theta(u)$. This is at most the sum of [Lemma 89](089-capped-clusters-on-cycles.md) (which has no upper limit on the sizes; without capped points it is [Lemma 87](087-cycles-of-absent-arrows.md)) with $r=|\Gamma_i|$ and $A=K-K_1$, where $K=\lfloor L-\log_{1/q}L\rfloor$. Here $0\le A\le\log_{1/q}\tau+1\le c_0\log_{1/q}L$ for a constant $c_0$, because $\tau$ is at most a power of $L$ and $\tau\ge L/q$. So the cycle contributes at most a fixed power of $L$ times the product over its points of $\rho_t^{-K}\le n^{\log_{1/q}(1/\rho_t)}$, or $4^{K}\le n^{\log_{1/q}4}$, or $4^{K}\theta^{K_1}$ (treated above), that is, of $n^{\delta_t}$ and factors that go to the paid points.

*Together.* The sum over the good configurations is at most

$$
L^{C}\cdot n^{\,\sum_{t\in R_0}\delta_t\ -\ \sum_{u\text{ paid}}\gamma_u}
$$

for a constant $C$, and the exponent of $n$ is negative by (S).

### 7. Conclusion

In (1) there are $M+1$ values of $j$ and fewer than $2^{M}$ sets $S$. For each pair, the sum over the configurations is at most $n^{-Mb}$ (bad configurations) plus one of: $\exp(Mb\omega L-p^{2M}n/2)$, $n^{-Mb}$, $2b^{M}q^{L^{2}/2}$, $L^{C}n^{-\varepsilon_S}$, where $-\varepsilon_S$ is the exponent of section 6; and the sets excluded by (E1) contribute $2q^{3L^{2}}$ in all. The largest of these is $L^{C}n^{-\varepsilon}$ with $\varepsilon$ the least $\varepsilon_S$. **Q.E.D.**

## Remarks

- **What each part means.** A cluster $P_t$ is *forced* when a point that receives arrows from all small clusters, and sends arrows into all of them except $P_t$, has nowhere to go; a fixed fraction of the points that send no arrow into $P_t$ are of this kind, so all but a few points must send an arrow into it, and it has at least about $L$ points. (The arrows *from* the small clusters matter: a large cluster that some small cluster has no arrow to cannot take such a point.) (E3) says that a large cluster cannot avoid a forced one. In the crude part, each small cluster with $k$ points can be chosen in $n^{k}$ ways, and each absent arrow between clusters with $k$ and $k'$ points costs $q^{kk'}$; the condition on $Q$ says that the cost wins by a factor $q^{L^{2}/2}$ whatever the sizes. A *pendant* is a cluster whose choices are exactly paid by the forcing of its anchor: summing $\binom nkq^{k k'}$ over $k$ gives $e^{nq^{k'}}$, and the anchor must be hit by all outside points, which has probability $e^{-nq^{k'}}$. In the sharp part the count and the cost cancel to leading order for the clusters of the core (Lemma 87). The gain comes from the *paid* clusters: with $e$ absent arrows to forced clusters, each point of such a cluster costs $n\cdot q^{eK_1}\approx n^{-(e-1)}$. A *leaf* is a cluster with a single absent arrow to a core cluster $t$. Summing over its sizes would cancel the forcing of $t$ completely, as for a pendant, and then nothing would hold the size of $t$. But if the leaf has $d$ further absent arrows, each of its points costs at least $q^{d}$ more, and only the fraction $q^{d}$ of the forcing is cancelled. A core cluster forced with weight $\rho=1-\Theta$ is counted $\rho^{-K}\approx n^{\log_{1/q}(1/\rho)}$ times more often; that is the cost $\delta_t$. If the leaf is forced, its own size (at least about $L$) gives another limit, as soon as its points are tied to something by a further absent arrow: its at least $K_1$ points must be found among the points that the core cluster misses, each at a price, and the cost is at most $4^{K}$ (a *tied* leaf; the absent arrows to paid clusters count for the paid clusters as well). If instead a second forced cluster hangs on the leaf (a *chain*), there is a similar limit: the second cluster needs about $L$ points among those that the leaf misses, so the leaf cannot be large, and the cost is at most $4^{K}$ whatever $d$ is ([Lemma 89](089-capped-clusters-on-cycles.md)). A *pin* is a forced cluster $P_t$ with an arrow to a paid cluster $P_u$: all of its about $L$ points must send an arrow into $P_u$. If $P_u$ is a single point this has probability $p^{|P_t|}$, a further factor $1/n$ for $p=\tfrac12$; if $P_u$ has $k$ points, it is $(1-q^{k})^{|P_t|}$. The gain $\gamma_u$ is the best that the two effects give together over all $k$.
- **Why the sizes need a gap.** With a single threshold, a cluster just above it could be confined by a forced cluster (through an absent arrow) to a set of about $L$ points, and the count of the forced cluster would not be paid. With the gap, (E3) excludes this: a cluster with more than $B'$ points cannot be confined to the few points that a forced cluster misses.
- **The central point may be small.** $S$ ranges over all proper subsets of $V$. If the central point is in $S$, then (E2) excludes $S$ unless some large point has arrows to all small points.
- **What it settles.** For frames with at most five points the criterion (for $p=\tfrac12$) holds for 3 (three points), 72 (four points) and 2771 (five points) classes; all of them were already known to be absent, by other theorems. For six points it holds for 286,769 of the 291,225 absent classes; **306 of these are settled by no other theorem** (status CRITERION). Of the 306, 101 need no leaves and are absent for every $p$. Without tied leaves 286 would be settled; of those, 175 without pins and 235 without capped leaves. Eighteen of the 306 were known before to be absent at almost all sizes ([Theorem 71](071-almost-absent.md)).
- **Example: class 1357295** (absent arrows 15 25 32 35 42 43 45 52 53 54 55). Of the 63 sets $S$, 48 are excluded by (E1), 7 by (E2) and 6 by (E3). $S=\{y_2,y_3,y_4,y_5\}$ (the central point and the host $y_1$ large) is sharply bounded without leaves: $R=\{y_2,y_3,y_4\}$ is one cycle of absent arrows (32, 43, 42), and $y_5$ is paid, with six absent arrows to and from it. $S=\{y_1,\dots,y_5\}$ is crudely bounded with the host $y_1$ as a pendant of $y_5$ (absent arrow 15).
- **Example with a leaf: class 1416431** (absent arrows 15 24 25 34 35 43 45 52 53 54 55), $p=\tfrac12$, $S=\{y_2,y_3,y_4,y_5\}$. The forced points are $y_2,y_3,y_4$. The core is the pair $y_3,y_4$ (no arrows between them). $y_2$ has the single absent arrow 24 to the core: it is a leaf of $y_4$. Give it the pair 25, so $\Theta_{y_4}=\tfrac12$ and $\delta_{y_4}=1$. $y_5$ is paid with the five pairs 52, 35, 53, 45, 54 and has no pins; $\gamma_{y_5}=4$. The bound is $n^{-3}$ up to powers of $\log n$; the numerical evaluation of the sum falls like $n^{-3.1}$.
- **Example with a chain and pins: class 3600239** (absent arrows 15 23 33 42 45 53 54 55), $p=\tfrac12$, $S=\{y_2,y_3,y_4,y_5\}$. The forced points are $y_2,y_3,y_4$. The core is $y_3$ (no loop). $y_2$ is a leaf of $y_3$ (absent arrow 23) and $y_4$ is a pendant of $y_2$ (absent arrow 42), so $y_2$ is capped and $\delta_{y_3}=2$. $y_5$ is paid with the three pairs 45, 54, 53, and has the two pins $y_2$ and $y_3$ (arrows 25 and 35): $\gamma_{y_5}=\min_k(2k+2\log_2\frac1{1-2^{-k}})=4$, at $k=1$. The bound is $n^{-2}$ up to powers of $\log n$. The chain alone is frame 221, which is present; the hosted point, which must receive an arrow from every point of two of its clusters and has no arrows to or from the others, makes the frame absent.
- **Example with a tied leaf: class 7731055** (absent arrows 15 23 32 43 45 54 55), $p=\tfrac12$, $S=\{y_2,y_3,y_4,y_5\}$. The forced points are $y_2,y_3,y_4$; the core is the pair $y_2,y_3$ (no arrows between them); $y_4$ is a leaf of $y_3$ (absent arrow 43). The pairs 45 and 54 are given to the paid point $y_5$, which also has the pins $y_2,y_3$ (arrows 25, 35): $\gamma_{y_5}=\min_k(k+2\log_2\frac1{1-2^{-k}})=2.83$, at $k=2$. The leaf $y_4$ has $d=0$ and $m=2$: it is tied, and $\delta_{y_3}=2$. The bound is $n^{-0.83}$ up to powers of $\log n$; the numerical evaluation of the sum falls like $n^{-1.3}$ between $n=2^{12}$ and $2^{24}$ and like $n^{-0.8}$ between $2^{24}$ and $2^{32}$. Without the tied leaf the pairs 45, 54 would have to be divided between $y_4$ and $y_5$, and neither division works.
- **Example where arrows from small clusters matter: class 18216815** (absent arrows 15 23 32 43 45 52 53 54), $S=\{y_3,y_5\}$. The large points are the central point, $y_1$, $y_2$, $y_4$, and their patterns are all four subsets of $S$. But $y_3\not\to y_2$ and $y_5\not\to y_4$, so $G^{*}$ is the central point and $y_1$, and $\Pi^{*}_S=\{S,\{y_3\}\}$. Hence $S\setminus\{y_3\}=\{y_5\}\notin\Pi^{*}_S$: $y_3$ is forced. As $y_2\not\to y_3$, the set is excluded by (E3).
- **What it does not settle.** For 43 of the six-point classes that remain unsettled, a numerical evaluation of the first-moment sum falls with $n$ ([six-point-frames.md](../six-point-frames.md)), in most cases slowly. In about half of them gain and cost are *equal*: a chain with cost $\log_24=2$ and a paid point with $\gamma=2$. The true cost of a chain is $e^{K\Phi_1(x)}$ at the position $x$ that $n$ allows, between about $n^{1.83}$ and $n^{2}$ for $p=\tfrac12$, so these frames would need the exact sum, and some of them may oscillate. In most of the others two clusters are not forced singly but jointly (their sizes must add up to about $L$); a rule for that in the crude part settled three classes and was left out.
- **Consistency with the other theorems.** The criterion holds for no frame with at most six points that another theorem shows to be present or oscillating (604 classes); this is a test in `CentralFramesTest`. No such frame was found either among random frames with seven and eight points (for the version without leaves: 400,000 of each size, checked by the second session; with leaves: 300,000 of each size; for the versions with pins, capped and tied leaves: 200,000 to 300,000 of each size).
- **The central point is not used.** The proof nowhere uses that $\mathcal F$ has a central point; the theorem holds for any finite frame.
- **Dependence on $p$.** Only (S) involves $p$, and only when there are leaves (pins increase the gains, which are positive without them). Without leaves the hypothesis does not involve $p$, so a frame that satisfies it is absent for every $p$. The classification in this repository is for $p=\tfrac12$.
- *Checked by a second AI session, not reviewed by a person.* The first version of the theorem had a sharp part without leaves and pendants (the simplest case above). That session recomputed the proof, wrote the criterion a second time from the statement (it agrees with `CentralFrames.criterionRule` on 666,000 sets $S$), and searched small random frames for partitions; it found no error and asked for the justifications that are now in sections 1, 3 and 5. The sharp part with roles was checked by a further session in the same way (own implementation with exact arithmetic for (S), no mismatch on about a million sets $S$; no conflict with a presence rule on all classes up to six points and 300,000 random frames each with seven and eight points); it found no error either. The classifier compares the two sides of (S) in floating point with a tolerance; at these sizes an exact tie cannot be misjudged. The set $G^{*}$ in the definition of forced points, the pins and the capped leaves (Lemma 89) were added after that and checked by a third session, and the tied leaves by a fourth, in the same way: no error; its own implementation agrees with the classifier on every set $S$ of every class with up to six points (18 million sets) and of some 27,000 random frames with six to eight points; and the criterion holds for no frame that satisfies a presence rule among 300,000 random frames each with seven and eight points.
