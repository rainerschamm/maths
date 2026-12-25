# Theorem 199: The share of the simple frames is $3^{-k}$ up to $2^{o(k)}$; the share of the axiom frames is at least $3^{-k-o(k)}$

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. From the question of the true exponent of the simple frames ([Proposition 198](198-an-upper-bound-for-the-simple-frames.md), remarks). Replaces the bounds $2^{k^2-7.82k}$ ([Theorem 195](195-two-layers-of-special-points.md)) and $\frac43k(k-1)2^{k^2-1.415k}$ (Proposition 198). [Index and notation](README.md).*

Throughout, a frame has a central point $x$ and a set $V$ of $k$ non-central points; logarithms are to base 2. Congruences are as in [Proposition 167](167-congruences-and-images.md): a division into blocks, with $A$ the block of $x$, is a congruence iff (i) every point of $A$ has an arrow into every non-central block and (ii) for any two non-central blocks $B,B'$ (equal or not), either every point of $B$ has an arrow into $B'$ or none has. It is proper if it has at least two blocks and fewer blocks than the frame has points. A frame is **simple** if it has no sink and no proper congruence; simple frames are axiom frames for every $p$ ([Theorem 175](175-one-point-extensions.md)(a)). A simple frame with $k\ge2$ has exactly one non-central point $z$ without arrows to non-central points ([Theorem 197](197-axiom-frames-that-are-not-simple.md), "The point $z$"). A point *misses* a set if it has no arrow to a point of the set (a loop counts as an arrow). $S_k$ is the number of labelled simple frames with $k$ non-central points.

**Theorem 199.** (a) Let $\mathcal F$ be a simple frame with $k$ non-central points and $m\ge1$ with $k-m>2^m$. Then there are distinct points $w_1,\dots,w_{m+1}$, with $w_1=z$, such that for $j=1,\dots,m$ the point $w_{j+1}$ misses a non-empty *cell of level $j$*: a set of all the points of $V\setminus\{w_1,\dots,w_j\}$ that have the same arrows to $w_1,\dots,w_j$.

(b) For $m\ge1$ and $k-m>2^m$,

$$S_k\ \le\ k^{m+1}\,2^{m(m+1)/2}\left(\frac{2+4^{-m}}3\right)^{k-m-1}2^{k(k-1)} ,$$

and so $S_k\le2^{\,k^2-k\log3+\log^2k}$ for large $k$.

(c) For large $k$, $S_k\ge2^{\,k^2-k\log3-k/(4\log k)}$. (*Added later:* for every $k\ge2^{38}$, [Lemma 201](201-an-explicit-bound-for-near-kernels.md).)

(d) Hence $\log S_k=k^2-k\log3+O(k/\log k)$: the share of the simple frames among the $2^{k^2}$ labelled frames is $3^{-k}2^{O(k/\log k)}$. The share of the axiom frames among the labelled frames is at least $3^{-k}2^{-k/(4\log k)}$ for large $k$ and every $p$, and the number $N_k$ of axiom classes satisfies

$$\log N_k\ \ge\ k^2-k\log k-(\log3-\log e)k-o(k),\qquad\log3-\log e=0.1423\ldots$$

In words. The point $z$ divides the other points into those that see it and those that miss it. If nothing else were special, these two sets and $\{z\}$ would be a congruence; so some point $w_2$ misses one of the two sets. Then $z$ and $w_2$ divide the other points into four cells, and some point $w_3$ misses one of them; and so on. The cheapest way is to miss a cell inside the cell missed before. A point then lies in the $j$ nested missed cells with probability $4^{-j}$ instead of $2^{-j}$, and the count of the arrows gives the factor $\frac12+\frac14\big(\frac12+\frac14(\dots)\big)=\frac23$ for each point, beside the factor $\frac12$ for the arrows of $z$. Conversely the chain can be used as a construction, in place of the gadget of six points of Theorem 195, which cost $6k$ arrows.

## Proof of (a)

By induction on $j$ we find $w_{j+1}$, given distinct $w_1=z,w_2,\dots,w_j$ ($1\le j\le m$). Divide the points into $\{x\}$, the sets $\{w_i\}$ ($i\le j$) and the non-empty cells of level $j$. There are $k-j>2^j$ points in at most $2^j$ cells, so some cell has two points: the division has fewer blocks than the frame has points, and at least two blocks. It is proper, so it is not a congruence of $\mathcal F$. Condition (i) holds, since $A=\{x\}$. So (ii) fails for some non-central blocks $B,B'$: $B$ has a point with an arrow into $B'$ and a point $u$ without. Then $B$ has two points, so $B$ is a cell; and $B'$ is not a set $\{w_i\}$, because the points of a cell have the same arrows to $w_i$. So $B'$ is a non-empty cell, and $u$ misses it. Put $w_{j+1}=u$; it is not one of $w_1,\dots,w_j$, since it lies in a cell. **Q.E.D.**

## Proof of (b)

**The weight lemma.** For $j=1,\dots,m$ let $q_j\in\{0,1\}^j$. For $s\in\{0,1\}^m$ let $c(s)$ be the number of $j$ such that $q_j$ is the initial segment of $s$ of length $j$. Then

$$2^{-m}\sum_{s\in\{0,1\}^m}2^{-c(s)}\ \le\ 1-\sum_{i=1}^m4^{-i}=\frac{2+4^{-m}}3 ,$$

with equality if each $q_j$ is an initial segment of $q_{j+1}$.

*Proof.* More generally let $d\ge0$, let $J\subseteq\{1,\dots,d\}$ have the elements $j_1<\dots<j_r$, and for $j\in J$ let $S_j$ be a subcube of $\{0,1\}^d$ given by the first $j$ coordinates ($2^{d-j}$ points). With $c(s)=|\{j\in J:s\in S_j\}|$ and $\Lambda=\sum_s(1-2^{-c(s)})$ we claim

$$\Lambda\ \ge\ \ell_d(J):=\sum_{i=1}^r2^{\,d-j_i-i} .$$

Induction on $r$; $r=0$ is trivial. Let $r\ge1$. The $2^{j_1}$ subcubes given by the first $j_1$ coordinates (the *slabs*) divide the cube, $S_{j_1}$ is one of them, and each $S_j$, $j\in J'=J\setminus\{j_1\}$, lies in exactly one slab. For a slab $\sigma$ let $J_\sigma$ be the set of the $j\in J'$ with $S_j\subseteq\sigma$, $c'(s)$ the number of $j\in J'$ with $s\in S_j$, and $\Lambda_\sigma=\sum_{s\in\sigma}(1-2^{-c'(s)})$. A slab is a cube of dimension $d-j_1$ in which the sets $S_j$, $j\in J_\sigma$, are given by the first $j-j_1$ coordinates, so by induction $\Lambda_\sigma\ge\sum_{j\in J_\sigma}2^{\,d-j-\rho_\sigma(j)}$, where $\rho_\sigma(j)$ is the rank of $j$ in $J_\sigma$. This rank is at most the rank $\rho'(j)$ of $j$ in $J'$. For $s\in S_{j_1}$, $1-2^{-c(s)}=\frac12+\frac12(1-2^{-c'(s)})$; for the other $s$, $c=c'$. So

$$\Lambda=\tfrac12|S_{j_1}|+\tfrac12\Lambda_{S_{j_1}}+\sum_{\sigma\ne S_{j_1}}\Lambda_\sigma\ \ge\ 2^{d-j_1-1}+\tfrac12\sum_{j\in J'}2^{\,d-j-\rho'(j)}=\ell_d(J),$$

as the rank of $j\in J'$ in $J$ is $\rho'(j)+1$. With $d=m$ and $J=\{1,\dots,m\}$: $\ell_m(J)=\sum_i2^{m-2i}$, which is the inequality. If the $q_j$ are nested, exactly $2^{m-i}$ points have $c(s)\ge i$, and $\Lambda=\sum_i2^{m-i}(2^{-(i-1)}-2^{-i})=\ell_m(J)$. **Q.E.D. (lemma)**

**The count.** Fix distinct points $w_1,\dots,w_{m+1}$ of $V=\{1,\dots,k\}$ and $q_j\in\{0,1\}^j$ ($j\le m$). Consider the $2^{k(k-1)}$ labelled frames in which $w_1$ has no arrows to non-central points, and in such a frame the event $E$: for every $j\le m$, $w_{j+1}$ misses every point $u\in U:=V\setminus\{w_1,\dots,w_{m+1}\}$ that has the arrows $q_j$ to $w_1,\dots,w_j$ (that is, $u\to w_i$ iff $q_j(i)=1$). For one $u\in U$ this is a condition on the $2m$ arrows $u\to w_i$ ($i\le m$) and $w_{j+1}\to u$ ($j\le m$): if $s\in\{0,1\}^m$ is the vector of the arrows $u\to w_i$, the $c(s)$ arrows $w_{j+1}\to u$ with $q_j$ an initial segment of $s$ must be absent. These $2m$ arrows are different arrows, none of them leaves $w_1$, and for different $u$ they are different. So $E$ holds in a share of exactly $\big(2^{-m}\sum_s2^{-c(s)}\big)^{k-m-1}$ of the frames, which is at most $\big(\frac{2+4^{-m}}3\big)^{k-m-1}$ by the lemma.

By (a) every simple frame lies in $E$ for some choice of the points and of the $q_j$: take the points of (a) and for $q_j$ the arrows of the missed cell of level $j$; the points of $U$ with the arrows $q_j$ lie in that cell. (The cell may also contain some of $w_{j+2},\dots,w_{m+1}$; $E$ asks only for the points of $U$, which is all the upper bound needs.) There are at most $k^{m+1}$ choices of the points and $\prod_{j\le m}2^j=2^{m(m+1)/2}$ of the $q_j$. This gives the first bound.

For the second take $m=\lceil\frac12\log k\rceil$ (then $2^m\le2\sqrt k<k-m$ for $k\ge9$). $4^{-m}\le1/k$, so $\big(\frac{2+4^{-m}}3\big)^{k-m-1}\le(\frac23)^{k-m-1}(1+\frac1{2k})^k\le(\frac23)^k(\frac32)^{m+1}e^{1/2}$, and $2^{k(k-1)}(\frac23)^k=2^{k^2-k\log3}$. The other factors are $k^{m+1}2^{m(m+1)/2}(\frac32)^{m+1}e^{1/2}=2^{\frac58\log^2k+O(\log k)}\le2^{\log^2k}$ for large $k$. **Q.E.D.**

## The family of (c)

Fix distinct points $u_1,\dots,u_s$ of $V$, the *special* points, and $2\le h<s$. The points $u_1,\dots,u_h$ are the *coordinates*; $W_0=V\setminus\{u_1,\dots,u_s\}$, $n_0=|W_0|=k-s$. The *pattern* of $w\in W_0$ is the vector in $\{0,1\}^h$ of its arrows to the coordinates. Fix distinct vectors $c_{h+2},\dots,c_s\in\{0,1\}^h$ with $c_j(1)=0$ and $c_j(2)=1$ (so $s-h-1\le2^{h-2}$). For a frame define the sets $C_2,\dots,C_s\subseteq W_0$:

- $C_j$, $2\le j\le h+1$ (the *chain*): the points of $W_0$ without arrows to $u_1,\dots,u_{j-1}$. So $C_2\supseteq C_3\supseteq\dots\supseteq C_{h+1}$, and $C_2$ is the set of the points of $W_0$ that miss $u_1$.
- $C_j$, $h+2\le j\le s$ (the *second layer*): the points of $W_0$ with the pattern $c_j$. These sets are pairwise disjoint, they lie in $C_2$, and they are disjoint from $C_3$.

Put $X_j=\{u_1,\dots,u_j\}$ for $2\le j\le h+1$ and $X_j=\{u_1,u_2,u_j\}$ for $j\ge h+2$. Let $\mathcal B$ be the set of frames with

- (F0) $u_1$ has no arrows to non-central points, and every other special point has an arrow to $u_1$;
- (E2) for $2\le j\le s$, $u_j$ misses $C_j$;
- (E3) for $2\le j\le s$, $C_j\ne\emptyset$, and every point of $V\setminus X_j$ has an arrow into $C_j$;
- (E4) there is no non-empty set $B'\subseteq C_2$ such that no point of $B'$ has an arrow to a point of $B'$, and every point of $C_2\setminus B'$ that receives an arrow from $B'$ has an arrow into $B'$.

**Lemma A.** *In a frame of $\mathcal B$ every proper congruence has every special point as a block on its own. A frame of $\mathcal B$ has no sink.*

*Proof.* No sink: $u_1$ has no arrow to a non-central point. Let $\theta$ be a proper congruence, $A$ the block of $x$.

*$\{u_1\}$ is a block.* $u_1\notin A$: by (i) a point of $A$ has an arrow into every non-central block, there is one ($\theta$ has two blocks), and $u_1$ has no arrows. Let $B$ be the block of $u_1$ and $B'=B\setminus\{u_1\}$; suppose $B'\ne\emptyset$. By (ii) no point of $B$ has an arrow into a non-central block, since $u_1$ has none. In particular no point of $B'$ has an arrow to $u_1$ or to a point of $B'$. So no point of $B'$ is special (F0), and $B'\subseteq C_2$. Let $u\in C_2\setminus B'$ receive an arrow from $B'$. Then the block of $u$ is not non-central, so $u\in A$, and by (i) $u$ has an arrow into $B$; it has none to $u_1$ ($u\in C_2$), so it has one into $B'$. This contradicts (E4).

*The step.* Let $T$ be a set of special points, each a block on its own, with $u_1\in T$; let $j\ge2$ with $u_j\notin T$ and $X_j\setminus\{u_j\}\subseteq T$; and suppose $C_j$ is the set of all points of $W_0$ with certain prescribed arrows and non-arrows to the points of $T$, among them no arrow to $u_1$. We show that $\{u_j\}$ is a block. Let $P$ be a block that meets $C_j$, in $c$. $P\ne A$: a point of $A$ has an arrow to $u_1$ by (i), and $c$ has none. $P$ contains no point of $T$ (those are blocks on their own, and $c\notin T$). By (ii) for the blocks $P$ and $\{t\}$, every point of $P$ has the same arrows to each $t\in T$ as $c$. So no point of $P$ has an arrow to $u_1$, hence no point of $P$ is special (F0); so $P\subseteq W_0$, and then $P\subseteq C_j$. Thus $C_j$ is a union of non-central blocks, at least one (E3). $u_j$ misses $C_j$ (E2), so $u_j\notin A$ by (i). Let $w$ be a point of the block of $u_j$. By (ii) $w$ has no arrow into any block inside $C_j$, so $w$ misses $C_j$, and $w\in X_j$ by (E3). The points of $X_j\setminus\{u_j\}$ are blocks on their own, and the block of $w$ contains $u_j$; so $w=u_j$.

*Induction.* For $2\le j\le h+1$ take $T=\{u_1,\dots,u_{j-1}\}$: $C_j$ is given by "no arrow to $u_1,\dots,u_{j-1}$", and $X_j\setminus\{u_j\}=T$. For $j\ge h+2$ take $T=\{u_1,\dots,u_h\}$: $C_j$ is given by the pattern $c_j$, with $c_j(1)=0$, and $X_j\setminus\{u_j\}=\{u_1,u_2\}\subseteq T$ as $h\ge2$. **Q.E.D.**

## Proof of (c)

**Parameters.** $K_0=\lceil\log k\rceil+14$, $h=\lceil\log(K_0\log k)\rceil+2$, $s=h+K_0$. So $K_0\log k\le2^{h-2}<2K_0\log k$, the vectors $c_j$ exist ($s-h-1=K_0-1\le2^{h-2}$), $4^h<64K_0^2\log^2k\le256\log^4k$ for large $k$, and $s=O(\log k)$.

**Configurations and weights.** A *configuration* $c$ is a choice of the arrows from the points of $W_0$ to the coordinates, that is, of a pattern for each point of $W_0$; there are $2^{n_0h}$. It determines the sets $C_j$. For a pattern $a\in\{0,1\}^h$ let $\gamma(a)$ be the number of $j$ for which a point with the pattern $a$ lies in $C_j$, and

$$\tau=2^{-h}\sum_a2^{-\gamma(a)} .$$

Let $\Omega_c$ be the set of the frames with the configuration $c$ that satisfy (F0) and (E2). The arrows fixed in $\Omega_c$ are: the $k$ arrows of $u_1$ (absent), the $s-1$ arrows from the other special points to $u_1$ (present), the $n_0h$ arrows of $c$, and the arrows from $u_j$ to $C_j$, $j\ge2$ (absent). These are different arrows (those of the last kind go from a special point other than $u_1$ to $W_0$, and for different $j$ they leave different points). Call all other arrows *free*. So

$$|\Omega_c|=2^{\,k^2-k-(s-1)-n_0h-\sum_j|C_j|},\qquad\sum_c|\Omega_c|=2^{\,k^2-k-s+1-n_0h}\prod_{w\in W_0}\sum_a2^{-\gamma(a)}=2^{\,k^2-k-s+1}\,\tau^{n_0},$$

and in a uniform random frame of $\Omega_c$ the free arrows are independent fair coins.

*The value of $\tau$.* A pattern with $a(1)=1$ has $\gamma=0$. A pattern with $a(1)=0$, $a(2)=1$ lies in $C_2$ and in no other chain set; it has $\gamma=2$ if it is one of the $K_0-1$ vectors $c_j$ and $\gamma=1$ otherwise. A pattern that begins with exactly $i\ge2$ zeros lies in $C_2,\dots,C_{i+1}$ and has $\gamma=i$. For $3\le i\le h+1$ let $N_i$ be the average of $2^{-\gamma(a)+(i-1)}$ over the patterns that begin with $i-1$ zeros. Then $N_{h+1}=1$ and $N_i=\frac12+\frac14N_{i+1}$ ($a(i)=1$: no further set; $a(i)=0$: one more set, then $N_{i+1}$). Since $N=\frac12+\frac14N$ has the solution $\frac23$ and $N_{h+1}\ge\frac23$, all $N_i\ge\frac23$. The average of $2^{-\gamma(a)+1}$ over the patterns with $a(1)=0$ is

$$N_2=\tfrac12\Big(1-\frac{K_0-1}{2^{h-2}}\cdot\tfrac12\Big)+\tfrac14N_3\ \ge\ \tfrac12-\frac1{4\log k}+\tfrac16,\qquad\tau=\tfrac12+\tfrac14N_2\ \ge\ \tfrac23-\frac1{16\log k} .$$

Also $\tau\le1$, $N_i\le1$.

**Good configurations.** Let $\mu$ be the probability measure on the configurations with $\mu(c)$ proportional to $|\Omega_c|$, that is, to $2^{-\sum_j|C_j|}=\prod_w2^{-\gamma(a_w)}$. Under $\mu$ the patterns of the points of $W_0$ are independent, each $a$ with probability $2^{-\gamma(a)}/(2^h\tau)$. Each of the following sets $R$ of patterns has probability at least $4^{-h}$: the single pattern $0^h$ ($\gamma=h$; probability $4^{-h}/\tau$); a pattern $c_j$ (probability $2^{-h-2}/\tau$); the patterns that begin with $0^{i-1}1$, $3\le i\le h$ (probability $2^{-i}2^{-(i-1)}/\tau$). And the patterns with $a(1)=0$ have probability $N_2/(4\tau)\ge\frac18$. Call $c$ *good* if

- $|C_j|\ge8\log k$ for every $j$, and $|C_j\setminus C_{j+1}|\ge8\log k$ for $2\le j\le h$;
- $|C_2|\ge n_0/16$.

Every $C_j$ contains the points with the pattern $0^h$ or with the pattern $c_j$; $C_j\setminus C_{j+1}$ ($3\le j\le h$) is the set of the points whose pattern begins with $0^{j-1}1$; $C_2\setminus C_3\supseteq C_{h+2}$. So $c$ is good as soon as the numbers of points with patterns in these $K_0+h-2$ sets $R$ and in $\{a(1)=0\}$ are at least half their means. The means are at least $n_04^{-h}\ge n_0/(256\log^4k)\ge16\log k$ for large $k$, so by Chernoff's bound ($P(X\le\frac12EX)\le e^{-EX/8}$) $c$ is not good with $\mu$-probability at most $s\,e^{-2\log k}+e^{-n_0/64}\le1/k$ for large $k$.

**The frames with a given good configuration.** Fix a good $c$ and let $\mathcal G$ be uniform in $\Omega_c$.

*(E3).* Let $j\ge2$ and $w\in V\setminus X_j$. If $w\in W_0$, its arrows to $C_j\subseteq W_0$ are free. If $w=u_i$ is special, then $i\notin\{1\}$ and its arrows to $W_0$ are free except those to $C_i$. For $j\le h+1$: $i>j$; if $i\le h+1$ then $j\le h$, $C_i\subseteq C_{j+1}$, and the arrows to $C_j\setminus C_{j+1}$ are free (at least $8\log k$, as $c$ is good); if $i\ge h+2$ then $C_i\cap C_3=\emptyset$, and the arrows to $C_j$ ($j\ge3$) or to $C_3\subseteq C_2$ ($j=2$; $C_3$ exists as $h\ge2$) are free. For $j\ge h+2$: $i\ge3$, $i\ne j$, and $C_i\cap C_j=\emptyset$. In each case at least $8\log k$ arrows from $w$ into $C_j$ are free, so $w$ misses $C_j$ with probability at most $k^{-8}$, and (E3) fails with probability at most $sk\cdot k^{-8}\le1/k$.

*(E4).* The arrows among the points of $C_2$ are free. Let $\kappa=|C_2|\ge n_0/16$. A set $B'\subseteq C_2$ of $b$ points is as in (E4) with probability $2^{-b^2}\big(1-2^{-b}(1-2^{-b})\big)^{\kappa-b}$ (its $b^2$ inner arrows are absent; for each other point $u$ of $C_2$, not both: some arrow from $B'$ to $u$, and no arrow from $u$ to $B'$). So (E4) fails with probability at most

$$E^*(\kappa)=\sum_{b=1}^{\kappa}\binom\kappa b2^{-b^2}\big(1-2^{-b}+4^{-b}\big)^{\kappa-b} .$$

$E^*(\kappa)\to0$ as $\kappa\to\infty$: for $4^b\ge\kappa$, $1-2^{-b}+4^{-b}\le(1-2^{-b})(1+2\cdot4^{-b})$ and $(1+2\cdot4^{-b})^\kappa\le e^2$, so these terms are at most $e^2$ times the terms of the expected number of kernels of a random frame of size $\kappa$ with $p=\frac12$, which is $O(1/\sqrt{\log\kappa})$ ([Theorem 1](001-no-kernels.md)); for $4^b<\kappa$ a term is at most $\kappa^b\exp(-(\kappa-b)2^{-b-1})\le\kappa^{\log\kappa}\exp(-\sqrt\kappa/4)$, and there are fewer than $\log\kappa$ such terms. So (E4) fails with probability at most $\frac18$ for large $k$.

*Congruences in which the special points are blocks.* Let $\Theta$ be the set of the divisions into at least two blocks and fewer blocks than points in which every special point is a block on its own. For $\theta\in\Theta$ let $Q$ be the set of the non-central points that are blocks on their own, $Q'=Q\setminus\{u_1,\dots,u_h\}$, $D=V\setminus Q$, $d=|D|\ge1$, and $d_P$, $b$ the numbers of points and of blocks in the non-central blocks with at least two points. Then $D\subseteq W_0$ and $\sigma:=|Q'|=k-d-h$. If $\theta$ is a congruence, every point of $A\setminus\{x\}$ has an arrow to every point of $Q'$ (i), and in a non-central block $P$ with at least two points every point other than its least point $r_P$ has arrows to exactly the points of $Q'$ that $r_P$ has arrows to (ii). These are conditions on the $\sigma$ arrows from $w$ to $Q'$ for $d-b$ points $w\in W_0$; these arrows are free (they go from $W_0$ to points that are not coordinates), and for different $w$ they are different. Conditioning on the arrows of the points $r_P$,

$$P(\theta\text{ is a congruence of }\mathcal G)\le2^{-\sigma(d-b)},$$

and the number of $\theta\in\Theta$ with given $d,d_P,b$ is at most $\binom{n_0}d\binom d{d_P}\binom{d_P}b\,b^{\,d_P-b}\le\binom kd4^dk^{d-b}$. Further $\sigma\ge s-h=K_0\ge\log k+14$ (the special points that are not coordinates), $\sigma\ge k/2$ when $d\le k/4$ (as $h\le k/4$), and $b\le d/2$. These are the facts that the computation of regime 1 in the proof of [Theorem 189](189-gadget-of-two-log-k-points.md)(b) uses (as in Theorems 194(b) and 195(b)), so for $k\ge2^{10}$

$$P(\text{some }\theta\in\Theta\text{ is a congruence of }\mathcal G)\le2^{-k/8} .$$

*Simple frames.* A frame of $\Omega_c$ with (E3) and (E4) lies in $\mathcal B$; if moreover no $\theta\in\Theta$ is a congruence of it, it has no proper congruence and no sink (Lemma A), so it is simple. For large $k$ these are at least $\big(1-\frac1k-\frac18-2^{-k/8}\big)|\Omega_c|\ge\frac12|\Omega_c|$ frames.

**The count.** The sets $\Omega_c$ are disjoint. So for large $k$

$$S_k\ \ge\ \tfrac12\sum_{c\text{ good}}|\Omega_c|\ \ge\ \tfrac12\Big(1-\frac1k\Big)2^{\,k^2-k-s+1}\tau^{n_0}\ \ge\ 2^{\,k^2-k-s-1}\Big(\frac23\Big)^{k}\Big(1-\frac3{32\log k}\Big)^{k},$$

using $\tau\ge\frac23\big(1-\frac3{32\log k}\big)$ and $n_0\le k$. As $-\log(1-y)\le1.5y$ for small $y>0$, the last factor is at least $2^{-0.15k/\log k}$, and $s+1=O(\log k)\le0.1k/\log k$ for large $k$. With $2^{k^2-k}(\frac23)^k=2^{k^2-k\log3}$ this is (c). **Q.E.D.**

## Proof of (d)

The first sentence is (b) and (c). Simple frames are axiom frames for every $p$. A class has at most $k!$ labelled frames and $\log k!=k\log k-k\log e+O(\log k)$, so $\log N_k\ge\log S_k-\log k!\ge k^2-k\log k-(\log3-\log e)k-o(k)$. **Q.E.D.**

## Remarks

- **Against the earlier bounds.** For the simple frames: $2^{k^2-7.82k}\le S_k$ (Theorem 195) and $S_k\le k2^{k^2-k}$ (one point without arrows; remarks of Theorem 195), then $S_k\le\frac43k(k-1)2^{k^2-1.415k}$ (Proposition 198, which is the case $m=1$ of (b) up to the factor), now $\log S_k=k^2-k\log3+O(k/\log k)$, $\log3=1.585$. For the axiom classes: $\log N_k\ge k^2-k\log k-7k$ (Theorem 195), now $k^2-k\log k-0.143k-o(k)$, against the upper bound $k^2-k\log k+(\log e)k+o(k)$ from the number of all classes (Theorem 172): the gap in the term of order $k$ is $\log3=1.585$ instead of $8.4$. The share of the axiom frames among the labelled frames is now between $3^{-k-o(k)}$ and $\exp(-k^{1-\delta})$ ([Theorem 196](196-the-share-of-axiom-frames-is-nearly-exponentially-small.md)).
- **Where the gadget went.** In Theorems 189 to 195 a small simple frame (the gadget) that sees none of the other points supplied the first blocks; its arrows cost $k$ for each of its points. Here the point $z$, which every simple frame has, is the only point without arrows, and (E4) makes it a block: a congruence in which the block of $z$ has more points gives a set $B'$ that is nearly a kernel of the points that miss $z$, and such sets are rare for the same reason as kernels (Theorem 1). This is the only place where the proof gives a probability that is not close to 1; so (c) holds "for large $k$" without an explicit threshold, as the bound of Theorem 1 is asymptotic. (*Added later:* [Lemma 201](201-an-explicit-bound-for-near-kernels.md) bounds $E^*(\kappa)\le\frac1{10}$ for $\kappa\ge2^{30}$ directly, and (c) holds for $k\ge2^{38}$.) Numerically $E^*(\kappa)$ is $2^{-3.4}$, $2^{-3.8}$ and $2^{-4.8}$ at $\kappa=2^{16},2^{36},2^{76}$ (the script); it oscillates, with a local maximum about every factor 2.1 in $\kappa$, and by the referee's scan it is at most $\frac18$ for every $\kappa\ge2^{14.63}$ up to $2^{400}$ (largest value $2^{-3.12}$ for $\kappa\ge2^{16}$).
- **Nested cells.** In Theorem 195 the cells missed by the chain are disjoint (see $u_1,\dots,u_{j-2}$, miss $u_{j-1}$) and the configurations are counted uniformly. Here the missed cells are nested, as in the extremal case of the weight lemma, and the configurations are counted with their weights $2^{-\sum|C_j|}$; under the weighted measure a point misses $z$ with probability about $\frac14$.
- **What (d) does not say.** The $o(k)$ terms are $O(k/\log k)$ from below and $O(\log^2k)$ from above; nothing is claimed about the true second-order term. For very large $k$ the congruences of Theorem 172 exist in almost every frame, but they do not show at the scale $2^{O(k/\log k)}$: the family of (c) excludes them by the special points.
- **The question of Theorem 197.** The simple frames are a share $3^{-k+o(k)}$ of all frames. So the axiom frames that are not simple are the majority for large $k$ if the share of the axiom frames is at least $2^{-1.58k}$, say; proved for them is only a share of $2^{-9.82k}$ (Theorem 197(c)). *Added later:* at least $2^{-(\log3+1)k-o(k)}$, [Theorem 200](200-more-axiom-frames-that-are-not-simple.md), from Theorem 197(a) inside the family of (c). The question stays open.

## Check

- [`scripts/thm199_check.py`](../scripts/thm199_check.py) (standard library): (a) for every simple frame with $k=4$ ($m=1$) and random ones with $k=5,6$ ($m=1$) and $k=7$ ($m=2$), every chain; the weight lemma for $m\le5$, all choices of the $q_j$ (largest weights $\frac34,\frac{11}{16},\frac{43}{64},\frac{171}{256},\frac{683}{1024}$, attained by the nested choices); Lemma A by brute force on random frames with (F0), (E2), (E3), (E4), $k=7,8$, $h=2$, $s=4$ (every proper congruence has the four special points as blocks on their own); the numbers of (c) at $k=2^{20},\dots,2^{1000}$ (the parameters, $\tau$, the least mean, $E^*$, the exponent; the least mean reaches $16\log k$ between $2^{20}$ and $2^{40}$). Not a test of (c) itself, which concerns sizes that cannot be enumerated.
- Checked by a second AI session, not reviewed by a person. Verdict: correct, with corrections of wording only (made). The referee went through (a), the weight lemma (the slabs, the ranks, the equality case), the count of (b), Lemma A line by line (the base case with (E4), the step for the chain and for the second layer), and (c): the fixed arrows, $\tau$, the measure $\mu$, the Chernoff step, every case of (E3), the comparison of $E^*$ with Theorem 1, the facts used by regime 1 of Theorem 189(b), and the arithmetic. Its own programs (no shared code, congruences from the definition of Proposition 167): the general weight lemma for all $d\le5$, all $J$ and all subcubes (78,184 cases, the minimum always $\ell_d(J)$); (a) on all 1,536 simple frames with $k=4$ and on random ones with $k=5,\dots,8$; Lemma A on 1,389 frames with (F0), (E2), (E3), (E4), $k=6,\dots,10$, $h=2,3$, $s=3,\dots,6$, no special point ever inside a larger block; each hypothesis is needed (without (E4): 300 of 300 frames have a congruence with a larger block of $u_1$; without (E3) 205 of 300, without (E2) 165 of 200, without (F0) 147 of 200); $\tau$ by enumeration of the patterns equal to the recursion (up to $h=12$); $E^*(\kappa)\le\frac18$ for $\kappa\ge2^{14.63}$ (scan up to $2^{400}$; the largest value above $2^{14}$ is $0.129$ at $2^{14.49}$); regime 1 at $k=2^{10},2^{12}$. Not checked beyond the text: Theorem 1 and the regime-1 computation of Theorem 189 themselves, which have their own checks.
- *Lean: partly verified (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S199a.lean`, `S199Weight`, `S199b`, `S199bAsym`, `S199LemmaA`; theorems `S199a`, `S199b`, `S199b_asym`, `S199_lemmaA`): (a), (b) with the upper bound S_k ≤ 2^{k² − k log 3 + (log k)²} for every k ≥ 2^10, and Lemma A of the proof of (c). Not verified: the rest of (c), the lower bound, and (d). No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: verified in full (25 December 2026)*, completing the line above (`Maths/Statements/S199c*.lean`, `S199d.lean`; theorems `S199c`, `S199d_log`, `S199d_share`, `S199d_classes_log`): (c) for every k ≥ 2^38, and (d) with the o(k) explicit, k/(4 log k) + (log k)/2 + log e. The proof of (c) deviates: an exact product and the binomial theorem in place of Chernoff, "good" by counts of the patterns, and a union bound over witnesses in place of regime 1 of Theorem 189. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
