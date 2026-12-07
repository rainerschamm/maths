# Theorem 189: A gadget of $3\log_2k+17$ points suffices, one of fewer than about $\log_2k$ does not; $2^{k^2-4k\log_2k-O(k)}$ axiom classes

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. Sharpens [Theorem 181](181-a-gadget-and-a-random-block.md) (the gadget had $24\log_2k$ points) and shows that its construction fails below $\log_2k$ points. [Index and notation](README.md).*

Notation as in [Theorem 181](181-a-gadget-and-a-random-block.md): logarithms are to base $2$; $\mathcal W(\mathcal F,n)$ is the set of frames on the non-central points $V\cup W$, $|V|=m$, $|W|=n$, $k=m+n$, whose restriction to $V$ is $\mathcal F$, with no arrow from $V$ to $W$ and arbitrary arrows from the points of $W$ ($2^{nk}$ frames); $N(v)$ is the set of points of $V$ that $v$ has no arrow to. Simple frames are axiom frames for every $p$ (Theorem 175(a)).

**Theorem 189.** (a) For every $m\ge1$ there is a simple frame $\mathcal F^{*}_m$ with $m$ non-central points in which $|N(v)|\ge m-3$ for every $v$.

(b) Let $k\ge2^{16}$, $m=\lceil3\log k\rceil+17$, $n=k-m$, and let $\mathcal F$ be a simple frame with $m$ non-central points and $|N(v)|\ge m-3$ for every $v$. Then at least $(1-k^{-3})\,2^{nk}$ frames of $\mathcal W(\mathcal F,n)$ are simple.

(c) Let $m\ge1$ and $n\ge4$ with $2^{m}\cdot16\log n\le n$, and let $\mathcal F$ be *any* frame with $m$ non-central points. Then all but at most $2^{nk}\cdot2/n$ frames of $\mathcal W(\mathcal F,n)$ have a proper congruence whose quotient has no sink. So they are not axiom frames, for any $p$. The condition holds for $m\le\log k-\log\log k-5$.

(d) Hence, for every fixed $0<p<1$ and $k\ge2^{16}$, the number $N_k$ of axiom classes with $k$ non-central points satisfies

$$
\log N_k\ \ge\ k\big(k-\lceil3\log k\rceil-17\big)-1-\log k!\ \ge\ k^{2}-4k\log k-18k ,
$$

against $\log N_k\le k^{2}-k\log k+O(k)$ ([Theorem 172](172-almost-no-frame-is-an-axiom-frame.md)).

In words: a simple gadget that the random points do not see makes almost every frame of the family simple once it has $\lceil3\log k\rceil+17$ points (and misses enough), and almost every frame of the family fails to be an axiom frame while the gadget has at most $\log k-\log\log k-5$ points.

## Proof of (a)

As in Theorem 181(a), build $\mathcal F^{*}_m$ in the family $T_m$ of Theorem 175(d): for $m\le4$ take any member of $T_m$; otherwise the frame on $y_1,\dots,y_4$ is any member of $T_4$, and for $j\ge4$ the point $y_{j+1}$ is added with a pair $(O,\ell)$ that is not a twin and has $|O|\ge j-2$. There are $2\big(1+j+\binom j2\big)=j^{2}+j+2$ pairs with $|O|\ge j-2$, and at most $3j$ of them are twins; $j^{2}+j+2>3j$. The frame is simple by Theorem 175(b). Every point misses every later point, and $y_i$ misses its set $O$: for $i\ge5$, $|N(y_i)|\ge(m-i)+(i-1)-2=m-3$; for $2\le i\le4$, $|N(y_i)|\ge(m-i)+1\ge m-3$; and $|N(y_1)|=m$.

## Proof of (b)

Take a uniform random $\mathcal G\in\mathcal W(\mathcal F,n)$. As in the proof of Theorem 181(b): $\mathcal G$ has no sink; the restriction $\theta'$ of a congruence $\theta$ to $V\cup\{x\}$ is a congruence of $\mathcal F$; if $\theta'$ has one block, so has $\theta$; and otherwise $\theta$ has the blocks $A=\{x\}\cup A_W$, the mixed blocks $M_v=\{v\}\cup W_v$ and pure blocks in $W$, with the conditions (R1) to (R3) there. Let $Q$ be the set of points that are pure blocks on their own, $D=W\setminus Q$, $d=|D|\ge1$, $S=\{u\in V:W_u=\emptyset\}$, $U=V\setminus S$, $\sigma=|S|+|Q|$. Let $d_P$ be the number of points in pure blocks with at least two points (the *larger* pure blocks) and $b$ the number of these blocks; $b\le d_P/2$. Put $K=\log k+14$.

**Regime 1: $\sigma\ge K$.** As in Theorem 181, the points of $A_W$ and of the mixed blocks have $\sigma$ arrows fixed, and every point of a larger pure block other than its least point has $\sigma$ arrows equal to those of the least point. So $P(\theta\text{ is a congruence})\le2^{-\sigma(d-b)}$.

The number of $\theta$ with given $d,d_P,b$ is at most

$$
\binom nd\binom d{d_P}(m+1)^{d-d_P}\binom{d_P}b\,b^{\,d_P-b}\ \le\ \binom nd\,4^{d}\,k^{\,d-b} :
$$

choose $D$; choose which of its points are in larger pure blocks; give each other point one of the $m+1$ labels $A$ or $v\in V$; choose the least points of the $b$ blocks and assign each other point to a block. ($m+1\le k$ and $b\le d\le k$.) So the $\theta$ with given $d,d_P,b$ contribute at most $\binom nd4^{d}(k2^{-\sigma_0})^{d-b}$, where $\sigma_0$ is a lower bound for $\sigma$ over these $\theta$ (below: $K$, or $k/2$); write $\sigma$ for it. As $k2^{-\sigma}\le k2^{-K}=2^{-14}$ and $d-b\ge d/2$, this is at most $\binom nd4^{d}(k2^{-\sigma})^{d/2}$, and there are at most $(d+1)^{2}$ pairs $(d_P,b)$.

- *$d\le k/4$.* Then $\sigma\ge(m-d)+(n-d)\ge k/2$ (at most $d$ points of $V$ have $W_u\ne\emptyset$, and $|Q|=n-d$). With $\binom nd\le k^{d}$ the contribution is at most $(d+1)^{2}\big(4k^{3/2}2^{-k/4}\big)^{d}$.
- *$d>k/4$.* Then $\binom nd\le2^{n}<16^{d}$, and the contribution is at most $(d+1)^{2}\big(64\cdot2^{-7}\big)^{d}=(d+1)^{2}2^{-d}$.

Summed over $d$, regime 1 contributes at most $2^{-k/8}$ for $k\ge2^{16}$.

**Regime 2: $\sigma<K$.** Then $|U|>m-K\ge2\log k+3$. Let $B\ge|U|>2\log k+3$ be the number of points in mixed blocks and $\Pi=d_P$. By (R2) a point of $W_v$ has no arrow to the at least $m-3$ points of $N(v)$ and none to the $\Pi$ points of the larger pure blocks, and these conditions concern different arrows for different points. So $P(\theta\text{ is a congruence})\le2^{-B(m-3)-B\Pi}$.

$\theta$ is determined by $Q$, the points of the mixed blocks with their points $v$, and the points of the larger pure blocks with their division; $A_W$ is the rest. With $|Q|=q$ there are at most $k^{q}(km)^{B}(k\Pi)^{\Pi}\le k^{q}(km)^{B}k^{2\Pi}$ of them. So regime 2 contributes at most

$$
\sum_{q<K}k^{q}\ \sum_{B\ge2\log k+3}\big(km2^{-(m-3)}\big)^{B}\ \sum_{\Pi\ge0}\big(k^{2}2^{-B}\big)^{\Pi}\ \le\ 2k^{K}\cdot2k^{-(2\log k+3)}\cdot\frac87\ \le\ 5\,k^{\,11-\log k}\ \le\ 5k^{-5},
$$

because $km2^{-(m-3)}\le8km\,2^{-3\log k-17}=m\,k^{-2}2^{-14}\le k^{-1}$ and $k^{2}2^{-B}\le\frac18$.

So $\mathcal G$ has a proper congruence with probability at most $2^{-k/8}+5k^{-5}\le k^{-3}$, and it has no sink.

## Proof of (c)

For $a\in\{0,1\}^{V}$ let the *cell* $C_a$ be the set of $w\in W$ with $w\to v$ exactly for the $v$ with $a_v=1$. The cells are determined by the arrows from $W$ to $V$. $|C_a|$ is binomial with mean $\mu=n2^{-m}\ge16\log n$, so $|C_a|<\mu/2$ with probability at most $e^{-\mu/8}\le n^{-2.8}$, and all $2^{m}\le n$ cells have at least $8\log n$ points outside an event of probability $n^{-1.8}$. The arrows among the points of $W$ are independent of the cells. Given the cells, a point $w\in W$ has no arrow into a given cell with probability at most $2^{-8\log n}=n^{-8}$ (if $w$ is in the cell, its loop is one of the arrows). So outside an event of probability $n^{-6}$ every point of $W$ has an arrow into every cell.

On these events the division into $\{x\}$, the sets $\{v\}$ ($v\in V$) and the cells is a congruence (Proposition 167(b)): $x$ has an arrow into every block; a single point is trivially "all or none"; the points of a cell $C_a$ all have an arrow to $v$, or none has, according to $a_v$; and they all have an arrow into every cell. It has $1+m+2^{m}$ blocks, at least two and fewer than $1+m+n$, so it is proper. Its quotient has no sink: no point $v$ has an arrow into a cell, so no cell is a sink ($m\ge1$); and the cell $C_a$ with $a_v=0$ has no arrow to $v$, so $\{v\}$ is not a sink. A frame without a sink is absent for every $p$ ([Theorem 99](099-frames-without-a-sink.md)), so $\mathcal G$ has an absent proper image and is not an axiom frame (Proposition 167(d)). The exceptional probability is at most $n^{-1.8}+n^{-6}\le2/n$.

If $m\le\log k-\log\log k-5$, then $n\ge k/2$ and $2^{m}\le k/(32\log k)\le n/(16\log n)$.

## Proof of (d)

By (a) and (b), at least $2^{nk-1}$ labelled frames with $k$ non-central points are simple, hence axiom frames; a class has at most $k!$ labelled frames; $km\le3k\log k+18k$ and $\log k!\le k\log k-k$. **Q.E.D.**

## Remarks

- **Where the improvement over Theorem 181 comes from.** (i) The gadget: every point misses all but at most three points, instead of a quarter of them, so a point of $W$ that shares a block with a gadget point must lack $m-3$ arrows. (ii) The count of congruences in regime 1 uses that a block of $p$ points costs $p-1$ agreements and has $p-1$ points to assign, and that $\sigma\ge k/2$ when few points are involved; this lowers the threshold $K$ from $6\log k$ to $\log k+14$. (iii) Regime 2 then needs $m-K\ge2\log k+3$.
- **The gap.** Between about $\log k$ and $3\log k$ gadget points the behaviour of the family is not determined here. The construction of (c) needs every cell to be seen by every point; with $m$ slightly above $\log k$ the cells are too small. The second-order term of $\log N_k$ itself is between $-4k\log k$ and $-k\log k$. (c) is a statement about the method, not an upper bound on a count: the argument "almost every member of the family is simple" cannot work with $m\le\log k-\log\log k-5$, so it cannot give a lower bound better than about $k^{2}-2k\log k+k\log\log k$ (the cost $mk$ of the gadget plus $\log k!$). A share of at most $2/n$ of the members could still be axiom frames.
- **The condition $k\ge2^{16}$ is a convenience.** The sums of (b) are very slack: with the same $m$ and $K$ they are below $2^{-100}$ already at $k=2^{8}$ (computed by the referee).
- *Checks.* `scripts/thm188_189_check.py` builds $\mathcal F^{*}_m$ for $m\le9$ (least miss set at least $m-3$; simple for $m\le7$ by brute force), evaluates the sums of (b) at $k=2^{16},2^{20},2^{40}$, and tests (c) on random frames with small gadgets (all cells present and seen by every point in 195 of 200 frames with $m=2$, $n=80$, and in 100 of 100 with $m=3$, $n=200$).
- Checked by a second AI session, not reviewed by a person. Correct: (a) (the count $j^{2}+j+2$, the miss sets), every inequality of (b) (the probability and the count in both regimes, the sums; against the exact number of congruences on small cases the count used is never exceeded, largest ratio $0.17$), (c) for any $\mathcal F$ (Chernoff, independence, every pair of blocks, properness, no sink), and (d). Independently: its own gadgets for $m\le11$ were all simple with least miss set $m-3$; whenever all cells occur and every point sees every cell the cell division was a proper congruence with a sink-free quotient, in thousands of random frames (including parameters satisfying the hypothesis of (c): $m=1,n=256$ and $m=2,n=1024$); the share of simple frames grows with the gadget (33, 59, 184, 238, 254 of 300 for $m=1,\dots,5$, $n=4$). Its corrections (a subscript in the regime-2 sum, the wording of the title and of the gap remark, which claimed an upper bound on a count) are made.
