# Theorem 189: A gadget of $2\log_2k+33$ points suffices, one of fewer than about $\log_2k$ does not; $2^{k^2-3k\log_2k-O(k)}$ axiom classes

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. Sharpens [Theorem 181](181-a-gadget-and-a-random-block.md) (the gadget had $24\log_2k$ points) and shows that its construction fails below $\log_2k$ points. [Index and notation](README.md).*

Notation as in [Theorem 181](181-a-gadget-and-a-random-block.md): logarithms are to base $2$; $\mathcal W(\mathcal F,n)$ is the set of frames on the non-central points $V\cup W$, $|V|=m$, $|W|=n$, $k=m+n$, whose restriction to $V$ is $\mathcal F$, with no arrow from $V$ to $W$ and arbitrary arrows from the points of $W$ ($2^{nk}$ frames); $N(v)$ is the set of points of $V$ that $v$ has no arrow to. Simple frames are axiom frames for every $p$ (Theorem 175(a)).

**Theorem 189.** (a) For every $m\ge1$ there is a simple frame $\mathcal F^{*}_m$ with $m$ non-central points in which $|N(v)|\ge m-3$ for every $v$.

(b) Let $k\ge2^{10}$, $m=\lceil2\log k\rceil+33$, $n=k-m$, and let $\mathcal F$ be a simple frame with $m$ non-central points and $|N(v)|\ge m-3$ for every $v$. Then at least $(1-k^{-3})\,2^{nk}$ frames of $\mathcal W(\mathcal F,n)$ are simple.

(c) Let $m\ge1$ and $n\ge4$ with $2^{m}\cdot16\log n\le n$, and let $\mathcal F$ be *any* frame with $m$ non-central points. Then all but at most $2^{nk}\cdot2/n$ frames of $\mathcal W(\mathcal F,n)$ have a proper congruence whose quotient has no sink. So they are not axiom frames, for any $p$. The condition holds for $m\le\log k-\log\log k-5$.

(d) Hence, for every fixed $0<p<1$ and $k\ge2^{10}$, the number $N_k$ of axiom classes with $k$ non-central points satisfies

$$
\log N_k\ \ge\ k\big(k-\lceil2\log k\rceil-33\big)-1-\log k!\ \ge\ k^{2}-3k\log k-34k ,
$$

against $\log N_k\le k^{2}-k\log k+O(k)$ ([Theorem 172](172-almost-no-frame-is-an-axiom-frame.md)).

In words: a simple gadget that the random points do not see makes almost every frame of the family simple once it has $\lceil2\log k\rceil+33$ points (and misses enough), and almost every frame of the family fails to be an axiom frame while the gadget has at most $\log k-\log\log k-5$ points.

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

Summed over $d$, regime 1 contributes at most $2^{-k/8}$ for $k\ge2^{10}$.

**Regime 2: $\sigma<K$.** Then $|U|>m-K\ge\log k+19$. Let $B\ge|U|$ be the number of points in mixed blocks, so $B\ge\log k+19$, and $\Pi=d_P$. By (R2) a point of $W_v$ has no arrow to the at least $m-3$ points of $N(v)$ and none to the $\Pi$ points of the larger pure blocks, and these conditions concern different arrows for different points. So $P(\theta\text{ is a congruence})\le2^{-B(m-3)-B\Pi}$.

$\theta$ is determined by $Q$, the points of the mixed blocks with their points $v$, and the points of the larger pure blocks with their division; $A_W$ is the rest. With $|Q|=q$ (and $q\le\sigma<K$) the number of such $\theta$ is at most

$$
\binom nq\cdot\binom nBm^{B}\cdot\binom n\Pi\Pi^{\Pi}\ \le\ k^{q}\Big(\frac{enm}B\Big)^{B}(en)^{\Pi},
$$

since a set of $\Pi$ points has at most $\Pi^{\Pi}$ divisions and $\binom n\Pi\le(en/\Pi)^{\Pi}$. So regime 2 contributes at most

$$
\sum_{q<K}k^{q}\ \sum_{B\ge\log k+19}\Big(\frac{enm\,2^{-(m-3)}}B\Big)^{B}\ \sum_{\Pi\ge0}\big(en2^{-B}\big)^{\Pi}\ \le\ 2k^{K}\cdot2k^{-(\log k+19)}\cdot2\ =\ 8k^{-5},
$$

because:

- $m\le2\log k+34\le2B$, so $enm2^{-(m-3)}/B\le2ek\cdot2^{3-2\log k-33}=2e\,2^{-30}k^{-1}\le k^{-1}$;
- $en2^{-B}\le ek2^{-\log k-19}\le\frac12$;
- $K-(\log k+19)=-5$.

So $\mathcal G$ has a proper congruence with probability at most $2^{-k/8}+8k^{-5}\le k^{-3}$, and it has no sink.

## Proof of (c)

For $a\in\{0,1\}^{V}$ let the *cell* $C_a$ be the set of $w\in W$ with $w\to v$ exactly for the $v$ with $a_v=1$. The cells are determined by the arrows from $W$ to $V$. $|C_a|$ is binomial with mean $\mu=n2^{-m}\ge16\log n$, so $|C_a|<\mu/2$ with probability at most $e^{-\mu/8}\le n^{-2.8}$, and all $2^{m}\le n$ cells have at least $8\log n$ points outside an event of probability $n^{-1.8}$. The arrows among the points of $W$ are independent of the cells. Given the cells, a point $w\in W$ has no arrow into a given cell with probability at most $2^{-8\log n}=n^{-8}$ (if $w$ is in the cell, its loop is one of the arrows). So outside an event of probability $n^{-6}$ every point of $W$ has an arrow into every cell.

On these events the division into $\{x\}$, the sets $\{v\}$ ($v\in V$) and the cells is a congruence (Proposition 167(b)): $x$ has an arrow into every block; a single point is trivially "all or none"; the points of a cell $C_a$ all have an arrow to $v$, or none has, according to $a_v$; and they all have an arrow into every cell. It has $1+m+2^{m}$ blocks, at least two and fewer than $1+m+n$, so it is proper. Its quotient has no sink: no point $v$ has an arrow into a cell, so no cell is a sink ($m\ge1$); and the cell $C_a$ with $a_v=0$ has no arrow to $v$, so $\{v\}$ is not a sink. A frame without a sink is absent for every $p$ ([Theorem 99](099-frames-without-a-sink.md)), so $\mathcal G$ has an absent proper image and is not an axiom frame (Proposition 167(d)). The exceptional probability is at most $n^{-1.8}+n^{-6}\le2/n$.

If $m\le\log k-\log\log k-5$, then $n\ge k/2$ and $2^{m}\le k/(32\log k)\le n/(16\log n)$.

## Proof of (d)

By (a) and (b), at least $2^{nk-1}$ labelled frames with $k$ non-central points are simple, hence axiom frames; a class has at most $k!$ labelled frames; $km\le2k\log k+34k$ and $\log k!\le k\log k-k$. **Q.E.D.**

## Remarks

- **Where the improvement over Theorem 181 comes from.** (i) The gadget: every point misses all but at most three points, instead of a quarter of them, so a point of $W$ that shares a block with a gadget point must lack $m-3$ arrows. (ii) The count of congruences in regime 1 uses that a block of $p$ points costs $p-1$ agreements and has $p-1$ points to assign, and that $\sigma\ge k/2$ when few points are involved; this lowers the threshold $K$ from $6\log k$ to $\log k+14$. (iii) In regime 2 the points of the mixed blocks are chosen as a set, and the larger pure blocks are counted together with the choice of their points (at most $(en)^{\Pi}$); then $m-K\ge\log k+19$ suffices. (A first version of this theorem counted them separately and needed $m=\lceil3\log k\rceil+17$.)
- *Added later (December 2026):* the bounds of this remark are superseded. [Theorem 193](193-gadget-of-log-k-points.md) reaches $k^2-2k\log k-15k$ with the same gadget of $\lceil\log k\rceil+14$ points, and [Theorem 194](194-special-points-that-miss-a-cell.md) reaches $k^2-k\log k-k\log\log k-6k$, both by counting a subfamily instead of asking for almost every frame of the family. The sentence below that the argument "cannot give a lower bound better than about $k^2-2k\log k+k\log\log k$" is true only of the statement "almost every member of the family is simple". (*Added 11 December 2026:* the current bound is $\log N_k\ge k^2-k\log k-0.143k-o(k)$, [Theorem 199](199-the-share-of-the-simple-frames.md), which uses the count of regime 1 of (b); so the second-order term in "The gap" is $-k\log k+O(k)$.)
- **The gap.** Between about $\log k$ and $2\log k$ gadget points the behaviour of the family is not determined here. The construction of (c) needs every cell to be seen by every point; with $m$ slightly above $\log k$ the cells are too small. The second-order term of $\log N_k$ itself is between $-3k\log k$ and $-k\log k$. In the proof of (b) the limit is the pure blocks: a point in a larger pure block must be missed by all $B$ points of the mixed blocks, which pays for its choice only if $B$ is at least about $\log k$; and likewise the choice of $Q$ (up to $k^{K}$ ways) is paid for by the points of the mixed blocks only if $m-K$ is at least about $\log k$. Going below $2\log k$ would need the agreements of the points of a pure block on the other blocks, and a cost for the choice of $Q$. (c) is a statement about the method, not an upper bound on a count: the argument "almost every member of the family is simple" cannot work with $m\le\log k-\log\log k-5$, so it cannot give a lower bound better than about $k^{2}-2k\log k+k\log\log k$ (the cost $mk$ of the gadget plus $\log k!$). A share of at most $2/n$ of the members could still be axiom frames.
- **The condition $k\ge2^{10}$** is used only to make the sums small and $m<k$.
- *Checks.* `scripts/thm188_189_check.py` builds $\mathcal F^{*}_m$ for $m\le9$ (least miss set at least $m-3$; simple for $m\le7$ by brute force), evaluates the sums of (b) at $k=2^{10},2^{16},2^{40}$, and tests (c) on random frames with small gadgets (all cells present and seen by every point in 195 of 200 frames with $m=2$, $n=80$, and in 100 of 100 with $m=3$, $n=200$).
- Checked by a second AI session, in two rounds, not reviewed by a person. The first round checked a version with $m=\lceil3\log k\rceil+17$ and $k\ge2^{16}$: (a) (the count $j^{2}+j+2$, the miss sets), every inequality of (b), (c) for any $\mathcal F$ (Chernoff, independence, every pair of blocks, properness, no sink), and (d); with its own code, gadgets for $m\le11$ were all simple with least miss set $m-3$, and whenever all cells occur and every point sees every cell the cell division was a proper congruence with a sink-free quotient, in thousands of random frames. The second round checked the revised regime 2 and the new constants: the count (no violation of $\binom n\Pi\cdot\#\text{divisions}\le(en)^{\Pi}$ for $n<400$, $\Pi\le60$), the three inequalities and the sums, regime 1 for $k\ge2^{10}$, and, by its own summation of both regimes at nine values of $k$ from $2^{10}$ to $10^{6}$, the total $\le k^{-3}$. Its corrections (a subscript, the wording of the title and of the gap remark) are made.
- *Lean: verified (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S189*.lean`; theorems `S189a`, `S189b`, `S189c`, `S189c_axiom`, `S189d`, `S189d_axiom`): (a) to (d), with k ≥ 2^10 in (b) and (d) as stated. The union bound of (b) is organised differently (per labelling of the random points, bad share at most about 1.25k^{−3}), (c) uses an exponential moment in place of Chernoff, and the gadget of (a) is an explicit frame with |N(v)| ≥ m − 1. Not verified: the last sentence of (c). No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
