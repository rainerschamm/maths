# Theorem 194: Special points that miss a cell; $\log_2N_k=k^2-k\log_2k-O(k\log\log k)$

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. Improves the lower bound of [Theorem 193](193-gadget-of-log-k-points.md) from $k^2-2k\log_2k$ to $k^2-k\log_2k-k\log_2\log_2k$, which with the upper bound of [Theorem 172](172-almost-no-frame-is-an-axiom-frame.md) fixes the coefficient of $k\log_2k$. [Index and notation](README.md).*

Notation as in Theorems [181](181-a-gadget-and-a-random-block.md), [189](189-gadget-of-two-log-k-points.md) and [193](193-gadget-of-log-k-points.md): logarithms are to base $2$; $\mathcal W(\mathcal F,n)$ is the set of frames on the non-central points $V\cup W$, $|V|=r$, $|W|=n$, $k=r+n$, whose restriction to $V$ is $\mathcal F$, with no arrow from $V$ to $W$ and arbitrary arrows from the points of $W$; $N(v)$ is the set of points of $V$ that $v$ has no arrow to. A frame is simple if it has no sink and no proper congruence; simple frames are axiom frames for every $p$ (Theorem 175(a)). Congruences are as in [Proposition 167](167-congruences-and-images.md).

**The family.** Let $\mathcal F$ be a simple frame with $r$ non-central points $V$ and $|N(v)|\ge r-3$ for every $v$ (Theorem 189(a)). For a frame of $\mathcal W(\mathcal F,n)$ the *pattern* of $w\in W$ is $a_w\in\{0,1\}^V$, $a_w(v)=1$ iff $w\to v$, and the *cell* of $a\in\{0,1\}^V$ is $C_a=\{w\in W:a_w=a\}$. Fix $s$ distinct points $u_1,\dots,u_s$ of $W$ (the *special* points; so $n\ge s$) and $s$ distinct patterns $a_1,\dots,a_s$, each with at least four ones and none equal to $\mathbf 1$. Let $\mathcal A$ be the set of frames of $\mathcal W(\mathcal F,n)$ with

- (E1) every point of $W$ has arrows to at least four points of $V$;
- (E2) for every $j$, the point $u_j$ has no arrow to any point of $C_{a_j}$ (and no loop, if it lies in $C_{a_j}$);
- (E3) for every $j$, $C_{a_j}\ne\emptyset$, and every point of $W$ other than $u_j$ has an arrow to some point of $C_{a_j}$ (a loop counts).

**Theorem 194.** (a) In a frame of $\mathcal A$ every proper congruence has each point of $V$ and each special point as a block on its own. (For every $r,n,s$.)

(b) Let $k\ge2^{16}$, $s=\lceil\log k\rceil+14$, $r=\lceil\log s\rceil+3$ and $n=k-r$. Then, for every choice of the special points and of the patterns $a_j$, at least $2^{nk-1.07n-2}$ frames of $\mathcal A$ are simple.

(c) Hence, for every fixed $0<p<1$ and $k\ge2^{16}$, the number $N_k$ of axiom classes with $k$ non-central points satisfies

$$
\log N_k\ \ge\ k^2-k\log k-k\log\log k-6k ,
$$

and with $\log N_k\le k^2-k\log k+O(k)$ (Theorem 172; there are $2^{k^2-k\log k+O(k)}$ classes in all)

$$
\log N_k=k^2-k\log k-O(k\log\log k).
$$

So the share of the axiom classes among all classes with $k$ non-central points tends to $0$ (Theorem 172), but is at least $2^{-k\log\log k-O(k)}$: it falls more slowly than $2^{-\varepsilon k\log k}$ for every $\varepsilon>0$.

In words: Theorems 181 to 193 made about $\log k$ points into blocks on their own by fixing all their arrows, which costs $k$ arrows each. It is enough to fix few arrows. Once a small gadget of about $\log\log k$ points is in place, the other points fall into cells by their arrows into the gadget, and every block of a congruence lies inside a cell. A point that misses one whole cell (about $k/\log k$ arrows) cannot share a block with a point that sees that cell, so it is a block on its own. With $\log k+14$ such points, each missing its own cell, the counting of Theorem 189 excludes every other congruence.

## Proof of (a)

Let $\theta$ be a proper congruence of a frame of $\mathcal A$. By (E1) and Theorem 193(a) (with its proof: the restriction of $\theta$ to $V\cup\{x\}$ is a congruence of the simple frame $\mathcal F$), the points of $V$ lie in distinct blocks, none of them in the block $A$ of $x$, and no point of $W$ lies in the block of a point of $V$. So every $\{v\}$, $v\in V$, is a block, and every other block is $A=\{x\}\cup A_W$ or a *pure* block, a subset of $W$.

*Blocks lie inside cells.* For a pure block $P$ and $v\in V$, all points of $P$ have an arrow to $v$ or none has (Proposition 167(b)(ii), for the blocks $P$ and $\{v\}$); so the points of $P$ have the same pattern, $P\subseteq C_a$ for some $a$. Every point of $A_W$ has an arrow into every block $\{v\}$ (Proposition 167(b)(i)), so $A_W\subseteq C_{\mathbf 1}$.

*The special points.* Fix $j$. As $a_j\ne\mathbf1$, no point of $C_{a_j}$ is in $A$, so $C_{a_j}$ is a union of pure blocks, and there is at least one since $C_{a_j}\ne\emptyset$ (E3). By (E2), $u_j$ has no arrow into any of them. So $u_j\notin A$ (a point of $A$ has an arrow into every non-central block), and $u_j$ lies in a pure block $P_j$. Let $w\in P_j$. For every pure block $P\subseteq C_{a_j}$, $u_j$ has no arrow into $P$, so neither has $w$ (Proposition 167(b)(ii) for the blocks $P_j$ and $P$; this includes $P=P_j$ if $u_j\in C_{a_j}$). These blocks cover $C_{a_j}$, so $w$ has no arrow to any point of $C_{a_j}$, and by (E3) $w=u_j$. So $P_j=\{u_j\}$. **Q.E.D. (a)**

## Proof of (b)

**Parameters.** $s\ge30$ and $8s\le2^r<16s$, so $r\ge8$. Let $q$ be the probability that a binomial variable with $r$ trials and probability $\frac12$ is at most $3$: $q=(r^3+5r+6)/(6\cdot2^r)$. The ratio of consecutive values is below $1$ for $r\ge3$ (it is $<1$ iff $r(r-1)(r-2)>0$), so $q\le q(8)=93/256<0.37$. The number of patterns with at least four ones other than $\mathbf1$ is $2^r(1-q)-1\ge0.63\cdot8s-1\ge s$, so the patterns $a_1,\dots,a_s$ exist. Put

$$
\pi=\frac{2^{-r}}{1-q},\qquad\frac1{16s}\le\pi\le\frac{1}{0.63\cdot8s}=\frac1{5.04s}.
$$

For $k\ge2^{16}$: $n\pi\ge(k-r)/(16s)\ge6\log k$ (as $s\le\log k+15$, this follows from $k-r\ge96(\log k+15)\log k$, which holds at $k=2^{16}$, where the right side is $47616$, and for larger $k$ since the left side grows faster).

**Counting by the arrows into the gadget.** A *configuration* $c$ is a choice of the arrows from $W$ to $V$ that satisfies (E1); there are $\big(2^r(1-q)\big)^n$ of them, and under the uniform distribution on configurations the patterns $a_w$, $w\in W$, are independent and uniform on the patterns with at least four ones. So for each such pattern $a$, $|C_a|$ is binomial with $n$ trials and probability $\pi$. Call $c$ *good* if $n\pi/2\le|C_{a_j}|\le2n\pi$ for every $j$. By Chernoff's bounds ($P(\mathrm{Bin}\le\mu/2)\le e^{-\mu/8}$, $P(\mathrm{Bin}\ge2\mu)\le e^{-\mu/3}$) and $n\pi\ge6\log k$, a configuration is not good with probability at most $2s\,e^{-n\pi/8}\le2s\,e^{-0.75\log k}=2s\,k^{-0.75/\ln2}\le2s\,k^{-1.08}\le\frac12$. So at least $\frac12\big(2^r(1-q)\big)^n$ configurations are good.

Fix a good configuration $c$; it fixes the cells. Let $\Omega_c$ be the set of frames of $\mathcal W(\mathcal F,n)$ with the configuration $c$ that satisfy (E2). A frame of $\Omega_c$ is given by the $n^2$ arrows among the points of $W$ (loops included), of which the arrows from $u_j$ to $C_{a_j}$, $j=1,\dots,s$, are absent and the others are arbitrary. So

$$
|\Omega_c|=2^{\,n^2-\sum_j|C_{a_j}|}\ \ge\ 2^{\,n^2-2sn\pi}\ \ge\ 2^{\,n^2-0.4n},
$$

and in a uniform random frame of $\Omega_c$ the arrows among the points of $W$ other than those from $u_j$ to $C_{a_j}$ are independent fair coins. Call these arrows *free*.

*(E3) holds for most frames of $\Omega_c$.* Fix $j$ and $w\in W$, $w\ne u_j$. The $|C_{a_j}|$ arrows from $w$ to the points of $C_{a_j}$ are free: if $w=u_i$ with $i\ne j$, the arrows of $w$ that are not free go to $C_{a_i}$, which is disjoint from $C_{a_j}$ because $a_i\ne a_j$. So $w$ has no arrow to $C_{a_j}$ with probability $2^{-|C_{a_j}|}\le2^{-n\pi/2}\le k^{-3}$, and (E3) fails with probability at most $s\,n\,k^{-3}\le1/k$. ($C_{a_j}\ne\emptyset$ since $c$ is good.)

*Congruences.* Let $\mathcal G$ be a uniform random frame of $\Omega_c$, and let $\Theta$ be the set of divisions $\theta$ of the points of $\mathcal G$ into at least two blocks and fewer blocks than points in which every point of $V$ and every special point is a block on its own. For $\theta\in\Theta$ write $A=\{x\}\cup A_W$ for the block of $x$, $Q$ for the set of the points of $W$ that are blocks on their own (so $\{u_1,\dots,u_s\}\subseteq Q$), $D=W\setminus Q$, $d=|D|\ge1$, $d_P$ for the number of points in pure blocks with at least two points and $b$ for the number of these blocks; $D$ consists of $A_W$ and these blocks, and $|Q|=n-d$.

If $\theta$ is a congruence of $\mathcal G$, then: every $w\in A_W$ has an arrow to every point of $Q$; and in a pure block $P$ with at least two points, with least point $r_P$, every other $w\in P$ has an arrow to exactly the points of $Q$ that $r_P$ has an arrow to (the points of $Q$ are blocks). These are conditions on the $|Q|$ arrows from $w$ to $Q$, for the $d-b$ points $w\in D$ other than the points $r_P$. These arrows are free (no point of $D$ is special, since the special points are in $Q$), and they are different arrows for different $w$. The arrows from $w$ to the blocks $\{v\}$ are fixed by $c$ and are not used; so $\sigma$ below is $|Q|=n-d$, not $r+n-d$. Conditioning on the arrows of the points $r_P$:

$$
P(\theta\text{ is a congruence of }\mathcal G)\le2^{-(n-d)(d-b)} .
$$

This is the bound $2^{-\sigma(d-b)}$ of regime 1 in the proof of Theorem 189(b), with $\sigma=n-d$. The number of $\theta\in\Theta$ with given $d,d_P,b$ is at most $\binom nd\binom d{d_P}\binom{d_P}b\,b^{\,d_P-b}\le\binom nd4^dk^{d-b}$, which is the count used there (without the labels of the mixed blocks). And $\sigma=n-d\ge s\ge\log k+14=K$ always, and $\sigma=n-d\ge k-r-k/4\ge k/2$ when $d\le k/4$ (as $r\le k/4$). These are the three facts that the computation of regime 1 uses, so as there

$$
P(\text{some }\theta\in\Theta\text{ is a congruence of }\mathcal G)\le2^{-k/8}\qquad(k\ge2^{10}).
$$

*Simple frames.* Let $\mathcal G\in\Omega_c$ satisfy (E3) and have no congruence in $\Theta$. Then $\mathcal G\in\mathcal A$; it has no sink (Theorem 181(b)); and by (a) every proper congruence of $\mathcal G$ would be in $\Theta$. So $\mathcal G$ is simple. The number of such frames is at least $|\Omega_c|\,(1-1/k-2^{-k/8})\ge\frac12|\Omega_c|$.

**The count.** Summing over the good configurations, the number of simple frames in $\mathcal A$ is at least

$$
\tfrac12\big(2^r(1-q)\big)^n\cdot\tfrac12\,2^{\,n^2-0.4n}=2^{\,nr+n^2-n\log\frac1{1-q}-0.4n-2}\ \ge\ 2^{\,nk-1.07n-2},
$$

since $\log\frac1{1-q}\le\log\frac1{0.63}\le0.67$. **Q.E.D. (b)**

## Proof of (c)

A class has at most $k!$ labelled frames, $\log k!\le k\log k-k$, and $nk=k^2-rk$. With $r<\log s+4$, $s\le\log k+15\le2\log k$ (as $\log k\ge15$), so $r<\log\log k+5$:

$$
\log N_k\ge k^2-rk-1.07k-2-k\log k+k\ \ge\ k^2-k\log k-k\log\log k-5.07k-2\ \ge\ k^2-k\log k-k\log\log k-6k .
$$

For the upper bound, $N_k$ is at most the number of all classes with $k$ non-central points, which is $\frac{2^{k^2}}{k!}(1+o(1))$ by Burnside's lemma (proof of Theorem 172(b)), and $\log k!=k\log k-O(k)$; so $\log N_k\le k^2-k\log k+O(k)$. **Q.E.D.**

## Remarks

- **Why Theorem 189(c) is not in the way.** Theorem 189(c) says that with a gadget of at most $\log k-\log\log k-5$ points almost every frame of $\mathcal W(\mathcal F,n)$ has the cells as a congruence. In a frame of $\mathcal A$ in which some $u_j$ shares its cell with another point, the cells are not a congruence (the other point sees $C_{a_j}$ by (E3), $u_j$ does not); in any case the simple frames counted in (b) have no proper congruence. $\mathcal A$ is a share $2^{-O(k)}$ of $\mathcal W(\mathcal F,n)$, far below the exceptional share $2/n$ of that theorem.
- **The cost.** The gadget costs $rk\approx k\log\log k$ fixed arrows (its points see nothing outside it). The special points cost $\sum_j|C_{a_j}|\le0.4n$ arrows in all, (E1) costs $0.67n$, (E3) nothing to speak of. The term $k\log\log k$ comes from the gadget alone: this proof needs about $\log k$ cells of at least $3\log k$ points with a pattern other than $\mathbf1$. A second layer (special points that miss cells defined by the gadget and by earlier special points, which are blocks on their own as well) reduces the gadget to six points and the loss to $7k$: [Theorem 195](195-two-layers-of-special-points.md).
- **What is still open.** Whether the share of the axiom classes is exponentially small or only polynomially small ($\log N_k=k^2-k\log k-O(k)$ is now Theorem 195; *added 11 December 2026:* the share is at least $3^{-k-o(k)}$, [Theorem 199](199-the-share-of-the-simple-frames.md), and at most $\exp(-k^{1-\delta})$, Theorem 196, so it is not polynomially small). The upper bound on the share is still $o(1)$ only (Theorem 172; its proof gives no bound better than about $1/\log k$; *added later:* at most $\exp(-k^{1-\delta})$ for every $\delta>0$, [Theorem 196](196-the-share-of-axiom-frames-is-nearly-exponentially-small.md)). All frames counted here are simple; nothing is known about the number of axiom frames that are not simple.
- **The correction to an earlier remark.** The remark on the gap in Theorem 189 said that the argument "cannot give a lower bound better than about $k^2-2k\log k+k\log\log k$". That is true of the statement "almost every frame of the family is simple", not of the family: a subfamily does better, as here.
- *Checks.* `scripts/thm194_check.py`: (1) brute force over all divisions of small frames of $\mathcal A$ (gadgets of 5 and 6 points, 3 or 4 further points, one or two of them special): in every frame, every proper congruence has the gadget points and the special points as blocks on their own; (2) the inequalities of (b) and (c) for $k=2^{16},\dots,2^{200}$ with the exact $\log k!$.
- Checked by a second AI session, not reviewed by a person. Verdict: correct. The referee checked (a) against Proposition 167(b) with the edge cases (a special point in its own missed cell, with the pattern $\mathbf1$, two special points in one cell, a special point in another's missed cell, a cell of special points only), every parameter inequality, the description of $\Omega_c$ and of the free arrows, the congruence count and regime 1 of Theorem 189(b) line by line, the logic of "simple", and (c); it noted that an isomorphism fixes $x$, so a class has at most $k!$ labelled frames. Its own code (gadgets by random search) found no violation of (a) in 5,440 frames of $\mathcal A$ with $r=5,6$, $n=3,4$ and one or two special points, of which 1,270 had a proper congruence, while without (E3) 337 of 1,200 frames violate it; and it asserted every inequality of (b) and (c) for 220,702 values of $k$ (every integer from $2^{16}$ to $2^{16}+200{,}000$, powers of two up to $2^{299}$). Its corrections are made: one false sentence in the remark on Theorem 189(c), and wording.
- *Lean: verified (26 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S194*.lean`; theorems `S194a`, `S194b`, `S194c_Nk`, `S194c_upper`, `S194c_two_sided`, `S194c_share`): (a), (b) and (c) for k ≥ 2^16 and every 0 < p < 1, (b) by an exact count of the frames with (E1) and (E2) in place of good configurations, and the upper bound explicit, log N_k ≤ k² − k log k + 3k for k ≥ 63. Findings (no error): (b) holds with 2^{nk−n−2}; the step "holds at k = 2^16 and grows faster" is informal and is replaced in Lean by an explicit estimate. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
