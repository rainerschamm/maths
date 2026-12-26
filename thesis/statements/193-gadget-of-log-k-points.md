# Theorem 193: A gadget of $\log_2k+14$ points, in the frames whose random points see four gadget points; $2^{k^2-2k\log_2k-O(k)}$ axiom classes

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. Improves the lower bound of [Theorem 189](189-gadget-of-two-log-k-points.md)(d) from $k^2-3k\log_2k$ to $k^2-2k\log_2k$. [Index and notation](README.md).*

Notation as in Theorems [181](181-a-gadget-and-a-random-block.md) and [189](189-gadget-of-two-log-k-points.md): logarithms are to base $2$; $\mathcal W(\mathcal F,n)$ is the set of frames on the non-central points $V\cup W$, $|V|=m$, $|W|=n$, $k=m+n$, whose restriction to $V$ is $\mathcal F$, with no arrow from $V$ to $W$ and arbitrary arrows from the points of $W$ ($2^{nk}$ frames); $N(v)$ is the set of points of $V$ that $v$ has no arrow to. A frame is simple if it has no sink and no proper congruence; simple frames are axiom frames for every $p$ (Theorem 175(a)).

Let $\mathcal W_4(\mathcal F,n)$ be the set of frames of $\mathcal W(\mathcal F,n)$ in which every point of $W$ has arrows to at least four points of $V$.

**Theorem 193.** Let $k\ge2^{10}$, $m=\lceil\log k\rceil+14$, $n=k-m$, and let $\mathcal F$ be a simple frame with $m$ non-central points and $|N(v)|\ge m-3$ for every $v$ (it exists by Theorem 189(a)).

(a) In a frame of $\mathcal W_4(\mathcal F,n)$ no proper congruence has a block that contains a point of $V$ and a point of $W$. (This holds for every simple $\mathcal F$ with $|N(v)|\ge m-3$ for every $v$, every $m\ge1$ and $n\ge0$.)

(b) $|\mathcal W_4(\mathcal F,n)|\ge2^{nk-m^3/40960}$, and all but at most $2^{nk-k/8}$ frames of $\mathcal W_4(\mathcal F,n)$ are simple. So at least $2^{nk-m^3/40960-1}$ frames of $\mathcal W(\mathcal F,n)$ are simple.

(c) Hence, for every fixed $0<p<1$ and $k\ge2^{10}$, the number $N_k$ of axiom classes with $k$ non-central points satisfies

$$
\log N_k\ \ge\ k\big(k-\lceil\log k\rceil-14\big)-\frac{m^3}{40960}-1-\log k!\ \ge\ k^2-2k\log k-15k ,
$$

against $\log N_k\le k^2-k\log k+O(k)$ ([Theorem 172](172-almost-no-frame-is-an-axiom-frame.md)).

In words: Theorem 189 needed $2\log k$ gadget points because it asked for almost every frame of the family to be simple, and half of the gadget was there to make it unlikely that a random point shares a block with a gadget point. For a count this is not needed. A random point can share a block with a gadget point only if it misses all but at most three gadget points; the frames in which no random point does so are still a share $2^{-O(\log^3k)}$ of the family, and in them every gadget point is a block on its own, so $\log k+14$ gadget points are enough.

## Proof

**(a)** Let $\theta$ be a proper congruence of a frame of $\mathcal W_4(\mathcal F,n)$. As in the proof of Theorem 181(b), the restriction of $\theta$ to $V\cup\{x\}$ is a congruence of $\mathcal F$, and if it has one block, so has $\theta$. As $\mathcal F$ is simple and $\theta$ is proper, the points of $V$ lie in distinct blocks, none of them in the block of $x$. Suppose that $w\in W$ lies in the block of $v\in V$. By (R2) of that proof, $w$ has no arrow to any point of $N(v)$: for $u\in N(v)$ the point $v$ has no arrow into the block of $u$ (it has none to $u$ and none to $W$; this includes $u=v$ when $v$ has no loop, where the block is that of $w$ itself), so neither has $w$. So $w$ has arrows to at most $m-|N(v)|\le3$ points of $V$, against the definition of $\mathcal W_4$. (For $m\le3$ the set $\mathcal W_4$ is empty if $n\ge1$, and for $n=0$ there is nothing to show.)

**(b)** *The size of $\mathcal W_4$.* For a uniform random frame of $\mathcal W(\mathcal F,n)$ the numbers of arrows from the points $w\in W$ to $V$ are independent and binomial with $m$ trials and probability $\frac12$. Let $q$ be the probability that such a number is at most $3$:

$$
q=\Big(1+m+\binom m2+\binom m3\Big)2^{-m}=\frac{m^3+5m+6}{6}\,2^{-m}\le\frac{m^3}{5}\cdot\frac{2^{-14}}{k},
$$

since $m^3\ge25m+30$ for $m\ge6$ and $2^{-m}\le2^{-14}/k$. In particular $q\le\frac12$ ($m^3\le5\cdot2^{13}k$ for $k\ge2^{10}$, where $m\le\log k+15$), so $1-q\ge4^{-q}$ and

$$
\frac{|\mathcal W_4(\mathcal F,n)|}{2^{nk}}=(1-q)^n\ge2^{-2qn}\ge2^{-m^3/40960}.
$$

*Congruences.* Take a uniform random frame $\mathcal G$ of $\mathcal W(\mathcal F,n)$. It has no sink (Theorem 181(b): no point of $V$ sees a point of $W$, and $\mathcal F$ has no sink). In the notation of the proof of Theorem 189(b) a proper congruence $\theta$ has the blocks $A=\{x\}\cup A_W$, the mixed blocks $M_v=\{v\}\cup W_v$ and pure blocks in $W$; $S=\{u\in V:W_u=\emptyset\}$, $Q$ is the set of the points of $W$ that are blocks on their own, and $\sigma=|S|+|Q|$. If $\mathcal G\in\mathcal W_4(\mathcal F,n)$, then by (a) every $W_v$ is empty, so $S=V$ and

$$
\sigma\ge m\ge\log k+14=K ,
$$

which is regime 1 of that proof. Regime 1 uses only that $\mathcal F$ is simple, that no point of $V$ has an arrow to $W$, $m+1\le k$, $n\le k$ and $K=\log k+14$; it does not use $|N(v)|\ge m-3$ or the size of $m$. It shows: the probability that $\mathcal G$ has a proper congruence with $\sigma\ge K$ is at most $2^{-k/8}$ for $k\ge2^{10}$. (The set $D$ of the points of $W$ that are not blocks on their own is not empty, because $\theta$ has fewer blocks than points and the points of $V$ are in distinct blocks, none with $x$.) So at most $2^{nk-k/8}$ frames of $\mathcal W_4(\mathcal F,n)$ have a proper congruence, and the others are simple. Finally $m^3/40960+1\le k/8$ for $k\ge2^{10}$, so $2^{nk-k/8}\le\frac12|\mathcal W_4(\mathcal F,n)|$.

**(c)** By (b) at least $2^{nk-m^3/40960-1}$ labelled frames with $k$ non-central points are simple, hence axiom frames, and a class has at most $k!$ labelled frames. With $m\le\log k+15$, $\log k!\le k\log k-k$ and $m^3/40960+1\le k$:

$$
\log N_k\ge k^2-k(\log k+15)-k-(k\log k-k)=k^2-2k\log k-15k .
$$

**Q.E.D.**

## Remarks

- **What changed against Theorem 189.** Nothing in the frames: the gadget and the family are the same, only shorter. Theorem 189(b) is a statement about almost every frame of $\mathcal W(\mathcal F,n)$, and for that the mixed blocks have to be made unlikely (its regime 2), which needs $m-K\ge\log k+19$. The count of axiom classes needs only $2^{nk-o(k\log k)}$ simple frames, so a subfamily of exponentially small share is enough, and $\mathcal W_4$ removes regime 2 altogether. For $m=\lceil\log k\rceil+14$ the share of $\mathcal W_4$ in $\mathcal W$ is $\exp(-\Theta(\log^3k))$; it is $0.87$ at $k=2^{10}$, $0.67$ at $2^{20}$, $0.20$ at $2^{40}$ and $2^{-21.8}$ at $2^{100}$ (`scripts/thm193_check.py`).
- **This is not the limit.** Theorem 189(c) shows that for $m\le\log k-\log\log k-5$ all but a share $2/n$ of $\mathcal W(\mathcal F,n)$ are not axiom frames. That does not exclude a subfamily of small share, and [Theorem 194](194-special-points-that-miss-a-cell.md) uses one: a gadget of about $\log\log k$ points, and $\log k+14$ of the random points made into blocks on their own by letting each miss one cell. It gives $\log N_k\ge k^2-k\log k-k\log\log k-6k$, so the count of (c) is superseded; part (a) is used there.
- *Checks.* `scripts/thm193_check.py`: (1) brute force over all divisions of small frames ($m=5,6,7$ gadget points, $n=3,3,2$ random points): in 1,000 frames of $\mathcal W_4$ no proper congruence has a mixed block, as (a) says, while 76 of 1,000 frames outside $\mathcal W_4$ have one; (2) the constants of (b) and (c) for $k=2^{10},\dots,2^{100}$: the exact share of $\mathcal W_4$ against the bound $2^{-m^3/40960}$, and the final inequality with the exact $\log k!$.
- Checked by a second AI session, not reviewed by a person. Verdict: correct. The referee checked (a) against Proposition 167 (including a block of $u$ with points of $W$, and $u=v$), the bound on $q$, regime 1 of Theorem 189(b) line by line with the shorter gadget, the unconditional bound, and (c) for every integer $k$ from 1,024 to 200,000. Its own code (gadgets found by random search, not the family $T_m$) found no mixed block in 785 frames of $\mathcal W_4$ with $m=4,\dots,7$, and its exact regime-1 sum at $k=2^{10}$ is $2^{-1000}$. Its wording fixes are made; it also pointed out that a heuristic in an earlier version of the remarks (every cell must be missed by some point) was unfounded, which is what Theorem 194 exploits.
- *Lean: verified (26 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S193*.lean`; theorems `S193a`, `S193b`, `S193c_Nk`, `S193c_classes_log`): (a), (b) and (c) with the book's constants, for k ≥ 2^10 and every 0 < p < 1; the upper bound quoted from Theorem 172 is `S194c_upper`. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
