# Theorem 195: Two layers of special points; $\log_2N_k=k^2-k\log_2k-O(k)$, and the share of the axiom frames is at least $2^{-8k}$

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. Improves the lower bound of [Theorem 194](194-special-points-that-miss-a-cell.md) from $k^2-k\log_2k-k\log_2\log_2k-6k$ to $k^2-k\log_2k-7k$; this is the second layer that the remarks there announce. [Index and notation](README.md).*

Notation as in Theorems [189](189-gadget-of-two-log-k-points.md), [193](193-gadget-of-log-k-points.md) and [194](194-special-points-that-miss-a-cell.md): logarithms are to base $2$; $\mathcal W(\mathcal F,n)$ is the set of frames on the non-central points $V\cup W$, $|V|=r$, $|W|=n$, $k=r+n$, whose restriction to $V$ is $\mathcal F$, with no arrow from $V$ to $W$ and arbitrary arrows from the points of $W$; the *$V$-pattern* of $w\in W$ is the set of points of $V$ that $w$ has an arrow to, written as a vector in $\{0,1\}^V$. A frame is simple if it has no sink and no proper congruence; simple frames are axiom frames for every $p$ (Theorem 175(a)). Congruences are as in [Proposition 167](167-congruences-and-images.md).

**The family.** Let $\mathcal F$ be a simple frame with $r$ non-central points $V$ in which every point has arrows to at most three points of $V$ (Theorem 189(a)). Fix

- distinct points $u_1,\dots,u_s$ of $W$, the *special* points, and a number $h$ with $1\le h<s$; the points $u_1,\dots,u_h$ are the *coordinates*; $W_0=W\setminus\{u_1,\dots,u_s\}$;
- four distinct $V$-patterns $b_0,b_1,b_2,b_3$ with at least four ones each, $b_0,b_1,b_2\ne\mathbf1$;
- distinct vectors $c_{h+2},\dots,c_s\in\{0,1\}^h$ (so $s-h-1\le2^h$).

For a frame of $\mathcal W(\mathcal F,n)$ define the sets $C_1,\dots,C_s\subseteq W_0$:

- $C_1$: the points of $W_0$ with $V$-pattern $b_1$;
- $C_j$, $2\le j\le h+1$ (the *chain*): the points of $W_0$ with $V$-pattern $b_0$ that have arrows to $u_1,\dots,u_{j-2}$ and no arrow to $u_{j-1}$;
- $C_j$, $h+2\le j\le s$ (the *second layer*): the points $w$ of $W_0$ with $V$-pattern $b_2$ such that, for $i=1,\dots,h$, $w\to u_i$ iff $c_j(i)=1$.

These sets are pairwise disjoint. Let $\mathcal B$ be the set of frames of $\mathcal W(\mathcal F,n)$ with

- (E0) every special point has the $V$-pattern $b_3$;
- (E1) every point of $W_0$ has arrows to at least four points of $V$;
- (E2) for every $j$, $u_j$ has no arrow to any point of $C_j$;
- (E3) for every $j$, $C_j\ne\emptyset$, and every point of $W$ other than $u_j$ has an arrow to some point of $C_j$ (a loop counts).

**Theorem 195.** (a) In a frame of $\mathcal B$ every proper congruence has each point of $V$ and each special point as a block on its own. (For all $r,n,s,h$.)

(b) Let $k\ge2^{18}$, $r=6$, $n=k-6$, $K_0=\lceil\log k\rceil+14$, $h=\lceil\log K_0\rceil$, $s=K_0+h$. Then, for every choice of the special points, the patterns and the vectors, at least $2^{k^2-7.82k}$ frames of $\mathcal B$ are simple.

(c) Hence, for every fixed $0<p<1$ and $k\ge2^{18}$, the number $N_k$ of axiom classes with $k$ non-central points satisfies

$$
\log N_k\ \ge\ k^2-k\log k-7k,\qquad\text{so}\qquad \log N_k=k^2-k\log k-O(k)
$$

by the upper bound $\log N_k\le k^2-k\log k+O(k)$ (Theorem 172). The share of the axiom frames among the $2^{k^2}$ labelled frames with $k$ non-central points is at least $2^{-7.82k}$, and the share of the axiom classes among all classes is at least $2^{-8k}$ for large $k$; both shares tend to $0$ (Theorem 172).

In words: in Theorem 194 the gadget had about $\log\log k$ points, because about $\log k$ cells of the right size were needed for the special points to miss. Here the gadget has six points. The first special point misses a cell of the gadget, about $k/22$ points. Each special point is a block on its own, so the arrows into it divide the cells further, and the next special point misses a cell of half the size, and so on for about $\log\log k$ steps. After that there are about $\log k$ cells of about $k/\log k$ points for the remaining special points. The missed cells have about $3k/22$ points in all, so only $O(k)$ arrows are fixed.

## Proof of (a)

Let $\theta$ be a proper congruence of a frame of $\mathcal B$. By (E0) and (E1) every point of $W$ has arrows to at least four points of $V$, so by Theorem 193(a) every $\{v\}$, $v\in V$, is a block, and every other block is $A=\{x\}\cup A_W$ or a pure block (a subset of $W$).

*A set of blocks divides the pure blocks.* If $T$ is a set of points each of which is a block on its own, then for a pure block $P$ and $t\in T$ either all points of $P$ have an arrow to $t$ or none has (Proposition 167(b)(ii), for the blocks $P$ and $\{t\}$), and every point of $A$ has an arrow to every $t\in T$ (Proposition 167(b)(i)). In particular (with $T=V$) the points of a pure block have the same $V$-pattern, and the points of $A_W$ have the $V$-pattern $\mathbf1$.

*Claim: if every point of a set $T\supseteq V$ is a block on its own, and $C\subseteq W_0$ is non-empty and consists of all the points of $W_0$ with a certain $V$-pattern $b\in\{b_0,b_1,b_2\}$ and certain prescribed arrows and non-arrows to the special points in $T$, and $u_j$ has no arrow to $C$ while every other point of $W$ has one, then $\{u_j\}$ is a block.* Let $P$ be a block that meets $C$. It is not $A$, since $b\ne\mathbf1$; so it is pure. Its points have the $V$-pattern $b\ne b_3$, so none of them is special (E0): $P\subseteq W_0$. Its points have the same arrows to the points of $T$ as its point in $C$, so $P\subseteq C$. Hence $C$ is a union of pure blocks, at least one, and $u_j$ has no arrow into any of them. So $u_j\notin A$; let $P_j$ be its block, and $w\in P_j$. For each pure block $P\subseteq C$, $w$ has no arrow into $P$, because $u_j$ has none (Proposition 167(b)(ii)). So $w$ has no arrow to $C$, and $w=u_j$.

Now by induction on $j$ every $\{u_j\}$ is a block. For $j=1$: $T=V$, $C=C_1$, by (E2) and (E3). For $2\le j\le h+1$: $T=V\cup\{u_1,\dots,u_{j-1}\}$, blocks on their own by induction, $C=C_j$. For $j\ge h+2$: $T=V\cup\{u_1,\dots,u_h\}$, $C=C_j$. **Q.E.D. (a)**

## Proof of (b)

**Parameters.** With $r=6$ there are $\binom64+\binom65+1=22$ patterns with at least four ones, $21$ of them other than $\mathbf1$; so $b_0,\dots,b_3$ exist, and the gadget exists (Theorem 189(a): $|N(v)|\ge r-3$). $K_0\ge32$, $K_0\le2^h<2K_0$, so $s-h-1=K_0-1\le2^h$ and the vectors $c_j$ exist. Put $n_0=|W_0|=n-s$ and $\pi=\frac1{22}$.

**Configurations.** A *configuration* $c$ consists of the arrows from $W$ to $V$, subject to (E0) and (E1), and of the arrows from the points of $W_0$ to the coordinates $u_1,\dots,u_h$. There are $22^{n_0}\,2^{n_0h}$ configurations. A configuration determines the sets $C_j$. Under the uniform distribution on configurations the points of $W_0$ are independent, each with a uniform $V$-pattern among the $22$ and independent fair coins for its arrows to the coordinates. So $|C_j|$ is binomial with $n_0$ trials and probability

$$
\pi_1=\pi,\qquad \pi_j=\pi2^{-(j-1)}\ (2\le j\le h+1),\qquad \pi_j=\pi2^{-h}\ (j\ge h+2).
$$

The least mean is $\mu=n_0\pi2^{-h}>n_0/(44K_0)$, and $\mu\ge6\log k$ for $k\ge2^{18}$: at $k=2^{18}$, $K_0=32$, $h=5$ and $\mu=372>108$; for $k>2^{18}$, $n_0/(44K_0)\ge(k-\log k-27)/(44(\log k+15))$, which is at least $180>6\cdot18.01$ just above $2^{18}$ and whose ratio to $6\log k$ increases in $k$. ($\mu$ itself is not monotone: $h$ jumps from 5 to 6 at $k=2^{18}+1$.) Call $c$ *good* if $n_0\pi_j/2\le|C_j|\le2n_0\pi_j$ for every $j$. By Chernoff's bounds a configuration is not good with probability at most $2s\,e^{-\mu/8}\le2s\,k^{-0.75/\ln2}\le2s\,k^{-1.08}\le\frac12$. For a good configuration

$$
\sum_j|C_j|\ \le\ 2n_0\pi\Big(1+\sum_{j=2}^{h+1}2^{-(j-1)}+(K_0-1)2^{-h}\Big)\ \le\ 6n_0\pi=\tfrac3{11}n_0 ,\qquad |C_j|\ge\mu/2\ge3\log k .
$$

**The frames with a given good configuration.** Fix a good $c$ and let $\Omega_c$ be the set of frames of $\mathcal W(\mathcal F,n)$ with the configuration $c$ that satisfy (E2). Besides the arrows of $c$, a frame of $\mathcal W(\mathcal F,n)$ has the arrows among the points of $W$ (loops included) other than those from $W_0$ to the coordinates: $n^2-n_0h$ arrows. In $\Omega_c$ the arrows from $u_j$ to $C_j$ are absent and the others are arbitrary; call the others *free*. (The arrows from $u_j$ to $C_j$ go from a special point to $W_0$, so they are not arrows of $c$, and for different $j$ they are different.) So

$$
|\Omega_c|=2^{\,n^2-n_0h-\sum_j|C_j|}\ \ge\ 2^{\,n^2-n_0h-\frac3{11}n_0},
$$

and in a uniform random frame of $\Omega_c$ the free arrows are independent fair coins.

*(E3).* For $j$ and $w\in W$, $w\ne u_j$, the arrows from $w$ to the points of $C_j$ are free: they go to points of $W_0$, so they are not arrows of $c$; and if $w=u_i$, $i\ne j$, its arrows that are not free go to $C_i$, which is disjoint from $C_j$. So $w$ has no arrow to $C_j$ with probability $2^{-|C_j|}\le k^{-3}$, and (E3) fails with probability at most $s\,n\,k^{-3}\le1/k$.

*Congruences.* Let $\mathcal G$ be uniform in $\Omega_c$ and let $\Theta$ be the set of divisions of the points into at least two blocks and fewer blocks than points in which every point of $V$ and every special point is a block on its own. For $\theta\in\Theta$ let $Q$ be the set of the points of $W$ that are blocks on their own, $Q'=Q\setminus\{u_1,\dots,u_h\}$, $D=W\setminus Q$, $d=|D|\ge1$, and $d_P$, $b$ the numbers of points and of blocks in the pure blocks with at least two points. Then $D\subseteq W_0$, and $\sigma:=|Q'|=n-d-h$. If $\theta$ is a congruence, every $w\in A_W$ has an arrow to every point of $Q'$, and in a pure block $P$ with at least two points every $w$ other than its least point $r_P$ has arrows to exactly the points of $Q'$ that $r_P$ has arrows to. These are conditions on the $\sigma$ arrows from $w$ to $Q'$, for $d-b$ points $w\in W_0$; these arrows are free (they go from $W_0$ to points of $W$ that are not coordinates), and they are different arrows for different $w$. Conditioning on the arrows of the points $r_P$,

$$
P(\theta\text{ is a congruence of }\mathcal G)\le2^{-\sigma(d-b)},
$$

and the number of $\theta\in\Theta$ with given $d,d_P,b$ is at most $\binom nd\binom d{d_P}\binom{d_P}b\,b^{\,d_P-b}\le\binom nd4^dk^{d-b}$. We have $\sigma\ge|\{u_{h+1},\dots,u_s\}|=K_0\ge\log k+14$, and $\sigma=n-d-h\ge k/2$ when $d\le k/4$ (as $r+h\le k/4$). These are the facts that the computation of regime 1 in the proof of Theorem 189(b) uses (as in Theorem 194(b)), so

$$
P(\text{some }\theta\in\Theta\text{ is a congruence of }\mathcal G)\le2^{-k/8}.
$$

*Simple frames.* A frame of $\Omega_c$ with (E3) and without a congruence in $\Theta$ lies in $\mathcal B$, has no sink (Theorem 181(b)), and by (a) has no proper congruence; so it is simple. There are at least $|\Omega_c|(1-1/k-2^{-k/8})\ge\frac12|\Omega_c|$ of them.

**The count.** The sets $\Omega_c$ for different $c$ are disjoint. Summing over the good configurations, the number of simple frames in $\mathcal B$ is at least

$$
\tfrac12\,22^{n_0}2^{n_0h}\cdot\tfrac12\,2^{\,n^2-n_0h-\frac3{11}n_0}=2^{\,n^2+n_0(\log22-\frac3{11})-2}\ \ge\ 2^{\,n^2+4.186\,n_0-2}.
$$

With $k^2=n^2+12n+36$ and $n_0=n-s$: $k^2-(n^2+4.186n_0-2)=7.814n+4.186s+38\le7.82k$, since $4.186s+38\le0.006k$ for $k\ge2^{18}$ ($s\le\log k+15+h$ and $h\le\log\log k+2$). **Q.E.D. (b)**

## Proof of (c)

A class has at most $k!$ labelled frames (an isomorphism fixes $x$), and $\log k!\le k\log k-k$; so $\log N_k\ge k^2-7.82k-k\log k+k\ge k^2-k\log k-7k$. The share among the labelled frames is (b). The number of classes with $k$ non-central points is $\frac{2^{k^2}}{k!}(1+o(1))$ (proof of Theorem 172(b)), so the share of the axiom classes is at least $2^{k^2-7.82k}/k!$ divided by this, that is $2^{-7.82k}(1-o(1))\ge2^{-8k}$ for large $k$. **Q.E.D.**

## Remarks

- **The constant.** No attempt is made to optimise $7.82$. Of it, $6$ is the gadget (its six points see nothing outside), $6-\log22=1.54$ is (E1), and $\frac3{11}$ the missed cells. A gadget of $5$ points gives $5+\log\frac{32}6+1=8.4$, one of $7$ points $7+1+\frac6{64}=8.1$. The bound for $\log N_k$ uses $\log k!\le k\log k-k$ instead of $k\log k-k\log e+O(\log k)$; with Stirling's formula the loss is about $6.38k$. The factor 2 in the definition of a good configuration could also be brought close to 1, which gives about $7.68$ in place of $7.82$.
- **What is still open.** The share of the axiom frames among the labelled frames is between $2^{-7.82k}$ and $o(1)$ (the proof of Theorem 172 gives no bound better than about $1/\log k$). Whether it is exponentially small is open. (*Added later in December 2026:* it is at most $\exp(-k^{1-\delta})$ for every $\delta>0$ and large $k$, [Theorem 196](196-the-share-of-axiom-frames-is-nearly-exponentially-small.md); whether it is at most $2^{-ck}$ is still open.) A frame in which every non-central point has an arrow to a non-central point has the congruence with the two blocks $\{x\}$ and the rest, so a simple frame has a point without arrows to non-central points, and the share of the *simple* frames is at most $k2^{-k}$: for simple frames the answer is $2^{-\Theta(k)}$. Axiom frames need not be simple, and nothing is known about the number of those that are not. (*Added later in December 2026:* at least $2^{k^2-9.82k}$ labelled axiom frames are not simple, [Theorem 197](197-axiom-frames-that-are-not-simple.md); which kind is the larger is open. The share of the simple frames is at most $\frac43k^2\,2^{-1.415k}$, [Proposition 198](198-an-upper-bound-for-the-simple-frames.md). The bounds of this theorem are superseded by [Theorem 199](199-the-share-of-the-simple-frames.md): the share of the simple frames is $3^{-k+o(k)}$, and $\log N_k\ge k^2-k\log k-0.143k-o(k)$.)
- *Checks.* `scripts/thm195_check.py`: (1) brute force over all divisions of small frames of $\mathcal B$ (a gadget of 5 points; a chain of two special points with 4 or 5 further points, which is a member of $\mathcal B$, and a variant with 6 further points, $u_1$ and two second-layer points but without the chain point $u_2$, which is covered by the claim in the proof of (a) and is not a member of $\mathcal B$; the frames of the variant are built, not drawn by rejection: one point is placed in each cell and missing arrows into the cells are added): in every frame, every proper congruence has the gadget points and the special points as blocks on their own; (2) the inequalities of (b) and (c) for $k=2^{18},\dots,2^{300}$.
- Checked by a second AI session, not reviewed by a person. Verdict: correct. The referee checked the disjointness of the sets $C_j$ and that nothing is circular, (a) against Proposition 167(b) (a block that meets $C$ contains no special point and lies in $C$; $b_3=\mathbf1$; the order of the induction), the configurations and the binomial laws, the free arrows, the congruence count with $\sigma=n-d-h$ and regime 1 of Theorem 189(b) line by line, the final arithmetic in exact rationals, (c), and the remark on simple frames. Its own code (C, gadgets by random search, $b_3$ sometimes $\mathbf1$) found no violation of (a) in 5,586 frames of $\mathcal B$ with up to 9 further points, chains of two or three special points and second-layer points, while without (E3), (E0) or (E2) violations appear (518, 360 and 652 frames); and it asserted the inequalities of (b) and (c) for 322,782 values of $k$, including every integer from $2^{18}$ to $2^{18}+300{,}000$ and the jumps of $h$. Its corrections are made: the justification of $\mu\ge6\log k$ (the monotonicity claimed first was false), the description of the third family of the script, and wording. Not covered by its brute force: two coordinates together with second-layer points (too large).
- *Lean: verified (26 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S195*.lean`; theorems `S195a`, `S195a_labelled`, `S195b`, `S195b_std`, `S195c_share`): (a) for any frame and any simple gadget, (b) for k ≥ 2^18 with the book's parameters, and the share of the simple frames in (c), at least 2^{−7.82k}; with a fixed layout of the points, the exact measure of Ω, an exponential moment for the tails and a union bound over witnesses for the congruences. Not verified: log N_k and the share of the axiom classes in (c). Finding: the exact weight would give about 2^{k²−7.65k−O(log k)} in (b) (not carried into the text). No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the statements on classes of (c) (26 December 2026)* (`Maths/Statements/S195c.lean`; theorems `S195c_classes_log`, `S195c_Nk`, `S195c_class_share`, `S195c_iso_share`): for k ≥ 2^18, log N_k ≥ k² − k log k − 7k and the share of the axiom classes at least 2^{−8k}, for sets of non-isomorphic frames, relabelling classes and isomorphism classes. The proof gives −6.82k (not carried into the text). By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
