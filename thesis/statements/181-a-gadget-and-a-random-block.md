# Theorem 181: A small simple frame and a random block that it does not see; $2^{k^2-O(k\log k)}$ axiom classes

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. From the question how the number of axiom frames grows ([axiom-patterns.md](../axiom-patterns.md)); improves the lower bound of [Theorem 175](175-one-point-extensions.md). [Index and notation](README.md).*

Notation as in [Theorem 175](175-one-point-extensions.md): a frame has a central point $x$ and non-central points; congruences and quotients are as in [Proposition 167](167-congruences-and-images.md); a congruence is *proper* if it has at least two blocks and fewer blocks than the frame has points; a frame is *simple* if it has no sink and no proper congruence, and a simple frame is an axiom frame for every $p$ (Theorem 175(a)). For a point $v$ of a frame on the non-central points $V$, $N(v)$ is the set of points of $V$ to which $v$ has no arrow. Logarithms are to base $2$.

**The frames.** Let $\mathcal F$ be a frame with non-central points $V$, $|V|=m$, and let $W$ be a set of $n$ further points. $\mathcal W(\mathcal F,n)$ is the set of frames on the non-central points $V\cup W$ such that:

- the restriction to $V$ (with $x$) is $\mathcal F$;
- no point of $V$ has an arrow to a point of $W$;
- $x$ and every point of $W$ have arrows to each other;
- the arrows from the points of $W$ to the points of $V\cup W$, loops included, are arbitrary.

So $|\mathcal W(\mathcal F,n)|=2^{nk}$ with $k=m+n$; a uniform random member has these $nk$ arrows as independent fair coins.

**Theorem 181.** (a) For every $m\ge1$ there is a simple frame $\mathcal F_m$ with $m$ non-central points in which $|N(v)|\ge(m-1)/3$ for every $v$.

(b) Let $k\ge181$, $m=\lceil24\log k\rceil$, $n=k-m$, and let $\mathcal F$ be a simple frame with $m$ non-central points and $|N(v)|\ge m/4$ for every $v$ (for example $\mathcal F_m$). Then at least $(1-5/k)\,2^{nk}$ frames of $\mathcal W(\mathcal F,n)$ are simple.

(c) Hence, for every fixed $0<p<1$ and $k\ge181$, the number $N_k$ of axiom classes with $k$ non-central points satisfies

$$
\log N_k\ \ge\ k(k-\lceil24\log k\rceil)-\log k!-1\ \ge\ k^2-25\,k\log k,
$$

and with [Theorem 172](172-almost-no-frame-is-an-axiom-frame.md) ($N_k=o(2^{k^2}/k!)$), $\log N_k=k^2-\Theta(k\log k)$. In particular the constant in the exponent is $1$; Theorem 175 gave $\tfrac12$.

*Proof of (a).* Build $\mathcal F_m$ as a member of the family $T_m$ of Theorem 175(d): start with $K_2$ and add points $y_2,\dots,y_m$ one at a time, where $y_{j+1}$ is the point $w$ of $\mathcal F^{O,\ell}$ added to the frame on $y_1,\dots,y_j$, with $(O,\ell)$ not a twin and, in addition, $|O|\ge\lceil j/3\rceil$. For $j\le3$ this asks only $O\ne\emptyset$, so the frame on $y_1,\dots,y_4$ can be any member of $T_4$ (Theorem 175, table). For $j\ge4$, at least half of the subsets of a $j$-set have at least $\lceil j/2\rceil\ge\lceil j/3\rceil$ elements, so there are at least $2^j$ pairs $(O,\ell)$ with $|O|\ge\lceil j/3\rceil$; at most $3j<2^j$ of them are twins. The frame is simple by Theorem 175(b). Every point misses every later point, and $y_i$ ($i\ge2$) misses its set $O$, so $|N(y_i)|\ge(m-i)+\lceil(i-1)/3\rceil\ge(m-1)/3$; the bound is linear in $i$, and $|N(y_1)|=m$.

*Proof of (b).* Fix a frame $\mathcal G\in\mathcal W(\mathcal F,n)$.

*No sink.* A point of $W$ receives no arrow from the points of $V$ ($m\ge1$). A point $v\in V$ is not a sink of $\mathcal F$, so some point of $V$ has no arrow to $v$.

*Restriction.* Let $\theta$ be a congruence of $\mathcal G$, and let $\theta'$ be its restriction to $V\cup\{x\}$: the non-empty sets $C\cap(V\cup\{x\})$, $C$ a block. As in the proof of Theorem 175, $\theta'$ is a congruence of $\mathcal F$: a point of $V$ has no arrow into $W$, so it has an arrow into $C$ iff it has one into $C\cap V$; $x$ has arrows into everything; so "all or none" for $\theta$ gives it for $\theta'$, and a point of the central block of $\theta'$ has an arrow into every block of $\theta'$. Since $\mathcal F$ is simple, $\theta'$ is not proper, so it has one block or $m+1$ blocks.

- *One block.* Then the central block $A$ of $\theta$ contains $V$. A non-central block of $\theta$ lies in $W$, and the points of $V\subseteq A$ would need an arrow into it (Proposition 167(b)(i)), which they do not have. So $\theta$ has one block and is not proper.
- *$m+1$ blocks.* Then every block of $\theta$ contains at most one point of $V$, and $A\cap V=\emptyset$.

So it remains to bound the probability that some proper congruence of the second kind exists. Such a $\theta$ has the blocks

- $A=\{x\}\cup A_W$, $A_W\subseteq W$;
- $M_v=\{v\}\cup W_v$ for $v\in V$, $W_v\subseteq W$ (the *mixed* blocks);
- blocks contained in $W$ (the *pure* blocks); $Q\subseteq W$ is the set of points that form a pure block on their own.

Let $S=\{u\in V:W_u=\emptyset\}$, $U=V\setminus S$, $D=W\setminus Q$, $d=|D|$, and let $E\subseteq D$ be the set of points in mixed blocks or in pure blocks with at least two points; $A_W=D\setminus E$. If $d=0$, every block is a single point, so $\theta$ is not proper; hence $d\ge1$. The congruence conditions give, for a point $w\in W$:

- (R1) if $w\in A_W$, then $w$ has an arrow into every non-central block (Proposition 167(b)(i));
- (R2) if $w\in W_v$, then $w$ has an arrow into a block $C$ iff $v$ has. The point $v$ has no arrow into a pure block, and has an arrow into $M_u$ iff $v\to u$. So $w$ has no arrow into any pure block, and none to any $u\in N(v)$;
- (R3) the points of a pure block with at least two points have arrows into the same blocks.

All three are conditions on the out-arrows of $w$ only (in (R3), of $w$ and of one fixed point of its block). Fix $\theta$ and put $K=6\log k$ and $\sigma=|S|+|Q|$.

*Regime 1: $\sigma\ge K$.* The sets $\{u\}$, $u\in S$, and $\{q\}$, $q\in Q$, are blocks. For $w\in A_W$, (R1) fixes the $\sigma$ arrows from $w$ to $S\cup Q$ (all present). For $w\in W_v$, (R2) fixes them ($w\to u$ iff $v\to u$ for $u\in S$; none to $Q$). In a pure block $P$ with at least two points, let $r_P$ be its least point; (R3) says that every other $w\in P$ has the same $\sigma$ arrows to $S\cup Q$ as $r_P$. Condition on the out-arrows of all the points $r_P$. The remaining conditions concern the out-arrows of distinct points, so they are independent, and each has probability $2^{-\sigma}$ given the out-arrows of the points $r_P$. The points of $D$ other than the $r_P$ number at least $d/2$ (a pure block with $p\ge2$ points has $p-1\ge p/2$ of them). So

$$
P(\theta\text{ is a congruence})\ \le\ 2^{-\sigma d/2}\ \le\ 2^{-3d\log k}=k^{-3d}.
$$

*Regime 2: $\sigma<K$.* Then $|U|=m-|S|>m-K\ge3K=18\log k$, since $m\ge24\log k=4K$. Every $u\in U$ has $W_u\ne\emptyset$, so the number $B$ of points in mixed blocks is at least $|U|>18\log k$. Let $\Pi$ be the number of points in pure blocks with at least two points; $|E|=B+\Pi$. By (R2), a point $w\in W_v$ has no arrow to the $|N(v)|\ge m/4$ points of $N(v)$ and none to the $\Pi$ points of the larger pure blocks. These conditions for distinct $w$ concern disjoint sets of arrows, so

$$
P(\theta\text{ is a congruence})\ \le\ 2^{-B(m/4+\Pi)}\ \le\ 2^{-6B\log k-18\,\Pi\log k}\ \le\ k^{-6|E|},
$$

using $m/4\ge6\log k$ and $B>18\log k$.

*Union bound.* In regime 1, $\theta$ is determined by $D$ and, for each point of $D$, its label: $A$, a point $v\in V$, or the least point of its pure block. There are at most $\binom nd(1+m+d)^d\le(2k^2)^d$ such $\theta$ with $|D|=d$, so regime 1 contributes at most

$$
\sum_{d\ge1}(2k^2)^dk^{-3d}=\sum_{d\ge1}(2/k)^d\le4/k .
$$

In regime 2, $\theta$ is determined by $Q$, by $E$ with the labels of its points (a point $v\in V$ or the least point of the block), and $A_W=W\setminus(Q\cup E)$. With $|Q|=q<K$ and $|E|=e>18\log k$ there are at most $k^q(2k^2)^e$ of them, so regime 2 contributes at most

$$
\sum_{q<K}k^q\sum_{e>18\log k}\Big(\frac2{k^4}\Big)^e\ \le\ 2k^K\cdot2\Big(\frac2{k^4}\Big)^{18\log k}=4\cdot2^{6\log^2k+18\log k-72\log^2k}\ \le\ \frac1k .
$$

So a uniform random $\mathcal G\in\mathcal W(\mathcal F,n)$ has a proper congruence with probability at most $5/k$. With no sink, it is simple with probability at least $1-5/k$.

*Proof of (c).* By (a), $\mathcal F_m$ satisfies the hypothesis of (b), since $(m-1)/3\ge m/4$ for $m\ge4$ (and $m\ge180$ for $k\ge181$); $m<k$ for every $k\ge181$ (`scripts/thm181_check.py`). The frames of $\mathcal W(\mathcal F_m,n)$ are distinct labelled frames with $k$ non-central points, and at least $(1-5/k)2^{nk}\ge2^{nk-1}$ of them are simple, hence axiom frames for every $p$ (Theorem 175(a)). An isomorphism class contains at most $k!$ labelled frames. So $N_k\ge2^{k(k-m)-1}/k!$, and $\log k!=k\log k-O(k)$. The upper bound is Theorem 172. **Q.E.D.**

## Remarks

- **Why this escapes Theorem 172.** In a random frame the points can be sorted into large groups by their arrows into about $\log k$ points, and the quotient by such a sorting has no sink. Here the $m$ points of $V$ play the role of those points, but they are fixed in advance and see nothing of $W$. In a congruence they stay apart (they form a simple frame), so every point of $W$ must either copy one of them, which costs its arrows to the $m/4$ points that it would have to miss, or be told apart from the others by its random arrows into $V$ and the singleton blocks. The family is otherwise as random as possible: all but $mk=O(k\log k)$ of the $k^2$ arrows are free.
- **Sharpened since:** [Theorem 189](189-gadget-of-two-log-k-points.md) shows that $\lceil2\log k\rceil+33$ gadget points suffice and that fewer than about $\log k$ do not, for this construction.
- **The second-order term.** $\log N_k$ lies between $k^2-25k\log k$ and $k^2-k\log k+O(k)$. The constant $24$ in $m$ is not optimised; the proof needs $m\ge C\log k$ for some $C$, so it cannot reach $k^2-(1+o(1))k\log k$. Whether the share of axiom frames among all labelled frames is $2^{-o(k\log k)}$ is open (Theorem 172 shows only that it tends to $0$; here it is at least $2^{-mk-1}$). *Added later (December 2026):* it is; [Theorem 194](194-special-points-that-miss-a-cell.md) gives $\log N_k\ge k^2-k\log k-k\log\log k-6k$ with a gadget of about $\log\log k$ points, by counting a subfamily. (*Added 11 December 2026:* now $\log N_k\ge k^2-k\log k-0.143k-o(k)$ and a share of at least $3^{-k-o(k)}$, [Theorem 199](199-the-share-of-the-simple-frames.md).)
- **Small sizes** (`scripts/thm181_check.py`, which builds $\mathcal F_m$ for $m\le8$, tests $\mathcal F_1,\dots,\mathcal F_7$, and tests the frames by brute force over all divisions into blocks): $\mathcal F_1,\dots,\mathcal F_7$ are simple. For random members of $\mathcal W(\mathcal F_m,n)$ the share that is simple already tends to grow with $m$ (samples of 30, so noisy): 2, 10, 14, 25, 23, 26 and 28 of 30 for $(m,n)=(2,2),(3,2),(3,3),(4,3),(4,4),(5,3),(5,4)$.
- **Relation to one-point extensions.** Theorem 175 adds points one at a time, each unseen by the earlier points, which leaves only the arrows from each new point to the earlier ones free ($k^2/2$ bits). Here only the $m$ points of the gadget are added that way; the remaining $n$ points are added all at once and see each other freely.
- Checked by a second AI session, not reviewed by a person. Correct: the referee checked every step by hand, including the construction in (a), (R1) to (R3), the independence in both regimes, the encoding and counting of the congruences and the sums. Its own code (not reusing `thm181_check.py`) found no sink and all 839 proper congruences of random small frames with a discrete restriction to $V$ and none violating (R1) to (R3); exact probabilities of 1,600 random divisions satisfied the charges of both regimes, and exact counts of the divisions were below the bound used. Its wording fixes (the error term in (c), the base of the construction in (a), the conditioning in regime 1) are made.
- *Lean: verified (26 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S181Bad.lean`, `S181`; theorems `S181a`, `S181b`, `S181c`, `S181c_Nk`): for k ≥ 181 and every 0 < p < 1; (a) with the gadget of Theorem 189(a), (b) by the union bound of Theorem 189 in place of the two regimes, (c) with Stirling's bound. Not verified: the comparison with Theorem 172. Findings (no error): (b) holds with 1 − 3/k; for k up to about 250 the bound of (c) is negative. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
