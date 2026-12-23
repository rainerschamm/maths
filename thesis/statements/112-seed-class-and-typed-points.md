# Theorem 112: A seed without a loop, its class, and points that differ only at the class

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

In frame 30139 of [Theorem 59](059-chains.md) an independent set $S$ whose class $C=Z(S)\setminus S$ has a prescribed size $0.45L$ determines the partition: the other clusters are cut out of the *pools* of points with given arrows to and from $C$. The same construction works with any number of further clusters, as long as each of them differs from a complete point only in its arrows to and from the class (and at most one of them in an arrow from the seed).

**The frames.** Let $\mathcal F$ have central point $x$ and non-central points $s$, $c$ and the points of a set $T$ (the *third points*), such that:

- (T1) $s$ has no loop, $c$ has no arrow to $s$, and every point of $T$ has an arrow to $s$. So $N_s=\{s,c\}$.
- (T2) $c$ has a loop, and $s$ has an arrow to $c$.
- (T3) Every point of $T$ has a loop, and all arrows between different points of $T$ are present.
- (T4) $s$ has arrows to all points of $T$, except possibly one; that point, if there is one, is called $r$, and it has arrows to and from $c$.
- (T5) Some point $f\in T$, $f\ne r$, has no arrow to $c$ and receives one from $c$.

Nothing else is assumed about the arrows between $c$ and the points of $T$. Give a third point $t$ the *type*

| Type | $t\to c$ | $c\to t$ |
|---|---|---|
| Z | absent | present |
| B | absent | absent |
| D | present | absent |
| N | present | present |

So $N_c$ consists of the points of types Z and B; $N_t=\{c\}$ for $t$ of type B or D, $N_r=\{s\}$, and $N_t=\emptyset$ for the other points of types Z and N; $r$ has type N and $f$ type Z.

**Theorem 112.** For $p=\tfrac12$, a frame with (T1) to (T5) is present.

Examples: frame 221 ($T$ = one point of type Z), 30139 (types B, Z), 30203 (D, Z), 16253 (Z, and $r$), 30651 and 30655, which were known; and the six-point classes 16047863 (B, B, Z), 16048119 (B, D, Z), 16113399 (B, Z, Z), 16121591 (D, Z, Z), 8370043 (B, Z, $r$) and 8372091 (Z, Z, $r$), which were open.

Without (T5) the statement is false: frames 213, 29883 and 29951 satisfy (T1) to (T4) and are absent.

### Sizes

$L=\log_2n$. Let $\gamma\in\Lambda_n\cap[1.6,3.2)$, let $k$ be the integer with $U=n2^{-k}=\gamma L$, and $c_0=\lfloor0.4L\rfloor$. Let $m$ be the number of points of $\mathcal F$. Let $W''$ be the number of independent $k$-sets $S$ with $|Z(S)\setminus S|=c_0$, and $W$ the number of those for which the construction below gives a partition.

*The second moment of $W''$.* As for frame 30139 in [Theorem 59](059-chains.md): since $c_0\le U$ and $kU^{2}\le29L^{3}$, step 3 of the proof of [Theorem 55](055-frame-221-every-p.md) (a) applies as it stands, and step 1 with the bound of [Lemma 46](046-frame-215-first-moment.md):

$$
E[W'']\ge\frac{c}{L}\Big(\frac{eU}k\Big)^{k}\Big(\frac{eU}{c_0}\Big)^{c_0}e^{-U}\ge L^{-C}\exp\Big(L\big[1+\ln\gamma+\chi\,(1+\ln\tfrac\gamma\chi)-\gamma\big]\Big),\qquad\chi=0.4 .
$$

The bracket is concave in $\gamma$; it is $0.82$ at $\gamma=1.6$ and $0.19$ at $\gamma=3.2$. So $E[W'']\to\infty$ and $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.

### Given $S$ and $C$, the rest works with probability near 1

Condition on $S$ being independent and $Z(S)\setminus S=C$, a fixed set of $c_0$ points. Only arrows that end in $S$ are involved. Write $V'$ for the set of points outside $S\cup C$.

**Stage 0.** Every point of $S\cup C$ sends an arrow into $C$, except with probability $2L\,2^{-c_0}\le4L\,n^{-0.4}$.

**Stage 1 (the point $r$, if there is one).** Look at the arrows from $S$ to $V'$. Let $R_S$ be the set of points of $V'$ that receive none; $|R_S|$ is binomial with mean $(n-k-c_0)2^{-k}=(1-o(1))\,\gamma L\ge1.59L$, so $1.5L\le|R_S|\le4L$ outside an event of probability $n^{-c'}$ (Chernoff). Look at the arrows from $R_S$ to $C$. Outside an event of probability $4L\,2^{-c_0}$ every point of $R_S$ sends one. Put $P_r=R_S$. If there is no point $r$, this stage is omitted, and $R_S=\emptyset$ below.

A point $u\in V'\setminus R_S$ is now known to receive at least one arrow from $S$. Given this, the arrows from a fixed point of $S$ to different points $u$ are still independent, and each is absent with probability $(\frac12-2^{-k})/(1-2^{-k})\le\frac12$.

**Stage 2 (the pools).** Divide $V'\setminus R_S$, in the order of the points, into $m-2$ blocks of equal size (up to one point): $W_t$ for $t\in T$, and $W_0$ (the block $W_r$ is not used). Look at the arrows from $V'\setminus R_S$ to $C$; let $Z_C$ be the set of points of $V'\setminus R_S$ that send none. For $t$ of type B or D look also at the arrows from $C$ to $W_t$. The *pool* $\Pi_t$ of $t\in T\setminus\{r\}$ is the set of points $u\in W_t$ with

- type Z: $u\in Z_C$;
- type B: $u\in Z_C$, and $u$ receives no arrow from $C$;
- type D: $u\notin Z_C$, and $u$ receives no arrow from $C$;
- type N: $u\notin Z_C$.

A point of $W_t$ lies in $\Pi_t$ with probability at least $2^{-2c_0}\ge n^{-0.8}$, independently. So $|\Pi_t|\ge n^{0.19}$ for every $t$, outside an event of probability $e^{-n^{0.1}}$.

The arrows that have been looked at are: those that end in $S$; those from $S$ to $V'$; those from $V'$ to $C$; those from $C$ to the blocks of the points of types B and D. In particular no arrow between two points of $V'$ has been looked at, and no arrow from $C$ into the block of a point of type Z or N.

**Stage 3 (the clusters).**

- For $t\in T\setminus\{r\}$ of type B, D or N, let $P_t$ be the set of the first $\lceil2L\rceil$ points of $\Pi_t$.
- Let $f_1,\dots,f_j$ be the points of type Z ($j\ge1$ by (T5)). Put $P_{f_i}=\Pi_{f_i}$ for $i\ge2$, and let $P_{f_1}$ be the set of all points of $Z_C$ that are in none of the clusters defined so far. It contains $\Pi_{f_1}$.
- $A$ is the set of all points of $V'\setminus R_S$ that are not in $Z_C$ and in none of the clusters. It contains the points of $W_0$ outside $Z_C$, at least $n/(2m)$ of them outside an event of probability $e^{-cn}$.

**The arrows that must be present.** Outside an event of probability $O(n^{-1/2})$:

- *Into $P_t$, $t$ of type B, D or N, from a point of $V'$ or $R_S$.* These arrows join points of $V'$ and have not been looked at, and $P_t$ was chosen by arrows to and from $C$ only. A given point sends none with probability $2^{-\lceil2L\rceil}\le n^{-2}$.
- *Into $P_t$, $t$ of type N, from a point of $C$.* Not looked at; the same bound.
- *Into $P_t$, $t\ne r$, from a point of $S$.* The points of $P_t$ are outside $R_S$, so by the remark in stage 1 a given point of $S$ sends no arrow into $P_t$ with probability at most $2^{-|P_t|}\le n^{-2}$.
- *Into $P_{f_i}$.* It contains $\Pi_{f_i}$, at least $n^{0.19}$ points of $W_{f_i}$, which were selected by their own arrows to $C$. The arrows into them from $V'$ and from $C$ have not been looked at; those from $S$ are covered by the remark in stage 1. So every point sends an arrow into $P_{f_i}$, except with probability $n2^{-n^{0.19}}$.
- *Into $A$.* The same, with the points of $W_0$ outside $Z_C$.
- *Into $P_r$, from a point other than those of $S$.* $P_r=R_S$ was selected by the arrows from $S$ to it and from it to $C$; the arrows into it from $V'\cup C$ (loops included) have not been looked at. A given point sends none with probability at most $2^{-1.5L}=n^{-1.5}$.
- *Into $S$ and into $C$.* Every point outside $S\cup C$ sends an arrow into $S$ (by the conditioning); the points of $S\cup C$ send arrows into $C$ (stage 0); a point of $V'$ sends an arrow into $C$ exactly if it is not in $Z_C$ and, for the points of $R_S$, by stage 1.

**It is a partition.** The sets $S$, $C$, $P_t$ ($t\in T$) and $A$ are disjoint, non-empty and cover all points. By [Lemma 38](038-set-equations.md) it has to be checked that $Z(P_u)=\bigcup_{w\in N_u}P_w$ for every point $u$ of $\mathcal F$.

- $Z(S)=S\cup C$: the conditioning.
- $Z(C)$: no point of $S\cup C$ or of $P_r$ is in it. A point of $V'\setminus R_S$ is in it exactly if it lies in $Z_C$, and the points of $Z_C$ are exactly the points of the clusters of types Z and B: the clusters of types Z and B lie in $Z_C$ by their pools, those of types D and N and $A$ lie outside, and $P_{f_1}$ takes all the remaining points of $Z_C$.
- $Z(P_t)$ for $t$ of type B or D: the points of $C$ send no arrow into $P_t$ by the pool, and every other point sends one.
- $Z(P_r)=S$: the points of $S$ send no arrow into $R_S$, every other point sends one.
- $Z(P_t)=\emptyset$ for the other points of types Z and N, and $Z(A)=\emptyset$.

So $E[W]\ge(1-\varepsilon_n)E[W'']$ and $P(W=0)\to0$, as in [Theorem 55](055-frame-221-every-p.md). **Q.E.D.**

## Remarks and checks

- **Why $\gamma\ge1.6$ and $\chi=0.4$.** The point $r$ needs a set of at least $1.5L$ points that receive no arrow from $S$; there are about $\gamma L$. This is the condition of frame 16253 in Theorem 59. A larger $\gamma$ makes independent $k$-sets rarer, and a class of $0.4L$ points makes up for it. For a point of type B the pool has about $n^{1-2\chi}$ points, which is why $\chi<\frac12$.
- **At most one point $r$.** Two such points would need $3L$ points without an arrow from $S$, so a window like $[3.2,6.4)$ for $\gamma$; at $\gamma=6.4$ the bracket is negative for every $\chi\le\frac12$. A point $r$ of another type would need points that receive no arrow from $S$ and have no arrow to $C$ (or none from $C$); there are none.
- **The classifier.** `CentralFrames.seedClass` returns 1 for these frames. Among all frames with at most six points it holds for 20 classes; none of them is absent by any rule (`CentralFramesTest`), and 6 six-point classes had been open.
- Checked by a second AI session, not reviewed by a person. It found no mathematical gap (fixed: a probability $O(1/n)$ that is $O(n^{-1/2})$, the number of blocks, and the wording of the citation of Theorem 55). It tested (T1) to (T5) with a program of its own and found the same 20 classes, none absent or oscillating by any rule. Its simulation of class 16047863 (all independent sets $S$, three fixed divisions of the pool into two clusters) found a partition in 0 of 200 frames at $n=40$, 1 of 100 at $n=80$, 0 of 40 at $n=160$, 3 of 16 at $n=320$ and 1 of 6 at $n=640$: the construction gives partitions, but they are rare at these sizes, and the search is much narrower than the theorem.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the changed sizes were carried through all four ranges of Theorem 55's step 3, which applies as it stands; the first-moment bracket is positive at every position of $n$ (end values $0.824$ and $0.195$). Precision: the bound $n^{-c'}$ of stage 1 has $c'\approx0.004$ (mean $1.59L$ against $1.5L$), so the convergence is extremely slow. (In the first bullet of the required arrows, "from a point of $V'$ or $R_S$" is redundant: $R_S\subseteq V'$.) In all of these, $W$ counts seeds or configurations for which one fixed construction succeeds, and only $W\ge1$ is used, so nothing is overcounted.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S112`, `S112_chi`, `S112_six` (`Maths/Statements/S112.lean`, `Maths/Random/S112*.lean`): the theorem under (T1)–(T5) as stated, at p = 1/2, limit only, and all twelve examples (checked against (T1)–(T5) by `decide`); sizes in a narrower window, the second moment of Theorem 200 instead of the bracket, Chebyshev for Chernoff; the remarks after the theorem not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
