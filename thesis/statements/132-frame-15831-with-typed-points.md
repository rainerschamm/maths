# Theorem 132: Frame 15831 and frame 30653 with further points that differ only at the third point

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

In frame 15831 ([Theorem 125](125-frame-15831-second-moment.md)) one independent set $S$ determines its class $C$ and the small set $T=Z(C)$ of about $2\log_2L$ points, and the last cluster $P_w$ is the set of the points that send no arrow into $T$. Here $P_w$ is split, by the method of [Theorem 112](112-seed-class-and-typed-points.md) with $T$ in the place of the class: further clusters that differ from a complete point only in their arrows to and from $T$ are cut out of *pools*. The same works when the third point $t$ has a loop (then $T$ need not be independent; frame 30653 of [Theorem 59](059-chains.md) is the smallest such frame). The second moment is that of Theorem 125, unchanged when $t$ has no loop and with one requirement changed when it has one.

**The frames.** Let $\mathcal F$ have central point $x$ and non-central points $s$, $c$, $t$ and the points of a set $R\neq\emptyset$ (the *further points*), such that:

- (R1) $s$ has no loop, $c$ has no arrow to $s$, and $t$ and every point of $R$ have an arrow to $s$. So $N_s=\{s,c\}$.
- (R2) $c$ has a loop, $s$ has an arrow to $c$, $t$ has no arrow to $c$, and every point of $R$ has an arrow to $c$. So $N_c=\{t\}$.
- (R3) $s$ and $c$ have arrows to $t$. The loop at $t$ may be present or absent.
- (R4) Every point of $R$ has a loop; all arrows between different points of $R$ are present, and $s$ and $c$ have arrows to every point of $R$.
- (R5) Some point $f\in R$ has no arrow to $t$ and receives one from $t$.

Nothing else is assumed about the arrows between $t$ and the points of $R$. Give a further point $r$ the *type*

| Type | $r\to t$ | $t\to r$ |
|---|---|---|
| Z | absent | present |
| B | absent | absent |
| D | present | absent |
| N | present | present |

So $N_t$ consists of the points of types Z and B, together with $t$ if $t$ has no loop; $N_r=\{t\}$ for $r$ of type B or D, and $N_r=\emptyset$ for $r$ of type Z or N; $N_x=\emptyset$. By [Lemma 38](038-set-equations.md), with clusters $S=P_s$, $C=P_c$, $T=P_t$, $P_r$ ($r\in R$) and $A=P_x$, a partition is a cover with

$$
S\text{ independent},\ Z(S)=S\cup C,\qquad Z(C)=T,\qquad Z(T)=\bigcup_{r\text{ of type Z or B}}P_r\ \cup\ \begin{cases}T&t\text{ without loop}\\ \emptyset&t\text{ with loop}\end{cases},
$$

$$
Z(P_r)=T\ (r\text{ of type B or D}),\qquad Z(P_r)=\emptyset\ (r\text{ of type Z or N}),\qquad Z(A)=\emptyset .
$$

**Theorem 132.** For $p=\tfrac12$, a frame with (R1) to (R5) is present.

Examples: 15831 ($t$ without loop, $R$ = one point of type Z) and 30653 ($t$ with loop, one point of type Z), which were known (Theorem 59); the six-point classes 8252927 (Z, N) and 16244607 ($t$ with loop; Z, N), which were present by Theorem 59 with a complete point, and 16242683 ($t$ with loop; Z, D), which was present by another rule; and the six-point classes

| class | absent arrows | $s,c,t$ | $t$ | further points |
|---|---|---|---|---|
| 8252911 | 15 25 33 43 54 55 | $y_3,y_4,y_5$ | no loop | $y_1$ Z, $y_2$ Z |
| 3667887 | 15 22 32 45 53 54 55 | $y_2,y_3,y_5$ | no loop | $y_1$ Z, $y_4$ B |
| 4128687 | 15 22 42 53 54 55 | $y_2,y_4,y_5$ | no loop | $y_1$ Z, $y_3$ D |
| 16244603 | 13 23 34 45 55 | $y_5,y_4,y_3$ | loop | $y_1$ Z, $y_2$ Z |
| 16242555 | 13 23 32 34 45 55 | $y_5,y_4,y_3$ | loop | $y_1$ Z, $y_2$ B |

which were open.

The construction needs (R5): with $|T|\approx2\log_2L$, $Z(T)$ contains about $n/L^2$ points outside $S\cup C\cup T$, and these cannot all lie in clusters that receive no arrow from $T$ (see the remarks). This says nothing about frames without (R5); some of them (for instance with $t$ looped and no point of type Z or B, where $Z(T)=\emptyset$) need a large $T$ and a different proof.

Throughout $L=\log_2n$, $M=L+1$; "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants; $m$ is the number of points of $\mathcal F$.

### Sizes, configurations, the event $G_\omega$

Exactly as in [Theorem 125](125-frame-15831-second-moment.md): $k$ is the smallest integer with $U=n2^{-k}\le2\sqrt2L$, $y=\lceil2\log_2L\rceil$, $c$ the smallest integer with $\mu=n2^{-c}\le2y$, and a configuration is a triple $\omega=(S,C,T)$ of disjoint sets of sizes $k,c,y$; $\mathcal U=S\cup C\cup T$ and $O$ is the set of the other points.

*If $t$ has no loop*, the forbidden pairs, the event $G_\omega$ (requirements (f), (d1), (d2), (d3)), $\pi$ and $W''$ are those of Theorem 125, word for word.

*If $t$ has a loop*, the forbidden pairs are $S\to S$, $C\to S$, $T\to C$ only (so $F=k^2+ck+yc$), and $G_\omega$ has the requirements (f), (d1), (d2), (d3) of Theorem 125 and

- (d4) every point of $T$ sends an arrow into $T$ (loops count).

The arrows of (d4) begin and end in $T$; the other requirements concern arrows that end in $S$ or $C$, or arrows from $S\cup C$ to $T$. So all requirements still concern disjoint sets of arrows, and

$$
\pi=2^{-F}(1-2^{-k})^{n-k-c}(1-2^{-c})^{n-y}(1-2^{-y})^{k+c}(1-2^{-y})^{y}.
$$

In both cases $S$ determines the configuration: $C=Z(S)\setminus S$ by (f) and (d1), and $T=Z(C)$ by (f) and (d2) (the forbidden pair $T\to C$ is present in both cases).

### Step 1: the expected number

*Without loop at $t$:* Theorem 125, step 1: $E[W'']\ge e^{1.25L-C_1\log^2L}$.

*With loop at $t$:* the same computation, with the factor $2^{-y^2}$ replaced by $(1-2^{-y})^{y}\ge1-y/L^{2}$; so $E[W'']\ge\exp(L\Phi_1(\gamma)-C_1\log L\cdot\log\log L)\ge e^{1.25L-C_1\log^2L}$ as well.

**Exact values** (`scripts/thm132_133_expected.py`, variants `B1-loopless` and `B1-looped`; $n=2^L$, grid $0.002$ in $L$ over $L_0\le L<L_0+10$):

| $L_0$ | 40 | 80 | 160 | 320 | 640 | 960 |
|---|---|---|---|---|---|---|
| no loop: min $\ln E[W'']$ | $-62.8$ | $-37.1$ | $17.7$ | $173.0$ | $522.7$ | $896.5$ |
| no loop: max | $-37.3$ | $-11.5$ | $60.0$ | $236.5$ | $629.0$ | $1043.3$ |
| loop: min | $31.2$ | $80.1$ | $173.7$ | $373.3$ | $772.9$ | $1173.8$ |
| loop: max | $53.5$ | $105.7$ | $216.0$ | $436.8$ | $879.3$ | $1320.6$ |

The first two rows reproduce the values of Theorem 125. Without loop the expected number exceeds $1$ at all sizes from $L\approx144.7$; with loop at all sizes $L\ge20$ scanned (grid $0.01$, $20\le L\le1000$).

### Step 2: the second moment of $W''$

*Without loop at $t$:* Theorem 125, step 2, unchanged: $E[W''^2]\le(1+o(1))E[W'']^2+(1+o(1))E[W'']$.

*With loop at $t$:* the same proof with these changes.

- *The lemma.* $\Lambda$ is now the sum of the products $x_{XX'}x_{YY'}$ over the nine pairs of forbidden pairs from $\{S\to S,C\to S,T\to C\}$; these are nine of the sixteen products of the lemma of Theorem 125. Dropping the other seven terms from $\Lambda$ only increases $Ma-\Lambda$, so the identity there becomes an inequality "$\ge$" with the same right side, and $\Lambda\le\frac45Ma$ when $i\le\frac34M$.
- *The far pairs.* For a point $v\notin\mathcal U\cup\mathcal U'$ the requirements are those of Theorem 125 ((d4) concerns only points of $T$). The lower bound for $\pi$ becomes $\pi\ge2^{-F}e_0^{\,n}(1-2^{-y})^{k+c+y}\ge(1-3/L)\,2^{-F}e_0^{\,n}$, and (1) holds as before. The rest is unchanged.
- *The close pairs.* Unchanged: the cost arrows begin in $U_0=\mathcal U\cup S'$, are not forbidden for $\omega$ (an arrow is forbidden only if it ends in $S$ and begins in $S\cup C$, or ends in $C$ and begins in $T$), and $G^-_\omega$, which now also drops (d4) (a requirement of points of $T\subseteq U_0$), still satisfies $P(G^-_\omega)\le(1+o(1))\pi$, since the dropped factor is $(1-2^{-y})^{-(k+c+y)}(1-3L/n)^{-2|U_0|}=1+o(1)$.

### Step 3: a good configuration gives a partition, with probability near 1

Fix $\omega$ and condition on $G_\omega$. This involves only arrows that end in $\mathcal U$ (for (d4): arrows inside $T$). In particular no arrow that ends in $O$ has been looked at, and no arrow from $O$ to $T$.

**Blocks and pools.** Divide $O$, in the order of the points, into $|R|+1$ blocks of equal size (up to one point): $W_r$ for $r\in R$, and $W_0$. Look at the arrows from $O$ to $T$; let $Z_T$ be the set of points of $O$ that send none. For $r$ of type B or D look also at the arrows from $T$ to $W_r$. The *pool* $\Pi_r$ of $r\in R$ is the set of points $u\in W_r$ with

- type Z: $u\in Z_T$;
- type B: $u\in Z_T$, and $u$ receives no arrow from $T$;
- type D: $u\notin Z_T$, and $u$ receives no arrow from $T$;
- type N: $u\notin Z_T$.

Since $\frac12L^{-2}<2^{-y}\le L^{-2}$, a point of $W_r$ lies in $\Pi_r$ with probability at least $\frac14L^{-4}$, independently of the other points (the events concern the arrows between $u$ and $T$). So $|\Pi_r|\ge n/(8mL^{4})$ for every $r$, and $|W_0\setminus Z_T|\ge n/(4m)$, outside an event of probability $e^{-n^{1/2}}$ (Chernoff).

The arrows looked at so far are: those of $G_\omega$ (ending in $\mathcal U$); those from $O$ to $T$; those from $T$ to the blocks of the points of types B and D. In particular no arrow between two points of $O$, no arrow from $S\cup C$ to $O$, and no arrow from $T$ into $W_0$ or into the block of a point of type Z or N has been looked at.

**The clusters.**

- For $r$ of type B, D or N let $P_r$ be the set of the first $\lceil2L\rceil$ points of $\Pi_r$.
- Let $f_1,\dots,f_j$ be the points of type Z ($j\ge1$ by (R5)). Put $P_{f_i}=\Pi_{f_i}$ for $i\ge2$, and let $P_{f_1}$ be the set of all points of $Z_T$ that are in none of the clusters defined so far. It contains $\Pi_{f_1}$.
- $A$ is the set of the points of $O\setminus Z_T$ that are in none of the clusters. It contains $W_0\setminus Z_T$.

**The arrows that must be present.** Outside an event of probability $O(n^{-1/2})$:

- *Into $P_r$, $r$ of type B, D or N, from a point of $S$, $C$ or $O$*, and *from a point of $T$ if $r$ has type N*: these arrows have not been looked at, and $P_r$ was chosen by the arrows between its points and $T$ only. A given point sends none with probability $2^{-\lceil2L\rceil}\le n^{-2}$.
- *Into $P_{f_i}$ and into $A$, from any point.* $P_{f_i}$ contains $\Pi_{f_i}$, and $A$ contains $W_0\setminus Z_T$, at least $n/(8mL^4)$ points each, which were selected by their arrows to $T$ (and, for no type used here, by arrows from $T$). No arrow into them has been looked at. So every point sends an arrow into each of these sets, except with probability $2mn\,2^{-n/(8mL^4)}$.

**It is a partition.** The sets $S$, $C$, $T$, $P_r$ ($r\in R$) and $A$ are disjoint, non-empty and cover all points. By Lemma 38:

- $Z(S)=S\cup C$: (f) and (d1).
- $Z(C)=T$: (f) and (d2).
- $Z(T)$: the points of $S\cup C$ are not in it by (d3); the points of $T$ are in it if $t$ has no loop (by (f)) and are not in it if $t$ has a loop (by (d4)); a point of $O$ is in it exactly if it lies in $Z_T$, and the points of $Z_T$ are exactly the points of the clusters of types Z and B: these clusters lie in $Z_T$ by their pools, the clusters of types D and N and $A$ lie outside $Z_T$, and $P_{f_1}$ takes all the remaining points of $Z_T$.
- $Z(P_r)=T$ for $r$ of type B or D: the points of $T$ send no arrow into $P_r$ by the pool, every other point sends one.
- $Z(P_r)=\emptyset$ for $r$ of type Z or N, and $Z(A)=\emptyset$.

So, with $W$ the number of configurations for which $G_\omega$ holds and this succeeds, $E[W]\ge(1-\varepsilon_n)E[W'']$, and $P(W=0)\to0$ exactly as at the end of Theorem 125. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** The second moment is cited from [Theorem 125](125-frame-15831-second-moment.md); for a looped $t$ the three changes are listed above. Step 3 is written in full; it is the pool construction of stages 2 and 3 of [Theorem 112](112-seed-class-and-typed-points.md) with $T$ in the place of $C$ and the conditioning of Theorem 125.
- **Why the construction needs (R5).** $Z_T$ has about $n2^{-y}\approx n/L^2$ points, and every one of them must lie in a cluster of type Z or B. A cluster of type B receives no arrow from $T$, so it can only take points of $Z_T$ that receive no arrow from $T$, about a fraction $L^{-2}$ of them. So a cluster of type Z must take the rest.
- **Why only differences at $t$.** A further point with an absent arrow to or from $s$ or $c$ would have to be cut out of a pool defined by arrows that end in $S$ or $C$, which the conditioning on $G_\omega$ has already fixed; that is a different construction (Theorems 112, 124, 126 to 129).
- **The predicate.** `CentralFrames.seedClassTypedAtT` recognises (R1) to (R5). Among all frames with at most six points it holds for 15831 and 30653 (five points, both CHAIN) and for eight six-point classes: 8252927 and 16244607 (CHAIN), 16242683 (MOMENT), and the five open classes 3667887, 4128687, 8252911, 16242555, 16244603 (`predicates-run.txt`). None is absent, oscillating or almost absent by any rule.
- **Numbers:** `scripts/thm132_133_expected.py` (table above).
- Checked by a second AI session, not reviewed by a person. It found no mathematical error or gap; it checked the hypotheses against what the proof uses, every "not looked at" claim of step 3 and every ordered pair of clusters, recomputed the expected numbers, ran an independent version of the hypotheses over all classes with 4 to 6 points (same result, none absent), and simulated 16244603 (all independent sets, the clusters as in the proof, a direct check of the definition): partitions in 3 of 30 frames at $n=40$, 1 of 20 at $n=50$, 2 of 10 at $n=60$, and the direct check never failed.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the three changes for a point $t$ with a loop carry through Theorem 125; the cost arrows are distinct, join two points of $U_0$, are not forbidden and are independent of $G^-_\omega$.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S132`, `S132_chi`, `S132_six` (`Maths/Statements/S132.lean`, `Maths/Random/S132*.lean`): the theorem under (R1)–(R5) as stated, at p = 1/2, limit only, with frames 15831 and 30653 and the eight six-point classes (among them the five of the table) checked by `decide`; step 3 by a global event instead of conditioning; the remarks not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
