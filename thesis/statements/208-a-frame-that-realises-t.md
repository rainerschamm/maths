# Theorem 208: A frame with ten non-central points that is present by an independent set with a distinguished point; five seven-point classes; the type $t$ on a present frame

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. Decides the test case of [Proposition 206](206-one-variable-depth-three.md)(d) and [Theorem 207](207-the-type-t-in-random-frames.md). [Index and notation](README.md).*

Let $p=\frac12$; a random frame $\mathcal G$ has $n$ points and each of the $n^2$ arrows independently with probability $\frac12$. Partitions are as in the [notation](README.md): an $\mathcal F$-partition gives every point of $\mathcal F$ a non-empty cluster such that for an arrow $s\to t$ of $\mathcal F$ every point of the cluster of $s$ has an arrow into the cluster of $t$, and for an absent arrow there is no arrow from the one cluster to the other.

**The frame $\mathcal F_t$.** It has the central point $x$ and the ten non-central points

$$w,\quad j,\quad u_1,\ u_0,\quad x_{10},\ x_{01},\quad y_{11},\ y_{10},\ y_{01},\ y_{00}.$$

All arrows among them, loops included, are present except these 19:

- $w$ has arrows only to $x_{10}$ and $x_{01}$ (and $x$): absent are $w\to w,j,u_1,u_0,y_{11},y_{10},y_{01},y_{00}$;
- $j\not\to w,j,u_1,u_0$;
- $u_0\not\to w$; $\ x_{01}\not\to w$; $\ y_{01}\not\to w$; $\ y_{00}\not\to w$;
- $x_{10}\not\to j$; $\ y_{10}\not\to j$; $\ y_{00}\not\to j$.

So an index $1$ or $0$ in first place says whether the point has an arrow to $w$, and in second place whether it has one to $j$; $u_1,u_0$ have arrows to $j$; the points $x_{ab}$ receive an arrow from $w$ and the points $y_{ab}$ do not; $j$ has arrows to all points $x_{ab},y_{ab}$ and to none of $w,j,u_1,u_0$. The point $x$ plays the role of $x_{11}$.

**Theorem 208.** (a) $\mathcal F_t$ is present at $p=\frac12$: the probability that a random frame has an $\mathcal F_t$-partition tends to $1$.

(b) Hence every p-morphic image of $\mathcal F_t$ is present at $p=\frac12$. Among them are five classes with six non-central points that the classifier leaves open (missing arrows among the non-central points $1,\dots,6$, as in [seven-point-unsettled.txt](../seven-point-unsettled.txt)):

| Missing arrows | Blocks of $\mathcal F_t$: the central block; then $y_1,\dots,y_6$ |
|---|---|
| 15 26 35 36 46 54 55 56 63 64 65 66 | $\{x,u_1,y_{11}\}$; $\{x_{10},y_{10}\}$, $\{x_{01},y_{01}\}$, $\{y_{00}\}$, $\{u_0\}$, $\{j\}$, $\{w\}$ |
| 15 26 35 36 54 55 56 63 64 65 66 | $\{x,y_{11}\}$; $\{x_{10},y_{10}\}$, $\{u_0,x_{01},y_{01}\}$, $\{y_{00}\}$, $\{u_1\}$, $\{j\}$, $\{w\}$ |
| 15 26 35 45 46 55 56 63 64 65 66 | $\{x,u_1,y_{11}\}$; $\{x_{10}\}$, $\{u_0,x_{01},y_{01}\}$, $\{y_{10}\}$, $\{y_{00}\}$, $\{j\}$, $\{w\}$ |
| 15 26 36 45 46 55 56 63 64 65 66 | $\{x,u_1,y_{11}\}$; $\{x_{10},y_{10}\}$, $\{u_0,x_{01}\}$, $\{y_{01}\}$, $\{y_{00}\}$, $\{j\}$, $\{w\}$ |
| 15 26 45 46 55 56 63 64 65 66 | $\{x,u_1\}$; $\{x_{10},y_{10}\}$, $\{u_0,x_{01},y_{01}\}$, $\{y_{11}\}$, $\{y_{00}\}$, $\{j\}$, $\{w\}$ |

(c) The type $t$ of Proposition 206(d) is realised on $\mathcal F_t$ (valuation true at $w,j,u_1,u_0$; at the point $w$), and on the first frame of the table, which has seven points (valuation true at the blocks $\{w\},\{j\},\{u_0\}$; at $\{w\}$). So the formula $\varphi_t$ is refuted on a present frame with seven points, the least number possible (Proposition 206(d)): $\varphi_t\notin\Lambda$, in agreement with $\varphi_t\notin ML^{as}$ (Theorem 207). The test case does not separate $ML^{as}$ from the logic of its finite frames.

## Proof of (a)

Notation and results of Theorem 207: $k$ is the largest integer with $u:=n2^{-k}\ge2.6k$; $\beta=1-2^{-k-1}$; for a set $S$ of $k$ points and $w\in S$, $D_{S,w}$ is the event that no point of $S$ has an arrow to a point of $S$ ($A_S$) and no $v\notin S$ has $w\to v$ without having an arrow into $S$ ($B_{S,w}$); $Y$ is the number of pairs with $D_{S,w}$, and $E[Y^2]\le(1+o(1))E[Y]^2$.

**The blocks.** Fix $(S,w)$ and put $J=S\setminus\{w\}$. For $v\notin S$ let $c(v),a(v),b(v),e(v)\in\{0,1\}$ say whether $w\to v$; whether $v\to w$; whether $v$ has an arrow into $J$; whether $v$ receives an arrow from $J$. Put

- $U_a=\{v:c=0,\ e=0,\ a(v)=a\}$, $a=0,1$ (the points that receive no arrow from $S$);
- $X_{ab}=\{v:c=1,\ a(v)=a,\ b(v)=b\}$ for $(a,b)=(1,1),(1,0),(0,1)$;
- $Y_{ab}=\{v:c=0,\ e=1,\ a(v)=a,\ b(v)=b\}$ for all four $(a,b)$.

On $B_{S,w}$ no $v$ has $c=1,a=0,b=0$, so these nine sets are a division of the points outside $S$. Let $H_{S,w}$ be the event:

- (h1) every point outside $S$ has an arrow into each of the nine sets;
- (h2) every point of $J$ has an arrow into each of the seven sets $X_{ab},Y_{ab}$;
- (h3) every point of $U_0\cup U_1$ has an arrow into $J$.

**Lemma 2.** *On $D_{S,w}\cap H_{S,w}$ (with $k\ge2$) the clusters $\{w\}$ for $w$, $J$ for $j$, $U_a$ for $u_a$, $X_{11}$ for $x$, $X_{ab}$ for $x_{ab}$ and $Y_{ab}$ for $y_{ab}$ are an $\mathcal F_t$-partition.*

*Proof.* The clusters are non-empty by (h1) (there is a point outside $S$, as $n>k$) and cover all points. *Absent arrows.* From $w$: none into $S$ ($A_S$), none into $U_a$ or $Y_{ab}$ ($c=0$ there). From $J$: none into $S$ ($A_S$), none into $U_a$ ($e=0$). From $U_0$, $X_{01}$, $Y_{01}$, $Y_{00}$: none to $w$ ($a=0$). From $X_{10}$, $Y_{10}$, $Y_{00}$: none into $J$ ($b=0$). *Present arrows.* $w$ has an arrow to every point of $X_{11},X_{10},X_{01}$ ($c=1$), and these are non-empty. Every point of $J$ has arrows into $X_{11}$ and the six other sets $X_{ab},Y_{ab}$ (h2). Every point outside $S$ has arrows into all nine sets (h1); it has one to $w$ if its set has $a=1$ (that is, $U_1,X_{11},X_{10},Y_{11},Y_{10}$), and one into $J$ if its set has $b=1$ ($X_{11},X_{01},Y_{11},Y_{01}$) or is $U_0,U_1$ (h3). These are all the arrows of $\mathcal F_t$, with $X_{11}$ as the cluster of the central point: it has arrows into every cluster and receives one from every point. **Q.E.D.**

**$P(H_{S,w}\mid D_{S,w})\to1$.** Condition on $D_{S,w}$. As in Theorem 207, the arrows inside $S$ are absent; for each $v\notin S$ the arrow $w\to v$ and the $k$ arrows from $v$ into $S$ are uniform on the combinations other than "$c=1$ and no arrow from $v$ into $S$", independently for different $v$; and all other arrows (from $J$ to the outside, and among the points outside $S$) are independent fair coins.

*Sizes.* For $v\notin S$: $P(c=1,a=1,b=0)=P(c=0,a,b=0)=2^{-k-1}/\beta$ for $a=0,1$ (the arrow $w\to v$, the arrow $v\to w$, and no arrow into the $k-1$ points of $J$), and $P(c=0,e=0,a)=2^{-k-1}/\beta$ (two arrows at $w$, and no arrow from the $k-1$ points of $J$). So the five numbers $|X_{10}|$, $|Q_{10}|$, $|Q_{00}|$, $|U_1|$, $|U_0|$, where $Q_{a0}=\{v:c=0,a(v)=a,b=0\}$, are binomial with $n-k$ trials and mean at least $(n-k)2^{-k-1}=u/2-k2^{-k-1}\ge1.299k$ for $k\ge9$ ($u\ge2.6k$). By Chernoff's bound for a binomial variable with this or a larger mean ($P(X\le(1-\delta)\mu)\le e^{-\delta^2\mu/2}$, $\delta=0.153$) each is at least $1.1k$ outside an event of probability $e^{-0.015k}$. The four sets $X_{11},X_{01}$ and $\{c=0,a,b=1\}$, $a=0,1$, have at least $n/5$ points each outside an event of probability $e^{-cn}$ (each has probability at least $\frac14-2^{-k}$).

*(h3).* A point $v\notin S$ with $c=0$, $e=0$ and $b=0$ has two arrows at $w$ fixed, none from and none into $J$: probability at most $2^{-2k+1}/\beta$ (for $a$ arbitrary). So (h3) fails with probability at most $4n2^{-2k}=4u2^{-k}\to0$. On (h3), $Y_{a0}=Q_{a0}$ for $a=0,1$ (a point of $Q_{a0}$ with $e=0$ would lie in $U_a$ with $b=0$), and $Y_{a1}\supseteq\{c=0,a,b=1\}\setminus(U_0\cup U_1)$ has at least $n/5-2u$ points when $|U_0\cup U_1|\le2u$.

*(h1).* The nine sets are determined by the arrows with an end in $S$. The arrows among the points outside $S$ are fair coins, so a given point outside $S$ has no arrow into a given set of $m$ points with probability $2^{-m}$. So the probability that the sizes are as stated and (h1) fails is at most $9n2^{-1.1k}=9u2^{-0.1k}\to0$.

*(h2).* Let $j'\in J$. For a set $X_{ab}$, which does not depend on the arrows from $J$: $j'$ has no arrow into it with probability $2^{-|X_{ab}|}$. For $Y_{ab}$: $j'$ has no arrow into $Y_{ab}$ iff $j'$ has no arrow to a point of $\{v:c=0,a,b\}$ (a point of this set that receives an arrow from $j'$ has $e=1$ and lies in $Y_{ab}$); this has probability $2^{-|\{c=0,a,b\}|}$. So the probability that the sizes are as stated (each $X_{ab}$ and each set $\{c=0,a,b\}$ has at least $1.1k$ points; these sets do not depend on the arrows from $J$) and (h2) fails is at most $7k2^{-1.1k}\to0$.

With the event $|U_0\cup U_1|\le2u$ of Theorem 207 (probability at least $1-e^{-u/3}(1+o(1))$): $P(\neg H_{S,w}\mid D_{S,w})\le5e^{-0.015k}+4e^{-cn}+e^{-u/3}(1+o(1))+4u2^{-k}+9u2^{-0.1k}+7k2^{-1.1k}\to0$.

**Conclusion.** Let $Y^{**}\le Y$ be the number of pairs with $D_{S,w}\cap H_{S,w}$. As in Theorem 207, $P(Y^{**}>0)\ge E[Y]^2P(H_{S,w}\mid D_{S,w})^2/E[Y^2]\to1$, and by Lemma 2 a frame with $Y^{**}>0$ has an $\mathcal F_t$-partition. **Q.E.D. (a)**

## Proof of (b) and (c)

(b) If $\mathcal G$ has an $\mathcal F_t$-partition and $\mathcal F'$ is a p-morphic image of $\mathcal F_t$, then $\mathcal G$ has an $\mathcal F'$-partition (the composition of two onto p-morphisms is one; [Lemma 9](009-transfer-down.md)). The five divisions of the table are congruences of $\mathcal F_t$ ([Proposition 167](167-congruences-and-images.md); checked by the script), and their quotients are the five classes named.

(c) On $\mathcal F_t$ with the valuation true at $w,j,u_1,u_0$: the points $x,x_{ab},y_{ab}$ have the colour $0$ and arrows to $x$ (colour $0$) and to $u_1$ (colour $1$): type $g_0$. $w$ and $j$ have the colour $1$ and arrows only to points of colour $0$: type $d_1$. $u_1,u_0$ have the colour $1$ and arrows to $u_1$ and to $x$: type $g_1$. The successors of $w$ are $x,x_{10},x_{01}$; each has the colour $0$ and arrows to $x$ ($g_0$), to $u_1$ ($g_1$) and to $w$ or $j$ ($d_1$): 2-type $(0,\{g_0,g_1,d_1\})$. So $w$ has the type $t$. The first frame of the table is the quotient in which $u_1,y_{11}$ are put into the central block and $x_{10},y_{10}$ and $x_{01},y_{01}$ are merged; with the valuation true at $\{w\},\{j\},\{u_0\}$ the same verification applies ($u_0$ has a loop and an arrow to the central block: $g_1$; the successors of $w$ are the central block and the blocks $\{x_{10},y_{10}\}$, $\{x_{01},y_{01}\}$, each with arrows to the central block, to $u_0$, and to $w$ or $j$). $\varphi_t$ fails at a point of type $t$; a present frame is not absent; so $\varphi_t\notin\Lambda$. **Q.E.D.**

## Remarks

- **A new way of being present.** In the anchor construction a cluster is one point, and every point is sorted by its arrows to and from it; in the constructions with seeds a cluster is an independent set of about $\log n$ points whose non-predecessors form the next cluster. Here both occur in one object: an independent set $S$ and a point $w$ of it that is a cluster on its own, tied to $S$ by the condition that every successor of $w$ sees $S$. The rest of $S$ is a second cluster. The known anchor and seed constructions do not apply directly: with a single point alone, every successor of $w$ would have to see $w$; and a cluster of $w$ with several points would have to be seen by its own successors, like a kernel. (This is a remark about those constructions, not a proof that the frames cannot be shown present otherwise.) The classifier has no rule of this kind; the five classes of (b), which it leaves open, are the first settled in this way.
- **What (c) decides and what it leaves.** The type $t$ was the simplest of eight 3-types of $K_5$ that no frame with at most six points that is not absent realises (Proposition 206). For $t$ the smallest such frame has seven points and needs this theorem. The other seven types, and the finite frame property of $ML^{as}$ in general, are open; but the example shows how a formula outside $ML^{as}$ can be valid on all the small finite frames of $ML^{as}$ and still fail on a larger one. (*Added 11 December 2026:* the other types of $K_5$ were settled since: $T_2$ by Theorems [209](209-a-critical-type.md), [213](213-the-critical-type-at-the-critical-sizes.md) and [214](214-an-oscillating-frame-for-the-critical-type.md), $T_3$ and $T_4$ by Theorems [211](211-the-types-of-the-central-point.md) and [212](212-a-frame-for-the-types-of-the-central-point.md); none separates $ML^{as}$ from the logic of its finite frames. The finite frame property in general is still open.)
- **The classifier.** *Added after the check:* the rule `IndependentSetFrames.imageOfFt` (status MOMENT, placed after all other rules, so it changes only classes that were open) holds for the frames isomorphic to $\mathcal F_t$ or to one of its quotients; these are 52 classes with 2 to 11 points (1, 2, 3, 5, 6, 8, 11, 10, 5 and 1). The 17 with at most six points were present already (anchor frames, one by Theorem 58); of the 8 with seven points, 5 were open, the classes of (b). They were moved from open to present in place in [seven-point-classes.tsv](../seven-point-classes.tsv) and [seven-point-unsettled.txt](../seven-point-unsettled.txt): 3,490 open classes were left at the time (3,412 now, after Theorem 178).
- **Other $p$**: as for Theorem 207, not worked out.

## Check

- [`scripts/thm208_check.py`](../scripts/thm208_check.py) (standard library): a test of Lemma 2, not of the limit in (a): Lemma 2 on planted configurations (a random frame in which a fixed $S$ and $w$ satisfy $D_{S,w}$): with $n=12{,}000$, $k=8$ the conditions (h1) to (h3) hold in 16 of 30 frames, and the nine blocks with $\{w\}$ and $J$ are an $\mathcal F_t$-partition in exactly these (a general test of the definition of a partition); likewise with $n=26{,}000$, $k=9$. (At these sizes $P(H\mid D)$ is far from $1$ and depends strongly on $u/k$: for $n=12{,}000$ the $k$ of the proof is $9$, and there the conditions hold in none of 30 frames; the bounds of the proof are below $1$ only for $k$ beyond about 110. So (a) is a theorem about large $n$; the simulation supports Lemma 2 and the block sizes only.) The constants. All 8,132 congruences of $\mathcal F_t$ with at most seven blocks: every quotient has a sink; the five quotients with seven points that are in the list of the unsettled classes; no quotient with fewer than seven points realises $t$, and the first of the five does.
- Scratch program (Java, against the classifier, not kept): of the classes of images of $\mathcal F_t$ with at most seven points, none is absent (statuses ANCHOR, ANCHORED and, for seven classes of labelled quotients with seven points, OPEN); $\mathcal F_t$ itself has the status OPEN.
- Checked by a second AI session, not reviewed by a person. Verdict: correct; corrections to wording and to this section (made), no gap in (a), (b) or (c). The referee went through all $11\times11$ pairs of clusters of Lemma 2 by hand, recomputed the conditional probabilities (each of the five small sets has probability exactly $1/(2^{k+1}-1)$ per point), and checked the independence used in (h1) and (h2). Its own programs: $\mathcal F_t$ from the description by indices has exactly the 19 absent arrows listed; the five divisions of (b) are congruences with the listed quotients, each in the list of the unsettled classes with status OPEN; the classifier finds no absent class among all 140 labelled quotients of $\mathcal F_t$ (ANCHOR for 91, ANCHORED for 1, OPEN for 48 with seven to ten points); $t$ on $\mathcal F_t$ only at $w$, on the first seven-point quotient, and on no quotient with fewer points; and its own planted test (a random $S$, a partition test from the list of arrows): an $\mathcal F_t$-partition in 6 of 30 frames with $n=4{,}000$, $k=7$, in 16 of 30 with $n=12{,}000$, $k=8$, in 7 of 10 with $n=26{,}000$, $k=9$, and in none of 30 with $n=12{,}000$, $k=9$; the failures are always a point that misses one of the small blocks. Not rechecked by the referee: the computation of Proposition 206(d) behind "the least number possible", and the count of eight 3-types.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S208.S208a`, `S208b`, `S208c_Ft`, `S208c_seven`, `S208c_refuted` (`Maths/Statements/S208.lean`, `Maths/Random/S208*.lean`), at p = 1/2, the limit only, by one construction for all frames F(P) of Theorem 210; the five images by explicit maps (`decide`). **Not formalised:** that the classes were open, the counts 52 and 610, "seven points is the least". The table above had the blocks in the wrong order (corrected 15 December 2026). No error found. Only the standard axioms; the Lean statement was read by the author.
