# Anchored frames and chains: 29 more five-point frames, and a sorting of the rest

*Written in November 2026 as a follow-up to `second-moment-theorem.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

After `second-moment-theorem.md`, 69 five-point frames were open. This note proves 29 of them present and sorts the other 40 by what can be expected.

| Statement | Status |
|---|---|
| **Theorem G.** If a point $y$ has a host and the frame without $y$ is an out-seed frame (Theorem B of `seed-lemma.md`), the frame is present, for every $p$ and whatever the arrows between $y$ and the other points are. This settles **26** five-point frames. | **proved**; the construction was run on random frames for five of the 26 and checked with an independent test |
| **Theorem H.** Frames 16253, 30203 and 30653 are present for $p=\tfrac12$. | **proved**, by the second-moment argument of Theorem F; all three have a partition in every random frame tried with $n\ge320$ |
| The sorting of the remaining 40 frames (last section) | **heuristic**: exponents computed by hand in one regime each; nothing proved |

Two earlier expectations turned out wrong and are corrected here: that most frames with loops at all points would need a new second-moment theorem (most of them fall to a construction with an anchor), and that the frames with a cycle of missing arrows are candidates for slow decay (14203, 15735, 46971 and 48503 are present by Theorem G).

## Theorem G: an anchor with an out-seed

Recall from `sparse-frames-proof.md`: a non-central point $h$ is a *host* for $y$ if $h\ne y$, $h$ has no arrow to $y$, and all other arrows between $h$ and the non-central points are present (the loop at $h$, the arrows from $h$ to all points other than $y$, and the arrows from all non-central points to $h$).

**Theorem G.** Let $\mathcal F$ be a frame with a central point and let $y$ be a non-central point such that

- **(G1)** $y$ has a host $h$;
- **(G2)** the frame $\mathcal F\setminus y$, obtained by deleting $y$, satisfies (B1) to (B3) of Theorem B: it has a non-central point $t$ with a loop, to which every non-central point has an arrow; the set $\Gamma$ of non-central points that receive no arrow from $t$ is non-empty; and all other arrows among the non-central points of $\mathcal F\setminus y$ are present.

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$, for every fixed $0<p<1$.

Nothing is assumed about the loop at $y$ or about the arrows between $y$ and the points other than $h$. In $\mathcal F\setminus y$ the host $h$ has all arrows, so it is neither $t$ nor in $\Gamma$.

**The idea.** The cluster of $y$ is a single point $v$. That divides the other points into those that send an arrow to $v$ and those that do not, and into those that receive one from $v$ and those that do not. Each cluster must lie on the side that the frame prescribes. For the large clusters this is free, because the central point takes whatever sends an arrow to $v$ and the host takes whatever does not. For the small clusters (that of $t$ and those of $\Gamma$) it means that they are built inside a prescribed part of the frame, a set of linear size, and the construction of Theorem B works inside such a set just as well.

The existing anchor construction (Lemma 2 of `four-point-frames.md`) does not cover these frames: there *all* small clusters are single points, which needs a large cluster for every combination of anchors. Here one cluster is a single point and the others have about $\log_{1/q}n$ points.

### Proof

Let $g=|\Gamma|$, and let $b_1,\dots,b_r$ be the non-central points other than $y$, $h$, $t$ and those in $\Gamma$. Put $\varepsilon_0=\dfrac{\min(p,q)^{2}}{40\,(r+1)(g+2)}$.

**Stage 0 (the anchor).** Before looking at any arrow, fix a division of the points into $r+1$ blocks $W_0,\dots,W_r$ of nearly equal size. Let $v$ be the first point that has a loop if $y$ has one, and the first point without a loop otherwise; with probability tending to $1$ it is among the first $\lceil\log n\rceil$ points, and the loops of those points are the only arrows looked at so far. These first points will not be used in any small cluster. Look at all arrows that begin or end in $v$. Among the other points let $\mathrm{Pre}$ be the set of those that send an arrow to $v$ and $\mathrm{Zv}$ the rest; let $\mathrm{Dv}$ be the set of those that receive no arrow from $v$.

For a non-central point $u\ne y$ define its **pool**: start with $\mathrm{Zv}$ if $u$ has no arrow to $y$, and with $\mathrm{Pre}$ if it has one; if $y$ has no arrow to $u$, intersect with $\mathrm{Dv}$. A pool is the union of one or two of the four cells $\mathrm{Pre}\cap\mathrm{Dv}$, $\mathrm{Pre}\setminus\mathrm{Dv}$, $\mathrm{Zv}\cap\mathrm{Dv}$, $\mathrm{Zv}\setminus\mathrm{Dv}$. Outside an event of probability $e^{-cn}$, every cell has at least $20(g+2)\varepsilon_0n$ points in every block.

Inside the pool of $t$ fix disjoint sets $T_0$ (with $t_0$ points, chosen below) and $\Pi_J$; for each pool $\Pi$ that occurs as the pool of a point of $\Gamma$ fix a set $\Pi_D^{\Pi}\subseteq\Pi$. Take all these sets disjoint, each $\Pi_J$ and $\Pi_D^{\Pi}$ with at least $\varepsilon_0n$ points and none of the first $\lceil\log n\rceil$ points, and choose them by the indices of the points. When the pool in question does not involve $\mathrm{Dv}$, the choice then does not depend on the arrows that leave $v$.

**Constants.** As in Theorem 3 of `open-frames.md`, with (K3) replaced by $\frac{\varepsilon_0q}4(1-q^{j})\,j\ln\frac1q\ge2(g+1)$, and $t_0$ such that $\rho=nq^{t_0}\in(\frac q2j\kappa_jL,\frac12j\kappa_jL]$. Lemma 4 of `open-frames.md` holds for $N\ge\varepsilon_0n/2$ in place of $N\ge n/4$, with other constants: its proof uses only $\binom Nj\ge(cn)^{j}$ and $w_i\le A\,n^{-i}$.

**Stages 1 and 2 (the cluster of $t$).** Let $R$ be the set of points other than $v$ that send no arrow into $T_0$. The arrows from points other than $v$ into $T_0$ have not been looked at, so $|R|\le\frac34j\kappa_jL$ outside an event of probability $n^{-c}$. By Lemma 4 there is a $j$-set $J\subseteq\Pi_J\setminus R$ into which every point of $R$ sends an arrow. Put $T=T_0\cup J$. Every point other than $v$ sends an arrow into $T$.

For $v$: if $y$ has no arrow to $t$, then $T\subseteq\mathrm{Dv}$ and $v$ sends no arrow into $T$, as required. If $y$ has an arrow to $t$, then $T_0$ was chosen without regard to the arrows leaving $v$, so $v$ sends no arrow into $T_0$ with probability $q^{t_0}=\rho/n$; add this to the exceptional events.

**Stages 3 and 4 (the clusters of $\Gamma$).** For each pool $\Pi$ of a point of $\Gamma$ let $D^{\Pi}$ be the set of points of $\Pi_D^{\Pi}\setminus R$ that receive no arrow from $T$. The arrows from $T$ into $\Pi_D^{\Pi}$ are new. By the new (K3), $E|D^{\Pi}|\ge2(g+1)L$, so $|D^{\Pi}|\ge\frac32(g+1)L$ outside an event of probability $n^{-c}$. Divide $D^{\Pi}$ among the points $\gamma\in\Gamma$ whose pool is $\Pi$, in parts $P_\gamma$ of at least $\frac32L$ points. The arrows into the sets $P_\gamma$ from points outside $T\cup\{v\}$ are new, so outside an event of probability $g\,n^{-1/2}$ each such point sends an arrow into every $P_\gamma$. For $v$: if $y$ has no arrow to $\gamma$, then $P_\gamma\subseteq\mathrm{Dv}$; otherwise $P_\gamma$ was formed without regard to the arrows leaving $v$, and $v$ sends no arrow into it with probability at most $n^{-3/2}$.

**Stage 5 (the large clusters).** Let $X=T\cup\bigcup_\gamma P_\gamma\cup\{v\}$; it has $O(L)$ points. Put

$$
P_{b_i}=\big(W_i\cap\text{pool of }b_i\big)\setminus X,\qquad A=\mathrm{Pre}\setminus\big(X\cup\textstyle\bigcup_iP_{b_i}\big),\qquad P_h=\mathrm{Zv}\setminus\big(X\cup\textstyle\bigcup_iP_{b_i}\big).
$$

So $A\supseteq(W_0\cap\mathrm{Pre})\setminus X$ and $P_h\supseteq(W_0\cap\mathrm{Zv})\setminus X$. For a point $w\ne v$ and a cell $Q$, whether another point $z$ lies in $Q$ depends on the two arrows between $z$ and $v$, not on the arrow $w\to z$. So the number of successors of $w$ in $W_i\cap Q$ is binomial with mean at least $20\varepsilon_0pn$, and outside an event of probability $e^{-cn}$ every point other than $v$ has more than $|X|$ successors in every $W_i\cap Q$. Then every point other than $v$ sends an arrow into $A$, into $P_h$ and into every $P_{b_i}$. The point $v$ sends an arrow into each of these sets unless the set lies in $\mathrm{Dv}$, which is the case exactly for the $P_{b_i}$ such that $y$ has no arrow to $b_i$: the others contain a whole cell of a block outside $\mathrm{Dv}$, less $O(L)$ points.

**It is a partition.** Put $P_y=\{v\}$ and $P_t=T$. Go through the points of $\mathcal F$ as targets.

- *Into $P_y=\{v\}$.* A cluster $P_u$ ($u\ne y$) lies in $\mathrm{Pre}$ if $u\to y$ and in $\mathrm{Zv}$ if not: the small clusters because they were built inside their pools, $A$ and $P_h$ by definition ($x\to y$, $h\not\to y$), the $P_{b_i}$ by their pools. The loop at $v$ is as that of $y$.
- *Into $P_t=T$.* Required from every point of $\mathcal F$ except possibly $y$: stages 1 and 2.
- *Into $P_\gamma$.* Forbidden from $t$: the definition of $D^{\Pi}$. Required from all other points except possibly $y$: stage 4.
- *Into $A$, $P_h$, $P_{b_i}$.* Required from every point except possibly $y$ (for $b_i$): stage 5. Here (G1) is used: $y\to h$, and $y\to x$.

Outside the exceptional events, whose probabilities tend to $0$, this is an $\mathcal F$-partition. **Q.E.D.**

### What it covers

`CentralFrames.anchoredOutSeed` checks (G1) and (G2); the classifier gives the status ANCHORED. The smallest frames of this kind have five points ($y$, $h$, $t$ and one point in $\Gamma$).

- 31 five-point frames satisfy the theorem. Five were already present by the seed theorems. The other **26** were open: 5495, 5623, 6071, 7671, 13687, 13815, 14135, 14203, 15735, 15863, 16183, 16251, 30071, 30199, 38263, 38391, 38839, 38843, 38907, 40379, 40439, 40443, 40445, 40955, 46971, 48503.
- No frame classified absent satisfies it (a unit test).
- Among the 26 are frames with as many as **seven** missing arrows among four points (5495), and frames in which two points have no arrows between them in either direction (for instance 38907). In `critical-frames-proof.md` such a pair made the frame critical. Here one of the two is the anchor, a single point, and nothing is critical.

**Simulation.** `scripts/anchored_frames_sim.py` carries out the construction on random frames ($p=\tfrac12$), trying every anchor $v$ and every set $T$ of at most the given size in the pool of $t$, and verifies the result with a direct test of the definition of a partition.

| Frame | $n=24$ | $n=40$ | $n=56$ | larger |
|---|---|---|---|---|
| 40955 | 48 of 60 | 40 of 40 | 25 of 25 | |
| 48503 | 15 of 60 | 35 of 40 | 25 of 25 | |
| 14203 | 22 of 60 | 37 of 40 | 25 of 25 | |
| 5495 | 2 of 60 | 13 of 40 | 9 of 25 | 15 of 16 at $n=80$; 10 of 10 at $n=110$ |

Frame 5495 is slower because both small clusters must lie in the cell $\mathrm{Zv}\cap\mathrm{Dv}$, a quarter of the points.

## Theorem H: three chains from a seed without a loop

**Theorem H.** For $p=\tfrac12$, frames 16253, 30203 and 30653 are present.

In all three, $y_4=s$ has no loop and $c$ is the only other point with no arrow to $s$; so $S=P_s$ is independent and $C=P_c=Z(S)\setminus S$. The remaining clusters are determined by $S$ as well:

| Frame | absent arrows | $c$ | the other clusters | prescribed $\mu=nq^{|C|}$ |
|---|---|---|---|---|
| 30203 | $y_1\to y_3$, $y_3\to y_2$, $y_3\to y_4$, $y_4\to y_4$ | $y_3$ | $P_1=Z(C)$; $P_2$ = the points outside $S\cup C\cup P_1$ that receive no arrow from $C$ | $2L<\mu\le2L/q$ |
| 30653 | $y_1\to y_2$, $y_2\to y_3$, $y_3\to y_4$, $y_4\to y_4$ | $y_3$ | $P_2=Z(C)$; $P_1=Z(P_2)$ | $q\sqrt L<\mu\le\sqrt L$ |
| 16253 | $y_1\to y_2$, $y_2\to y_4$, $y_4\to y_3$, $y_4\to y_4$ | $y_2$ | $P_1=Z(C)$; $P_3$ = the points outside $S\cup C\cup P_1$ that receive no arrow from $S$ | $L^{2}<\mu\le L^{2}/q$ |

Frame 30653 is the chain mentioned after Theorem D of `seed-lemma.md`.

*Proof.* Let $c$ be the integer for which $\mu=nq^{c}$ lies in the interval of the table; then $L-2\log_{1/q}L-1\le c\le L$. Choose $k$ with $U=nq^{k}=\gamma L$ where $\gamma\in\Lambda_n$ has $\Phi_1(\gamma)\ge\delta>0$, and for frame 16253 in addition $\gamma\ge1.6$. For $q=\tfrac12$ such a $\gamma$ exists for every $n$: $\Lambda_n$ has a point in $[1.6,3.2)$, and $\Phi_1\ge1.12$ there. Let $W''$ be the number of independent $k$-sets $S$ with $|Z(S)\setminus S|=c$ and $W$ the number of those that give a partition.

*The second moment of $W''$.* This is steps 1 and 3 of the proof of Theorem F (a) in `second-moment-theorem.md`, with the following changes, needed because $c$ may now be larger than $U$.

- Step 1: since $c\le L$ and $c\ge L-2\log_{1/q}L-1$, $(eU/c)^{c}\ge(e\gamma)^{c}\ge L^{-C}(e\gamma)^{L}$ whether or not $e\gamma\ge1$. So $E[W'']\ge L^{-C}e^{L\Phi_1(\gamma)}\to\infty$.
- Step 3, first two ranges: unchanged.
- Step 3, range $i>L/2$: going from $c$ to $c-x$ multiplies the binomial probability by at most $(1+o(1))(c/U)^{x}\le(1+2/\gamma)^{m}$, so $B''_i\le2(1+2/\gamma)^{m}\sigma''$, and the term is at most $2\big(29\,(1+2/\gamma)\,L^{3}n^{-1/2}\big)^{m}/E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.

*Given $S$ and $C$, the rest works with probability near $1$.* Condition on $S$ being independent and $Z(S)\setminus S=C$, a fixed set of $c$ points. Only arrows ending in $S$ are involved. In each frame, every point of $S\cup C$ must send an arrow into $C$; this fails with probability at most $2L\,q^{L/3}$. Then:

- *30203.* $P_1=Z(C)$ has a binomial number of points with mean about $\mu>2L$, so at least $\frac32L$ outside an event of probability $n^{-c'}$; then every point sends an arrow into it, outside an event of probability $n^{-1/2}$. The set $P_2$ is defined by the arrows leaving $C$, which are new; it has at least $\frac32L$ points likewise, and every point outside $C$ sends an arrow into it.
- *30653.* $P_2=Z(C)$ has between $\frac q4\sqrt L$ and $2\sqrt L$ points outside an event of probability $e^{-c'\sqrt L}$. Every point of $S\cup C\cup P_2$ sends an arrow into $P_2$, except with probability $3L\,q^{\frac q4\sqrt L}$. $P_1=Z(P_2)$ then has at least $\frac12nq^{2\sqrt L}$ points, and every point sends an arrow into it.
- *16253.* $P_1=Z(C)$ has at least $\frac12L^{2}$ points and every point sends an arrow into it. $P_3$ is defined by the arrows leaving $S$, which are new; its size is binomial with mean about $U\ge1.6L$, so at least $\frac32L$ outside an event of probability $n^{-c'}$, and every point outside $S$ sends an arrow into it.

In each case the rest $A$ has at least $n/2$ points and receives an arrow from every point. Checking Lemma 1 of `seed-lemma.md` for each frame shows that this is a partition; for instance in 30203, $Z(S)=C\cup S$, $Z(C)=P_1$, $Z(P_2)=C$ and $Z(P_1)=Z(A)=\emptyset$, which are the sets $N_t$ of that frame.

So $E[W]\ge(1-\varepsilon_n)E[W'']$, and $P(W=0)\to0$ as in Theorem F. **Q.E.D.**

**Other values of $p$.** For 30203 and 30653 the proof needs only a point of $\Lambda_n$ with $\Phi_1>0$, that is in $(0.465,5.357)$. That exists for every $n$ when $q>0.087$. For 16253 the window is $(1.6,5.357)$ and the proof as written needs $q>0.3$. Only $p=\tfrac12$ is claimed.

**Simulation** (`scripts/chain_frames_sim.py`, all independent sets, $p=\tfrac12$): fraction of frames with a partition, and mean number of partitions.

| Frame | $n=40$ | $n=80$ | $n=160$ | $n=320$ |
|---|---|---|---|---|
| 30203 | 52 of 200; 0.34 | 88 of 120; 1.3 | 60 of 60; 6.2 | 24 of 24; 25 |
| 30653 | 34 of 200; 0.19 | 66 of 120; 0.95 | 60 of 60; 5.1 | 24 of 24; 20 |
| 16253 | 18 of 200; 0.12 | 52 of 120; 0.62 | 59 of 60; 3.6 | 24 of 24; 19 |

`CentralFrames.chainSeed` recognises the three frames (status CHAIN).

## The 40 frames that remain

*Added later: the eight frames expected to be present below are proved present in `eight-frames.md`. Of the twelve expected to be absent, eleven are proved absent in `absent-frames.md` and one, 30139, is present: the sorting below overlooked clusters of a fraction of $L$ points. Its labels for the 20 frames still open should not be relied on.*

What follows is a sorting, not a classification. For each frame one regime was examined, and the exponent of the expected number of configurations in that regime was computed by hand with the rules of `second-moment-theorem.md`: a seed without a loop together with its class is worth at most $2\ln2$; a further set of exact size costs $\ln2$; a single-point anchor can be chosen in $n$ ways, worth $\ln\frac1q$; and every small cluster that has to lie on a prescribed side of an anchor costs $\ln\frac1\pi$ per such condition, where $\pi$ is $p$ or $q$. A frame may have a better regime that was not examined, as 30203 and 30653 did.

**Six frames without a host.**

| Frame | absent arrows | Expectation |
|---|---|---|
| 40703 | 31 42 43 | Present. Three small clusters and more: the count is super-polynomial. Needs the construction of Theorem B applied twice in succession, which requires a covering lemma for subsets of a set of only $O(L)$ points. |
| 30639 | 21 23 34 44 | Like 215: exponent at most $\ln2$. One seed determines everything. |
| 16239 | 21 24 43 44 | Like 215 with one more cluster: exponent at most $\ln2$. In simulation a partition is as rare as for 215 (1 of 200 frames at $n=40$, none of 84 at $n\ge160$). |
| 29951 | 31 32 34 44 | Exponent $0$ at best: critical. |
| 30191 | 21 32 34 44 | Exponent $0$ at best: critical. |
| 40699 | 13 31 42 43 | Two points with loops and no arrows between them, neither with a host: the situation of $K_9$. Expected absent or critical. |

**Twenty-three frames in which a point has a host and the rest is a seed without a loop with its class** (the rest is frame 223). With the hosted point as anchor, both small clusters have to lie on a prescribed side of the anchor, and each also inside the set that receives no arrow from the anchor if the anchor misses it. At $p=\tfrac12$ the exponent is $(1-e)\ln2$, where $e\in\{0,1,2\}$ counts those extra conditions.

| $e$ | Exponent at $p=\tfrac12$ | Frames | Expectation |
|---|---|---|---|
| 0 | $\ln2$ | 15163, 15227, 16187, 30167, 30205 | like 215: present, by a second moment over pairs (anchor, seed) |
| 1 | $0$ | 13111, 13655, 13783, 14139, 14715, 15159, 15675, 15739, 15831, 30077, 30141 | critical at $p=\tfrac12$ |
| 2 | $-\ln2$ | 4919, 5591, 7095, 13627, 13691, 30011, 30075 | absent |

For $p\ne\tfrac12$ the exponents change, since the two sides of an anchor then have different sizes. If this sorting is right, the eleven critical frames are critical only at $p=\tfrac12$.

**Eleven frames in which a point has a host and the rest is absent.**

| Frames | Why the rest is absent | Expectation |
|---|---|---|
| 7607, 15671, 15799, 40375, 38845, 46973 | two points with loops and no arrows between them, neither of them the hosted point | absent or critical, as $K_9$ (for 15799 the expected count is about $0.1/(\log_2n)^{2}$, see `five-point-open.md`) |
| 15677, 15741, 16189, 30139, 30171 | with the hosted point as anchor, a cluster would have to be an independent set that receives an arrow from every other point, a kernel | absent, unless another regime exists; none was found |

**Summary of the sorting.**

| Expectation | Frames |
|---|---|
| present | 8 (40703; 30639, 16239; the five with $e=0$) |
| critical | 13 (29951, 30191 and the eleven with $e=1$) |
| absent or critical | 19 |

## What was learned

- **An anchor and a seed do combine at five points**, contrary to a remark in `seed-lemma.md`. That remark considered a seed whose class is forced, which then falls on both sides of the anchor. An out-seed is built, not forced, and can be built on one side.
- **The number of missing arrows is a poor guide.** Frame 5495 has seven missing arrows among four points and is present. In `classification.md` the largest number for a present frame had been $2m-2$; that pattern is gone.
- **Simulation is informative when the construction is explicit.** For the frames of Theorems G and H a partition is found in nearly every frame with a few hundred points. For frames of the kind of 215 it is not.
- **The previous estimate of what remained was wrong in both directions.** It expected a new theorem to be needed for the frames with loops everywhere (an old construction sufficed) and treated the frames with one seed without a loop as a uniform group (they split into chains that are easy, frames like 215, and frames that are critical).

## Reproducing

```sh
python3 scripts/anchored_frames_sim.py 40955            # Theorem G: 40955, 48503, 14203 or 5495
python3 scripts/anchored_frames_sim.py 5495 80 16 6     # n, number of frames, largest |T|
python3 scripts/chain_frames_sim.py 30203               # Theorem H: 30203, 30653, 16253 (also 16239)
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 5 | head -1
```
