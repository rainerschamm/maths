# Theorem 58: An anchor with an out-seed

*Formerly Theorem G of anchored-frames.md. Range of $p$: every p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

Recall from [Theorem 17](017-sparse-frames.md): a non-central point $h$ is a *host* for $y$ if $h\ne y$, $h$ has no arrow to $y$, and all other arrows between $h$ and the non-central points are present (the loop at $h$, the arrows from $h$ to all points other than $y$, and the arrows from all non-central points to $h$).

**Theorem 58.** Let $\mathcal F$ be a frame with a central point and let $y$ be a non-central point such that

- **(G1)** $y$ has a host $h$;
- **(G2)** the frame $\mathcal F\setminus y$, obtained by deleting $y$, satisfies (B1) to (B3) of [Theorem 41](041-out-seed.md): it has a non-central point $t$ with a loop, to which every non-central point has an arrow; the set $\Gamma$ of non-central points that receive no arrow from $t$ is non-empty; and all other arrows among the non-central points of $\mathcal F\setminus y$ are present.

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$, for every fixed $0<p<1$.

Nothing is assumed about the loop at $y$ or about the arrows between $y$ and the points other than $h$. In $\mathcal F\setminus y$ the host $h$ has all arrows, so it is neither $t$ nor in $\Gamma$.

**The idea.** The cluster of $y$ is a single point $v$. That divides the other points into those that send an arrow to $v$ and those that do not, and into those that receive one from $v$ and those that do not. Each cluster must lie on the side that the frame prescribes. For the large clusters this is free, because the central point takes whatever sends an arrow to $v$ and the host takes whatever does not. For the small clusters (that of $t$ and those of $\Gamma$) it means that they are built inside a prescribed part of the frame, a set of linear size, and the construction of [Theorem 41](041-out-seed.md) works inside such a set just as well.

The existing anchor construction ([Lemma 10](010-anchor-construction.md)) does not cover these frames: there *all* small clusters are single points, which needs a large cluster for every combination of anchors. Here one cluster is a single point and the others have about $\log_{1/q}n$ points.

### Proof

Let $g=|\Gamma|$, and let $b_1,\dots,b_r$ be the non-central points other than $y$, $h$, $t$ and those in $\Gamma$. Put $\varepsilon_0=\dfrac{\min(p,q)^{2}}{40\,(r+1)(g+2)}$.

**Stage 0 (the anchor).** Before looking at any arrow, fix a division of the points into $r+1$ blocks $W_0,\dots,W_r$ of nearly equal size. Let $v$ be the first point that has a loop if $y$ has one, and the first point without a loop otherwise; with probability tending to $1$ it is among the first $\lceil\log n\rceil$ points, and the loops of those points are the only arrows looked at so far. These first points will not be used in any small cluster. Look at all arrows that begin or end in $v$. Among the other points let $\mathrm{Pre}$ be the set of those that send an arrow to $v$ and $\mathrm{Zv}$ the rest; let $\mathrm{Dv}$ be the set of those that receive no arrow from $v$.

For a non-central point $u\ne y$ define its **pool**: start with $\mathrm{Zv}$ if $u$ has no arrow to $y$, and with $\mathrm{Pre}$ if it has one; if $y$ has no arrow to $u$, intersect with $\mathrm{Dv}$. A pool is the union of one or two of the four cells $\mathrm{Pre}\cap\mathrm{Dv}$, $\mathrm{Pre}\setminus\mathrm{Dv}$, $\mathrm{Zv}\cap\mathrm{Dv}$, $\mathrm{Zv}\setminus\mathrm{Dv}$. Outside an event of probability $e^{-cn}$, every cell has at least $20(g+2)\varepsilon_0n$ points in every block.

Inside the pool of $t$ fix disjoint sets $T_0$ (with $t_0$ points, chosen below) and $\Pi_J$; for each pool $\Pi$ that occurs as the pool of a point of $\Gamma$ fix a set $\Pi_D^{\Pi}\subseteq\Pi$. Take all these sets disjoint, each $\Pi_J$ and $\Pi_D^{\Pi}$ with at least $\varepsilon_0n$ points and none of the first $\lceil\log n\rceil$ points, and choose them by the indices of the points. When the pool in question does not involve $\mathrm{Dv}$, the choice then does not depend on the arrows that leave $v$.

**Constants.** As in [Theorem 36](036-frame-319-present.md), with (K3) replaced by $\frac{\varepsilon_0q}4(1-q^{j})\,j\ln\frac1q\ge2(g+1)$, and $t_0$ such that $\rho=nq^{t_0}\in(\frac q2j\kappa_jL,\frac12j\kappa_jL]$. [Lemma 37](037-covering.md) holds for $N\ge\varepsilon_0n/2$ in place of $N\ge n/4$, with other constants: its proof uses only $\binom Nj\ge(cn)^{j}$ and $w_i\le A\,n^{-i}$.

**Stages 1 and 2 (the cluster of $t$).** Let $R$ be the set of points other than $v$ that send no arrow into $T_0$. The arrows from points other than $v$ into $T_0$ have not been looked at, so $|R|\le\frac34j\kappa_jL$ outside an event of probability $n^{-c}$. By [Lemma 37](037-covering.md) there is a $j$-set $J\subseteq\Pi_J\setminus R$ into which every point of $R$ sends an arrow. Put $T=T_0\cup J$. Every point other than $v$ sends an arrow into $T$.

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

## Remarks and checks

`CentralFrames.anchoredOutSeed` checks (G1) and (G2); the classifier gives the status ANCHORED. The smallest frames of this kind have five points ($y$, $h$, $t$ and one point in $\Gamma$).

- 31 five-point frames satisfy the theorem. Five were already present by the seed theorems. The other **26** were open: 5495, 5623, 6071, 7671, 13687, 13815, 14135, 14203, 15735, 15863, 16183, 16251, 30071, 30199, 38263, 38391, 38839, 38843, 38907, 40379, 40439, 40443, 40445, 40955, 46971, 48503.
- No frame classified absent satisfies it (a unit test).
- Among the 26 are frames with as many as **seven** missing arrows among four points (5495), and frames in which two points have no arrows between them in either direction (for instance 38907). In [Theorem 27](027-critical-cycles.md) such a pair made the frame critical. Here one of the two is the anchor, a single point, and nothing is critical.

**Simulation.** `scripts/anchored_frames_sim.py` carries out the construction on random frames ($p=\tfrac12$), trying every anchor $v$ and every set $T$ of at most the given size in the pool of $t$, and verifies the result with a direct test of the definition of a partition.

| Frame | $n=24$ | $n=40$ | $n=56$ | larger |
|---|---|---|---|---|
| 40955 | 48 of 60 | 40 of 40 | 25 of 25 | |
| 48503 | 15 of 60 | 35 of 40 | 25 of 25 | |
| 14203 | 22 of 60 | 37 of 40 | 25 of 25 | |
| 5495 | 2 of 60 | 13 of 40 | 9 of 25 | 15 of 16 at $n=80$; 10 of 10 at $n=110$ |

Frame 5495 is slower because both small clusters must lie in the cell $\mathrm{Zv}\cap\mathrm{Dv}$, a quarter of the points.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$ after one precision in stage 0: the fixed sets must be chosen before any arrow is looked at, by splitting the indices into $g+2$ fixed ranges and taking $T_0\cup\Pi_J$ and each $\Pi^\Pi_D$ inside its own range (the pools overlap, so choosing one set by index and the next from the remainder would make the second depend on arrows leaving $v$; the factor $g+2$ in $\varepsilon_0$ leaves room for this, and the bias would only favour arrows from $v$). The changes to Theorem 36 are complete and every equation of Lemma 38 holds. `CentralFrames.anchoredOutSeed` tests exactly (G1) and (G2).
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S058`, `S058_chi`, `S058_codes` (`Maths/Statements/S044.lean`, `Maths/Random/S044Anchor*.lean`), for every 0 < p < 1, the limit only; all 26 five-point frames listed above are present (`decide`). The anchor is the first point of a fixed residue class with the right loop; Chebyshev instead of Chernoff. No error found. Only the standard axioms; the Lean statement was read by the author.
