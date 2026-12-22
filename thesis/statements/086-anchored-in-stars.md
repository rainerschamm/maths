# Theorem 86: Seeds with loops and several class points, next to an anchor

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Call a frame with a central point an **in-star frame** if

- every non-central point has a loop;
- every non-central point *misses* at most one other non-central point (has at most one absent arrow to another non-central point);
- a point that is missed by some point misses nobody.

Call a point that is missed a **seed**, a point that misses a seed a **class point** of that seed, and the other non-central points **free**. By [Lemma 38](038-set-equations.md), in a partition the cluster $S_w$ of a seed $w$ satisfies $Z(S_w)=\bigcup P_u$ over its class points $u$, and all other clusters receive an arrow from every point.

Without an anchor such a frame is present by [Theorem 42](042-forests.md) (the seeds are the roots and the class points are leaves). The construction there takes $S_w$ as a typical set and distributes the points that send no arrow into it among the class points. Next to an anchor that does not work: each class point may take only points on its own side of the anchor, and a typical set $S_w$ is missed by points on all sides.

**Theorem 86.** Let $\mathcal F$ have a non-central point $y$ with a host $h$, such that the frame $\mathcal F\setminus y$ obtained by deleting $y$ is an in-star frame. Then the probability that a random frame has an $\mathcal F$-partition tends to $1$, for every fixed $0<p<1$.

Nothing is assumed about the loop at $y$ or about the arrows between $y$ and the points other than $h$.

**The idea.** The cluster of $y$ is a single point $v$, as in [Theorem 58](058-anchored-out-seed.md) and [Theorem 85](085-out-forests.md). The cluster of a seed is chosen by [Lemma 84](084-covering-general-constant.md) as a set into which *every point outside the pools of its class points* sends an arrow. Then the points that send none lie in those pools by construction, and Lemma 84 leaves enough of them.

### Constants

Let $m$ be the number of non-central points of $\mathcal F$,

$$
\varepsilon=\frac{\min(p,q)^{2}}{4(m+1)},\qquad c_1=\frac4\varepsilon,\qquad K=e^{(c_1+2)/q},
$$

and let $\rho$ be the integer with $c_1L<nq^{\rho}\le c_1L/q$.

### The construction

**Stage 0** is stage 0 of [Theorem 85](085-out-forests.md), case (b): blocks $W_0$ and $W_t$ for the non-central points $t\ne y$; the point $v$; the sets $\mathrm{Pre}$, $\mathrm{Zv}$, $\mathrm{Dv}$; the pool of each point $t\ne y$ (one of the four cells, according to the arrows between $t$ and $y$); and $\Pi_t=W_t\cap(\text{pool of }t)$ without the first $\lceil\log n\rceil$ points, with $|\Pi_t|\ge\varepsilon n$. After it, no arrow between two points other than $v$ has been looked at.

**Stage 1 (the seeds).** For a seed $w$ let $Q_w$ be the union of the sets $\Pi_u$ over the class points $u$ of $w$, let $D_w$ be the set of the first $\lceil KL\rceil$ points of $\Pi_w$, and let $M_w$ be the set of all points other than $v$ that are not in $Q_w$. Note that $D_w\subseteq M_w$, because the blocks are disjoint and $v$, being among the first $\lceil\log n\rceil$ points, is not in $D_w$. Look at the arrows from $M_w$ into $D_w$. By Lemma 84, outside an event whose probability tends to $0$, there is a set $S_w\subseteq D_w$ of $\rho$ points into which every point of $M_w$ sends an arrow. Fix one, by a rule that depends only on the arrows from $M_w$ into $D_w$.

The arrows looked at for $w$ end in $D_w\subseteq W_w$; so for different seeds they are different arrows.

**Stage 2 (the class points).** Let $u$ be a class point of the seed $w$. The arrows from $\Pi_u\subseteq Q_w$ into $D_w$ have not been looked at. Look at the arrows from $\Pi_u$ into $S_w$, and let $P_u$ be the set of points of $\Pi_u$ that send none. Its size is binomial with $|\Pi_u|$ trials and success probability $q^{\rho}$; its mean lies between $\varepsilon c_1L=4L$ and $c_1L/q$. So outside an event of probability $n^{-c}$, $2L\le|P_u|\le L^{2}$.

No arrow that ends in $\Pi_u$ has been looked at, except from $v$: all arrows examined so far end in sets $D_w$, in blocks of seeds, and $u$ is not a seed, because a point that is missed misses nobody. So a given point other than $v$ sends no arrow into $P_u$ with probability at most $q^{2L}=n^{-2}$, and outside an event of probability $1/n$ every point other than $v$ sends an arrow into $P_u$.

**Stage 3 (the large clusters)** is stage 3 of Theorem 85: with $X$ the union of the clusters $S_w$ and $P_u$ and of $\{v\}$, put $P_b=\Pi_b\setminus X$ for a free point $b\ne h$, and

$$
A=\mathrm{Pre}\setminus\big(X\cup\textstyle\bigcup_bP_b\big),\qquad P_h=\mathrm{Zv}\setminus\big(X\cup\textstyle\bigcup_bP_b\big),\qquad P_y=\{v\}.
$$

The arrows examined in stages 1 and 2 end in blocks of seeds. So, as there, outside an event of probability $e^{-cn}$ every point other than $v$ sends an arrow into every $P_b$, into $A$ and into $P_h$.

### It is a partition

The sets cover all points and are disjoint. In $\mathcal F$: $N_w$ consists of the class points of $w$, and of $y$ if $y$ has no arrow to $w$; for every other point $t\ne y$, $N_t$ is empty or $\{y\}$; and $N_y$ consists of the points with no arrow to $y$, and of $y$ if it has no loop.

- *The point $v$* sends an arrow into $P_t$ exactly when $y$ has one to $t$, by the pools, as in Theorem 85.
- *A seed $w$.* Every point of $M_w$ sends an arrow into $S_w$. A point of $Q_w$ lies in exactly one $\Pi_u$, and it sends no arrow into $S_w$ exactly if it is in $P_u$. So $Z(S_w)$ is $\bigcup_uP_u$, together with $v$ if $y\in N_w$.
- *A class point, a free point, $h$, the central point.* Every point other than $v$ sends an arrow into the cluster (stages 2 and 3).
- *The point $y$.* As in Theorem 85: each cluster lies on the side of $v$ that its point requires.

It remains to note that the requirements include all the arrows that must be present between small clusters: the points of $S_w$ lie in $M_{w'}$ for every other seed $w'$ (a seed misses nobody, so $\Pi_w$ is not part of $Q_{w'}$), and the points of $P_u$ lie in $M_{w'}$ for every seed $w'$ other than the one that $u$ misses. **Q.E.D.**

## Remarks and checks

- **Without an anchor** the same construction works (take all pools to be the whole set of points), but that case is contained in [Theorem 42](042-forests.md).
- **One class point per seed.** Then the frame without $y$ is also an out-forest in which every tree has one edge, and the statement is part of [Theorem 85](085-out-forests.md) (and of [Theorem 58](058-anchored-out-seed.md) when there is a single seed). What is new is several class points for one seed.
- **Seeds without loops are excluded**, and not for convenience. An independent set cannot be chosen thin by Lemma 84 (a subset of $KL$ points is independent with probability $q^{\rho^{2}}$), so its class is typical and lies on all sides of the anchor. A count shows that for the five-point in-seed frame 30655 with an anchor on top, the expected number of configurations with a single-point anchor has exponent at most $0$; see [six-point-frames.md](../six-point-frames.md).
- **In the classifier.** `CentralFrames.anchoredInStar` checks the hypotheses. No frame with at most six points that is classified absent or oscillating satisfies them. At six points the theorem settles 61 open classes.
- **Not simulated:** the constants are as large as in Theorem 85.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$ and any number of points. `CentralFrames.anchoredInStar` tests exactly the hypotheses.
- *Lean: verified (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S086`, `S086_chi`, `S086_frames` (`Maths/Statements/S086.lean`), for every 0 < p < 1, the limit only, as stated. The proof is a reduction to [Theorem 190](190-out-forests-with-hosts.md)(b): in an in-star frame a class point is a host whose guest is its seed point, and no ordinary point has a parent, so this theorem is the parent-free case of 190(b). **Not verified:** the count of 61 classes. No error found. Only the standard axioms; the Lean statement is still to be read by the author.
