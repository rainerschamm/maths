# Theorem 85: Out-forests, with or without an anchor

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Call a frame with a central point an **out-forest** if

- every non-central point has a loop;
- every non-central point $t$ is *missed* by at most one other non-central point, that is, $N_t$ has at most one element; call that point the **parent** of $t$, and $t$ a **child** of it;
- no point is its own ancestor.

So the absent arrows are the arrows from a parent to its children, and they form a forest directed away from the roots. By [Lemma 38](038-set-equations.md), in a partition the cluster of a root receives an arrow from every point, and the cluster of a child receives an arrow from every point outside the cluster of its parent, and from no point inside it.

**Theorem 85.** Let $\mathcal F$ be a frame with a central point such that either

- **(a)** $\mathcal F$ is an out-forest, or
- **(b)** $\mathcal F$ has a non-central point $y$ with a host $h$, and the frame $\mathcal F\setminus y$ obtained by deleting $y$ is an out-forest.

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$, for every fixed $0<p<1$.

In (b) nothing is assumed about the loop at $y$ or about the arrows between $y$ and the points other than $h$. The theorem contains [Theorem 36](036-frame-319-present.md) and [Theorem 41](041-out-seed.md) (one root with children that are leaves), [Theorem 58](058-anchored-out-seed.md) (the same with an anchor) and [Theorem 61](061-frame-40703-present.md) (a tree two steps deep), and it carries out what the first remark after Theorem 61 announces.

**The idea.** A point with children gets a cluster of about $L$ points that receives an arrow from every point it should, and is at the same time *thin*: a constant multiple of $L$ points receive no arrow from it. Such a set is found by [Lemma 84](084-covering-general-constant.md) inside any set of $KL$ points whose incoming arrows have not been looked at. The points that receive no arrow from it are the material for the clusters of its children. Going down the forest, the constants grow from the leaves towards the roots. In (b) the cluster of $y$ is a single point $v$, and every cluster is built among the points that have the right arrows to and from $v$, as in Theorem 58.

### Constants

Let $m$ be the number of non-central points of $\mathcal F$ and

$$
\varepsilon=\frac{\min(p,q)^{2}}{4(m+1)} .
$$

Call a non-central point other than $y$ a **leaf** if it has a parent and no children, **inner** if it has a parent and children, a **source** if it has children and no parent, and **free** if it has neither. For every inner point or source $u$ define constants $c_u$ and $K_u$, starting from the points all of whose children are leaves and going towards the roots:

$$
c_u=\frac4\varepsilon\,\max\Big(1,\ \max_{t\text{ an inner child of }u}K_t\Big),\qquad K_u=e^{(c_u+2)/q} .
$$

Let $\rho_u$ be the integer with $c_uL<nq^{\rho_u}\le c_uL/q$.

### The construction

**Stage 0 (blocks, the anchor, pools).** Before looking at any arrow, divide the points into blocks $W_0$ and $W_t$, one for each non-central point $t\ne y$, of at least $\lfloor n/(m+1)\rfloor$ points each.

In case (b) choose $v$ as in stage 0 of [Theorem 58](058-anchored-out-seed.md): the first point that has a loop if $y$ has one, and the first point without a loop otherwise; with probability tending to $1$ it is among the first $\lceil\log n\rceil$ points, which are then excluded from all sets below. Look at all arrows that begin or end in $v$. Let $\mathrm{Pre}$ be the set of points other than $v$ that send an arrow to $v$, $\mathrm{Zv}$ the set of those that do not, and $\mathrm{Dv}$ the set of points other than $v$ that receive no arrow from $v$. The **pool** of a non-central point $t\ne y$ is the set of points that lie in $\mathrm{Pre}$ if $t$ has an arrow to $y$ and in $\mathrm{Zv}$ if not, and that lie in $\mathrm{Dv}$ if $y$ has no arrow to $t$ and outside $\mathrm{Dv}$ if it has one. Outside an event of probability $e^{-cn}$, every pool has at least $2\varepsilon n$ points in every block.

In case (a) there is no point $v$, and the pool of every point is the set of all points.

Put $\Pi_t=W_t\cap(\text{pool of }t)$, without the first $\lceil\log n\rceil$ points. So far no arrow between two points other than $v$ has been looked at, and $|\Pi_t|\ge\varepsilon n$.

**Stage 1 (sources).** For a source $u$ let $D_u$ be the set of the first $\lceil K_uL\rceil$ points of $\Pi_u$. Look at the arrows from all points other than $v$ into $D_u$. By [Lemma 84](084-covering-general-constant.md), with $M$ the set of all points other than $v$, outside an event whose probability tends to $0$ (uniformly, so that it does not matter that the sets $D_t$ below are random) there is a set $P_u\subseteq D_u$ of $\rho_u$ points into which every point other than $v$ sends an arrow. Fix one.

**Stage 2 (going down).** Treat the points that have a parent in the order of their distance from the root. Let $t$ be such a point and $u$ its parent; the cluster $P_u$ has been fixed and has $\rho_u$ points. No arrow that ends in $\Pi_t$ has been looked at so far, except those from $v$: the sets into which arrows were examined lie in the blocks of other points. Look at the arrows from $P_u$ into $\Pi_t$, and let $D_t$ be the set of points of $\Pi_t$ that receive none. Its size is binomial with $|\Pi_t|$ trials and success probability $q^{\rho_u}$, so its mean lies between $\varepsilon\,c_uL$ and $c_uL/q$. By the choice of $c_u$ and Chernoff's bound, outside an event of probability $n^{-c}$,

$$
2L\le|D_t|\le L^{2},\qquad\text{and}\qquad|D_t|\ge K_tL\ \text{ if }t\text{ is inner.}
$$

Let $M_t$ be the set of all points outside $P_u\cup\{v\}$. The arrows from $M_t$ into $\Pi_t$ have still not been looked at, and $D_t$ and $P_u$ were determined by other arrows.

- If $t$ is a leaf, put $P_t=D_t$. A given point of $M_t$ sends no arrow into $P_t$ with probability at most $q^{2L}=n^{-2}$; so outside an event of probability $1/n$ every point of $M_t$ sends an arrow into $P_t$.
- If $t$ is inner, look at the arrows from $M_t$ into $D_t$. By Lemma 84 there is a set $P_t\subseteq D_t$ of $\rho_t$ points into which every point of $M_t$ sends an arrow. Fix one.

**Stage 3 (the large clusters).** Let $X$ be the union of the clusters formed so far, together with $v$; $|X|\le mL^{2}$. For a free point $b$ (in case (b): other than $h$) put $P_b=\Pi_b\setminus X$. In case (a) let $A$ be the set of all remaining points. In case (b) put

$$
A=\mathrm{Pre}\setminus\big(X\cup\textstyle\bigcup_bP_b\big),\qquad P_h=\mathrm{Zv}\setminus\big(X\cup\textstyle\bigcup_bP_b\big),\qquad P_y=\{v\},
$$

where the union is over the free points other than $h$. (The host $h$ is a free point of $\mathcal F\setminus y$; its cluster is defined here and not as $\Pi_h\setminus X$.)

For a point $w\ne v$ and a point $z\notin\{v,w\}$, whether $z$ lies in a given pool and block depends on the arrows between $z$ and $v$ and not on the arrow $w\to z$. In the stages above an arrow $w\to z$ was looked at only if $z$ lies in one of the sets $D_u$, $D_t$ or $\Pi_t$ for a point $t$ with a parent; these lie in blocks $W_t$ of points that are not free. So for a free point $b$, and for the block $W_0$, the arrows from $w$ into $\Pi_b$, into $W_0\cap\mathrm{Pre}$ and into $W_0\cap\mathrm{Zv}$ have not been looked at, and each of these sets contains a set of at least $\varepsilon n$ points, none among the first $\lceil\log n\rceil$, that is determined by the arrows at $v$ alone. Outside an event of probability $e^{-cn}$ every point other than $v$ has more than $mL^{2}$ successors in each of them, and so sends an arrow into every $P_b$, into $A$ and into $P_h$.

### It is a partition

The sets $P_t$, $A$ (and $P_h$, $P_y$) are disjoint and cover all points. Outside the exceptional events we check [Lemma 38](038-set-equations.md) for $\mathcal F$. In case (b), $N_t$ for a point $t\ne y$ is its set in $\mathcal F\setminus y$ (empty, or the parent of $t$), together with $y$ if $y$ has no arrow to $t$; and $N_y$ consists of the points with no arrow to $y$, and of $y$ if it has no loop.

- *The point $v$ as a source of arrows.* Each cluster $P_t$ with $t\ne y$ lies in the pool of $t$, or contains a subset of that pool with at least $\varepsilon n-mL^{2}$ points (for $A$ and $P_h$: the part of $W_0$ in $\mathrm{Pre}$, respectively $\mathrm{Zv}$, outside $\mathrm{Dv}$; note that $y$ has arrows to $x$ and to $h$). A pool lies in $\mathrm{Dv}$ if $y$ has no arrow to $t$, and then $v$ sends no arrow into $P_t$; otherwise the pool lies outside $\mathrm{Dv}$ and $v$ sends an arrow to each of its points. So $v\in Z(P_t)$ exactly when $y\in N_t$.
- *A source $u$.* Every point other than $v$ sends an arrow into $P_u$ (stage 1). So $Z(P_u)$ is empty or $\{v\}$, as required.
- *A point $t$ with parent $u$.* No point of $P_u$ sends an arrow into $P_t\subseteq D_t$. Every point of $M_t$, that is every other point except $v$, sends one (stage 2). So $Z(P_t)$ is $P_u$, or $P_u\cup\{v\}$, as required.
- *A free point, the central point, and $h$.* Every point other than $v$ sends an arrow into the cluster (stage 3).
- *The point $y$.* $Z(\{v\})$ consists of $\mathrm{Zv}$, and of $v$ if it has no loop. A cluster $P_t$ lies in $\mathrm{Zv}$ if $t$ has no arrow to $y$ and in $\mathrm{Pre}$ otherwise: the small clusters and the $P_b$ by their pools, $A$ and $P_h$ by definition ($x$ has an arrow to $y$ and $h$ has none). So $Z(\{v\})=\bigcup_{t\in N_y}P_t$.

There are finitely many exceptional events, and the probability of each tends to $0$. **Q.E.D.**

## Remarks and checks

- **What is used where.** Loops everywhere: a cluster must receive arrows from its own points, which Lemma 84 provides because $M$ contains $D$. At most one parent: a child's cluster is taken from the points that receive no arrow from *one* fixed set. No cycles: the clusters are built in an order.
- **Why the method of Theorem 36 is not needed.** There the cluster of a source was built in two steps (a set with a few exceptions, and a few points to cover the exceptions, [Lemma 37](037-covering.md)). Lemma 84 does both at once and also serves for the inner points, where the cluster has to be found inside a set of only $O(L)$ points.
- **The constants are enormous.** With $p=\tfrac12$ and $m=5$, $\varepsilon=\frac1{96}$; a point whose children are leaves has $c=384$ and $K=e^{772}$, and each further step towards the root exponentiates again. The theorem says nothing about frames of any size one could examine, and it was not simulated.
- **In the classifier.** `CentralFrames.outForest` and `CentralFrames.anchoredOutForest` check the hypotheses. For frames with at most five points every frame that satisfies them was already present by another rule. At six points (a) settles 5 open classes and (b) 120.
- **No frame classified absent satisfies the hypotheses** (checked for all frames with at most six points; a unit test). Cycle frames ([Theorem 14](014-cycle-frames-absent.md)) show that the condition "no point is its own ancestor" cannot be dropped.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$ and any number of points, parts (a) and (b): the stages use disjoint groups of arrows, the leftover points satisfy all requirements, and the constants are consistent. `CentralFrames.outForest` and `anchoredOutForest` test exactly the hypotheses; independent implementations agreed on all classes with up to six points, with no accepted frame absent or with an absent image.
- *Lean: verified for the path frames only (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`: `Modal.Pk_present` (`Maths/Statements/S171/Paths.lean`): the frames P_k (a central point and k points with all arrows except u_i → u_{i+1}) are present for every k ≥ 1 and 0 < p < 1, by the second-moment lemma `cover` (`Maths/Random/Cover.lean`) and the staged construction of the note `note/ml-as-not-finitely-axiomatisable.tex` (with Chebyshev in place of Chernoff). **Not verified:** part (a) for out-forests in general, and the other parts. Only the standard axioms; the Lean statement was read by the author. No error found.
