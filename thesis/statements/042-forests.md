# Theorem 42: Forests

*Formerly Theorem C of seed-lemma.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

Call $c$ a *child* of $t$, and $t$ a *parent* of $c$, if $c\ne t$ are non-central points and $c$ has no arrow to $t$. So the children of $t$ are the points of $N_t$ other than $t$. A point without children is a *leaf*; a point without a parent is a *root*.

**Theorem 42.** Suppose that:

- **(C1)** every non-central point has at most one parent, and no point is its own ancestor (the child relation is a forest);
- **(C2)** a non-central point without a loop is a root and has a child;
- **(C3)** every point that has children has a child that is a leaf.

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$, for every fixed $0<p<1$.

By (C1) and (C2) the only absent arrows among non-central points are the arrows from a child to its parent and the loops at some roots. In terms of [Lemma 38](038-set-equations.md), $Z(P_t)$ is the union of the clusters of the children of $t$ (together with $P_t$ if $t$ has no loop). (C3) is what frees the construction from luck: the forced set $Z(P_t)$ is divided among the children of $t$; the children that have children of their own get a prescribed number of points, and a leaf child takes whatever is left.

### Sizes

Call a root with children a *seed* and a non-root with children an *inner class*. Let $b$ be the number of seeds without a loop, or $1$ if there are none. Put

$$
\kappa=\big\lceil(1-\tfrac q4)L\big\rceil,\qquad\text{so that}\qquad q\,n^{-(1-q/4)}<q^{\kappa}\le n^{-(1-q/4)},
$$

and for a seed $t$ let $k_t$ be the smallest integer with $U_t:=nq^{k_t}\le12bmL/q$; then $12bmL<U_t\le12bmL/q$. Every inner class will get exactly $\kappa$ points.

### The construction for given seeds

Let the seeds be given as disjoint sets $S_t$ with $|S_t|=k_t$, and let $\mathbf S$ be their union. [Lemma 43](043-forests-construction.md) gives a construction that turns such sets into an $\mathcal F$-partition with probability near $1$.

### Finding the seeds

*Proof of Theorem 42.* Divide the points into $b+1$ fixed blocks $V_0,\dots,V_b$ of at least $n/(b+1)-1$ points. Fix the seeds with a loop in advance, inside $V_0$. For the $i$-th seed $t$ without a loop let $S_t$ range over the $k_t$-subsets of $V_i$, and let $I_i$ be the number of those that are independent.

With $n_i=|V_i|$, the proof of [Lemma 33](033-independent-sets-exist.md) gives $E[I_i]\ge\frac{1}{2e\sqrt{k_t}}\big(\frac{e\,n_iq^{k_t}}{k_t}\big)^{k_t}$, and here $\frac{e\,n_iq^{k_t}}{k_t}\ge\frac{e\,U_t}{2(b+1)L}\ge3e$. So $E[I_i]\to\infty$, and the second-moment estimate of that proof, which needs only $\frac12L\le k_t\le L$ and $U_t=O(L)$, gives $P(I_i\le\frac12E[I_i])\to0$.

Consider the tuples $(S_t)$ of independent sets, one in each block. Sets in different blocks are independent of each other as events, so the expected number of tuples is $\prod_iE[I_i]$, and by [Lemma 43](043-forests-construction.md) the expected number of tuples for which the construction fails is at most $\varepsilon_n\prod_iE[I_i]$. By Markov's inequality, with probability at least $1-2^{b}\varepsilon_n$ fewer than $2^{-b}\prod_iE[I_i]$ tuples fail. With probability tending to $1$ every $I_i$ exceeds $\frac12E[I_i]$, and then there are more than $2^{-b}\prod_iE[I_i]$ tuples. So some tuple succeeds. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct with Lemma 43 for every $p$.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S041.S042`, `forest_present`, `S042_frames` (`Maths/Statements/S041.lean`, `Maths/Random/S041*.lean`), for every 0 < p < 1, the limit only, following the proof here (seeds without loops by Lemma 33's second moment on blocks). Frames 30587, 30685, 48637 present. **Not verified:** the explicit sizes. No error found. Only the standard axioms; the Lean statement was read by the author.
