# Lemma 43: The construction for forests

*Formerly Lemma 3 of seed-lemma.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

The frame $\mathcal F$, the notions of child, leaf, seed and inner class, the conditions (C1) to (C3) and the sizes $\kappa$, $k_t$, $U_t$ are those of [Theorem 42](042-forests.md). The seeds are given as disjoint sets $S_t$ with $|S_t|=k_t$, $\mathbf S$ is their union, and $m$ is the number of non-central points.

**Lemma 43.** Conditionally on $S_t$ being independent for every seed $t$ without a loop, the following construction yields an $\mathcal F$-partition with probability at least $1-\varepsilon_n$, where $\varepsilon_n\to0$ depends only on $n$, $q$ and $\mathcal F$.

*Proof.* Clusters are created one after another; a point is *placed* once it belongs to a cluster. Each step looks only at arrows ending in a set whose incoming arrows have not been looked at before.

*Step 0.* Look at the arrows between points of $\mathbf S$, except those inside seeds without a loop. Require that every point of a seed sends an arrow into every other seed, and into its own seed if that seed has a loop. As in [Lemma 40](040-in-seeds-construction.md) this fails with probability $O(L^{2}/n)$.

*Step 1 (the seeds).* Look at the arrows from the points outside $\mathbf S$ into $\mathbf S$. For a seed $t$ let $Z_t$ be the set of points outside $\mathbf S$ that send no arrow into $S_t$. As in [Lemma 40](040-in-seeds-construction.md), outside an event of probability $n^{-c}$ the sets $Z_t$ are pairwise disjoint and $4mL<\frac13U_t\le|Z_t|\le2U_t$. Divide $Z_t$, in the order of the indices of its points: give $\kappa$ points to each child of $t$ that is an inner class, and distribute the remaining points in turn among the leaf children of $t$; there is at least one by (C3). At least $4mL-m(L+1)\ge2mL$ points remain, so every leaf child gets at least $2L-1\ge\frac32L$ points.

*Step 2 (the inner classes).* Take the inner classes in the order of their distance from the root. When the turn of an inner class $c$ comes, its cluster $C$ exists already and has $\kappa$ points. Look at the arrows from all points into $C$.

- Require that every placed point sends an arrow into $C$. The points placed so far are those of the seeds, of the sets $Z_t$, and of the sets $Z_{c'}$ of the inner classes treated earlier. By the bound below there are at most $3m\,n^{q/4}$ of them, so this fails with probability at most $3m\,n^{q/4}q^{\kappa}\le3m\,n^{-(1-q/2)}$.
- Let $Z_c$ be the set of unplaced points that send no arrow into $C$. At least $n/2$ points are unplaced and each is in $Z_c$ with probability $q^{\kappa}$. By Chernoff's bounds, outside an event of probability $2e^{-qn^{q/4}/16}$,
  $$
  \tfrac q4\,n^{q/4}\le|Z_c|\le2\,n^{q/4}.
  $$
- Divide $Z_c$ as in step 1: $\kappa$ points to each child of $c$ that is an inner class, the rest in turn to the leaf children of $c$. For large $n$ every leaf child gets at least $\ell:=\frac{q}{8m}n^{q/4}$ points.

*Step 3 (the rest).* Let $R$ be the set of points still unplaced; $|R|\ge n/2$. Distribute them in turn among $A$ and the clusters of the roots without children. Now look at the arrows from all points into the clusters that are neither seeds nor inner classes, that is, the clusters of the leaf children and the clusters just formed. No arrow ending in these sets has been looked at. Each of them has at least $\frac32L$ points, so a given point sends no arrow into a given one with probability at most $n^{-3/2}$. Outside an event of probability $(m+1)\,n^{-1/2}$, every point sends an arrow into every one of these clusters.

*It is a partition.* Outside the exceptional events, go through the clusters as targets.

- *A seed $S_t$.* Arrows are required from every point except the children of $t$, and from $t$ itself iff it has a loop. The clusters of the children of $t$ are parts of $Z_t$ and send none. Every other point outside $\mathbf S$ is not in $Z_t$ and sends one. For the seeds see step 0; a seed without a loop is independent by assumption.
- *An inner class $C$.* Arrows are required from every point except the children of $c$. The points placed before the turn of $c$ send one by the first requirement of step 2; this includes the points of $C$ itself, as $c$ has a loop by (C2). The points unplaced at that time are either in $Z_c$, which is divided among the children of $c$, or send an arrow into $C$.
- *A leaf, or a root without children, or $x$.* Arrows are required from every point: step 3.

By (C1) and (C2) these are all the requirements. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct (Lemma 33 is used with $|V_i|\approx n/(b+1)$ in place of $n$; only constants change).
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S041.S043` (`Maths/Random/S041ForestBound.lean`, `S041ForestLim.lean`), for every 0 < p < 1, with ε_n → 0 uniformly in the seeds; fixed reservoirs, one cluster size k for every point with children (not κ and k_t), Chebyshev instead of Chernoff. The size arithmetic here was checked and holds. No error found. Only the standard axioms; the Lean statement was read by the author.
