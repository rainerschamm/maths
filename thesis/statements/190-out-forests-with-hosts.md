# Theorem 190: Out-forests with hosts, with or without an anchor

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. Extends [Theorem 85](085-out-forests.md) (out-forests, with or without an anchor), which is the case without hosts; first needed for the open seven-point classes. [Index and notation](README.md).*

Frames have a central point $x$ and non-central points. $N_t$ is the set of points with no arrow to $t$; by [Lemma 38](038-set-equations.md) a division of the points of a random frame into non-empty clusters is an $\mathcal F$-partition exactly when $Z(P_t)=\bigcup_{c\in N_t}P_c$ for every point $t$ of $\mathcal F$, where $Z(P)$ is the set of points that send no arrow into $P$.

## Definitions

Let $\mathcal F'$ be a frame with a central point in which every non-central point has a loop.

- A **host** of $\mathcal F'$ is a non-central point $h$ that receives an arrow from every non-central point and has an arrow to every non-central point except exactly one, its **guest**. The other non-central points are **ordinary**. (A guest is ordinary: it receives no arrow from its host. A point may have several hosts.)
- $\mathcal F'$ is an **out-forest with hosts** if every ordinary point is missed by at most one other ordinary point, its **parent**, and no ordinary point is its own ancestor.

So the absent arrows of an out-forest with hosts are the arrows from a parent to its children and the arrows from a host to its guest, and for an ordinary point $t$ the set $N_t$ consists of its parent (if any) and its hosts (if any); for a host $N_h=\emptyset$. Without hosts this is an out-forest in the sense of Theorem 85. Every out-forest of Theorem 85 is an out-forest with hosts; a point without a parent that has exactly one child counts as a host here (it receives all arrows and misses one point), and its child as a guest, so for such frames the construction below differs from that of Theorem 85.

As in [Theorem 17](017-sparse-frames.md), a non-central point $h$ of a frame $\mathcal F$ is a *host for $y$* if $h\ne y$, $h$ has no arrow to $y$, and all other arrows between $h$ and the non-central points are present.

## The theorem

**Theorem 190.** Let $\mathcal F$ be a frame with a central point such that either

- **(a)** $\mathcal F$ is an out-forest with hosts, or
- **(b)** $\mathcal F$ has a non-central point $y$ with a host $h_y$, and the frame $\mathcal F\setminus y$ obtained by deleting $y$ is an out-forest with hosts.

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$, for every fixed $0<p<1$.

In (b) nothing is assumed about the loop at $y$ or about the arrows between $y$ and the points other than $h_y$; the hosts, guests and parents are those of $\mathcal F\setminus y$ (in which $h_y$ is an ordinary point with all arrows).

**The idea.** In Theorem 85 the cluster of a point with a parent consists of points that receive no arrow from the parent's cluster, and it must receive an arrow from *every* other point. A guest is allowed more: the points that send no arrow into its cluster, other than those of its parent's cluster, become the cluster of its host. A host has all other arrows, so its cluster only has to receive an arrow from every point, which a set of $2L$ points with unexamined incoming arrows does. So the cluster of a guest is built like that of an inner point of Theorem 85, but the points of one block, reserved for the host, are not asked to send an arrow into it; those that send none are the host's cluster.

## Proof

### Constants

Let $m$ be the number of non-central points of $\mathcal F$, $q=1-p$, $L=\log_{1/q}n$ and

$$
\varepsilon=\frac{\min(p,q)^{2}}{4(m+1)} .
$$

In case (b) all notions below refer to $\mathcal F\setminus y$. Call an ordinary point **thin** if it has a child or a host, a **full leaf** if it has a parent, no child and no host, and **free** if it has no parent, no child and no host. (In case (b), $h_y$ is free.) For every thin point $u$ define constants, starting from the thin points without thin children and going towards the roots:

$$
c_u=\frac4\varepsilon\,\max\Big(1,\ \max_{t\text{ a thin child of }u}K_t\Big),\qquad K_u=e^{(c_u+2)/q} .
$$

Let $\rho_u$ be the integer with $c_uL<nq^{\rho_u}\le c_uL/q$. "For large $n$" is understood, and $c$ denotes positive constants.

### The construction

**Stage 0 (blocks, the anchor, pools).** Before looking at any arrow, divide the points into blocks $W_0$ and $W_t$, one for each non-central point $t\ne y$ (hosts included), of at least $\lfloor n/(m+1)\rfloor$ points each.

In case (b) choose $v$ as in stage 0 of [Theorem 58](058-anchored-out-seed.md): the first point that has a loop if $y$ has one, and the first point without a loop otherwise; with probability tending to $1$ it is among the first $\lceil\log n\rceil$ points, which are then excluded from all sets below. Look at all arrows that begin or end in $v$. Let $\mathrm{Pre}$ be the set of points other than $v$ that send an arrow to $v$, $\mathrm{Zv}$ the set of those that do not, and $\mathrm{Dv}$ the set of points other than $v$ that receive no arrow from $v$. The **pool** of a non-central point $t\ne y$ is the set of points that lie in $\mathrm{Pre}$ if $t$ has an arrow to $y$ and in $\mathrm{Zv}$ if not, and that lie in $\mathrm{Dv}$ if $y$ has no arrow to $t$ and outside $\mathrm{Dv}$ if it has one. Outside an event of probability $e^{-cn}$, every pool has at least $2\varepsilon n$ points in every block.

In case (a) there is no point $v$, and the pool of every point is the set of all points; read "other than $v$" below as no restriction.

Put $\Pi_t=W_t\cap(\text{pool of }t)$, without the first $\lceil\log n\rceil$ points. So far no arrow between two points other than $v$ has been looked at, and $|\Pi_t|\ge\varepsilon n$.

**The step for a thin point.** It is used in stages 1 and 2. Given a thin point $t$, a set $D_t\subseteq\Pi_t$ with $K_tL\le|D_t|\le L^{2}$ and a set $E_t$ of points (empty, or the cluster of the parent of $t$), such that no arrow into $D_t$ has been looked at except from $v$ and from $E_t$:

1. Let $M_t$ be the set of all points outside $E_t\cup\{v\}$ and outside $\Pi_h$ for every host $h$ of $t$. It contains $D_t$. Look at the arrows from $M_t$ into $D_t$. By [Lemma 84](084-covering-general-constant.md), outside an event whose probability tends to $0$ (uniformly in $D_t$ and $M_t$), there is a set $P_t\subseteq D_t$ of $\rho_t$ points into which every point of $M_t$ sends an arrow. Fix one.
2. For every host $h$ of $t$ look at the arrows from $\Pi_h$ into $P_t$, and let $R_h$ be the set of points of $\Pi_h$ that send no arrow into $P_t$. These arrows were not looked at before ($\Pi_h$ is outside $M_t$, and they end in $D_t$), so given $P_t$ the size of $R_h$ is binomial with $|\Pi_h|\ge\varepsilon n$ trials and success probability $q^{\rho_t}$; its mean lies between $\varepsilon c_tL\ge4L$ and $c_tL/q$. By Chernoff's bound, outside an event of probability $n^{-c}$,

$$
2L\le|R_h|\le L^{2}.
$$

**Stage 1 (thin points without a parent).** For such a point $u$ let $D_u$ be the set of the first $\lceil K_uL\rceil$ points of $\Pi_u$, and carry out the step with $E_u=\emptyset$.

**Stage 2 (going down).** Treat the ordinary points that have a parent in the order of their distance from the root. Let $t$ be such a point and $u$ its parent; $u$ is thin, and its cluster $P_u$ has been fixed and has $\rho_u$ points. No arrow that ends in $\Pi_t$ has been looked at so far, except those from $v$: the arrows examined so far, apart from those at $v$, end in sets $D_{t'}$ or $\Pi_{t'}$ of other points $t'$ that are thin or full leaves, which lie in other blocks. Look at the arrows from $P_u$ into $\Pi_t$, and let $D_t$ be the set of points of $\Pi_t$ that receive none. Its size is binomial with $|\Pi_t|\ge\varepsilon n$ trials and success probability $q^{\rho_u}$, so its mean lies between $\varepsilon c_uL$ and $c_uL/q$, and $\varepsilon c_uL\ge4K_tL$ if $t$ is thin. By the choice of $c_u$ and Chernoff's bound, outside an event of probability $n^{-c}$,

$$
2L\le|D_t|\le L^{2},\qquad\text{and}\qquad|D_t|\ge K_tL\ \text{ if }t\text{ is thin.}
$$

- If $t$ is a full leaf, put $P_t=D_t$. Let $M_t$ be the set of all points outside $P_u\cup\{v\}$. The arrows from $M_t$ into $\Pi_t$ have not been looked at, so a given point of $M_t$ sends no arrow into $P_t$ with probability at most $q^{2L}=n^{-2}$; outside an event of probability $1/n$ every point of $M_t$ sends an arrow into $P_t$.
- If $t$ is thin, carry out the step with $E_t=P_u$.

A host has exactly one guest, so its block is used for one set $R_h$ only; for every other point $t'$ the points of $\Pi_h$ belong to $M_{t'}$ and are treated like all other points.

**Stage 3 (the hosts and the large clusters).** For a host $h$ put $P_h=R_h$. Let $X$ be the union of the clusters formed so far (of the thin points, the full leaves and the hosts), together with $v$; $|X|\le mL^{2}+1$. For a free point $b$ (in case (b): other than $h_y$) put $P_b=\Pi_b\setminus X=\Pi_b$. In case (a) let $A$ be the set of all remaining points. In case (b) put

$$
A=\mathrm{Pre}\setminus\big(X\cup\textstyle\bigcup_bP_b\big),\qquad P_{h_y}=\mathrm{Zv}\setminus\big(X\cup\textstyle\bigcup_bP_b\big),\qquad P_y=\{v\},
$$

where the union is over the free points other than $h_y$.

*Arrows into the large clusters.* For a point $w\ne v$ and a point $z\notin\{v,w\}$, whether $z$ lies in a given pool and block depends on the arrows between $z$ and $v$ and not on the arrow $w\to z$. In the stages above an arrow $w\to z$ was looked at only if $z$ lies in the block of a thin point or a full leaf. So for a free point $b$, and for the block $W_0$, the arrows from $w$ into $\Pi_b$, into $W_0\cap\mathrm{Pre}$ and into $W_0\cap\mathrm{Zv}$ have not been looked at, and each of these sets contains a set of at least $\varepsilon n$ points, none among the first $\lceil\log n\rceil$, that is determined by the arrows at $v$ alone. Outside an event of probability $e^{-cn}$ every point other than $v$ has more than $mL^{2}+1$ successors in each of them, and so sends an arrow into every $P_b$, into $A$ and into $P_{h_y}$.

*Arrows into the clusters of the hosts.* The set $R_h$ is determined by arrows that end in the block of the guest of $h$ and by arrows at $v$. No arrow from a point other than $v$ into the block $W_h$ has been looked at. So, given $R_h$, a point $w\ne v$ sends no arrow into $R_h$ with probability $q^{|R_h|}\le q^{2L}=n^{-2}$ (for $w\in R_h$ the loop of $w$ is one of these arrows). Outside an event of probability $m/n$ every point other than $v$ sends an arrow into every $P_h$.

### It is a partition

The sets $P_t$, $A$ (and $P_{h_y}$, $P_y$) are non-empty, disjoint and cover all points. Outside the exceptional events we check Lemma 38 for $\mathcal F$. In case (b), $N_t$ for a point $t\ne y$ is its set in $\mathcal F\setminus y$ (the parent and the hosts of $t$, if $t$ is ordinary; empty if $t$ is a host or the central point), together with $y$ if $y$ has no arrow to $t$; and $N_y$ consists of the points with no arrow to $y$, and of $y$ if it has no loop.

- *The point $v$ as a source of arrows.* Each cluster $P_t$ with $t\ne y$ lies in the pool of $t$, or contains a subset of that pool with at least $\varepsilon n-mL^{2}-1$ points (for $A$ and $P_{h_y}$: the part of $W_0$ in $\mathrm{Pre}$, respectively $\mathrm{Zv}$, outside $\mathrm{Dv}$; note that $y$ has arrows to $x$ and to $h_y$). A pool lies in $\mathrm{Dv}$ if $y$ has no arrow to $t$, and then $v$ sends no arrow into $P_t$; otherwise the pool lies outside $\mathrm{Dv}$ and $v$ sends an arrow to each of its points. So $v\in Z(P_t)$ exactly when $y\in N_t$. (The clusters of the thin points, full leaves and hosts lie in their pools; $R_h\subseteq\Pi_h$.)
- *A thin point $t$.* No point of $E_t$ (the cluster of its parent, if it has one) sends an arrow into $P_t\subseteq D_t$. No point of $R_h$ sends one, for every host $h$ of $t$, and every point of $\Pi_h\setminus R_h$ sends one, by the definition of $R_h$. Every point of $M_t$ sends one (step 1). These are all points other than $v$: a point other than $v$ outside $E_t$ and outside the sets $\Pi_h$ is in $M_t$. So $Z(P_t)$ is the union of the cluster of the parent and the clusters of the hosts of $t$, with $v$ added exactly when $y\in N_t$, as required.
- *A full leaf $t$ with parent $u$.* No point of $P_u$ sends an arrow into $P_t=D_t$, and every other point except $v$ sends one (stage 2). So $Z(P_t)$ is $P_u$, or $P_u\cup\{v\}$.
- *A host, a free point, the central point, and $h_y$.* Every point other than $v$ sends an arrow into the cluster (stage 3). So $Z$ of the cluster is empty or $\{v\}$.
- *The point $y$.* $Z(\{v\})$ consists of $\mathrm{Zv}$, and of $v$ if it has no loop. A cluster $P_t$ lies in $\mathrm{Zv}$ if $t$ has no arrow to $y$ and in $\mathrm{Pre}$ otherwise: the clusters of the thin points, full leaves, hosts and free points by their pools, $A$ and $P_{h_y}$ by definition ($x$ has an arrow to $y$ and $h_y$ has none). So $Z(\{v\})=\bigcup_{t\in N_y}P_t$.

There are finitely many exceptional events, and the probability of each tends to $0$. **Q.E.D.**

## Remarks and checks

- **What is new compared with Theorem 85.** Only the treatment of a guest: the points of its host's block are left out of the set $M_t$ of Lemma 84, and those that send no arrow into the cluster form the host's cluster. For this a guest without children is treated like an inner point (a cluster of $\rho_t$ points inside $D_t$), not like a leaf: if its cluster were all of $D_t$, with at least $2L$ points, no point of the host's block would be left without an arrow into it. Without hosts the construction is that of Theorem 85.
- **Why the hosted points of the open classes are not all anchors.** A frame with two points $y_1,y_2$ that have hosts cannot in general have two single-point clusters for them: about $q^{2}n$ points ($n/4$ at $p=\tfrac12$) send an arrow to neither, and they would have to lie in clusters of points that miss both. Here one of them is the anchor $v$ of (b), and the other is a guest with a cluster of about $L$ points.
- **What is used where.** Loops everywhere (except at $y$): Lemma 84 covers the points of $D_t$ themselves, and a host's cluster receives arrows from its own points. A host receives all arrows and misses only its guest: its cluster is a set of points that only have to send arrows into every other cluster, which every point outside a parent's cluster does. At most one parent among the ordinary points, and no cycles: as in Theorem 85.
- **The constants are enormous**, as in Theorem 85; the theorem says nothing about frames of any size one could examine, and it was not simulated.
- **In the classifier.** `CentralFrames.hostedOutForest` and `CentralFrames.anchoredHostedOutForest` check the hypotheses of (a) and (b) (statuses SEED and ANCHORED). The rule comes after all others, so it changes only frames that would otherwise be open. For frames with at most six points every frame that satisfies the hypotheses was already present by another rule: (a) and (b) hold for 5 and 5 classes with four points, 14 and 41 with five, 41 and 409 with six ((b) counted only where (a) fails; `scripts/thm190_check.py`). At seven points the theorem settles **1,244** open classes: 2 by (a) and 1,242 by (b), with 5 to 13 missing arrows.
- **No frame classified absent or oscillating satisfies the hypotheses** (all frames with at most six points, and the 308 seven-point classes that are oscillating or almost absent; a unit test for at most six points).
- Checked by a second AI session, not reviewed by a person. It found the statement and the proof correct for (a) and (b) and every $p$: the definitions, which arrows have been looked at at every step (in particular that $|R_h|$ is binomial given $P_t$, and that no arrow into a host's block is ever examined), the constants, and Lemma 38 for every kind of point; its wording corrections are made. With its own implementation of the hypotheses it agreed with the classifier on every class with four to six points and on the seven-point lists, confirmed the counts above, found that the 1,244 seven-point classes have no proper image that is absent, oscillating or unsettled, and that no absence or oscillation rule fires on about 2,300 random frames with seven and eight points that satisfy the hypotheses. The proof was checked by reading; the constants allow no simulation.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S190a`, `S190b`, `S190_seven` (`Maths/Statements/S190.lean`, `Maths/Random/S190*.lean`), for every 0 < p < 1, the limit only; (a) reduced to (b) by adding a point and its host; six seven-point classes checked. **Not verified:** the counts. No error found. Only the standard axioms; the Lean statement was read by the author.
