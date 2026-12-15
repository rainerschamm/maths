# Lemma 163: Adding complete points when the central cluster is cut out by an anchor

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for frames with seven and more points (Corollaries 165 and 166). [Index and notation](README.md).*

[Lemma 81](081-adding-complete-points.md) adds complete points to a frame when the partition found has small non-central clusters: then the central cluster is almost everything, and any fixed division of the points into blocks divides it into parts that every point reaches. The theorems with an anchor (Theorems 64, 73, 93, 107, 139, 140, 142, 147, 149, 150) produce partitions of another shape: the cluster of the hosted point $y$ is a single point $v$ (in Theorems 149 and 150 a set of three points), the host's cluster is essentially the set of points that send no arrow to $v$, about half of all points, and the central cluster is essentially the set $\mathrm{Pre}(v)$ of points that do send one. Lemma 81 does not apply, because the host's cluster is not small. But the central cluster is still a set of a known kind, less a few points, and that is enough.

## Statement

Notation of Lemma 81: a non-central point is *complete* if it has a loop and arrows to and from every other point; $\mathcal F^{+r}$ is $\mathcal F$ with $r$ further complete points $b_1,\dots,b_r$.

For a set $V$ of points of the random frame $\mathcal G$ let

$$
\mathrm{Pre}^{*}(V)=\{z\notin V:\ z\to v\text{ for every }v\in V\}.
$$

So $\mathrm{Pre}^{*}(\emptyset)$ is the set of all points, and $\mathrm{Pre}^{*}(\{v\})=\mathrm{Pre}(v)$ in the notation of [Theorem 64](064-anchor-with-seed.md).

**Lemma 163.** Fix integers $r\ge1$ and $a\ge0$, put

$$
\kappa=\frac{p^{\,a+1}}{2(r+1)},
$$

and fix, before looking at any arrow, a division of the $n$ points into disjoint blocks $W_0,\dots,W_r$ of at least $\lfloor n/(r+1)\rfloor$ points each. Let $E_{r,a}$ be the event that for every set $V$ of at most $a$ points, every block $W_i$ and every point $w$ (in $V$ or not), $w$ has more than $\kappa n$ successors in $\mathrm{Pre}^{*}(V)\cap W_i$. Then $P(E_{r,a})\to1$, and on $E_{r,a}$ the following holds.

*If the frame has an $\mathcal F$-partition with central cluster $A$ such that, for some set $V$ of at most $a$ points and some set $X$ of at most $\kappa n$ points,*

$$
A\ \supseteq\ \mathrm{Pre}^{*}(V)\setminus X, \tag{1}
$$

*then it has an $\mathcal F^{+r}$-partition; its non-central clusters for the points of $\mathcal F$ are the same sets as before.*

Nothing is assumed about the other clusters: they may be large. With $a=0$ (so $V=\emptyset$ and $X$ = the union of the non-central clusters) this is Lemma 81.

## Proof

*The event.* Fix a set $V$ of at most $a$ points, a block $W_i$ and a point $w$. For a point $z\in W_i\setminus(V\cup\{w\})$ let $I_z$ be the event that $w\to z$ and $z\to v$ for every $v\in V$. It concerns the arrow $(w,z)$ and the arrows $(z,v)$, $v\in V$. These are $|V|+1$ different arrows: $(w,z)$ starts at $w\ne z$, the others start at $z$. For two different points $z,z'$ the arrows of $I_z$ and of $I_{z'}$ are different: those that start at $z$ and at $z'$ are different, $(w,z)\ne(w,z')$, and $(w,z)=(z',v)$ would need $z'=w$, which is excluded. (This also covers $w\in V$: then $(z,w)$ is among the arrows of $I_z$, and it is not the arrow $(w,z)$.) So the events $I_z$ are independent, each of probability $p^{|V|+1}\ge p^{a+1}$, and the number of successors of $w$ in $\mathrm{Pre}^{*}(V)\cap W_i$ is at least a binomial variable with $\lfloor n/(r+1)\rfloor-a-1$ trials and success probability $p^{a+1}$. Its mean is at least $2\kappa n-(a+2)\ge\frac32\kappa n$ for large $n$, so by Chernoff's bound it is at most $\kappa n$ with probability at most $e^{-\kappa n/12}$. There are at most $(a+1)n^{a}$ sets $V$, $r+1$ blocks and $n$ points $w$. Hence

$$
P(\neg E_{r,a})\le(a+1)(r+1)\,n^{a+1}e^{-\kappa n/12}\to0 .
$$

*The partition.* Suppose $E_{r,a}$ holds and $(P_t)$ is an $\mathcal F$-partition with central cluster $A$, and $V$, $X$ are as in (1). Put

$$
A'=A\cap W_0,\qquad P_{b_i}=A\cap W_i\quad(i=1,\dots,r),
$$

and keep the cluster $P_t$ of every non-central point $t$ of $\mathcal F$. The blocks are disjoint and cover all points, so these sets are disjoint and cover all points.

For every $i=0,\dots,r$, by (1),

$$
A\cap W_i\ \supseteq\ \big(\mathrm{Pre}^{*}(V)\cap W_i\big)\setminus X .
$$

Every point $w$ has more than $\kappa n\ge|X|$ successors in $\mathrm{Pre}^{*}(V)\cap W_i$, hence at least one in $A\cap W_i$. So

$$
Z(A\cap W_i)=\emptyset\qquad(i=0,\dots,r), \tag{2}
$$

and in particular these sets are not empty.

We check the equations of [Lemma 38](038-set-equations.md) for $\mathcal F^{+r}$, that is $Z(P_t)=\bigcup_{c\in N^{+}_t}P_c$ for every point $t$ of $\mathcal F^{+r}$, where $N^{+}_t$ is the set of points of $\mathcal F^{+r}$ with no arrow to $t$.

- *$t$ a non-central point of $\mathcal F$.* The new points $b_i$ have arrows to $t$, and so has the central point. So $N^{+}_t=N_t$, the set for $\mathcal F$, which consists of non-central points of $\mathcal F$. The cluster $P_t$ and the clusters $P_c$, $c\in N_t$, are the same sets as in the $\mathcal F$-partition. So the equation holds because it held for $\mathcal F$.
- *$t$ the central point or one of the $b_i$.* Every point of $\mathcal F^{+r}$ has an arrow to $t$ (a complete point has a loop), so $N^{+}_t=\emptyset$; and $Z(A')=Z(P_{b_i})=\emptyset$ by (2).

So the cover is an $\mathcal F^{+r}$-partition. **Q.E.D.**

## Remarks and checks

- **Why the large clusters need nothing.** One might expect a condition on a host's cluster $P_h$, because the new points must send arrows into it and receive arrows from it. Both are contained in what was checked: $Z(P_h)=\bigcup_{c\in N_h}P_c$ is the old equation, and its right side is disjoint from the old central cluster $A\supseteq P_{b_i}$, so every point of $P_{b_i}$ sends an arrow into $P_h$; and $Z(P_{b_i})=\emptyset$ says that every point of $P_h$ sends an arrow into $P_{b_i}$. The same holds for the anchor: the points of $V$ are among the points $w$ of the event $E_{r,a}$, so each of them sends an arrow into every part of $A$; this is where it matters that the event includes $w\in V$ (as $E_*$ of Theorem 64 includes $w=v$).
- **Why $\mathrm{Pre}^{*}$.** The hypothesis (1) asks $A$ to contain, up to $X$, the points with *one* prescribed pattern of arrows to $V$, namely all present. In the applications the central cluster is $\mathrm{Pre}(v)\setminus X$ with a single point $v$ (then $\mathrm{Pre}^{*}=\mathrm{Pre}$), or the set of points outside a three-point set $T$ with *some* arrow into $T$, less $X$ (Theorems 149 and 150), which contains $\mathrm{Pre}^{*}(T)\setminus X$. A central cluster that is cut out by arrows *from* the anchor as well (the cells of [Theorem 83](083-anchor-families.md)) would need the event for those cells, and then a point of $V$ has no successor in a cell that it sends no arrow to; no theorem in Corollary 165 needs this.
- **Uniformity.** The event $E_{r,a}$ is about all sets $V$ of at most $a$ points at once, so the set $V$ may depend on the configuration that the second-moment argument finds. No independence between $E_{r,a}$ and the events of that argument is used: the lemma is deterministic on $E_{r,a}$.
- **Relation to Theorem 83.** For complete further points $b_i$ the construction in the proof of Theorem 83 is this one: there $P_{b_i}$ is the part in $W_i$ of the cell "sends an arrow to $v$ and receives one from $v$", less $T$, while here $P_{b_i}$ is all of $A\cap W_i$. Theorem 83 also allows further points that are not complete towards $y$; this lemma does not.
- **Size of $X$ in the applications.** At $p=\frac12$: $\kappa n=n/(8(r+1))$ for $a=1$ and $n/(32(r+1))$ for $a=3$, while $|X|\le40L$ in every application. So the condition holds for $n\ge n_0(r)$.
- Not reviewed by a person. Written by an AI session in December 2026; to be checked by a separate session before it is numbered. Points to check: the independence of the events $I_z$ when $w\in V$; that the blocks are a division of *all* points (otherwise $A\cap W_0$ would not be the rest of $A$); and that $N^{+}_t=N_t$ uses only that the new points have arrows to every old point.

- Checked by a second AI session, not reviewed by a person. Correct: the indicators are independent (also for $w\in V$), the Chernoff bound and the union over the sets $V$, the blocks and the points hold; each new cluster is non-empty and receives an arrow from every point, including points of $V$ and of large host clusters; the equations of the old clusters are unchanged.
- *Corrected 12 December 2026, from the referee of chapter 7 of the monograph (an AI session):* for $a=1$ at $p=\frac12$, $\kappa n=n/(8(r+1))$, not $n/(4(r+1))$ (which is the threshold $pn/(2(r+1))$ of Lemma 81). Only $\kappa n>40L$ for large $n$ is used, so nothing changes.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S163_det`, `S163`, `s081_tendsto_Ev` (`Maths/Statements/S081.lean`), for every 0 < p ≤ 1, with κ = p^(a+1)/(2(r+1)). No error found. Only the standard axioms; the Lean statement was read by the author.
