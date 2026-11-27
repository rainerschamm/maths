# The seed theorems: general sufficient conditions for presence

*Written in November 2026 as a follow-up to `open-frames.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

The proofs that frames 221 and 319 are present (`open-frames.md`) use the same idea: start from one cluster of logarithmic size, the *seed*, chosen so that every set it forces has its typical size. This note states that idea in general. It has three parts.

1. **Lemma 1** rewrites the definition of a partition as a system of equations between sets. This is exact, holds for every frame, and is the form in which all the recent proofs read a frame.
2. **Theorem A** (in-seeds) and **Theorem B** (out-seed) give two sufficient conditions for a frame to be present. Theorem A contains the proof for frame 221, Theorem B the proof for frame 319.
3. **Theorem C** (forests) allows a forced set to be split and the forcing to go on for several levels. **Theorem D** adds one link where a forced set must have a precise size; it is proved by trying many disjoint seeds, which succeed independently.
4. A short account of how far this reaches: together the theorems settle 10 of the 89 open 5-point frames, and the note says why the other 79 need more.

## Setting

$\mathcal F$ is a finite frame with central point $x$ and non-central points $Y=\{y_1,\dots,y_m\}$. Random frames $\mathcal G$ have $n$ points and each arrow independently with probability $p$; $q=1-p$ and $L=\log_{1/q}n$. A *cover* of $\mathcal G$ is a family of non-empty disjoint sets $A$ and $P_y$ ($y\in Y$) whose union is $\mathcal G$; we also write $P_x=A$.

For a set $S$ of points of $\mathcal G$, $Z(S)$ is the set of points that send **no** arrow into $S$. For a point $t$ of $\mathcal F$, $N_t$ is the set of points of $\mathcal F$ that have no arrow to $t$. So $N_x=\emptyset$, and $t\in N_t$ exactly when $t$ has no loop.

## Lemma 1: a partition is a solution of $Z(P_t)=\bigcup_{c\in N_t}P_c$

**Lemma 1.** A cover $(P_t)$ of $\mathcal G$ is an $\mathcal F$-partition if and only if

$$
Z(P_t)=\bigcup_{c\in N_t}P_c\qquad\text{for every point }t\text{ of }\mathcal F. \tag{1}
$$

*Proof.* By Definition 3.31 of the thesis, the cover is a partition iff for all points $c,t$ of $\mathcal F$: if $c\to t$, every point of $P_c$ sends an arrow into $P_t$; if $c\not\to t$, no point of $P_c$ does. In other words, $P_c\cap Z(P_t)=\emptyset$ when $c\to t$ and $P_c\subseteq Z(P_t)$ when $c\not\to t$. Since the $P_c$ cover $\mathcal G$, this says exactly that $Z(P_t)$ is the union of the $P_c$ with $c\in N_t$. **Q.E.D.**

**Reading a frame with Lemma 1.** In a random frame a set $P$ of $k$ points typically has $|Z(P)|\approx n\,q^{k}$. So the sizes in (1) are tied together, and four ranges of $k$ behave differently:

| $\lvert P\rvert=k$ | typical $\lvert Z(P)\rvert$ |
|---|---|
| bounded | a constant fraction of $n$ |
| $\theta L$ with $0<\theta<1$ | about $n^{1-\theta}$ |
| $L-\log_{1/q}(aL)$, exact up to $O(1)$ | about $aL$ |
| at least $(1+\varepsilon)L$ | empty |

A frame is easy to realise when (1) can be solved with sizes from this table, each set having its typical size. The third row is the delicate one: it requires $k$ to be right up to a bounded error, which can be arranged only for a set whose size we choose, not for a set that is itself defined as some $Z(\cdot)$. Such a chosen set is a *seed*.

Examples: for frame 221, $N_{y_3}=\{y_2,y_3\}$, $N_{y_2}=\{y_1\}$, $N_{y_1}=\emptyset$. So $P_3$ is independent with $Z(P_3)\setminus P_3=P_2$, $Z(P_2)=P_1$ and $Z(P_1)=\emptyset$: take $P_3$ in the third row with $a<1$, then $P_2$ is in the second row and $P_1$ in the fourth. For frame 215, $N_{y_1}=\{y_2\}$, $N_{y_3}=\{y_2,y_3\}$, $N_{y_2}=\emptyset$: the same set $P_2$ has to be $Z(P_1)$ and $Z(P_3)\setminus P_3$, and be in the fourth row. No choice of typical sizes does that, which is why frame 215 is hard.

## Theorem A: in-seeds

**Theorem A.** Suppose the non-central points of $\mathcal F$ can be divided into *seeds* $s_1,\dots,s_a$ ($a\ge1$), *classes* $c_1,\dots,c_a$ and *bulk points* (any number, possibly none) such that:

- **(A1)** $c_i$ has no arrow to $s_i$, for every $i$.
- **(A2)** Every other arrow among the non-central points is present, with two possible exceptions: the loop at a seed, and an arrow from a bulk point to a class.
- **(A3)** At most one seed has no loop.
- **(A4)** Let $I$ be the set of $i$ such that some bulk point has no arrow to $c_i$. For every non-empty $J\subseteq I$ there is a bulk point whose missed classes are exactly the $c_i$ with $i\in J$.
- **(A5)** If the seed without a loop is $s_i$ with $i\in I$, then $q>1/e$. *(Added later: Theorem A′ of `second-moment-theorem.md` replaces this by $q>0.0687$, and shows that for $q<0.0686$ the probability of a partition has no limit.)*

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$.

In terms of Lemma 1: $N_{s_i}=\{c_i\}$ or $\{c_i,s_i\}$; $N_{c_i}$ consists of bulk points; and $N_b=\emptyset$ for every bulk point $b$. Frame 221 is the case $a=1$ with seed $y_3$, class $y_2$ and one bulk point $y_1$, which misses $y_2$.

### Sizes

If there is a seed without a loop and its index is in $I$, put $\theta_1=\frac12(1+\frac1{eq})$, $\theta_2=\frac12(1+\theta_1)$ and $\rho=1-\theta_2$; otherwise put $\rho=1$. Let $\tau=\rho/(4a)$. For each $i$ let $k_i$ be the smallest integer with $U_i:=n\,q^{k_i}\le u_i$, where

- $u_i=\theta_1L$ if $s_i$ has no loop and $i\in I$;
- $u_i=\tau L$ if $s_i$ has a loop and $i\in I$;
- $u_i=2L/q$ if $i\notin I$.

So $q\,u_i<U_i\le u_i$, and $\frac12L\le k_i\le L$ for large $n$. The classes with $i\in I$ will have fewer than $L$ points and those with $i\notin I$ more than $L$.

### The construction for given seeds

Let $S_1,\dots,S_a$ be disjoint sets of points with $|S_i|=k_i$.

**Lemma 2.** Conditionally on $S_i$ being independent for the seed $s_i$ without a loop (if there is one), the following construction yields an $\mathcal F$-partition with probability at least $1-\varepsilon_n$, where $\varepsilon_n\to0$ depends only on $n$, $q$ and $\mathcal F$.

*Proof.* The conditioning fixes only the arrows inside that one $S_i$. Each step looks at arrows not used before. Write $\mathbf S=\bigcup_iS_i$; it has at most $aL$ points.

*Step 0 (inside the seeds).* Look at the arrows between points of $\mathbf S$, except those inside the seed without a loop. Require: every point of $S_i$ sends an arrow into $S_j$ for all $j\ne i$, and into $S_i$ itself if $s_i$ has a loop. A point sends no arrow into $S_j$ with probability $q^{k_j}=U_j/n$, so this fails with probability at most $a^{2}L\cdot\frac{2L}{qn}$.

*Step 1 (the classes).* Look at the arrows from the points outside $\mathbf S$ into $\mathbf S$. Let $C_i$ be the set of points outside $\mathbf S$ that send no arrow into $S_i$. A point is in $C_i$ with probability $q^{k_i}$, independently for different $i$ and different points. So $|C_i|$ is binomial with mean $U_i'\in[\frac12U_i,U_i]$. By Chernoff's bounds, outside an event of probability $n^{-c}$:

- $\frac14U_i\le|C_i|\le2U_i\le2\tau L$ if $s_i$ has a loop and $i\in I$;
- $\frac14U_i\le|C_i|\le\theta_2L$ if $s_i$ has no loop and $i\in I$;
- $\frac32L\le|C_i|\le4L/q$ if $i\notin I$.

A point lies in two of the $C_i$ with probability at most $(2L/qn)^{2}$, so outside an event of probability $a^{2}(2L/q)^{2}/n$ the $C_i$ are disjoint. Put $\mathbf C=\bigcup_iC_i$. From the bounds above,

$$
\sum_{i\in I}|C_i|\le(1-\rho)L+a\cdot2\tau L=\big(1-\tfrac\rho2\big)L,\qquad q^{|C_i|}\le n^{-\beta}\ \text{ for all }i, \tag{2}
$$

with $\beta=\min(q\tau/4,\,q\theta_1/4)>0$.

*Step 2 (seeds and classes point into the classes).* Look at the arrows from $\mathbf S\cup\mathbf C$ into $\mathbf C$. Require that every point of $\mathbf S\cup\mathbf C$ sends an arrow into every $C_i$. By (2) this fails with probability at most $|\mathbf S\cup\mathbf C|\cdot a\,n^{-\beta}=O(L\,n^{-\beta})$.

*Step 3 (types of the remaining points).* Let $R$ be the set of points outside $\mathbf S\cup\mathbf C$; $|R|\ge n/2$. Look at the arrows from $R$ into $\mathbf C$. For $v\in R$ let $z(v)$ be the set of $i$ such that $v$ sends no arrow into $C_i$.

- If $i\notin I$, then $q^{|C_i|}\le n^{-3/2}$. Outside an event of probability $a\,n^{-1/2}$, no $z(v)$ contains an $i\notin I$.
- For $J\subseteq I$ let $R_J=\{v\in R:z(v)=J\}$. A point of $R$ is in $R_J$ with probability $\prod_{i\in J}q^{|C_i|}\prod_{i\in I\setminus J}(1-q^{|C_i|})\ge\frac12n^{-(1-\rho/2)}$, by (2). So $|R_J|$ has mean at least $\frac14n^{\rho/2}$, and outside an event of probability $2^{a}e^{-n^{\rho/2}/32}$ every $R_J$ has at least $\frac18n^{\rho/2}$ points.

*Step 4 (the clusters).* Put $P_{s_i}=S_i$ and $P_{c_i}=C_i$. For $J\subseteq I$, the points of $\mathcal F$ whose set of missed classes is exactly $\{c_i:i\in J\}$ are: the bulk points with that property and, for $J=\emptyset$, also $x$. By (A4) there is at least one for every $J$. Distribute the points of $R_J$ among their clusters in turn, in order of their indices. Every cluster formed here has at least $\ell=\frac{n^{\rho/2}}{8(m+1)}-1$ points.

*Step 5 (everybody points into the bulk).* Look at the arrows from all points into $R$. They are new: so far only arrows ending in $\mathbf S$ or $\mathbf C$ were used, and the clusters of step 4 were formed without looking at arrows ending in $R$. Require that every point sends an arrow into every cluster formed in step 4. This fails with probability at most $n(m+1)q^{\ell}$.

*It is a partition.* Outside the exceptional events, check each ordered pair of points of $\mathcal F$, using (A1) and (A2) to know which arrows are present.

- *Into a seed $s_j$.* Required from every point except $c_j$, and from $s_j$ itself iff it has a loop. Points of $S_i$: step 0. Points of $C_i$, $i\ne j$: they are outside $\mathbf S$ and not in $C_j$, so they send an arrow into $S_j$. Points of $R$: the same. Points of $C_j$ send none, by definition. Points of $S_j$: step 0, or independence.
- *Into a class $c_j$.* Required from all seeds and classes: step 2. Required from a bulk point or $x$ iff it does not miss $c_j$: a point of $R_J$ sends an arrow into $C_j$ iff $j\notin J$.
- *Into a bulk point or $x$.* Required from every point: step 5.

**Q.E.D.**

### Finding the seeds

*Proof of Theorem A.* If all seeds have loops, fix $S_1,\dots,S_a$ in advance and apply Lemma 2.

Otherwise let $s_1$ be the seed without a loop. Fix the other seeds $S_2,\dots,S_a$ in advance, inside a set $V_0$ of $aL$ points, and let $S_1$ range over the $k_1$-subsets of the other $n_1=n-|V_0|$ points. Let $I^{*}$ be the number of these subsets that are independent.

- $E[I^{*}]\to\infty$ and $P(I^{*}\le\frac12E[I^{*}])\to0$. This is Lemma 6 of `open-frames.md`, with $n_1$ in place of $n$. Its proof goes through with changed constants: it uses only $\frac12L\le k_1\le L$, an upper bound $U_1=O(L)$, and a lower bound $eU_1/k_1\ge\vartheta>1$. If $1\in I$, then $U_1>q\theta_1L$ and $\vartheta=eq\theta_1>1$ by (A5). If $1\notin I$, then $U_1>2L$ and $\vartheta=2e$, for every $q$.
- Let $B^{*}$ be the number of independent $k_1$-subsets for which the construction of Lemma 2 fails. By Lemma 2, $E[B^{*}]\le\varepsilon_nE[I^{*}]$, so $P(B^{*}\ge\frac12E[I^{*}])\le2\varepsilon_n$.

Outside these two events $I^{*}>B^{*}$, so the construction succeeds for some $S_1$. **Q.E.D.**

## Theorem B: an out-seed

**Theorem B.** Suppose $\mathcal F$ has a non-central point $t$ such that:

- **(B1)** $t$ has a loop and every non-central point has an arrow to $t$;
- **(B2)** the set $\Gamma$ of non-central points that receive no arrow from $t$ is non-empty;
- **(B3)** all arrows among the non-central points other than $t$ are present, loops included.

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$.

In terms of Lemma 1: $N_t=\emptyset$, $N_c=\{t\}$ for $c\in\Gamma$, and $N_b=\emptyset$ for the other points. Frame 319 is the case $t=y_3$, $\Gamma=\{y_1,y_2\}$.

*Proof.* This is the proof of Theorem 3 of `open-frames.md` with two changes. Let $g=|\Gamma|$ and let $b_1,\dots,b_r$ be the non-central points other than $t$ and those in $\Gamma$.

*Constants.* Choose $j$ with (K1), (K2) and, instead of (K3), $\frac q8(1-q^{j})\,j\ln\frac1q\ge2(g+1)$.

*Stages 1 to 3* are unchanged. They give a set $T$ into which every point sends an arrow, and the set $D$ of points of $\Pi'$ that receive no arrow from $T$, with $E|D|\ge2(g+1)L$ and hence $|D|\ge\frac32(g+1)L$ outside an event of probability $n^{-c}$.

*Stage 4.* Split $D$ into $g$ parts $P_c$, $c\in\Gamma$, of sizes differing by at most one; each has at least $\frac32L$ points. The arrows from points outside $T$ into $D$ are new. So outside an event of probability $g\,n\cdot n^{-3/2}$, every point outside $T$ sends an arrow into every $P_c$.

*Stage 5.* Before looking at any arrow, fix a division of the $n$ points into $r+1$ blocks $W_0,\dots,W_r$ of nearly equal size. Put $A=W_0\setminus(T\cup D)$ and $P_{b_i}=W_i\setminus(T\cup D)$. Outside an event of probability $n(r+1)e^{-pn/(8(r+1))}$, every point of $\mathcal G$ has at least $\frac{pn}{2(r+1)}$ successors in every block. Since $|T\cup D|=O(L)$, every point then sends an arrow into $A$ and into every $P_{b_i}$.

*It is a partition.* With $P_t=T$: every point sends an arrow into $T$ (stage 2), as (B1) requires. No point of $T$ sends an arrow into a $P_c$, $c\in\Gamma$ (definition of $D$), and every other point does (stage 4), as (B2) and (B3) require. Every point, including those of $T$, sends an arrow into $A$ and into every $P_{b_i}$ (stage 5); these arrows are all required, because $t\to b_i$ by the definition of $\Gamma$ and the rest by (B3). **Q.E.D.**

## Theorem C: forests

Call $c$ a *child* of $t$, and $t$ a *parent* of $c$, if $c\ne t$ are non-central points and $c$ has no arrow to $t$. So the children of $t$ are the points of $N_t$ other than $t$. A point without children is a *leaf*; a point without a parent is a *root*.

**Theorem C.** Suppose that:

- **(C1)** every non-central point has at most one parent, and no point is its own ancestor (the child relation is a forest);
- **(C2)** a non-central point without a loop is a root and has a child;
- **(C3)** every point that has children has a child that is a leaf.

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$, for every fixed $0<p<1$.

By (C1) and (C2) the only absent arrows among non-central points are the arrows from a child to its parent and the loops at some roots. In terms of Lemma 1, $Z(P_t)$ is the union of the clusters of the children of $t$ (together with $P_t$ if $t$ has no loop). (C3) is what frees the construction from luck: the forced set $Z(P_t)$ is divided among the children of $t$; the children that have children of their own get a prescribed number of points, and a leaf child takes whatever is left.

### Sizes

Call a root with children a *seed* and a non-root with children an *inner class*. Let $b$ be the number of seeds without a loop, or $1$ if there are none. Put

$$
\kappa=\big\lceil(1-\tfrac q4)L\big\rceil,\qquad\text{so that}\qquad q\,n^{-(1-q/4)}<q^{\kappa}\le n^{-(1-q/4)},
$$

and for a seed $t$ let $k_t$ be the smallest integer with $U_t:=nq^{k_t}\le12bmL/q$; then $12bmL<U_t\le12bmL/q$. Every inner class will get exactly $\kappa$ points.

### The construction for given seeds

Let the seeds be given as disjoint sets $S_t$ with $|S_t|=k_t$, and let $\mathbf S$ be their union.

**Lemma 3.** Conditionally on $S_t$ being independent for every seed $t$ without a loop, the following construction yields an $\mathcal F$-partition with probability at least $1-\varepsilon_n$, where $\varepsilon_n\to0$ depends only on $n$, $q$ and $\mathcal F$.

*Proof.* Clusters are created one after another; a point is *placed* once it belongs to a cluster. Each step looks only at arrows ending in a set whose incoming arrows have not been looked at before.

*Step 0.* Look at the arrows between points of $\mathbf S$, except those inside seeds without a loop. Require that every point of a seed sends an arrow into every other seed, and into its own seed if that seed has a loop. As in Lemma 2 this fails with probability $O(L^{2}/n)$.

*Step 1 (the seeds).* Look at the arrows from the points outside $\mathbf S$ into $\mathbf S$. For a seed $t$ let $Z_t$ be the set of points outside $\mathbf S$ that send no arrow into $S_t$. As in Lemma 2, outside an event of probability $n^{-c}$ the sets $Z_t$ are pairwise disjoint and $4mL<\frac13U_t\le|Z_t|\le2U_t$. Divide $Z_t$, in the order of the indices of its points: give $\kappa$ points to each child of $t$ that is an inner class, and distribute the remaining points in turn among the leaf children of $t$; there is at least one by (C3). At least $4mL-m(L+1)\ge2mL$ points remain, so every leaf child gets at least $2L-1\ge\frac32L$ points.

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

### Finding the seeds

*Proof of Theorem C.* Divide the points into $b+1$ fixed blocks $V_0,\dots,V_b$ of at least $n/(b+1)-1$ points. Fix the seeds with a loop in advance, inside $V_0$. For the $i$-th seed $t$ without a loop let $S_t$ range over the $k_t$-subsets of $V_i$, and let $I_i$ be the number of those that are independent.

With $n_i=|V_i|$, the proof of Lemma 6 of `open-frames.md` gives $E[I_i]\ge\frac{1}{2e\sqrt{k_t}}\big(\frac{e\,n_iq^{k_t}}{k_t}\big)^{k_t}$, and here $\frac{e\,n_iq^{k_t}}{k_t}\ge\frac{e\,U_t}{2(b+1)L}\ge3e$. So $E[I_i]\to\infty$, and the second-moment estimate of that proof, which needs only $\frac12L\le k_t\le L$ and $U_t=O(L)$, gives $P(I_i\le\frac12E[I_i])\to0$.

Consider the tuples $(S_t)$ of independent sets, one in each block. Sets in different blocks are independent of each other as events, so the expected number of tuples is $\prod_iE[I_i]$, and by Lemma 3 the expected number of tuples for which the construction fails is at most $\varepsilon_n\prod_iE[I_i]$. By Markov's inequality, with probability at least $1-2^{b}\varepsilon_n$ fewer than $2^{-b}\prod_iE[I_i]$ tuples fail. With probability tending to $1$ every $I_i$ exceeds $\frac12E[I_i]$, and then there are more than $2^{-b}\prod_iE[I_i]$ tuples. So some tuple succeeds. **Q.E.D.**

## Theorem D: one link of precise size

In a forest, condition (C3) can fail in the following way: a point $t$ has a single child $c$, and $c$ has children. Then $P_c=Z(P_t)$ is forced as a whole and must have fewer than $L$ points (so that $Z(P_c)$ is not empty), which fixes $|P_t|$ up to a bounded error. If $t$ is itself the only child of a root $r$, then $P_t=Z(P_r)$ is forced as a whole too, and its size fluctuates by about $\sqrt L$. A given set $P_r$ then succeeds only with a small probability. But the event depends only on the arrows ending in $P_r$, so disjoint candidates for $P_r$ succeed or fail **independently**, and one can simply try many.

**Theorem D.** Suppose (C1) and (C2) hold, and (C3) holds for all points except two, $r$ and $t$, where

- $r$ is a root with a loop and $t$ is its only child;
- $t$ has exactly one child, $c$.

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$, for every fixed $0<p<1$.

(The point $c$ has children, and by (C3) one of them is a leaf.)

*Proof.* We describe the changes to the proof of Theorem C. All other seeds and inner classes are treated as there.

*Target sizes.* Let $k^{*}$ be the smallest integer with $nq^{k^{*}}\le\frac9{10}L$; this will be $|P_t|$, and $\frac9{10}qL<nq^{k^{*}}\le\frac9{10}L$. Let $k_r$ be the smallest integer with $U_r:=nq^{k_r}\le k^{*}$, so $q\,k^{*}<U_r\le k^{*}\le L$.

*Candidates.* Put $\psi=1-\dfrac{1-q}{\ln(1/q)}$ and $\psi'=\frac12(1+\psi)$. Since $\ln(1/q)>1-q$, we have $0<\psi<\psi'<1$. Inside $V_0$, away from the fixed seeds, take $M=\lfloor n^{\psi'}\rfloor$ disjoint sets $S^{1},\dots,S^{M}$ of $k_r$ points each, and let $V^{*}$ be their union; $|V^{*}|\le n^{\psi'}L$. Call the candidate $S^{j}$ *successful* if

- (s1) every point of $S^{j}$ sends an arrow into $S^{j}$;
- (s2) every point of $V^{*}\setminus S^{j}$ and every point of the other seeds sends an arrow into $S^{j}$;
- (s3) exactly $k^{*}$ of the remaining points send no arrow into $S^{j}$.

These conditions concern only arrows ending in $S^{j}$, so the candidates are successful independently of each other.

A point sends no arrow into $S^{j}$ with probability $\pi=q^{k_r}=U_r/n\le L/n$. So (s1) and (s2) fail with probability at most $(n^{\psi'}L+mL)\,L/n\to0$. In (s3) the number of points is binomial with $N=n-o(n)$ trials, and

$$
P(\text{s3})=\binom N{k^{*}}\pi^{k^{*}}(1-\pi)^{N-k^{*}}\ge(1-o(1))\,\frac{\mu^{k^{*}}e^{-\mu}}{k^{*}!},\qquad\mu=N\pi\in\big((1-o(1))\,q\,k^{*},\,k^{*}\big].
$$

The function $\mu\mapsto\mu^{k^{*}}e^{-\mu}$ increases on $(0,k^{*}]$, and $k^{*}!\le e\sqrt{k^{*}}(k^{*}/e)^{k^{*}}$, so

$$
P(\text{s3})\ge(1-o(1))\,\frac{(q\,e^{1-q})^{k^{*}}}{e\sqrt{k^{*}}}\ge\frac{(q\,e^{1-q})^{L}}{3\sqrt L}=\frac{n^{-\psi}}{3\sqrt L},
$$

because $q\,e^{1-q}<1$, $k^{*}\le L$ and $(q\,e^{1-q})^{L}=e^{-L(\ln(1/q)-(1-q))}=n^{-\psi}$. (The factors $1-o(1)$ come from $(1-k^{*}/N)^{k^{*}}$, from $(1-\pi)^{N}\ge e^{-\mu(1+2\pi)}$ and from $(N/n)^{k^{*}}$; all tend to $1$ because $k^{*}\le L$ and $n-N\le n^{\psi'}L+O(L)$.) The three conditions concern different arrows, so a candidate is successful with probability at least $n^{-\psi}/(4\sqrt L)$, and

$$
P(\text{no candidate is successful})\le\Big(1-\frac{n^{-\psi}}{4\sqrt L}\Big)^{M}\le\exp\!\Big(-\frac{n^{\psi'-\psi}}{5\sqrt L}\Big)\to0 .
$$

*The chain.* Let $S_r$ be the first successful candidate and $P_t$ the set of $k^{*}$ points in (s3). So far only arrows ending in $V^{*}$ have been looked at, and $P_t$ is disjoint from $V^{*}$ and from the seeds. From here on the points of $V^{*}\setminus S_r$ are ordinary points, but arrows ending in them are never used again. Steps 0 and 1 are carried out for all seeds as before (the arrows from the other seeds into $S_r$ are covered by (s2)). Then, before the other inner classes:

- Look at the arrows into $P_t$. Require that every placed point sends one; there are $O(L)$ placed points and $q^{k^{*}}\le L/n$. Let $P_c$ be the set of all unplaced points that send no arrow into $P_t$. Its size is binomial with mean in $\big((1-o(1))\frac9{10}qL,\frac9{10}L\big]$, so outside an event of probability $n^{-c}$, $\frac25qL\le|P_c|\le\frac{19}{20}L$.
- Treat $c$ as an inner class with cluster $P_c$, as in step 2. The set $Z_c$ of unplaced points that send no arrow into $P_c$ has mean size at least $\frac12n^{1/20}$, so outside an event of probability $e^{-n^{1/20}/16}$ it has at least $\frac14n^{1/20}$ points. It is divided among the children of $c$ as before.

*Keeping $V^{*}$ out of the way.* Arrows ending in $V^{*}$ were looked at when the candidates were tested, so no later step may depend on them. Three small changes ensure this.

- Require that no point of $V^{*}\setminus S_r$ sends no arrow into $P_t$, so that $P_c$ contains no point of $V^{*}$. The arrows concerned end in $P_t$ and are new; this fails with probability at most $n^{\psi'}L\cdot L/n\to0$.
- In every division of a set $Z_t$, $Z_c$ or $Z_{c'}$, and in the distribution of $R$ in step 3, set the points of $V^{*}$ aside, carry out the division with the other points, and then add the points of $V^{*}$ to one of the leaf children (in step 3, to $A$). Then no seed, no inner class, and neither $P_t$ nor $P_c$ contains a point of $V^{*}$ other than those of $S_r$. The size bounds are unaffected, since they were derived from at least $n/2$ unplaced points and $|V^{*}|=o(n)$.
- In step 3, require that every point sends an arrow into the part of each cluster that lies outside $V^{*}$. These parts have the sizes used there.

A point of $V^{*}$ is treated like any other point as a *source* of arrows: the arrows from it into seeds, inner classes, $P_t$ and $P_c$ end outside $V^{*}$ and are new when they are looked at.

*Error terms.* In step 2 the number of placed points may now be as large as $|Z_c|\le2n^{1-2q/5}$, so the first requirement there fails with probability at most $3m\,n^{1-2q/5}\,n^{-(1-q/4)}=3m\,n^{-3q/20}$, which still tends to $0$.

*It is a partition.* As for Theorem C, with two additions. Into $S_r$: arrows are required from every point except those of $P_t$; this is (s1), (s2) and (s3). Into $P_t$: arrows are required from every point except those of $P_c$; the placed points send one, and the unplaced points that send none form $P_c$. **Q.E.D.**

**Remarks.**

- *Where the luck is.* A given candidate succeeds with probability about $n^{-\psi}$, a negative power of $n$ and not just $1/\sqrt L$. The reason is the spacing of the possible values of $nq^{k_r}$: the mean size of $Z(S^{j})$ can be smaller than the required $k^{*}$ by a factor up to $1/q$. For $p=\tfrac12$, $\psi\approx0.28$.
- *Why the root must have a loop.* A root without a loop is an independent set of nearly maximal size. There are only polynomially many of those and they are not disjoint, so "try many disjoint candidates" is not available. This is the case of the five-point frame 30653, which stays open.

## What the theorems cover

`CentralFrames.seed` checks the hypotheses of the four theorems; the classifier applies them after the anchor construction (status SEED).

| Points | Classes satisfying A, B, C or D | of these, not already present by anchors |
|---|---|---|
| 3 | 3 | 0 |
| 4 | 8 | 2: frames 221 (A) and 319 (B) |
| 5 | 19 | 10 |

- For the frames already known to be present, the theorems give a second construction, with seeds of about $L$ points where the anchor construction uses single points.
- The ten new 5-point frames have the codes 30651, 30655, 30703, 49135 (Theorem A), 36863, 40959 (Theorem B), 30587, 30685, 48637 (Theorem C) and 48623 (Theorem D). After this, 79 of the 3044 five-point classes were open; `five-point-open.md` brings this down to 70.
- No frame with at most 5 points satisfies one of the four theorems and also the hypotheses of one of the absence results (kernel, sparse, merged, critical cycle), and none is classified absent by transfer. This is a unit test.

## What is still out of reach

*(Added later: the next paragraph is true only for seeds whose class is forced. For an out-seed, which is built, an anchor does combine with it at five points: Theorem G of `anchored-frames.md`, 26 frames.)*

**Combining anchors with seeds does not help below six points.** An anchor is a single point $v$; it divides all other points into those that send it an arrow and those that do not, two sets of linear size. If there is also a seed $S$, the points that send no arrow into $S$ fall on both sides of this division, so the frame needs two classes for the seed, one on each side. It also needs a bulk point for the points that send no arrow to $v$. With the anchor and the seed that makes five non-central points. So no frame with at most five points can use both, and the question only arises from six points on.

**The 79 open five-point frames** are of two kinds.

- *62 have a point that has no arrow to two or more other non-central points.* By Lemma 1 its cluster lies in $Z(P_t)\cap Z(P_{t'})$ for two different clusters. Unless one of the two is a single point, this intersection is typically empty or too small, so such a partition requires an event of small probability, as in frame 215 (where $P_2\subseteq Z(P_1)\cap Z(P_3)$). These need the second-moment computation described in `frame-215.md`, or an obstruction showing they are absent. Theorem B is the one case of this kind that is easy, because there the cluster in question is the seed itself.
- *17 have no such point but are not forests of the kind in Theorems C and D.* In 11 of them the child relation has a cycle: for example two points with no arrows between them, as in $K_9$. These are candidates for the critical frames of `critical-frames-proof.md` (slow decay) rather than for presence. In 5 a point without a loop has a parent, so a *forced* set would have to be independent. The last one, 30653, is a chain with a root without a loop (see the remark after Theorem D).

*Added later.* Frame 215 is settled in `frame-215.md`, and `second-moment-theorem.md` states its proof as a theorem (Theorem E), which also covers the five-point frame 30207. It shows in addition that for such frames the answer depends on $p$.

A general rule for presence would say: *$\mathcal F$ is present iff the system (1) has a solution in typical sizes, where a set of precise size may be obtained by trying many seeds.* Theorems A to D are the part of that statement that can be proved by a direct construction. What is missing is the case of two sets with a common $Z$.

## What the proofs rest on

Lemma 1 is a restatement of the definition. Theorems A and C use Lemma 6 of `open-frames.md` (independent sets of a given size exist) and otherwise only Chernoff bounds and independence of the arrows. Theorem B uses Lemma 4 and the stages of Theorem 3 of `open-frames.md`. Theorem D uses the proof of Theorem C and a lower bound for one binomial probability.
