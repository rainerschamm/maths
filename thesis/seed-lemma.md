# The seed theorems: a general sufficient condition for presence

*Written in November 2026 as a follow-up to `open-frames.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

The proofs that frames 221 and 319 are present (`open-frames.md`) use the same idea: start from one cluster of logarithmic size, the *seed*, chosen so that every set it forces has its typical size. This note states that idea in general. It has three parts.

1. **Lemma 1** rewrites the definition of a partition as a system of equations between sets. This is exact, holds for every frame, and is the form in which all the recent proofs read a frame.
2. **Theorem A** (in-seeds) and **Theorem B** (out-seed) give two sufficient conditions for a frame to be present. Theorem A contains the proof for frame 221, Theorem B the proof for frame 319.
3. A short account of how far this reaches: it settles 6 of the 89 open 5-point frames, and it says why the other 83 need more.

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
- **(A5)** If the seed without a loop is $s_i$ with $i\in I$, then $q>1/e$.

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

## What the theorems cover

`CentralFrames.seed` checks the hypotheses of both theorems; the classifier applies them after the anchor construction (status SEED).

| Points | Classes satisfying A or B | of these, not already present by anchors |
|---|---|---|
| 3 | 2 (patterns 10 and 11) | 0 |
| 4 | 5 | 2: frames 221 (A) and 319 (B) |
| 5 | 10 | 6 |

- For the frames already known to be present, Theorem A gives a second construction, with a seed of about $L$ points where the anchor construction uses a single point.
- The six new 5-point frames are those with codes 30651, 30655, 30703 and 49135 (Theorem A; the last has two seeds) and 36863 and 40959 (Theorem B). After this, **83 of the 3044 five-point classes are open**.
- No frame with at most 5 points satisfies A or B and also the hypotheses of one of the absence results (kernel, sparse, merged, critical cycle), and none is classified absent by transfer. This is a unit test.

## Why most open frames are out of reach

The theorems use one level of forcing: seeds, the sets they force, and bulk. Of the 83 open 5-point frames, most have a point $t$ whose set $N_t$ contains two or more other points, or a chain $N_{t_1}\ni t_2$, $N_{t_2}\ni t_3$, $N_{t_3}\ni t_4$ of length three. By Lemma 1 and the table of sizes this means one of the following, none of which a single level can handle.

- **A forced set must itself be split** between two clusters, each with further conditions. The split has to be found, not just read off.
- **A forced set must have a precise size** (third row of the table). Its size then fluctuates by about $\sqrt L$ where an error of $O(1)$ is needed, so a given seed works only with probability about $1/\sqrt L$. One then needs many seeds and a second-moment argument across them; the success events for disjoint seeds are nearly independent, so this should be routine, but it is not done.
- **Two different sets must have the same $Z$**, as in frame 215. This costs a power of $n$ and needs the full second-moment computation described in `frame-215.md`.
- **Anchors and seeds must be combined.** The anchor construction and Theorem A are the two ends of one scale (seeds of size $1$ and of size about $L$), and a frame may need both.

A general rule for presence would say: *$\mathcal F$ is present iff the system (1) has a solution in typical sizes, allowing the second and third of these mechanisms.* The two theorems here are the part of that statement that can be proved by a direct construction.

## What the proofs rest on

Lemma 1 is a restatement of the definition. Theorem A uses Lemma 6 of `open-frames.md` (independent sets of a given size exist) and otherwise only Chernoff bounds and independence of the arrows. Theorem B uses Lemma 4 and the stages of Theorem 3 of `open-frames.md`.
