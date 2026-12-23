# Theorem 130: A seed without a loop whose class is split into parts by size

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

[Theorem 112](112-seed-class-and-typed-points.md) treats a seed $s$ without a loop with a single class point $c$. Here the points with no arrow to $s$ may be several. Then the class $C=Z(S)\setminus S$ of an independent set $S$ has to be divided among them, and a point outside has a *pattern*: the set of parts it sends no arrow into. The sizes of the parts are chosen so that the patterns that occur at all are only those for which the frame has a cluster to take them.

**The frames.** Let $\mathcal F$ have central point $x$ and non-central points $s$, the points of a set $K$ (the *class points*) and the points of a set $Y$ (the *further points*), such that:

- (S1) $s$ has no loop, and the points other than $s$ with no arrow to $s$ are exactly those of $K\ne\emptyset$.
- (S2) Every point of $K$ has a loop, all arrows between points of $K$ are present, and $s$ has an arrow to every point of $K$.
- (S3) Every point of $Y$ has a loop, all arrows between different points of $Y$ are present, and $s$ has an arrow to every point of $Y$ except possibly one, $r$; if there is such a point $r$, it has arrows to and from every point of $K$.

For a further point $u\ne r$ write $P_u=\{c\in K:\ u\text{ has no arrow to }c\}$ (its *pattern*) and $R_u=\{c\in K:\ c\text{ has no arrow to }u\}$. A further point $f\ne r$ is a *free point for* $P$ if $P_f=P$ and $R_f=\emptyset$.

- (S4) There are numbers $\theta_c>0$ ($c\in K$), with $\chi:=\sum_c\theta_c\in[0.4,2.5]$, such that, writing $\theta(P)=\sum_{c\in P}\theta_c$:
  - $\theta(P)\ne1$ for every $P\subseteq K$;
  - for every non-empty $P\subseteq K$ with $\theta(P)<1$ there is a free point for $P$;
  - $\theta(P_u)+\theta(R_u)<1$ for every further point $u\ne r$.

Nothing else is assumed about the arrows between $K$ and $Y$. By [Lemma 38](038-set-equations.md), $N_s=\{s\}\cup K$, $N_c=\{u\in Y:\ c\in P_u\}$ for $c\in K$, $N_u=R_u$ for $u\in Y\setminus\{r\}$, and $N_r=\{s\}$.

**Theorem 130.** For $p=\tfrac12$, a frame with (S1) to (S4) is present.

For $|K|=1$ and $\theta_c=0.4$, (S4) asks for a point of type Z and allows types B, D and N, and the frames are exactly those of Theorem 112 (the window for $\gamma$ below is $(1,2]$ without $r$ and $(1.6,3.2]$ with $r$, against $[1.6,3.2)$ there). (S4) also allows $\theta_c>1$, so that nobody misses $c$; those frames are not in Theorem 112 (for example frame 5, absent arrows 12 22, and the four-point frames 123 and 223; with $|K|=2$ and $Y$ empty, frame 219). New with six points are two classes with $|K|=2$:

| Class | absent arrows | $s$ | $K$ | further points | $\theta$ |
|---|---|---|---|---|---|
| 16236283 | 13 24 35 45 55 | $y_5$ | $y_3,y_4$ | $y_1$ (pattern $\{y_3\}$), $y_2$ (pattern $\{y_4\}$) | $0.6,\ 0.6$ |
| 16113143 | 14 25 34 43 45 55 | $y_5$ | $y_2,y_4$ | $y_1$ (pattern $\{y_4\}$, free), $y_3$ (pattern $\{y_4\}$, $R=\{y_4\}$) | $1.05,\ 0.05$ |

In 16236283 both patterns $\{y_3\}$, $\{y_4\}$ occur ($0.6<1$) and have free points, and the pattern $\{y_3,y_4\}$ does not ($1.2>1$). In 16113143 the large part ($1.05L$ points) is missed by nobody, only the pattern $\{y_4\}$ occurs, $y_1$ is free for it and $y_3$ gets a pool ($0.05+0.05<1$).

Throughout $L=\log_2n$; $k$ is the size of the seed and $|K|$ the number of class points; "for large $n$" is understood; $C_0,C_1,\dots$ are constants that depend only on $\mathcal F$ and the $\theta_c$.

### Sizes

Fix $\theta_c$ as in (S4), let $\delta>0$ be smaller than $|\theta(P)-1|$ for all $P\subseteq K$ and than $1-\theta(P_u)-\theta(R_u)$ for all $u$, and put $a=\max(\chi,1)$, or $a=\max(\chi,1.6)$ if there is a point $r$. Let $\gamma\in\Lambda_n\cap(a,2a]$, $k$ the integer with $U=n2^{-k}=\gamma L$, $c_c=\lfloor\theta_cL\rfloor$ for $c\in K$, and $c_0=\sum_cc_c$. Then $c_0\le\chi L<U$ and $kU^{2}\le25L^{3}$.

Let $W''$ be the number of independent $k$-sets $S$ with $|Z(S)\setminus S|=c_0$, and $W$ the number of those for which the construction below gives a partition.

*The second moment of $W''$.* As in Theorem 112: since $c_0\le U$ and $kU^{2}\le25L^{3}$, step 3 of the proof of [Theorem 55](055-frame-221-every-p.md) (a) applies (nothing in it uses $c\le L$; in its first range the number of pairs of classes with given overlaps is bounded with $7L^{2}$ in place of $2L^{2}$, since $c_0\le2.5L$, which changes only a constant), and step 1 with the bound of [Lemma 46](046-frame-215-first-moment.md):

$$
E[W'']\ge L^{-C}\exp\Big(L\big[1+\ln\gamma-\gamma+\chi\,(1+\ln\tfrac\gamma\chi)\big]\Big).
$$

The bracket is concave in $\gamma$. On a grid of step $0.01$ in $\chi\in[0.4,2.5]$ and $\frac a{400}$ in $\gamma\in(a,2a]$ its smallest value is $0.195$ (at $\chi=0.4$, $\gamma=3.2$, with $r$); for the two classes above it is at least $1.18$ ($\chi=1.2$) and $1.09$ ($\chi=1.1$). So $E[W'']\to\infty$ and $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.

### Given $S$ and $C$, the rest works with probability near 1

Condition on $S$ being independent and $Z(S)\setminus S=C$, a fixed set of $c_0$ points; only arrows that end in $S$ are involved. Divide $C$, in the order of the points, into parts $C_c$ ($c\in K$) of sizes $c_c$. Write $V'$ for the set of points outside $S\cup C$.

**Stage 0.** Every point of $S\cup C$ sends an arrow into every part $C_c$, except with probability $|K|\cdot4L\cdot2^{-\min_cc_c}\le n^{-\min\theta_c/2}$.

**Stage 1 (the point $r$, if there is one).** As stage 1 of Theorem 112: $R_S$ is the set of points of $V'$ that receive no arrow from $S$; $1.5L\le|R_S|\le6L$ outside an event of probability $n^{-c'}$; every point of $R_S$ sends an arrow into every part $C_c$, except with probability $6|K|L\,2^{-\min_cc_c}$; $P_r=R_S$. A point of $V'\setminus R_S$ is known to receive an arrow from $S$, and given this the arrows from a fixed point of $S$ to different points of $V'\setminus R_S$ are independent, each absent with probability at most $\frac12$. Without a point $r$, $R_S=\emptyset$.

**Stage 2 (patterns and pools).** Divide $V'\setminus R_S$, in the order of the points, into blocks $W_u$ ($u\in Y\setminus\{r\}$) and $W_0$ of equal size up to one point. Look at the arrows from $V'\setminus R_S$ to $C$. The *pattern* of a point $w$ is the set of $c\in K$ such that $w$ sends no arrow into $C_c$. For each $u$ with $R_u\ne\emptyset$ look also at the arrows from $\bigcup_{c\in R_u}C_c$ to $W_u$. The *pool* $\Pi_u$ of $u$ is the set of points $w\in W_u$ whose pattern is $P_u$ and that receive no arrow from $C_c$ for every $c\in R_u$.

- A point of $W_u$ lies in $\Pi_u$ with probability at least $\frac12\,2^{-\sum_{c\in P_u}c_c-\sum_{c\in R_u}c_c}\ge\frac12n^{-1+\delta}$, independently; so $|\Pi_u|\ge n^{\delta/2}$ for every $u$, outside an event of probability $e^{-n^{\delta/3}}$.
- A pattern $P$ with $\theta(P)>1$ occurs for no point: the expected number of points with that pattern is at most $n2^{-\sum_{c\in P}c_c}\le2^{|K|}n^{-\delta}$, and there are at most $2^{|K|}$ patterns.

The arrows looked at so far are: those that end in $S$; those from $S\cup C$ to $C$; those from $S$ to $V'$ and from $R_S$ to $C$; those from $V'\setminus R_S$ to $C$; and those from $C_c$ to $W_u$ for $c\in R_u$. No arrow between two points of $V'$ has been looked at, and no arrow from $C_c$ into $W_u$ for $c\notin R_u$, or into $W_0$.

**Stage 3 (the clusters).** For each non-empty pattern $P$ with $\theta(P)<1$ fix one free point $f_P$ for $P$ (by (S4)). For every other further point $u\ne r$ let $P_u$ also denote its cluster: the first $\lceil2L\rceil$ points of $\Pi_u$. The cluster of $f_P$ is the set of all points of $V'\setminus R_S$ with pattern $P$ that are in no cluster of the first kind; it contains $\Pi_{f_P}$. Let $A$ be the set of the points of $V'\setminus R_S$ with pattern $\emptyset$ that are in no cluster; it contains the points of $W_0$ with pattern $\emptyset$, at least $n/(2(|Y|+1))$ of them outside an event of probability $e^{-cn}$ (a point has pattern $\emptyset$ with probability at least $1-|K|n^{-\min\theta_c/2}$).

**The arrows that must be present.** Outside an event of probability $O(n^{-1/2})$:

- *Into a cluster of the first kind,* from a point of $V'$, or from a point of $C_c$ with $c\notin R_u$: these arrows have not been looked at, and the cluster was chosen by arrows that leave it and by arrows from the parts $C_c$, $c\in R_u$. A given point sends none with probability $2^{-\lceil2L\rceil}\le n^{-2}$. From a point of $S$: the cluster lies outside $R_S$, so the remark in stage 1 gives the same bound.
- *Into the cluster of a free point $f_P$, and into $A$:* they contain at least $n^{\delta/2}$ points of their blocks, selected by their own arrows to $C$. No arrow into $W_{f_P}$ or into $W_0$ has been looked at except from $S$ (as $R_{f_P}=\emptyset$); for those the remark in stage 1 applies. So every point sends an arrow into these clusters, except with probability $2|K|n\,2^{-n^{\delta/2}}$.
- *Into $P_r=R_S$:* from every point outside $S$, as in Theorem 112, except with probability $n\,2^{-1.5L}$.
- *Into $S$:* every point outside $S\cup C$, by the conditioning. *Into $C_c$:* the points of $S\cup C$ (stage 0), of $R_S$ (stage 1), and the points of $V'\setminus R_S$ whose pattern does not contain $c$.

**It is a partition.** The sets $S$, $C_c$ ($c\in K$), the clusters of the further points and $A$ are disjoint, non-empty and cover all points (every point of $V'\setminus R_S$ has a pattern $P$ with $\theta(P)<1$, so it lies in a cluster of the first kind, in the cluster of $f_P$, or, if $P=\emptyset$, in $A$). By Lemma 38:

- $Z(S)=S\cup C$: the conditioning; and $C=\bigcup_cC_c$.
- $Z(C_c)$: no point of $S\cup C\cup R_S$ is in it. A point of $V'\setminus R_S$ is in it exactly if its pattern contains $c$, and every cluster of a further point $u\ne r$ consists of points with pattern $P_u$ (for $f_P$: pattern $P=P_{f_P}$), while $A$ consists of points with pattern $\emptyset$. So $Z(C_c)$ is the union of the clusters of the $u$ with $c\in P_u$, which is $\bigcup_{u\in N_c}P_u$.
- $Z(P_u)$ for a cluster of the first kind: the points of $C_c$, $c\in R_u$, send no arrow into it by the pool, and every other point sends one. So $Z(P_u)=\bigcup_{c\in R_u}C_c$, as $N_u=R_u$ requires.
- $Z(P_r)=S$; $Z(P_{f_P})=Z(A)=\emptyset$.

So $E[W]\ge(1-\varepsilon_n)E[W'']$ and $P(W=0)\to0$, as in Theorem 55. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** The construction in full; the second moment of $W''$ by reference to Theorems 55 and 112, as there.
- **Why the parts are divided by the order of the points.** Any fixed rule that depends only on $C$ does: the parts are needed only to have the prescribed sizes, and nothing about the arrows of $C$ is used except through the stages above.
- **The two six-point classes.** In 16236283 the two class points are each missed by one further point; a point outside that misses both parts would have nowhere to go, and the sizes $0.6L+0.6L>L$ make sure there is none. In 16113143 the part of $y_2$ has more than $L$ points, so that nobody misses it, as $N_{y_2}=\emptyset$ requires; the part of $y_4$ is tiny ($0.05L$ points), so that its pool and the free point $y_1$ cover everything that misses it.
- **The classifier.** `CentralFrames.seedSplitClass` tests (S1) to (S3) and searches for $\theta_c\le1.5$ in steps of $\frac1{20}$ with (S4) (with margin $\frac1{20}$ from $1$). Among all frames with at most six points it accepts 40 classes (1, 4, 10 and 25 with three to six points); the two above were open, the others are present by earlier rules, and none is absent, oscillating or absent at almost all sizes (checked by a program; `CentralFramesTest` checks the two codes and that no frame satisfies both a presence and an absence rule).
- Checked by a second AI session, not reviewed by a person. It found no mathematical gap; it corrected the notation $k$ (used for two things), the constant in the first range of step 3 ($7L^{2}$, not $3L^{2}$), the size of $A$ and the remark on $|K|=1$. Its simulation (all independent sets $S$, the class split by order, a direct test of the definition of a partition) found a partition for 16236283 in 12 of 400 frames at $n=40$, 10 of 20 at $n=80$, 30 of 30 at $n=160$ and 10 of 10 at $n=320$; for 16113143 in 6 of 400, 10 of 40, 20 of 20 and 8 of 8.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: Theorem 55's step 3 applies with $7L^2$; patterns with $\theta(P)>1$ do not occur. Precision for "Sizes": positivity of the bracket for all $\chi\in[0.4,2.5]$ rests on a grid of step $0.01$; it follows properly since by concavity in $\gamma$ the minimum is at $\gamma=a$ or $2a$ and along these curves the derivative in $\chi$ is bounded by about $3$, against a margin of $0.195$ (a scan at step $0.001$ gives the minima $0.737$ without $r$ and $0.195$ with $r$, at $\chi=0.4$). Stage 1 with $r$ converges as slowly as in Theorem 112. In all of these, $W$ counts seeds or configurations for which one fixed construction succeeds, and only $W\ge1$ is used, so nothing is overcounted.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S130`, `S130_chi`, `S130_six` (`Maths/Statements/S130.lean`, `Maths/Random/S130*.lean`): the theorem under (S1)–(S4) without a point r, at p = 1/2, limit only, which covers both six-point classes 16236283 and 16113143; the bracket proved for all χ in [2/5, 5/2] instead of the grid; the case with a point r and the remarks after the theorem not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
