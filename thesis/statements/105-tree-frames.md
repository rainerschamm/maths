# Theorem 105: Tree frames

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for [six-point-frames.md](../six-point-frames.md). [Index and notation](README.md).*

This generalises [Theorem 77](077-frame-30191-present.md) and the method of [Theorem 104](104-frame-16119775-present.md) (whose frame 16119775 is not a simple tree frame, see below; and the structure of Theorems [45](045-frame-215-present.md) and [62](062-frames-30639-16239-present.md)) to every frame whose partitions are organised by a tree. The hypotheses are numerical conditions on the tree, checked for each frame by `scripts/tree_frames_check.py`.

## Tree frames

For a non-central point $t$ let $N_t$ be the set of non-central points without an arrow to $t$ ([Lemma 38](038-set-equations.md)). A frame with a central point is a **tree frame** if

- exactly one non-central point $s$, the *seed*, has no loop, and $N_s=\{s,a\}$ for a point $a\ne s$;
- every other non-central point $t$ has $|N_t|\le1$;
- putting $\mathrm{par}(s)=a$ and $\mathrm{par}(t)=$ the point of $N_t$ (no parent if $N_t=\emptyset$), the parent relation has no cycles, and exactly one point, the *root*, has no parent.

So the non-central points form a tree; since the root $r$ has $N_r=\emptyset$, every point sends an arrow to it. By Lemma 38 a partition is a cover by sets $P_t$ (the clusters, $P_s=S$) and $A$ with

$$
S\text{ independent},\qquad Z(S)=S\cup P_{\mathrm{par}(s)},\qquad Z(P_t)=P_{\mathrm{par}(t)}\ (t\ne s),\qquad Z(P_r)=\emptyset\text{ for roots},\qquad Z(A)=\emptyset .
$$

The *path* is $s=a_0,a_1=\mathrm{par}(s),\dots,a_h$, ending in a root. Its clusters are **determined** by $S$: $P_{a_1}=Z(S)\setminus S$ and $P_{a_{j+1}}=Z(P_{a_j})$. A point $t$ off the path is **chosen**: $P_t$ must lie among the points that receive no arrow from $P_{\mathrm{par}(t)}$, and every other point must send an arrow into it. A point with at least one child off the path is a *choice node*. A choice node $x$ has one of two **modes**:

- *max*: $x$ has exactly one child off the path, $u$, which is a leaf; then $P_u$ is the whole set $R_x$ of the points (of a domain, below) that receive no arrow from $P_x$;
- *choose*: the set $R_x$ gets a prescribed size, and the clusters of the children of $x$ off the path are chosen inside it.

A tree frame is **simple** if every choice node off the path is in mode *max* (so the only free choices are made inside regions of path nodes, which are fixed by the seed), and **at most one** path node is in mode *choose*; it has one or two children off the path, two only if both are leaves. Frames 215, 30639, 16239 and 30191 are simple tree frames (16119775 is a tree frame but not simple: its node $t$ off the path has a child that is not a leaf; it is covered by Theorem 104). In 30191, for example, the path is $s\to c$ ($c$ a root), the root $c$ has the child $t$ off the path in mode *choose*, and $t$ has the leaf child $u$ in mode *max*.

## Parameters and the conditions

Fix for each non-central point $x$ a *window* $w_x>0$, for each choice node its mode, and for each choice node in mode *choose* a ratio $\rho_x>(\text{number of its children off the path})$. Let $q=\tfrac12$, $L=\log_2n$, and let $\tau$ be the fractional part of $L-\log_2L$. The cluster sizes $|P_x|$ will be chosen so that $m_x:=n2^{-|P_x|}/L$ lies in $(w_x/2,w_x]$ (for the seed, $|P_s|=k$ and $m_s=\gamma=U/L$); each $m_x$ is then a function $m_x(\tau)$ of the position of $n$. For a choice node $x$ put

$$
\mathrm{own}(x)=\begin{cases}1+\ln m_x-m_x&\text{mode max}\\ \rho_x\big(1+\ln\frac{m_x}{\rho_x}\big)-m_x&\text{mode choose,}\end{cases}
$$

and $\mathrm{own}(x)=0$ if $x$ is not a choice node. (These are the exponents, per $L$, of the probability that $R_x$ has the prescribed size, $L$ or $\rho_xL$, when its expected size is $m_xL$, together with the factor for the points outside $R_x$ receiving an arrow from $P_x$.) Let

$$
F_0=1+\ln\gamma+\sum_{j<h}\big(1+\ln m_{a_j}-m_{a_j}\big)-m_{a_h}+\sum_{j\le h}\mathrm{own}(a_j),
$$

the exponent of the expected number of seeds with their determined path. For a choice node $x$ in mode *choose* with children $t_1,\dots,t_c$ off the path (in a fixed order), the child $t_i$ is a **level**, with

$$
v_{t_i}=h_i-m_{t_i}+\mathrm{own}(t_i),\qquad e_{t_i}=h_i-\Big(\frac{m_{t_i}}2-\mathrm{own}(t_i)\Big),\qquad h_i=(\rho_x-i+1)\,H\Big(\frac1{\rho_x-i+1}\Big),
$$

where $h_i$ is the exponent of the number of ways to choose $P_{t_i}$ (about $L$ points) among the $(\rho_x-i+1)L$ points of $R_x$ still free, and $H$ is the entropy function. The **conditions** are, for some $\delta>0$ and every $\tau$:

- **(C1)** $F_0+\sum_tv_t\ge\delta$ (the expected number of configurations grows);
- **(C2)** $F_0+\sum_{t\in A}v_t\ge\delta$ for every set $A$ of levels other than the set of all levels (pairs of configurations with the same seed that agree exactly on the levels in $A$ are rare);
- **(C3)** $e_t\ge\delta$ for every level $t$ (near-identical choices at a level cost less than the choice gains);
- **(C4)** the coinciding-arrows constant $\kappa$ below is less than $1$;
- **(C5)** if the node in mode *choose* has two leaf children $t_1,t_2$, with gains $h_1\ge h_2$ and sizes $m_{t_1}L$, $m_{t_2}L$: $h_1+h_2-2\min(m_{t_1},m_{t_2})\ge\delta$ (added in December 2026; it covers two sibling clusters of unequal size of which one contains the other configuration's sibling).

`scripts/tree_frames_check.py` searches parameters, evaluates (C1) to (C3) on $4000$ positions $\tau$ (the functions are Lipschitz between the finitely many jumps of the windows), and computes $\kappa$ with weights as in Theorem 104.

**Theorem 105.** Let $p=\tfrac12$. A simple tree frame that satisfies (C1) to (C5) for some choice of parameters is present.

**Corollary 105.** The fourteen open six-point classes 4193759, 4193789, 8256991, 8257021, 8370171, 8372093, 16056311, 16119799, 16121567, 16121597, 16242655, 16242683, 16244575 and 16244605 are present at $p=\tfrac12$.

*Proof of the corollary.* They are simple tree frames (seven have no level, four have one level, and 4193759, 4193789, 16056311 have two leaf levels in the region of a path node: the seed for the first two, $y_4$ for the third), and the script finds parameters with $\min(C1,C2,C3)\ge0.27$ and $\kappa\le0.88$ (table below). **Q.E.D.**

## Proof of Theorem 105

The proof is that of Theorem 104 with the chain replaced by the tree. We describe the configurations and then go through the steps, pointing out what changes.

**Sizes.** $|S|=k$ and the path clusters and chosen clusters have sizes $|P_x|=L-\log_2(m_xL)$ (rounded as in Theorem 104 so that $m_x\in(w_x/2,w_x]$); a region in mode *choose* has $|R_x|=\lceil\rho_xL\rceil$, and in mode *max* the leaf child has $|P_u|=|R_x|=\lceil L\rceil$, so $n2^{-|P_u|}\le1$. All sizes are at most $M\cdot\max(1,\rho)$ with $M=L+1$.

**Configurations.** Order the choice nodes: first those on the path (from the seed upwards), then the others by depth. A configuration consists of $S$, the path clusters, and for each choice node $x$ its region $R_x$, split into the clusters of its children off the path and a rest $T_x$ (empty in mode *max*). The **domain** $Y_x$ of a choice node is the set of points not in $S$, not in a path cluster and not in a region of an earlier choice node. Let $G_\omega$ be the event that

- (seed) $S$ is independent, no point of $P_{a_1}$ sends an arrow into $S$, and every other point outside $S$ sends one;
- (path) for $1\le j<h$: no point of $P_{a_{j+1}}$ sends an arrow into $P_{a_j}$, and every point not in $P_{a_{j+1}}$ sends one; every point sends an arrow into $P_{a_h}$;
- (regions) for each choice node $x$: no point of $P_x$ sends an arrow into $R_x$, and every point of $Y_x\setminus R_x$ receives an arrow from $P_x$;
- (reach) for every point $t$ off the path, every point outside $P_{\mathrm{par}(t)}$ sends an arrow into $P_t$.

As in Theorem 104: a configuration with $G_\omega$ is determined by $S$ and the chosen clusters (the path clusters by the first two items, each region by the third, given its node's cluster), so

$$
W_S\le\prod_{x\text{ in mode choose}}\binom{|R_x|}{|P_{t_1}|,\dots,|P_{t_c}|,|T_x|}\le n^{C_F}. \tag{1}
$$

On $G_\omega$, with every point having more than $n/4$ successors, the clusters and $A=$ the rest form a partition: the first two items give $Z(S)=S\cup P_{a_1}$ and $Z(P_{a_j})=P_{a_{j+1}}$, $Z(P_{a_h})=\emptyset$; for $t$ off the path, $P_t\subseteq R_{\mathrm{par}(t)}$ receives no arrow from $P_{\mathrm{par}(t)}$ and an arrow from every other point; $Z(A)=\emptyset$ because $A$ has all but $O(L)$ points.

**Step 1.** A point outside all classes has one requirement per class it must send an arrow into or receive one from, and the arrows required absent are those of the forbidden pairs (below). As in (2) of Theorem 104, $E[W]=a_k\sigma$ with $\sigma=(1+o(1))N_\omega\pi_0$, and Stirling's formula gives, uniformly in $\tau$,

$$
\tfrac1L\ln E[W]\ge F_0+\sum_tv_t-o(1).
$$

Indeed each factor of $N_\omega\pi_0$ is one of the terms of $F_0$ and $v_t$: $\binom nk2^{-k^{2}}\approx e^{L(1+\ln\gamma)}$; a path cluster of size about $L$ that must be exactly the set of non-senders into the previous one, whose expected size is $m_{a_j}L$, gives $e^{L(1+\ln m_{a_j}-m_{a_j})}$; "every point sends an arrow into $P_x$" gives $e^{-m_xL}$; a prescribed region gives $e^{L\,\mathrm{own}(x)}$; the choice of the children gives the entropy terms. Let $\mathcal E$ be the expected number of seeds $S$ with their path and the regions of the path choice nodes ("eligible" seeds; exponent $F_0$), and for a level $t$ let $\vartheta_t$ be the probability that a given set passes its tests (reach, and its region if $t$ is a choice node), so that the expected number of choices at the level per eligible seed is $\binom{\cdot}{\cdot}\vartheta_t=e^{L(v_t+o(1))}$. As for (5) of Theorem 104 (the remaining requirements, those of points in classes and the reach of the *max* leaves, cost a constant factor, and the conditions only make the required arrows more likely),

$$
E[W]\ge c_F\,\mathcal E\prod_t\Big(\tbinom{\cdot}{\cdot}\vartheta_t\Big). \tag{5}
$$

By (C1), (C2): $E[W]\ge e^{\delta L/2}$ and $\mathcal E\prod_{t\in A}\binom{\cdot}{\cdot}\vartheta_t\ge e^{\delta L/2}$ for every proper set $A$ of levels.

**Step 2, range 1.** As in Theorem 104, with the following lemma in place of its coinciding-arrows lemma. The *forbidden pairs* of a configuration are $S\to S$, $P_{\mathrm{par}(t)}\to P_t$ for every $t$ (including the path and $P_{a_1}\to S$), and $P_x\to T_x$ for every choice node in mode *choose*. For two configurations, $\Lambda$, $i$ and $a$ are defined as there.

*Lemma.* $\Lambda\le i^{2}+ia+\kappa Ma$, where $\kappa$ is the largest charge of a cell for the weights found by the script. *Proof:* the proof of the lemma of Theorem 104, which uses only the list of forbidden pairs and the class sizes; the script builds the rows and the bounds from that list and checks the charges. **Q.E.D.**

With $\kappa<1$ (C4) and $i\le L/100$, a pair of configurations with $a$ overlapping points gains at most $n^{(\kappa+0.01)a}$ and costs $(C_FM^{2}/n)^{a}$, so range 1 gives $B_i\le(1+o(1))\sigma^{2}$ as in Theorem 104.

**Ranges 2 and 3.** By (1), $B_i\le n^{2C_F}$, and the bounds of Theorem 104 apply.

**Range 4.** Cauchy–Schwarz, $B_i\le E[W_S^{2}\mid S,S']$, and the claim of Theorem 104 with the same proof: repeat step 3 under the event $A_X$ that all arrows inside $S'$ with an end in $X=S'\setminus S$ are absent, dropping all requirements of the points of $X$ and those requirements of points of $S\cap S'$ that use arrows of $A_X$. A point of $X$ in the path cluster $P_{a_1}$ gains $2^{i}$ (it must send no arrow into $S$) and costs $|P_{a_1}|/n\le2L/n$, and $\frac{2L}n2^{i}=\frac{2L}{U2^{m}}\le\sqrt2\,2^{-m}$. If the seed is a choice node, a point of $X$ in its region $R_s$ also gains $2^{i}$ (it must receive no arrow from $S$, and the arrows from $S\cap S'$ are absent by $A_X$) and costs $|R_s|/n\le\rho_sL/n$, a factor at most $(\rho_s/\gamma)2^{-m}$. These are the only classes whose membership depends on arrows between $X$ and $S\cap S'$, so the sum over these points is bounded by $e^{C}$. A point of $X$ in a determined path cluster $P_{a_j}$, $j\ge2$, gains at most $2^{|X\cap P_{a_{j-1}}|}\le2^{m}$ from the arrows of $A_X$ into $P_{a_{j-1}}$, as for the class $B$ in Theorem 77. A point of $X$ in any other class gains at most $2^{O(m)}\le n^{O(1/4)}$ times a Poisson ratio for the prescribed sizes, and costs $C_FL2^{O(m)}/n$ for being in that class; the product is at most $n^{-1/2}$ for $m\le L/C$. (For $L/C<m\le L/4$ use ranges 2 and 3 with $L/C$ in place of $L/4$.) So $E[W_S(W_S-1)\mid S,S']\le K\,\mathcal R/a_k$ with $\mathcal R$ the bound of step 3, and range 4 contributes $O(L^{3}/n)$.

**Range 5 and step 3.** Fix $S$ and its path and path regions (the event $E_0$, which concerns arrows into $S$, into path clusters and from path clusters). For two configurations with this seed, drop all requirements of points that lie in a class of either configuration, other than those in $E_0$ and the forbidden arrows (each such requirement has probability at least $1-C_FL/n$, and there are $O(L)$ of them, so $\vartheta_t$ changes by $1+o(1)$). Then the events of a level $t$ are: (r1) every remaining point sends an arrow into $P_t$; (r2) the region of $t$ (if any) has its prescribed size; (r1) uses arrows from points outside all classes into $P_t$, (r2) arrows from $P_t$ into $Y_t$. Process the levels in the order of the choice nodes. Given the outcome of the earlier levels for both configurations (which fixes the regions $R_x,R^{*}_x$ and the domains), the events of level $t$ for both configurations depend only on arrows into $P_t\cup P^{*}_t$ from points outside all classes and on arrows from $P_t\cup P^{*}_t$, none of which was used before except through shared points of the two clusters, which is exactly the overlap that step 3 of Theorem 77 handles. So for each level, with $m'=|P_t\setminus P^{*}_t|$:

- $m'=0$ ($P_t=P^{*}_t$): the level contributes $\vartheta_t$ once;
- $m'\ge1$: at most $(1+o(1))\vartheta_t^{2}\min\big(e^{c\,m_tL2^{-m'}},\,e^{m_tL2^{-m'}}/P(\text{r2})\big)$, with $c$ depending on the ratios of the prescribed sizes to their expectations, by the computation of step 3 of Theorem 77; summed over the sets $P^{*}_t$ this is at most $3\binom{\cdot}{\cdot}\vartheta_t^{2}$ by (C3), as in (9) of Theorem 104.

*Two leaf siblings.* In a simple tree frame the only node with two levels is a path node $x$ in mode *choose* whose two children $t_1,t_2$ off the path are leaves; their region $R_x$ is fixed by the seed, and their only events are (r1). Fix $P_{t_1},P_{t_2}$ and sum over $(P^{*}_{t_1},P^{*}_{t_2})$. For a point outside all classes, the probability that it sends arrows into each of $P_{t_1},P_{t_2},P^{*}_{t_1},P^{*}_{t_2}$ is, by inclusion–exclusion, at most $\prod(1-2^{-|X|})\cdot\exp\big(\sum2^{-|X\cup Y|}+O(L^{2}/n^{2})\big)$, the product over the four sets and the sum over the pairs $X\in\{P_{t_1},P_{t_2}\}$, $Y\in\{P^{*}_{t_1},P^{*}_{t_2}\}$ (pairs inside one configuration are disjoint and contribute $n2^{-2|X|}\to0$). Over all points this gives the factor $\exp\big(n\sum2^{-|X\cup Y|}\big)$. Since $P^{*}_{t_1},P^{*}_{t_2}$ are disjoint and have about $L$ points each, at most one of them has more than half of its points in $P_{t_1}$, and likewise for $P_{t_2}$. So the starred sets fall into these cases: (a) neither is close to an unstarred set ($|X\cup Y|-|X|>3\log_2L$ for all pairs): the factor is $1+o(1)$, and these pairs give at most $\binom{\cdot}{\cdot}^{2}\vartheta_{t_1}^{2}\vartheta_{t_2}^{2}$ times $1+o(1)$; (b) one starred set equals an unstarred one and the other is far: the equal pair counts once, which is a pair agreeing at one level (for a swap, $P^{*}_{t_2}=P_{t_1}$, the factor $\vartheta$ is that of $t_1$, and $h_1\ge h_2$ makes the count of the remaining choice at most that of either level), bounded by (C2) with $|A|=1$; (c) one starred set is near (but not equal to) an unstarred one: by the computation of step 3 of Theorem 77 for a leaf (only (r1)), the near sets add at most $e^{C\log^{2}L}\exp\big(n2^{-|X\cup Y|}\big)\le e^{C\log^{2}L+\max(m_{t_1},m_{t_2})L/2}$ (if $Y\subset X$, use $|X\setminus Y|\ge1$ in place of $|Y\setminus X|$) times the main term divided by the number of choices of the starred set, which is at least $e^{Lh_2}$ in either role; by (C3) for both levels and $h_1\ge h_2$ this is $e^{-\delta L}$; (d) both starred sets equal or near the unstarred ones (in either order): such a pair agrees at both levels up to near-coincidence; a pair with one set equal and the other near combines (C2) for the equal level with (C3) for the near one, two near sets need (C3) for both levels, and the pairs with both equal (in either order) are distinct configurations only if the two sets are swapped, which happens for at most one $P^{*}$ per configuration and is bounded by $E[W]$ times a constant, that is, by (C1). Every case is covered by (C1), (C2) or (C3).

**Conclusion.** As in Theorem 104, $E[W^{2}]/E[W]^{2}\to1$, and $P(W=0)\to0$. **Q.E.D.**

## The table

`python3 scripts/tree_frames_check.py open` (parents listed for $y_1,\dots,y_5$, $0$ for a root; margins in units of $L$, worst over the position of $n$):

| class | seed | parents | (C1) | (C2) | (C3) | $\kappa$ |
|---|---|---|---|---|---|---|
| 4193759 | 5 | 2,0,5,5,2 | 2.18 | 0.39 | 0.67 | 0.67 |
| 4193789 | 5 | 0,1,5,5,2 | 3.62 | 1.02 | 1.20 | 0.67 |
| 8256991 | 5 | 2,0,4,5,2 | 0.72 | 0.42 | 0.65 | 0.80 |
| 8257021 | 5 | 0,1,4,5,2 | 1.84 | 1.07 | 1.08 | 0.75 |
| 8370171 | 5 | 0,3,1,5,3 | 1.03 | 1.03 | – | 0.75 |
| 8372093 | 5 | 0,1,2,5,3 | 1.03 | 1.03 | – | 0.75 |
| 16056311 | 5 | 0,4,4,1,4 | 3.33 | 0.85 | 0.85 | 0.82 |
| 16119799 | 5 | 0,3,4,1,4 | 1.66 | 0.99 | 0.99 | 0.88 |
| 16121567 | 5 | 2,0,4,2,4 | 0.39 | 0.39 | – | 0.86 |
| 16121597 | 5 | 0,1,4,2,4 | 1.09 | 1.09 | – | 0.80 |
| 16242655 | 5 | 2,3,0,3,4 | 0.28 | 0.27 | 0.28 | 0.83 |
| 16242683 | 5 | 0,3,1,3,4 | 1.08 | 1.08 | – | 0.75 |
| 16244575 | 5 | 2,0,2,3,4 | 0.39 | 0.39 | – | 0.80 |
| 16244605 | 5 | 0,1,2,3,4 | 1.08 | 1.08 | – | 0.75 |

("–": no level in mode *choose*, so (C3) is void.) Two further open tree frames, 16118783 and 16241663, fail (C2) (about $-0.31$): a choice node there must host two chosen clusters, as in frame 29951, which is absent ([Theorem 76](076-class-feeding-two-clusters.md)).

## Remarks and checks

- **Consistency.** On all tree frames with at most six points the conditions hold for every frame already proved present (Theorems 45, 62, 77, 104 and frames present by anchor, seed or chain constructions; for 30191 the script finds margin $0.31$, for 16119775 $0.21$) and fail for every frame proved absent (29951 and four six-point frames, with (C2) between $-0.25$ and $-0.88$). They are a first-moment and pair-counting criterion, so this agreement is evidence that they are the right conditions, not a proof of anything beyond the theorem.
- **How fully this is written out.** The theorem is proved by reference to the proof of Theorem 104, which is written out for one tree (a chain with two levels). The points where the general case differs are listed: two leaf siblings at one node (written out case by case), regions in mode *max*, the seed as a choice node, determined path clusters above the seed's parent (as in Theorem 62), and the per-frame coinciding-arrows constant. These parts are argued in less detail than Theorem 104.
- **Why only simple trees.** In a general tree frame two chosen clusters of the two configurations can lie in regions of *different* off-path nodes, which themselves depend on earlier choices; then a cluster of one configuration can overlap a cluster of the other at another node, and the arrows from the shared points are used at two different levels. That needs a new argument, which has not been found. Several roots (a forest) would need the reach of the extra roots in the model. (Levels at different path nodes whose children are in mode *max* would be harmless: the max leaves of the two configurations can overlap across nodes, but step 3 may drop their reach events at a constant cost, matched by the factor $e^{-\nu}$ in (5). None of the fourteen classes has this.)
- *Added 11 December 2026:* **Contained in later theorems at six points.** All fourteen classes of Corollary 105 satisfy Theorems [184](184-plain-determined-schemes.md) to [187](187-tiny-hosted-points.md) (the rule `DeterminedSchemes.present`; the two classifier predicates were run on all six-point classes), so at six points the corollary is a special case of those computer-checked criteria. [Theorem 186](186-determined-schemes-with-one-choice.md) allows one chosen cluster; frame 16119775 of Theorem 104, with two choices, is covered by none of them.
- *Checked by a second AI session, not reviewed by a person.* The first check found that the theorem as first stated (all tree frames) was not proved: overlaps across different nodes, forests and sibling overlaps were not handled, and the range-4 bound missed the region of the seed. The theorem is now restricted to simple tree frames, which include all fourteen classes of the corollary, and these points are written out; a second check confirmed this version (after wording corrections) and the corollary for all fourteen classes.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. **The corollary (the 14 classes) is correct; the general statement had two gaps, now closed by two added hypotheses** (above: at most one path node in mode *choose*, and condition (C5)). (G1) The definition of *simple* allowed several path nodes in mode *choose*, each with a level; the proof treats only one node with two levels, and overlaps of regions across different nodes were not handled. (G2) For two leaf siblings of unequal size, in case (d) with containment ($P^*_{t_2}\supset P_{t_1}$, $P^*_{t_1}\subset P_{t_2}$) the factor is $\exp(2\min(m_{t_1},m_{t_2})L)$, so the requirement is $h_1+h_2-2\min(m_{t_1},m_{t_2})\ge\delta$, which (C3) does not give; and in case (c) the ratio to the main term is $e^{-Lh_1}$ (not $e^{-Lh_2}$), with requirement $h_1-\max(m)/2\ge\delta$, which does follow from (C3) and $h_1\ge h_2$. No class of the corollary has more than one node in mode *choose*, and (C5) holds for the three classes with two levels by a wide margin ($h_1+h_2\approx2.25$ to $2.49$ against $2\min(m)\le0.046$). Further precisions: 16119775 is a tree frame but not simple (covered by Theorem 104; corrected above); in step 3 the dropped requirements should be those of the fixed sets $P_t\cup P^*_t$, as in Theorem 104, not of the random regions; the constants taken from Theorem 104 depend on the windows (the seed windows here reach from $1.04$ to $3.30$); "all sizes at most $M$" needs $\log_2L\ge10$ for the smallest windows; range 4 and the bounds per level remain a sketch, whose gain and cost factors were found right. Checked: $F_0$, $v_t$, $e_t$ (recomputed by hand for two classes), (C2) for sibling levels, the seed as a choice node in the lemma, and $\kappa$ (an adversarial search over overlap patterns for all 14 classes found at most $0.837$, never above the script's values).
