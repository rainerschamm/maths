# Theorem 141: A mutual pair, a seed without a loop and two hosts, by a second moment with a quadratic margin

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

In [Theorem 79](079-mutual-pair-frames-present.md) the expected number of configurations is only $e^{cL}$: the costs of the absent arrows cancel the number of choices to leading order ($L^{2}$), and the second moment has to be fought pair by pair (far, near, swapped). In the frames here a mutual pair $r,q'$ is joined by a cluster $s$ without a loop whose class is a large cluster, and the cluster $q'$ also has a large cluster in $Z$. Then $Q$ and $S$ need only about $0.45L$ and $0.6L$ points, and the expected number is $2^{cL^{2}}$. With such a margin a single inequality handles every pair of configurations at once: two configurations share at most as many forbidden arrows as the first configuration has among the common points, and that is less than $0.92L$ per common point.

**The frames.** Let $\mathcal F$ have central point $x$ and non-central points $r,q',s,h_1,h_2$ such that

- (P1) $r,q',h_1,h_2$ have loops and $s$ has none;
- (P2) there are no arrows between $r$ and $q'$ (in either direction);
- (P3) $h_1$ is a host for $q'$ and $h_2$ is a host for $s$ (README: $h$ has no arrow to its point and every other arrow between $h$ and the non-central points is present);
- (P4) every other arrow is present, except possibly some of $s\to r$, $r\to s$, $s\to q'$, $q'\to s$. Write $\sigma_{SR}=1$ if $s\to r$ is absent and $0$ otherwise, and $\sigma_{RS},\sigma_{SQ},\sigma_{QS}$ likewise for $r\to s$, $s\to q'$, $q'\to s$. It is required that
$$
\sigma_{SR}+\sigma_{RS}\le1,\qquad\text{and}\qquad\sigma_{SQ}=\sigma_{QS}=0\ \text{ if }\ \sigma_{SR}+\sigma_{RS}=1 .
$$

Then $N_r=\{q'\}\cup\{s:\sigma_{SR}=1\}$, $N_{q'}=\{h_1,r\}\cup\{s:\sigma_{SQ}=1\}$, $N_s=\{s,h_2\}\cup\{r:\sigma_{RS}=1\}\cup\{q':\sigma_{QS}=1\}$ and $N_{h_1}=N_{h_2}=\emptyset$. By [Lemma 38](038-set-equations.md), with $R,Q,S,P_1,P_2$ the clusters of $r,q',s,h_1,h_2$ and $A$ the central cluster, a partition is a cover with

$$
Z(R)=Q\,[\cup S],\qquad Z(Q)=P_1\cup R\,[\cup S],\qquad Z(S)=S\cup P_2\,[\cup R]\,[\cup Q],\qquad Z(P_1)=Z(P_2)=Z(A)=\emptyset,
$$

where a bracket $[\cup X]$ is present when the corresponding $\sigma$ is $1$.

**Theorem 141.** For $p=\tfrac12$, every frame with (P1) to (P4) is present.

Up to isomorphism these are six classes of six points:

| Class | absent arrows | $r$ | $q'$ | $s$ | $h_1$ | $h_2$ | $(\sigma_{SR},\sigma_{SQ},\sigma_{RS},\sigma_{QS})$ | status before |
|---|---|---|---|---|---|---|---|---|
| **7724535** | 14 25 34 43 45 54 55 | $y_3$ | $y_4$ | $y_5$ | $y_1$ | $y_2$ | $(0,1,0,1)$ | open |
| **8248827** | 13 25 34 43 54 55 | $y_4$ | $y_3$ | $y_5$ | $y_1$ | $y_2$ | $(1,0,0,0)$ | open |
| **16113147** | 13 25 34 43 45 55 | $y_4$ | $y_3$ | $y_5$ | $y_1$ | $y_2$ | $(0,0,1,0)$ | open |
| 8248823 | 14 25 34 43 54 55 | $y_3$ | $y_4$ | $y_5$ | $y_1$ | $y_2$ | $(0,1,0,0)$ | present (MOMENT) |
| 16113143 | 14 25 34 43 45 55 | $y_3$ | $y_4$ | $y_5$ | $y_1$ | $y_2$ | $(0,0,0,1)$ | present (CHAIN) |
| 16250747 | 13 23 32 45 55 | $y_2$ | $y_3$ | $y_5$ | $y_1$ | $y_4$ | $(0,0,0,0)$ | present (MOMENT) |

(8248827 and 16113147 are also covered by Theorems [139](139-anchor-seed-source-without-arrow-to-anchor.md) and [140](140-anchor-seed-split-class.md), by another construction.)

**What the condition on $\sigma$ excludes.** In the excluded patterns ($\sigma_{SR}+\sigma_{RS}=1$ together with $\sigma_{SQ}+\sigma_{QS}\ge1$, or $\sigma_{SR}=\sigma_{RS}=1$) the quadratic part of the exponent is at most $0$ for every choice of the sizes $|Q|=a_QL$, $|S|=a_SL$; see the remarks. Then there is no margin of order $L^{2}$, and this proof does not apply.

Throughout $L=\log_2n$ and $p=\frac12$ is written out; $q$ denotes the size of $Q$ (as in Theorem 79). "For large $n$" is understood.

### Sizes and configurations

$$
r=\lfloor L-\log_2L\rfloor,\qquad q=\lceil0.45L\rceil,\qquad s=\lceil0.6L\rceil,\qquad t=r+q+s,\qquad M=L+1 .
$$

So $\rho:=n2^{-r}\in[L,2L)$, $2^{-r}\le2L/n$, $n2^{-q-s}\le n^{-0.05}$, all three sizes are at most $M$, and $t\le2.05L+2$.

A **configuration** is a triple $\omega=(R,Q,S)$ of disjoint sets of sizes $r,q,s$; $\mathcal U$ is their union and $O$ the set of the other $n-t$ points. Its **forbidden arrows** are all arrows from $R$ to $Q$, from $Q$ to $R$, from $S$ to $S$ (loops included), and in addition from $S$ to $R$ if $\sigma_{SR}=1$, from $R$ to $S$ if $\sigma_{RS}=1$, from $S$ to $Q$ if $\sigma_{SQ}=1$, from $Q$ to $S$ if $\sigma_{QS}=1$. Their number is

$$
F=2rq+s^{2}+(\sigma_{SR}+\sigma_{RS})\,rs+(\sigma_{SQ}+\sigma_{QS})\,qs .
$$

$G_\omega$ is the event that

- (f) no forbidden arrow is present;
- (d1) every point outside $Q$ (outside $Q\cup S$ if $\sigma_{SR}=1$) sends an arrow into $R$;
- (d2) every point of $O$ sends an arrow into $Q\cup S$;
- (d3) every point of $Q$ sends an arrow into $Q$; every point of $R$ sends one into $S$ if $\sigma_{RS}=0$; every point of $Q$ sends one into $S$ if $\sigma_{QS}=0$; every point of $S$ sends one into $Q$ if $\sigma_{SQ}=0$.

All these arrows end in $\mathcal U$. Sorted by the set in which they end: the arrows into $R$ are subject to (f) (those from $Q$, and from $S$ if $\sigma_{SR}=1$) and to (d1) (all others); the arrows into $Q\cup S$ to (f), to (d2) (those from $O$) and to (d3) (those from $\mathcal U$; "into $Q$" and "into $S$" are different arrows). So the requirements concern disjoint sets of arrows, and

$$
\pi:=P(G_\omega)=2^{-F}(1-2^{-r})^{n-q-\sigma_{SR}s}\,(1-2^{-q-s})^{n-t}\,(1-2^{-q})^{q+(1-\sigma_{SQ})s}\,(1-2^{-s})^{(1-\sigma_{RS})r+(1-\sigma_{QS})q} .
$$

Let $W''$ be the number of configurations for which $G_\omega$ holds; $E[W'']=N\pi$ with $N=\dfrac{n!}{r!\,q!\,s!\,(n-t)!}$.

### The margin

For a vector $m=(m_R,m_Q,m_S)$ of numbers $0\le m_X\le|X|$ put

$$
F(m)=2m_Rm_Q+m_S^{2}+(\sigma_{SR}+\sigma_{RS})\,m_Rm_S+(\sigma_{SQ}+\sigma_{QS})\,m_Qm_S ,
$$

the number of forbidden arrows of $\omega$ between points of a set that has $m_X$ points in $X$ for each $X$. So $F=F(r,q,s)$.

**Claim 0.** For $L\ge200$ and all such $m$: $F(m)\le0.92\,L\,(m_R+m_Q+m_S)$.

*Proof.* For $0\le x\le X_0$, $0\le y\le Y_0$ and $0\le\lambda\le1$: $xy\le\min(xY_0,yX_0)\le\lambda xY_0+(1-\lambda)yX_0$; and $m_S^{2}\le m_Ss$. The function $F(m)$ only grows with the $\sigma$'s, so it suffices to treat the two largest cases allowed by (P4). Use $r\le L$, $q\le0.45L+1$, $s\le0.6L+1$.

- $\sigma_{SR}+\sigma_{RS}=1$, $\sigma_{SQ}=\sigma_{QS}=0$: with $2m_Rm_Q\le2(0.545\,m_Rq+0.455\,m_Qr)$ and $m_Rm_S\le0.69\,m_Rs+0.31\,m_Sr$, $F(m)\le w_Rm_R+w_Qm_Q+w_Sm_S$ with $w_R=1.09q+0.69s\le0.905L+2$, $w_Q=0.91r\le0.91L$, $w_S=0.31r+s\le0.91L+1$.
- $\sigma_{SR}=\sigma_{RS}=0$, $\sigma_{SQ}=\sigma_{QS}=1$: with $2m_Rm_Q\le2m_Rq$ and $2m_Qm_S\le2(0.7\,m_Qs+0.3\,m_Sq)$, the weights are $w_R=2q\le0.9L+2$, $w_Q=1.4s\le0.84L+1.4$, $w_S=0.6q+s\le0.87L+1.6$.

In both cases every weight is at most $0.92L$ for $L\ge200$. **Q.E.D.**

(Numerically the largest value of $F(m)/(L\,|m|)$ over all integer $m$ is attained at $m=(r,q,s)$ and is $0.904$ and $0.878$ at $L=1000$ for the two cases; `scripts/thm141_margin.py` in the draft directory.)

### Step 1: the expected number

**Claim 1.** $E[W'']\ge2^{0.16L^{2}}$ for large $n$.

*Proof.* $N\ge\frac12n^{t}/(r!q!s!)$ and $r!q!s!\le M^{t}$. In $\pi$: $(1-2^{-r})^{n}\ge e^{-2\rho}\ge e^{-4L}$, $(1-2^{-q-s})^{n}\ge\frac12$, and the last two factors are at least $(1-2^{-0.45L})^{4M}\ge\frac12$. So $\log_2E[W'']\ge tL-F-t\log_2M-8L$. By Claim 0 with $m=(r,q,s)$, $F\le0.92Lt$, so $\log_2E[W'']\ge0.08Lt-t\log_2M-8L\ge0.16L^{2}$ for large $n$, as $t\ge2.05L-\log_2L-1$. **Q.E.D.**

### Step 2: the second moment of $W''$

$E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$ over all ordered pairs, including $\omega'=\omega$. For $X\in\{R,Q,S\}$ and $Y'\in\{R',Q',S'\}$ let $x_{XY'}=|X\cap Y'|$ (nine cells), $a$ their sum, $m_X=\sum_{Y'}x_{XY'}$, and $\Lambda$ the number of arrows that are forbidden for both configurations.

**The number $\Lambda$.** An arrow forbidden for both has both ends in $\mathcal U\cap\mathcal U'$, and it is a forbidden arrow of $\omega$. The set $\mathcal U\cap\mathcal U'$ has $m_X$ points in $X$, so it carries exactly $F(m)$ forbidden arrows of $\omega$. Hence, by Claim 0,

$$
\Lambda\le F(m)\le0.92\,L\,a . \tag{1}
$$

**One pair.** Keep of $G_\omega\wedge G_{\omega'}$ only (f) for both configurations and, for every point $y\notin\mathcal U\cup\mathcal U'$, its requirements (d1) and (d2) for $\omega$ (event $E_y$: $y$ sends an arrow into $R$ and one into $Q\cup S$) and for $\omega'$ (event $E'_y$). The forbidden arrows of the two configurations are $2F-\Lambda$ arrows, all with both ends in $\mathcal U\cup\mathcal U'$; the events $E_y,E'_y$ concern arrows that start at $y$. So

$$
P(G_\omega\wedge G_{\omega'})\le2^{-2F+\Lambda}\prod_{y\notin\mathcal U\cup\mathcal U'}P(E_y\wedge E'_y).
$$

With $e_0=P(E_y)=(1-2^{-r})(1-2^{-q-s})$, the formula for $\pi$ gives $\pi\ge(1-o(1))\,2^{-F}e_0^{\,n}$ (all other factors of $\pi$ have exponent at most $n$, or are at least $(1-2^{-0.45L})^{4M}=1-o(1)$). As in the proof of [Lemma 48](048-frame-215-few-common.md) and in [Theorem 79](079-mutual-pair-frames-present.md),

$$
P(E_y\wedge E'_y)\le e_0^{2}+P(\neg E_y\wedge\neg E'_y)\le e_0^{2}\big(1+4P(\neg E_y\wedge\neg E'_y)\big),\qquad P(\neg E_y\wedge\neg E'_y)\le\sum_{X,X'}2^{-|X\cup X'|},
$$

the sum over $X\in\{R,Q\cup S\}$ and $X'\in\{R',Q'\cup S'\}$. Since $2^{-|X|}\le2L/n$ for both sets, each term is at most $\frac{2L}n2^{-(|X'|-|X\cap X'|)}$. Put $\Delta=\exp\big(4n\sum_{X,X'}2^{-|X\cup X'|}\big)$. Say the pair has a *large overlap* if $|X\cap X'|>|X'|-2\log_2L$ for one of the four choices. Then $\Delta\le e^{32L}$ always, and $\Delta\le e^{32/L}$ without a large overlap. Since $e_0^{-4t}=1+o(1)$,

$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta . \tag{2}
$$

**Counting.** As in Theorem 79: for a fixed $\omega$, the number of $\omega'$ with given cells of sum $a$ is at most $(1+o(1))\,N\,(M^{2}/n)^{a}$, and there are at most $(a+1)^{9}$ cell patterns with a given $a$.

**Summing.** By (1) and (2), the pairs with a given pattern of sum $a$ contribute at most $(1+o(1))\,E[W'']^{2}\,(M^{2}n^{-1}2^{0.92L})^{a}\,\Delta=(1+o(1))\,E[W'']^{2}\,(M^{2}n^{-0.08})^{a}\,\Delta$.

- $a=0$: no large overlap, so these pairs contribute at most $(1+o(1))E[W'']^{2}$.
- $a\ge1$ without a large overlap: at most $E[W'']^{2}\,e^{32/L}\sum_{a\ge1}(a+1)^{9}(M^{2}n^{-0.08})^{a}=o(E[W'']^{2})$.
- A large overlap: then $a\ge|X'|-2\log_2L\ge\min(r,q+s)-2\log_2L\ge L/2$, and these pairs contribute at most $E[W'']^{2}\,e^{32L}\sum_{a\ge L/2}(a+1)^{9}(M^{2}n^{-0.08})^{a}\le E[W'']^{2}\,2^{-0.03L^{2}}=o(E[W'']^{2})$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}$. (The pairs with $\omega'=\omega$ are among those with a large overlap; no separate treatment of near or swapped pairs is needed.)

### Step 3: a good configuration gives a partition with probability near 1

Fix $\omega$ and condition on $G_\omega$. This event concerns only arrows that end in $\mathcal U$. Put

$$
P_1=\{y\in O:\ y\text{ sends no arrow into }Q\},\qquad P_2=\{y\in O:\ y\text{ sends no arrow into }S\},\qquad A=O\setminus(P_1\cup P_2).
$$

By (d2), $P_1\cap P_2=\emptyset$. Given $G_\omega$, the arrows from different points of $O$ into $\mathcal U$ are independent, and the arrows from $y\in O$ into $\mathcal U$ are distributed as given "$y$ sends into $R$ and into $Q\cup S$". So the events $y\in P_1$ are independent with probability at least $2^{-q}(1-2^{-s})(1-2^{-r})\ge2^{-q-1}$, and similarly for $P_2$ (at least $2^{-s-1}$) and $A$ (at least $1-2^{-q}-2^{-s}\ge\frac12$). By Chernoff's bound, outside an event of probability $e^{-n^{0.3}}$: $|P_1|\ge n^{0.5}$, $|P_2|\ge n^{0.35}$, $|A|\ge n/3$. These three sets are determined by arrows that end in $\mathcal U$; no arrow that ends in $O$ has been looked at. So every point of the frame sends an arrow into each of $P_1,P_2,A$, except with probability $3n2^{-n^{0.35}}$.

**It is a partition.** The sets $R,Q,S,P_1,P_2,A$ are disjoint, non-empty and cover all points. By Lemma 38:

- $Z(R)=Q\,[\cup S]$: the points of $Q$ (and of $S$ if $\sigma_{SR}=1$) send no arrow into $R$ by (f); every other point sends one by (d1).
- $Z(Q)=P_1\cup R\,[\cup S]$: $R$ by (f), $S$ by (f) if $\sigma_{SQ}=1$ and otherwise its points send into $Q$ by (d3); the points of $Q$ send into $Q$ by (d3); a point of $O$ is in $Z(Q)$ exactly if it is in $P_1$.
- $Z(S)=S\cup P_2\,[\cup R]\,[\cup Q]$: $S$ by (f); the points of $R$ and $Q$ by (f) or (d3) according to $\sigma_{RS}$, $\sigma_{QS}$; a point of $O$ is in $Z(S)$ exactly if it is in $P_2$.
- $Z(P_1)=Z(P_2)=Z(A)=\emptyset$ by the last paragraph.

So with $W$ the number of configurations for which $G_\omega$ holds and step 3 succeeds, $E[W]\ge(1-\varepsilon_n)E[W'']$ with $\varepsilon_n\to0$, and $E[W^{2}]\le E[W''^{2}]\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$. By Chebyshev's inequality $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full, except the counting bound of Theorem 79 (cited) and the inequality $P(E\wedge E')\le e_0^{2}(1+4P(\neg E\wedge\neg E'))$ of Lemma 48 (cited).
- **The exponent.** In units of $L^{2}\ln2$, with $|Q|=a_QL$, $|S|=a_SL$ and $|R|\approx L$, the expected number has the exponent $1+a_Q+a_S-2a_Q-(\sigma_{SR}+\sigma_{RS})a_S-(\sigma_{SQ}+\sigma_{QS})a_Qa_S-a_S^{2}$, subject to $a_Q+a_S\ge1$ (no point of $O$ may miss both $Q$ and $S$, by $P_1\cap P_2=\emptyset$). On $a_Q=1-a_S$ it is $a_S-a_S^{2}$ in family (a) (largest $\frac14$), at least $a_S^{2}$ in family (b), identically $0$ for $\sigma_{SR}+\sigma_{RS}=1$ with $\sigma_{SQ}+\sigma_{QS}=1$ (classes 4054519, 8232443, 8232439, 16096759), and $-a_S(1-a_S)$ for $\sigma_{SR}+\sigma_{RS}=1$ with $\sigma_{SQ}=\sigma_{QS}=1$ (3530231, 7708151). The sizes $0.45L$, $0.6L$ are one choice that works for both families.
- **The exact expected number** $\ln E[W'']=\ln(N\pi)$ (`scripts/thm141_margin.py`, 64 positions of $n$ per unit of $L$): for 8248827 and 16113147 (the same numbers), minimum and maximum $-31$ to $-6$, $-5$ to $50$, $314$ to $429$, $2123$ to $2360$, $10618$ to $11098$ for $L_0=20,40,80,160,320$ ($L_0\le L<L_0+1$), positive at every position from $L\approx40.3$; for 7724535, $-76$ to $-31$, $-75$ to $17$, $280$ to $462$, $2526$ to $2892$, $13427$ to $14159$, positive from $L\approx53.7$. The growth is like $L^{2}$ ($\approx0.12L^{2}$ and $0.15L^{2}$ at $L=640$). Nothing was simulated.
- **The classifier.** The classifier rule `CentralFrames.mutualPairSeedHosts` accepts exactly the six classes of the table among all frames with at most six points; none is absent, oscillating or almost absent by any rule.
- **Thresholds.** The second-moment estimate is purely asymptotic: Claim 0 holds from about $L=113.4$ (by the weights of its proof; numerically, over all integer $m$, from $L\approx33.4$), the ratio $M^{2}n^{-0.08}$ is below $1$ from about $L=189.3$, and the bound $2^{-0.03L^{2}}$ for the pairs with a large overlap from about $L=6000$, unlike the first-moment table.
- Checked by a second AI session, not reviewed by a person. It found no mathematical error or gap; it built all sixteen patterns of arrows between $s$ and $r$, $q'$ by hand (the six allowed ones give exactly the six classes of the table, the excluded ones the classes named in the remarks), tested Claim 0 numerically for all six patterns (largest ratio $0.9049$), checked that bound (2) holds for every pair including $\omega'=\omega$ and that the large-overlap sum is $o(E^{2})$, checked step 3 against every cluster, and recomputed the expected numbers. No absence rule of the classifier holds for the three classes.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct, in full: $\Lambda\le F(m)$ holds for every pair (a doubly forbidden arrow is a forbidden arrow of $\omega$ with both ends common), Claim 0 is a weight bound over all $m$, and the one-pair bound is valid for nearly equal and equal pairs too. As with Theorem 136, what is proved is $\Lambda\le0.92L\cdot a$ with $a$ the number of common points. Claim 1 as written needs $L$ in the thousands; with the actual $F$ the margin is $0.19L^2$ and it holds much earlier.
- *Lean: verified (24 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S141`, `S141_chi`, `S141_six` (`Maths/Statements/S141.lean`, `Maths/Random/S141*.lean`): the theorem under (P1)–(P4) as stated, at p = 1/2, limit only, and the six classes 7724535, 8248827, 16113147, 8248823, 16113143, 16250747 (checked by `decide`); Claim 0 proved with the book's weights in the form the generic second moment takes, so every pair is far; configurations (R, Y) with Q a fixed subset of Y; step 3 by a global event; the remarks and the constants 0.92L, 2^{0.16L²} not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
