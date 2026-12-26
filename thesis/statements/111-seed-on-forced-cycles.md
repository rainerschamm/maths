# Theorem 111: A seed pinned to forced cycles, at the margin of the criterion

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Like [Theorem 91](091-chain-with-hosted-point.md), this treats a frame for which the criterion fails for exactly one set $S_0$, at a tie, and gets absence from the powers of $\log n$. Here $S_0$ consists of three forced clusters on cycles of absent arrows and a *seed*: a cluster without a loop that hangs on one of them by an absent arrow and into which at least two of them must send an arrow from every point. The criterion of Theorems 90 and [108](108-jointly-forced-clusters.md) to [110](110-pinned-leaves.md) sees the seed as a leaf, which would cancel half of the forcing of its core point ($\Theta=\tfrac12$, cost $n^{1}$) with nothing to pay for it. In fact the arrows into the seed from about $2L$ points make it have about $\log_2L$ points, and then its absent loop leaves only a bounded number of seeds.

## Statement

**Theorem 111.** Let $p=\tfrac12$ and let $\mathcal F$ be a frame with a central point. Suppose there is a set $S_0=\{a,b,c,z\}$ of four points such that

1. $S_0$ is not excluded, and its forced points are $a$, $b$, $c$;
2. $\{a,b,c\}$ is a disjoint union of cycles of absent arrows (in the sense of [Theorem 88](088-first-moment-criterion.md));
3. $z$ has no loop, and for some $t_0\in\{a,b,c\}$ the arrow $z\to t_0$ or the arrow $t_0\to z$ is absent;
4. at least two of $a,b,c$ have an arrow to $z$;
5. every $S\subsetneq V$ other than $S_0$ is excluded, crudely bounded, or sharply bounded in the sense of Theorems [90](090-criterion-with-leaves.md), 108, [109](109-joint-pairs.md) or 110 (for $p=\tfrac12$).

Then, for a constant $C$ and all large $n$,

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le\frac C{(\log n)^{3/2}} .
$$

In particular $\mathcal F$ is absent for $p=\tfrac12$.

`CentralFrames.seedTie` checks the hypotheses (it requires $S_0$ to be the only set for which `criterionRule` fails); classifier status TIE.

## Proof

Notation as in the proofs of Theorems 88 and 91: $L=\log_2n$, the thresholds $b$, $B'$ (those of Theorems 109 and 110, with $J$ chosen as in Theorem 110, which the other sets need), the good configurations ($k_t\ge K_1$ for forced $t$), $\tau$, $K=\lfloor L-\log_2L\rfloor$, $A=K-K_1$ with $0\le A\le c_0\log_2L$, $u_t=n2^{-t}$, $\Lambda=u_K\in[L,2L)$, $\mu=\Lambda/K\in[1,2.1]$, and $\chi(w)=w-1-\ln w\ge0$.

By (1) of Theorem 88 and hypothesis 5, the sets $S\ne S_0$ contribute at most $L^{C}n^{-\varepsilon}$, and the bad configurations of $S_0$ at most $n^{-Mb}$. ($S_0$ has no thin configurations: they are defined only for the sets treated by Theorems 108 to 110.) So let $S=S_0$, fix $j$, and consider a good configuration with sizes $k_a,k_b,k_c\ge K_1$ and $k_z\ge1$.

**Necessary conditions.** These concern different arrows:

- for each cycle of the decomposition in hypothesis 2, one absent pair per edge (for a single point without a loop, its loop; for two points, both pairs): probability $2^{-\sum k_tk_{t'}}$, the sum over the edges;
- no arrow inside $P_z$: $2^{-k_z^{2}}$;
- the absent pair between $z$ and $t_0$: $2^{-k_zk_{t_0}}$;
- for each $t\in\{a,b,c\}$ with $t\to z$ ((N4) of Theorem 90): every point of $P_t$ has an arrow into $P_z$, probability $(1-2^{-k_z})^{k_t}$. With at least two such $t$, the product is at most $(1-2^{-k_z})^{2K_1}\le\exp(-1.8K\,2^{-k_z})$, as $K_1\ge0.9K$ for large $n$;
- every outside point has arrows into $P_a$, $P_b$, $P_c$: by (3) of Theorem 88 at most $2e^{-u_{k_a}-u_{k_b}-u_{k_c}}$.

All other conditions are dropped. The number of configurations with these sizes is at most $\prod_t n^{k_t}/k_t!$, and $n^{k_z}2^{-k_zk_{t_0}}=u_{k_{t_0}}^{k_z}$. So the sum over the good configurations is at most $2T$ with

$$
T=\sum_{k_a,k_b,k_c\ge K_1}\ \prod_{t\in\{a,b,c\}}\frac{n^{k_t}}{k_t!}e^{-u_{k_t}}\cdot2^{-\sum_{\text{edges}}k_tk_{t'}}\cdot F\big(u_{k_{t_0}}\big),\qquad F(u)=\sum_{k\ge1}\frac{u^{k}}{k!}\,2^{-k^{2}}e^{-1.8K2^{-k}} .
$$

**Step 1: the seed.** Write $u=Kw$ and, for a given $k$ (the size of $P_z$), $y=K2^{-k}$. Then $u^{k}2^{-k^{2}}=(wy)^{k}$, and the term of $F$ is $(wy)^{k}e^{-1.8y}/k!$. As $\max_{y>0}y^{k}e^{-1.8y}=(k/(1.8e))^{k}$ and $k!\ge(k/e)^{k}$, the term is at most $(w/1.8)^{k}$. Hence

$$
F(Kw)\le\sum_{k\ge1}\Big(\frac w{1.8}\Big)^{k}\le5\qquad(w\le1.5). \tag{1}
$$

For larger $w$: with $k_1=2\log_2u+2$ (at least $2$, as $u\ge1.5K$), the terms with $k>k_1$ are at most $2^{k(\log_2u-k)}\le2^{-k^{2}/2}$ and add up to at most $1$, and the others are at most $(w/1.8)^{k}\le(1+w)^{k_1}$; so $F(Kw)\le k_1(1+w)^{k_1}+1$. In a good configuration $u\le u_{K_1}=\Lambda2^{A}$, a power of $L$, so $k_1=O(\log L)$ and $\ln F(Kw)\le C_2\log_2L\,\ln(2+w)$ for a constant $C_2$. As $\chi(w)\ge\chi(1.5)>0.09$ for $w\ge1.5$ and $\chi(w)\ge w/4\ge\ln(2+w)/4$ for $w\ge4$,

$$
e^{-K\chi(w)}F(Kw)\le e^{-K\chi(w)/2}\qquad(w\ge1.5,\ n\text{ large}). \tag{2}
$$

**Step 2: one term.** Write $k_t=K+a_t$ ($a_t\ge-A$) and $x_t=\mu2^{-a_t}$, so $u_{k_t}=Kx_t$. As in the proof of Lemma 87 and of Theorem 91, by (1) of Theorem 91 and Stirling's bound,

$$
\frac{n^{k_t}}{k_t!}\le\frac{n^{K}}{K!}\Big(\frac nK\Big)^{a_t},\qquad\frac{\Lambda^{K}}{K!}\le\frac{(e\mu)^{K}}{\sqrt{2\pi K}} .
$$

For a cycle with $r$ points the edges give $\sum k_tk_{t'}=rK^{2}+2K\sum_ta_t+Q$, where $Q$ is the sum of $a_ta_{t'}$ over the edges (for one point $a_t^{2}$, for two points $2a_ta_{t'}$). Since $n^{K}2^{-K^{2}}=\Lambda^{K}$ and $(n/K)^{a}2^{-2Ka}=\mu^{a}2^{-Ka}$, each $t$ contributes $\frac{(e\mu)^{K}}{\sqrt{2\pi K}}\mu^{a_t}2^{-Ka_t}e^{-Kx_t}=\frac{\mu^{a_t}}{\sqrt{2\pi K}}e^{-K\chi(x_t)}$, because $K(1+\ln\mu-a_t\ln2-x_t)=K(1+\ln x_t-x_t)$. So the term of $T$ is at most

$$
(2\pi K)^{-3/2}\prod_{t\in\{a,b,c\}}\mu^{a_t}e^{-K\chi(x_t)}\cdot2^{-Q}\cdot F(Kx_{t_0}),
$$

with $Q$ the sum over all cycles. By (1) and (2), $e^{-K\chi(x_{t_0})}F(Kx_{t_0})\le5e^{-K\chi(x_{t_0})/2}$ in all cases. So the term is at most $5(2\pi K)^{-3/2}\,g(a)$ with $g(a)=\prod_t\mu^{a_t}e^{-K\chi(x_t)/2}\cdot2^{-Q}$.

**Step 3: the sum over the $a_t$.** Call $a_t$ *small* if $-1\le a_t\le3$ and *large* otherwise. For large $a_t$, $\chi(x_t)\ge|a_t|/4$: for $a_t\ge4$, $x_t\le2.1\cdot2^{-a_t}$ and $\chi(x_t)\ge a_t\ln2-1.75\ge a_t/4$; for $a_t\le-2$, $x_t\ge4$ and $\chi(x_t)\ge x_t/4\ge2^{|a_t|}/4\ge|a_t|/4$. The factor $2^{-Q}$ is at most $1$ for the products $a_ta_{t'}\ge0$; a product $a_ta_{t'}<0$ has a negative factor, at least $-A$, and so $|a_ta_{t'}|\le A|a_{t''}|$ for its other factor $a_{t''}$; and if both are small, $|a_ta_{t'}|\le3$. Each $a_t$ occurs in at most two products. So

$$
g(a)\le2^{9}\cdot2.1^{9}\prod_{t\text{ large}}\exp\Big(-\frac{K|a_t|}8+|a_t|\big(2(A+3)\ln2+\ln2.1\big)\Big)\le C_3\prod_{t\text{ large}}e^{-|a_t|}
$$

once $K\ge16(A+5)$, which holds for large $n$ as $A=O(\log L)$. (A negative product $a_ta_{t'}$ with a large positive factor is at most $A$ times that factor, as the negative factor is at least $-A$ and $A\ge2$ (proof of Theorem 91); with a large negative factor and a small positive one, at most $3$ times the negative one; with both small, at most $3$. The factor $2^{9}$ bounds the products of small ones, counting the double edge of a cycle of two points twice.) There are $5^{3}$ choices for the small ones, and $\sum_{|a|\ge2}e^{-|a|}<1$; so $\sum_ag(a)\le C_4$, an absolute constant.

Hence $T\le5C_4(2\pi K)^{-3/2}$, and adding the $M+1$ values of $j$ and the other contributions proves the theorem. **Q.E.D.**

## Corollary

**Corollary.** The four six-point classes 8189935, 8255215, 8257011 and 8371927 (group D) are absent for $p=\tfrac12$.

*Proof.* `CentralFrames.seedTie` holds for them; the classifier test checks this. For example, in 8189935 (absent arrows 15 32 42 43 54 55) the only set the criterion leaves uncovered is $S_0=\{y_2,y_3,y_4,y_5\}$, with large points the central point and $y_1$ (pattern $\{y_2,y_3,y_4\}$, as $y_1\not\to y_5$). Its forced points are $y_2,y_3,y_4$, a cycle of absent arrows of length three (32, 43, 42); $z=y_5$ has no loop, $y_5\not\to y_4$ ($t_0=y_4$), and $y_2,y_3,y_4$ all have arrows to $y_5$. The other three classes have the same shape: 8255215 (absent arrows 15 24 32 43 54 55: the cycle $y_2,y_3,y_4$ with 32, 43, 24), 8257011 (13 14 25 43 54 55: $S_0=\{y_1,y_3,y_4,y_5\}$, cycle $y_1,y_3,y_4$ with 13, 43, 14), 8371927 (14 21 24 35 54 55: $S_0=\{y_1,y_2,y_4,y_5\}$, cycle $y_1,y_2,y_4$ with 21, 24, 14). **Q.E.D.**

## Remarks

- **Why it is a tie, and why it is absent all the same.** Three forced clusters on cycles of absent arrows cost nothing to leading order (Lemma 87), and at the best positions of $n$ their expected number is of order $K^{-3/2}$, one factor $K^{-1/2}$ for each prescribed size. The seed is where Theorem 90 loses: as a leaf of $t_0$ with one further absent pair (its loop) it would cost $n^{1}$. But at least two forced clusters, about $2L$ points, must send arrows into it, so it needs at least about $\log_2L$ points, and then its loop costs $2^{-|P_z|^{2}}$; what remains is bounded, and at the best positions it is a negative power of $K$ (about $K^{-\log_23}$ with three pins, $K^{-1}$ with two), but the proof only uses that it is bounded.
- **Numbers.** `scripts/group_d_expected.py` evaluates $T$ (with the exact factors $(1-2^{-k_z})^{k_a+k_b+k_c}$) at 16 positions of $n$ in each period. The largest value over the positions is $e^{-13.8}$, $e^{-16.0}$, $e^{-18.1}$, $e^{-20.4}$, $e^{-22.4}$ at $L=32,64,128,256,512$, falling by a factor of about $e^{-2.1}$ per doubling of $L$, roughly like $L^{-3}$; at the worst positions it falls like a power of $n$. The three forced clusters alone give $e^{-7.8}$ to $e^{-12.3}$, close to $(2\pi K)^{-3/2}$. These numbers agree with `FirstMoment` restricted to $S_0$ ($\log_{10}$ $-6.0$, $-7.0$, $-7.5$ at $L\approx32,64,96$).
- **A correction.** [six-point-frames.md](../six-point-frames.md) had said that the exact first moment of group D *rises* at one position of $n$ ($\ln$ $-4.2$, $-3.3$, $-2.1$ at $L=64,128,256$), suggesting absence at almost all sizes only. That computation was not kept, and it does not agree with the script above or with `FirstMoment`; it was wrong.
- **Other classes.** The hypotheses hold for 14 six-point classes: these four and ten that are absent anyway (five with a kernel, five by a map onto a smaller absent frame). In random samples of seven- and eight-point frames none satisfied them (the hypothesis that only one set fails is rare).
- **New axioms.** None of the four classes has a kernel or a smaller absent p-morphic image, so all four are irredundant axioms ([axioms.md](../axioms.md)).
- *Checked by a second AI session, not reviewed by a person.* The check went through the necessary conditions and the disjointness of their arrows, the seed bound (1) and (2), the per-index factor and the edge decomposition for cycles of one, two and three points, the bound on the cross terms in Step 3 (uniform in $A$; this is where the theorem improves on Lemma 87), and the reduction to $S_0$; it wrote hypotheses 1 to 4 independently and found the same 14 six-point classes as `seedTie`, verified the corollary by hand for 8189935, 8257011 and 8371927, and checked the per-term inequality and $\sum_ag(a)$ numerically. No mathematical error was found. Fixed after the check: the remark on the size of the seed factor (it is about $K^{-\log_23}$, not $C/K$), the statement about bad and thin configurations, the thresholds (those of Theorems 109 and 110), the letter $z$ used for both the point and the size, and two unstated small facts ($k_1\ge2$, $A\ge2$).

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the bound holds at every $n$. At the worst positions ($n2^{-k}=K(1+o(1))$) the proof's $T\cdot K^{3/2}$ falls like $K^{-0.85}$, and the exact sum is about $0.03L^{-3}$ with three pins and $0.04L^{-2.5}$ with two; the three cycle clusters alone give $(2\pi)^{-3/2}K^{-3/2}$, the three Stirling factors the proof keeps. The values in the remark at $L=256$ and $512$ are $e^{-20.23}$ and $e^{-22.31}$ at the true worst positions (16 positions per period no longer resolve the window there).
- *Lean: verified (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S111` and its corollary (four classes); `Maths/Statements/S091.lean`, `Maths/Random/S091*.lean`, at p = 1/2, with a weaker rate than the book's (extra log log n factors); the sets other than S₀ must satisfy the criterion of Theorem 90 (not 108–110). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the addendum (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S111A`, with rates (`Maths/Statements/S091Add.lean`): the other sets may satisfy the refined criterion (Theorems 90, 108–110, 144). Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claims of the TIE classes verified (26 December 2026)* (`Maths/Statements/S091AxData.lean`, `S091Ax.lean`; theorems `S091Ax_axiom`, `S091Ax_images`, `S091Ax_independent`): all 23 TIE classes (Theorems 91, 106, 145, 111 and the addendum) are axiom frames at p = 1/2, every proper congruence certified by a map from a frame proved present. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
