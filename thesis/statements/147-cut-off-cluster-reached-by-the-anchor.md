# Theorem 147: Theorem 73 with a cluster that the seed does not reach

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

The frames of [Theorem 73](073-present-at-exceptional-sizes.md) get a fifth non-central point $b$ that the seed $s$ does not reach. Its cluster must lie among the roughly $U=n2^{-k}$ points that receive no arrow from $S$, half of which have the right arrow to the anchor $v$. At the exceptional sizes $U\approx2L$, so this pool has about $L$ points, which is just enough for every point to send an arrow into it. If the sizes are chosen so that $U$ exceeds $2L$ by $K\sqrt L$, the pool is large enough with probability close to $1$, and the second moment of Theorem 73 can be used without change.

**Theorem 147.** Let $p=\tfrac12$. Let $\mathcal F$ have exactly the non-central points $y,a,s,c,b$, such that the absent arrows among them are

$$
a\to y,\quad c\to s,\quad c\to y,\quad s\to s,\quad s\to b,\quad y\to s,
$$

and any of $b\to y$, $s\to y$ and the loop at $y$; all other arrows are present (in particular $y\to b$ and $y\to c$). Let $K\ge3$ and let $(n_j)$ be an increasing sequence of sizes such that for every $n=n_j$ there is an integer $k$ with

$$
\big|\,n2^{-k}-2L-K\sqrt L\,\big|\le1,\qquad L=\log_2n. \tag{1}
$$

Then $\liminf_jP(\text{a random frame of size }n_j\text{ has an }\mathcal F\text{-partition})\ge(1-4/K^{2})^{2}$. Such sequences exist for every $K$. Hence

$$
\liminf_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=0\qquad\text{and}\qquad\limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=1,
$$

and $\mathcal F$ is oscillating, like the frames of [Corollary 74](074-oscillating-at-half.md).

The eight frames are the six-point classes

| class | absent among $b\to y$, $s\to y$, loop at $y$ | $(s,c,y,a,b)$ as $y_i$ |
|---|---|---|
| 3398903 | $b\to y$, $s\to y$, loop | 5, 2, 4, 1, 3 |
| 3407095 | $s\to y$, loop | 5, 2, 4, 1, 3 |
| 3661047 | $b\to y$, $s\to y$ | 5, 2, 4, 1, 3 |
| 3669239 | $s\to y$ | 5, 2, 4, 1, 3 |
| 7978223 | $b\to y$, loop | 4, 2, 5, 1, 3 |
| 7994607 | loop | 4, 2, 5, 1, 3 |
| 8240507 | $b\to y$ | 5, 2, 3, 1, 4 |
| 8369661 | none | 5, 3, 2, 1, 4 |

They had the status ALMOST_ABSENT (Theorem 71 only).

By the hypotheses the sets of [Lemma 38](038-set-equations.md) are

$$
N_s=\{s,c,y\},\quad N_c=N_a=N_x=\emptyset,\quad N_b=\{s\},\quad N_y=\{a,c\}\cup\{b\text{ if }b\not\to y\}\cup\{s\text{ if }s\not\to y\}\cup\{y\text{ if }y\text{ has no loop}\},
$$

where $x$ is the central point. The points $y,a,s,c$ form the frame of Theorem 73, with $a$ in the role of the host $h$: $a$ is a host for $y$; among $a,s,c$ only $c\to s$ and the loop at $s$ are absent; $y$ has an arrow to $c$ and none to $s$, and $c$ has none to $y$.

*Proof.* **The sizes with probability near $0$.** $\mathcal F$ satisfies the hypotheses of [Theorem 71](071-almost-absent.md) with $s,c,y$: $s$ has no loop, $N_s=\{s,c,y\}$, $N_c=\emptyset$, and $c$ has no arrow to $y$. So by [Corollary 72](072-almost-absent-density.md) the probability tends to $0$ along a set of sizes of density $1$, and the lower limit is $0$.

**Sequences as in (1) exist.** For an integer $k$ let $\varphi(n)=n2^{-k}-2\log_2n-K\sqrt{\log_2n}$. For $n\ge2^{k+2}$ and large $k$ it increases with $n$ in steps of less than $2^{-k}$: the derivative of $2\log_2n+K\sqrt{\log_2n}$ is $(2+K/(2\sqrt L))/(n\ln2)\le0.73\cdot2^{-k}$ there. And $\varphi(2^{k+1}k)<0<\varphi(2^{k+2}k)$ for large $k$. So there is a size $n_k$ between them with $|\varphi(n_k)|<1$, which is (1). If the lower bound holds along every such sequence, then $\limsup\ge(1-4/K^{2})^{2}$ for every $K$, so the upper limit is $1$.

**The configurations of Theorem 73.** Every $n$ satisfying (1) satisfies the hypothesis of Theorem 73 with the constant $K+1$ in place of $K$. Take its window $\mathcal C$, configurations $\omega=(v,S,C)$ with $|S|=k$, $|C|\in\mathcal C$, the events $H_\omega$ (h1) to (h4) and the number $W$, for the four-point frame $y,a,s,c$ (the loop at $y$ and the arrow $s\to y$ as in $\mathcal F$; they enter only (h2)). The proof of Theorem 73 shows, along such a sequence,

$$
E[W]\ \ge\ c_{K+1}(\sqrt L-1)\to\infty,\qquad E[W^{2}]\le(1+o(1))E[W]^{2}+(1+o(1))E[W]. \tag{2}
$$

Nothing in that proof depends on further points of the frame: it concerns the random frame and the events $H_\omega$ only. Recall $T=S\cup C$, $T^{+}=T\cup\{v\}$, $U=n2^{-k}$, $\lambda=U/2$; by (1), $\lambda\ge L+\frac K2\sqrt L-\frac12$, and $k<L$, $|C|\le L+\sqrt L$.

**The pool.** For a configuration $\omega$ let

$$
B_\omega=\{x\notin T^{+}:\ S\text{ sends no arrow to }x,\ \text{and }x\to v\text{ is present iff }b\to y\text{ is an arrow of }\mathcal F\}.
$$

Let $G_\omega$ be the event that

- (g1) $L+2\log_2L\le|B_\omega|\le4L$;
- (g2) every point outside $S\cup\{v\}$ sends an arrow into $B_\omega$;
- (g3) $v$ sends an arrow into $B_\omega$.

*$G_\omega$ is independent of $H_\omega$.* $H_\omega$ concerns the arrows of $T^{+}\times S^{+}$ ((h1), (h2)), arrows into $S$ ((h3)) and arrows into $C$ ((h4)). $G_\omega$ concerns the arrows $S\to x$, $x\to v$ and $v\to x$ for $x\notin T^{+}$, and arrows $w\to x$ with $x\notin T^{+}$. None of these ends in $S\cup C$, and an arrow $x\to v$ with $x\notin T^{+}$ does not start in $T^{+}$. So the two events depend on disjoint sets of arrows, and $P(H_\omega\wedge G_\omega)=P(H_\omega)P(G_\omega)$.

*$P(G_\omega)\ge1-4/K^{2}-o(1)$, uniformly in $\omega$.* The points $x\notin T^{+}$ lie in $B_\omega$ independently, each with probability $2^{-k}\cdot\frac12$; so $|B_\omega|$ is binomial with $n-k-|C|-1$ trials, mean $\mu_B\ge\lambda-1\ge L+\frac K2\sqrt L-2$ and variance at most $\mu_B\le\lambda\le1.1L$. By Chebyshev's inequality,

$$
P\big(|B_\omega|<L+2\log_2L\big)\le\frac{\lambda}{(\frac K2\sqrt L-2-2\log_2L)^{2}}=\frac{L(1+o(1))}{\frac{K^{2}}4L(1+o(1))}\longrightarrow\frac4{K^{2}},
$$

and $P(|B_\omega|>4L)\le e^{-L}$ by the Chernoff bound. Given the arrows that determine $B_\omega$ ($S\to x$, $x\to v$), (g2) asks each of at most $n$ points $w\notin S\cup\{v\}$ for one present arrow among the arrows $w\to x$, $x\in B_\omega$; these are not among the determining arrows ($w\notin S$; $x\ne v$) and are different for different $w$; so on (g1) the conditional probability of failure is at most $n2^{-|B_\omega|}\le L^{-2}$. (g3) uses the arrows $v\to x$, $x\in B_\omega$, which are not determining either; it fails with probability $2^{-|B_\omega|}\le1/n$. Hence $P(G_\omega)\ge1-\frac4{K^{2}}-o(1)$, with an $o(1)$ that depends only on $n$.

**The count.** Let $W_b$ be the number of configurations with $H_\omega\wedge G_\omega$. Then $W_b\le W$ pointwise for each configuration's indicator, so $E[W_b^{2}]\le E[W^{2}]$; and $E[W_b]=\sum_\omega P(H_\omega)P(G_\omega)\ge(1-\frac4{K^{2}}-o(1))E[W]$. By the Cauchy-Schwarz inequality and (2),

$$
P(W_b>0)\ \ge\ \frac{E[W_b]^{2}}{E[W_b^{2}]}\ \ge\ \Big(1-\frac4{K^{2}}-o(1)\Big)^{2}\frac{E[W]^{2}}{E[W^{2}]}\ \longrightarrow\ \Big(1-\frac4{K^{2}}\Big)^{2}.
$$

**A configuration gives a partition.** Let $E_*^{10}$ be the event that for all points $v,w$ (equal or not), $w$ has at least $10L$ successors in $\mathrm{Pre}(v)$ and at least $10L$ in $\mathrm{Zv}(v)$ (notation of Theorem 73). As there ([Theorem 64](064-anchor-with-seed.md)), the number of successors of $w$ in $\mathrm{Pre}(v)$ is binomial with at least $n-2$ trials and probability $\frac14$ (the arrows $w\to z$ and $z\to v$ are different), so $P(\neg E_*^{10})\le2n^{2}e^{-n/40}\to0$ for large $n$.

Suppose $E_*^{10}$, $H_\omega$ and $G_\omega$ hold. Put

$$
P_y=\{v\},\quad P_s=S,\quad P_c=C,\quad P_b=B_\omega,\quad P_a=\mathrm{Zv}(v)\setminus(T\cup B_\omega),\quad A=P_x=\mathrm{Pre}(v)\setminus(T\cup B_\omega).
$$

They are disjoint and cover all points. $|T\cup B_\omega|\le k+|C|+4L<7L$, so by $E_*^{10}$ every point (including $v$) sends an arrow into $P_a$ and into $A$, and both are non-empty; $P_b\ne\emptyset$ by (g1). We check [Lemma 38](038-set-equations.md) for every cluster.

- $Z(A)=\emptyset=Z(P_a)$, as required by $N_x=N_a=\emptyset$.
- $Z(S)=S\cup C\cup\{v\}$: by (h1) these send no arrow into $S$, and by (h3) every point outside $T^{+}$ sends one (this includes all of $P_b$, $P_a$, $A$). This is $P_s\cup P_c\cup P_y$, as $N_s=\{s,c,y\}$ requires.
- $Z(C)=\emptyset$ by (h4), as $N_c=\emptyset$ requires.
- $Z(P_b)=S$: by definition of $B_\omega$ no point of $S$ sends an arrow into it; by (g2) every point outside $S\cup\{v\}$ (including those of $C$ and of $P_b$) sends one; by (g3) $v$ sends one. As $N_b=\{s\}$ requires.
- $Z(\{v\})$: by (h2) the points of $C$ send no arrow to $v$, those of $S$ send none iff $s\not\to y$, and $v$ sends none iff $y$ has no loop. Outside $T^{+}$, the points that send none are those of $\mathrm{Zv}(v)\setminus T$, that is $P_a$, and $P_b$ if $b\not\to y$ (by definition of $B_\omega$, all of $P_b$ sends an arrow to $v$ if $b\to y$, none otherwise). This is $\bigcup_{t\in N_y}P_t$.

So $P(\text{partition})\ge P(W_b>0)-P(\neg E_*^{10})$, and the lower bound follows. **Q.E.D.**

## Remarks and checks

- **What is new and what is taken over.** The second moment (2) is that of Theorem 73, used as a black box; the new parts are the pool $B_\omega$, its independence from $H_\omega$, and the inequality $E[W_b^{2}]\le E[W^{2}]$, which avoids a second moment for the pool. The price is that the sizes must be pushed slightly off the centre of the exceptional window ($U=2L+K\sqrt L$ instead of $|U-2L|\le K\sqrt L$), so that the pool has more than $L+2\log_2L$ points with probability close to $1$; at $U=2L$ exactly it would succeed with probability about $\frac12$ only (and only for a lower bound on the upper limit).
- **Where the margin is.** $E[W]$ is of order $\sqrt L$ with the tiny constant $c_{K+1}=e^{-4(K+3)^{2}}/60$ of Theorem 73, so the theorem is purely asymptotic. The rest of Theorem 73's caveat applies: it rests on that theorem's second moment, which has a small margin and has been checked by a second AI session only.
- **Pool probabilities** (`scripts/thm147_pool_check.py`, Poisson approximation): $P(L+2\log_2L\le|B|\le4L)$ for mean $L+\frac K2\sqrt L$:

  | $L$ | $K=4$ | $K=6$ | $K=8$ |
  |---|---|---|---|
  | 80 | 0.703 | 0.920 | 0.987 |
  | 320 | 0.847 | 0.974 | 0.998 |
  | 2000 | 0.932 | 0.993 | 1.000 |

  (Chebyshev's bound $1-4/K^{2}$ used in the proof: 0.750, 0.889, 0.938.)
- **The classifier.** `CentralFrames.cutOffReachedByAnchor` checks the hypotheses. Over all classes with 4, 5 and 6 points it accepts exactly the eight classes above, all ALMOST_ABSENT; it accepts no absent, present, oscillating or open class.
- **Relation to Theorem 83.** Theorem 83 (b) adds further points complete among themselves and towards $h,s,c$; its last remark says that a point with no arrow from $s$ would change the count. Here it does not change the count of Theorem 73, only multiplies it by the probability of a good pool, because the pool depends on arrows that $H_\omega$ does not look at. The same argument should cover further such points $b_i$ as long as each pool has mean at least $L+\frac K2\sqrt L$, i.e. when $y$ has an arrow to every $b_i$ (with $y\not\to b$ the mean is $\lambda/2$ and Theorem 146 shows absence); this is not claimed here.
- **Precisions from the check.** (i) The bound (2) for $E[W^{2}]$ is a consequence of the proof of Theorem 73 (its conclusion paragraph), not of its statement; Theorem 73 is applied to the four-point frame on $y,a,s,c$, which satisfies (O1) to (O3). (ii) The count: $\mathbf 1[H_\omega\wedge G_\omega]\le\mathbf 1[H_\omega]$, so $0\le W_b\le W$ and $E[W_b^{2}]\le E[W^{2}]$, and the second-moment inequality $P(X>0)\ge E[X]^{2}/E[X^{2}]$ (Paley–Zygmund) gives the bound. (iii) $1-4/K^{2}$ is an asymptotic bound for the pool event; at finite $L$ the term $2\log_2L$ matters (at $L=80$, $K=4$ the computed probability is $0.703$). (iv) Theorem 83's last remark concerns a point with no arrow to $s$ or none from $c$; the point $b$ here has no arrow from $s$, which is the new case.
- Checked by a second AI session, not reviewed by a person. It found no mathematical error; it checked the use of Theorem 73 as a black box (including the 13111-type sub-case for 3398903 and 3407095), the independence of $G_\omega$ from $H_\omega$ arrow by arrow, the Chebyshev and Chernoff bounds, every Lemma 38 equation, the existence of the sizes, and the classifier (no absence rule holds for any of the eight). The result inherits Theorem 73's small margin and its status (checked by AI sessions only).

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct, given the second-moment conclusion of Theorem 73, which it uses unchanged: the pool event reads arrows disjoint from those of $H_\omega$, $0\le W_b\le W$, and Chebyshev's inequality for the pool gives $4/K^2$; all five equations of Lemma 38 hold. Precision: the upper limit $1$ is proved along sizes shifted to $U=2L+K\sqrt L$, with $K\to\infty$; at the centre of the window ($U=2L$) the argument gives about $\frac12$ and nothing is claimed there. The pool table was reproduced.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S147`, `S147_limsup`, `S147_liminf`, `S147_oscillating`, `S147_classes` (`Maths/Statements/S147.lean`, `Maths/Random/S147*.lean`), at p = 1/2: lim sup 1, lim inf 0, no limit, for the eight classes; the constant 2 − (1 − e^{4−K/2})^{−2} instead of (1 − 4/K²)² (both tend to 1). No error found. Only the standard axioms; the Lean statement was read by the author.
