# Theorem 214: A frame with 16 points that realises $T_2$ and oscillates between probability 0 and 1

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. The frame of the configuration of [Theorem 213](213-the-critical-type-at-the-critical-sizes.md); with the corollary of [Theorem 209](209-a-critical-type.md). [Index and notation](README.md).*

Let $p=\frac12$; a random frame has $n$ points and each of the $n^2$ arrows independently with probability $\frac12$. Logarithms are to base 2. The type $T_2$, the pairs $\tau=(D,r)$, the event $E_\tau$, the number $Y$ of pairs with $E_\tau$ and the sizes $n^*_s=\lceil(2+\sqrt{2\ln s/s})s2^s\rceil$ are those of Theorem 213. $\Lambda$ is the logic of the finite frames with a central point that are not absent ([Proposition 203](203-between-two-logics.md)).

**The frame $\mathcal F_2$.** Its points are $w$, $j$, four *small* points $q_1,q_0,u_1,u_0$, and ten *big* points $z_a^m$, $a\in\{1,0\}$, $m=\emptyset$ or one of the four small points. The arrows:

- $w\to w$ and all big points; no others;
- $j\to q_1,q_0$ and all big points; no others;
- $q_a\to w$ iff $a=1$; to all small and all big points; not to $j$;
- $u_a$: the same, and also $\to j$;
- $z_a^m\to w$ iff $a=1$; $\to j$; to all small points except $m$; to all big points.

The central point is $z_1^\emptyset$. There are 16 points, and 26 absent arrows among the 15 non-central ones.

**Theorem 214.** (a) The point $w$ of $\mathcal F_2$ has the type $T_2$ under the valuation true at $w,j,u_1,u_0$.

(b) Along the sizes $n^*_s$ the probability that a random frame has an $\mathcal F_2$-partition tends to $1$ (it is $1-O(s^{-1/4})$).

(c) Along the sizes $n_k=\lceil2.8k2^k\rceil$, and along every sequence of sizes outside the set $W$ of Theorem 209, which has density $0$, that probability tends to $0$.

So $\mathcal F_2$ is neither absent nor present; the probability of a partition has the lower limit $0$ and the upper limit $1$.

(d) Hence $\varphi_{T_2}\notin\Lambda$, in agreement with $\varphi_{T_2}\notin ML^{as}$ (Theorem 213). With Theorems [208](208-a-frame-that-realises-t.md) and [212](212-a-frame-for-the-types-of-the-central-point.md): each of the four 3-types of $K_5$ that no frame with at most six points that is not absent realises is realised on a finite frame that is not absent, and each of the four formulae is outside both $ML^{as}$ and $\Lambda$.

## Proof of (a)

Under the valuation: the big points and $q_1,q_0$ have the colour $0$ and arrows to the central point and to some $u_a$ (a big point misses at most one small point): type $g_0$. $u_1,u_0$ have the colour $1$ and arrows to $u_1$ and to the central point: $g_1$; so has $w$ (its loop, and the big points). $j$ has the colour $1$ and arrows only to $q_1,q_0$ and big points: $d_1$. The successors of $w$ are $w$, with successors of the types $g_1$ ($w$) and $g_0$ only: 2-type $B$; and the ten big points, each with the colour $0$ and arrows to $j$ ($d_1$), to some $u_a$ ($g_1$) and to the central point ($g_0$): 2-type $A$. So $w$ has the type $(1,\{A,B\})=T_2$. **Q.E.D.**

## Proof of (b)

Let $n=n^*_s$, with $u,\theta,\delta,\beta$ as in Theorem 213; there $E[Y]\to\infty$ and $E[Y^2]/E[Y]^2\le1+O(s^{-1/4})$.

**The blocks.** Fix $\tau=(D,r)$. For $v\notin D\cup\{r\}$ let $c(v),a(v),b(v),e(v)\in\{0,1\}$ say whether $r\to v$; $v\to r$; $v$ has an arrow into $D$; $v$ receives an arrow from $D$. Put

- $Q_a=\{v:c=0,\ b=0,\ a(v)=a\}$;
- $U_a=\{v:c=0,\ e=0,\ b=1,\ a(v)=a\}$;
- for the other points $v$ let $m(v)$ be the set of the four sets above that $v$ has no arrow into, and $Z_a^m=\{v:a(v)=a,\ m(v)=\{m\}\}$, respectively $m(v)=\emptyset$.

On $E_\tau$ no point has $c=1$, $b=0$; so the points outside the four small sets have $b=1$. Let $H_\tau$ be the event:

- (h1) every point outside $D\cup\{r\}$ that is in none of the four small sets has $|m(v)|\le1$; the points of the four small sets have an arrow into each of them;
- (h2) every point has an arrow into each of the ten sets $Z_a^m$;
- (h3) every point of $D$ has an arrow into $Q_1$ and into $Q_0$.

**Lemma 2.** *On $E_\tau\cap H_\tau$ the clusters $\{r\}$, $D$, $Q_a$, $U_a$, $Z_a^m$ for the points $w,j,q_a,u_a,z_a^m$ are an $\mathcal F_2$-partition.*

*Proof.* The sets cover all points (h1) and are non-empty: the big ones by (h2), and the small ones because a point of $Z_1^\emptyset$ has an arrow into each of them. *$r$:* its loop ($L$); arrows into the ten big sets (h2); none into $D$ ($R$); none into the small sets ($c=0$ there). *$D$:* none into $D$ ($A$), none to $r$ ($R$), none into $U_a$ ($e=0$); arrows into $Q_1,Q_0$ (h3) and the big sets (h2). *$Q_a$:* an arrow to $r$ iff $a=1$; none into $D$ ($b=0$); into all small sets (h1) and big sets (h2). *$U_a$:* the same, and an arrow into $D$ ($b=1$). *$Z_a^m$:* an arrow to $r$ iff $a=1$; into $D$ ($b=1$); into every small set except $m$; into all big sets (h2). These are the arrows of $\mathcal F_2$ and no others; $Z_1^\emptyset$ has arrows into every cluster and receives one from every point (h2). **Q.E.D.**

**$P(H_\tau\mid E_\tau)\to1$.** Condition on $E_\tau$ (the conditional law is in Theorem 213).

- *The small sets.* For $v\notin D\cup\{r\}$: $P(v\in Q_a)=\frac12\cdot\frac1{2^{s+1}-1}$ and $P(v\in U_a)=\frac12\cdot2^{-s}\cdot\frac{2^s-1}{2^{s+1}-1}$, independently for different $v$. So the number of points in the union of two of the four sets is binomial with a mean $\mu_2=(1-O(s2^{-s}))\,u/2\ge s+\frac12\delta s-1$, the mean of $|U'|-1$ in Theorem 213 up to $O(s2^{-s})$; as there, it is at least $s+2\log s$ outside an event of probability $(1+o(1))s^{-1/4}$. Each single set has a binomial number of points with mean $(1+o(1))u/4=(1+o(1))s/2$: between $0.4s$ and $0.6s$ outside an event of probability $2e^{-0.006s}$ (Chernoff, $\delta'=0.19$; for $s$ so large that $\delta\le0.016$). Call these events, for the six pairs and the four sets, *the sizes*: they hold outside an event of probability $O(s^{-1/4})$.
- *(h1).* The four small sets are determined by the arrows with an end in $D\cup\{r\}$; the arrows among the points outside $D\cup\{r\}$ are fair coins independent of these. Given the sizes, a point has no arrow into two given small sets with probability at most $2^{-s-2\log s}$: some point has $|m(v)|\ge2$ with probability at most $6n2^{-s}/s^2=6u/s^2$. The at most $2.4s$ points of the small sets: at most $4\cdot2.4s\cdot2^{-0.4s}$.
- *(h2).* Given the small sets and the sizes, a point $v$ outside them has $m(v)=\{m\}$ with probability at least $\frac122^{-0.6s}$ and $m(v)=\emptyset$ with probability at least $\frac12$, independently of $a(v)$, a fair coin, and of $c(v)$, which is $1$ with probability $1/(2-2^{-s})\ge\frac12$ for these points, and independently for different $v$. So each of the ten sets has at least $N:=n2^{-0.6s}/20\ge2^{0.4s}$ points with $c=1$ outside an event of probability $10e^{-N/40}$. As in Theorem 212: a point outside $D\cup\{r\}$ misses a big set with probability at most $2^{-N}$; a point of $D$ likewise (its arrows to the points with $c=1$ are fair coins given the sets and the values $c$); and $r$ has arrows to the points with $c=1$. So (h2) fails with probability at most $10e^{-N/40}+10n2^{-N}$.
- *(h3).* $Q_1,Q_0$ do not depend on the arrows from $D$: at most $2s2^{-0.4s}$.

So $P(\neg H_\tau\mid E_\tau)=O(s^{-1/4})$.

**Conclusion.** With $Y^{**}\le Y$ the number of pairs with $E_\tau\cap H_\tau$: $P(Y^{**}>0)\ge E[Y]^2P(H_\tau\mid E_\tau)^2/E[Y^2]=1-O(s^{-1/4})$, and by Lemma 2 a frame with $Y^{**}>0$ has an $\mathcal F_2$-partition. **Q.E.D. (b)**

## Proof of (c) and (d)

(c) By (a) and the corollary of Theorem 209: a random frame with an $\mathcal F_2$-partition has a point of type $T_2$ under the valuation pulled back from $\mathcal F_2$, and the probability of that tends to $0$ along these sizes. (d) $\mathcal F_2$ has a central point and is not absent by (b), and $\varphi_{T_2}$ fails at $w$. For $t$, $T_3$, $T_4$: Theorems 208 and 212; that the four formulae are outside $ML^{as}$: Theorems 207, 211, 213. **Q.E.D.**

## Remarks

- **An oscillating frame found through a type.** $\mathcal F_2$ oscillates in the same way as the four five-point frames of [Corollary 74](074-oscillating-at-half.md): the expected number of configurations is of order $\sqrt s$ when $n2^{-s}/s$ is within about $\sqrt{\ln s/s}$ of $2$ for an integer $s$, and tends to $0$ otherwise (there by Theorems 71 and 73, with the same critical value $2$). So its probability is near $0$ for almost all sizes and near $1$ at rare ones; in the terms of [classification.md](../classification.md) it is oscillating, with lower limit $0$ and upper limit $1$. What is new is that it was found through a 3-type and not by the classifier, and that it has 16 points. (The oscillating frames of [Corollary 94](094-no-limit-below-one.md) and Theorem 147 were not compared.)
- **The configuration is that of Theorem 210 with both blocks excluded; the frame is not.** With $w=r$, $S=D\cup\{r\}$ and $k=s+1$, the event $E_\tau$ is the event $D_\sigma$ of [Theorem 210](210-sixteen-frames-by-an-independent-set.md) with both $x_{00}$ and $x_{10}$ excluded and $\lambda=1$, $\alpha=0$, $g=0$. The remark there, that the exponent is then $1+\ln\theta-\theta\le0$ for every $\theta$, is true (with $\theta$ for $k=s+1$ it is the function $g$ here) but leaves out that the exponent is $0$ at $\theta=1$, where the factor $\sqrt s$ decides. The frame differs from the one that the recipe of Theorem 210 would give (ten points): the points seen by $w$ and the others that see $D$ are not kept apart; the big blocks are split by the small block they miss, because blocks of about $s/2$ points cannot be seen by every point; and the points with $c=0$, $e=0$, $b=0$ go to $Q_a$. $\mathcal F_2$ does not map onto that ten-point frame (referee's computation).
- **Small blocks.** As in Theorem 212 the smallest blocks ($u/4\approx s/2$ points) are too small to be seen by every point, so the frame has the points $z_a^m$; here the sizes are critical in a second way, since two small blocks together have about $s+\frac12\delta s$ points and must have more than $\log n\approx s+\log s$, so that no point misses both. The shift $\delta$ of Theorem 213 pays for both.
- **No smaller frame from this one.** Over all $2^{16}$ valuations $T_2$ occurs on $\mathcal F_2$ under exactly one, at $w$; and the coarsest congruence of $\mathcal F_2$ whose blocks respect that valuation is the trivial one (partition refinement from the two colour classes separates all sixteen points). So no proper p-morphic image of $\mathcal F_2$ realises $T_2$. In particular the seven-point class that realises $T_2$ (missing arrows 15 26 35 36 43 45 46 54 55 56 63 64 65 66; ALMOST_ABSENT by Theorem 209) is not an image of $\mathcal F_2$, and whether it is absent or oscillating stays open.
- **The rate** is slower than that of Theorem 213, because six pairs of small blocks must be large: the bounds of the proof give a probability of $0.27$ at $s=10^5$, $0.57$ at $10^6$, $0.86$ at $10^8$ (referee's evaluation).

## Check

- [`scripts/thm214_check.py`](../scripts/thm214_check.py) (standard library; a few seconds): the frame (16 points, 26 absent arrows, the central point); (a), and all $2^{16}$ valuations: $T_2$ occurs under exactly one of them, at $w$; Lemma 2 on 60 random graphs with a planted partition (46 points; a point of a big cluster that $w$ does not see is given an arrow from $D$, since otherwise the definitions put it into a set $U_a$): $E_\tau$ and $H_\tau$ hold and the blocks recomputed from the definitions are the planted ones; on 60 more with a few arrows among the outside points changed, $H_\tau$ holds exactly when the recomputed blocks are a partition; the sizes for $s=10^3,\dots,10^6$ (the bound for the six pairs of small blocks is below 1 only from about $s=10^5$). The second part changes only arrows among outside points, and the third uses $u=(2+\delta)s$ in place of the exact means. Nothing can be simulated at such sizes.
- Scratch programs: the partition refinement behind the remark "No smaller frame"; 338 congruences of $\mathcal F_2$ with at most eight blocks from random starting partitions, whose 86 classes of images the classifier calls anchor frames throughout (so none absent), none realising $T_2$.
- Checked by a second AI session, not reviewed by a person. Verdict: correct with corrections; no gap in (a) to (d). The corrections (made) were in the remarks: the first version called this "a new kind of oscillating frame", but the frames of Corollary 74 oscillate by the same mechanism; a broken link; the comparison with Theorem 210 overstated (the event is the same, the frame is not); the rate. The referee rebuilt the frame and the types (T_2 under one valuation of $2^{16}$, at $w$), went through all pairs of kinds of clusters, and computed the means of the six pairs of small sets with the exact $n^*_s$ (all exceed $s+\frac12\delta s-1$ by about 1). Its own programs: Lemma 2 on 32,000 perturbed planted graphs with arbitrary arrow changes (in all 5,862 with $E$ and $H$ the recomputed blocks are an $\mathcal F_2$-partition); 246 congruences with at most 8 blocks, none of whose quotients is absent or realises $T_2$. Not checked: the proofs of Theorems 207 to 213.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S214.S214a`, `S214b`, `S214_oscillating`, `S214d`, `lemma2` (`Maths/Statements/S214.lean`, `Maths/Random/S214*.lean`), at p = 1/2, the limit only; the step "fair coins given the sets and the values c" in (h2) made rigorous by a two-stage conditioning. **Not verified:** the rates and the remarks. No error found. Only the standard axioms; the Lean statement was read by the author.
