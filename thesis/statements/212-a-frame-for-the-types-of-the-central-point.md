# Theorem 212: A frame with 56 points that is not absent and realises the types $T_3$ and $T_4$

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. The analogue of [Theorem 208](208-a-frame-that-realises-t.md) for the types of [Theorem 211](211-the-types-of-the-central-point.md), along a set of sizes only. [Index and notation](README.md).*

Let $p=\frac12$; a random frame has $n$ points and each of the $n^2$ arrows independently with probability $\frac12$. Logarithms are to base 2. The types $T_3$, $T_4$, the triples $\sigma=(S,x_0,r)$, the event $D_\sigma$ and the number $Z$ of triples with $D_\sigma$ are those of Theorem 211. $\Lambda$ is the logic of the finite frames with a central point that are not absent ([Proposition 203](203-between-two-logics.md)).

**The frame $\mathcal F_x$.** Its points are

- $x_0$, $r$, $s_1$, $s_0$;
- eight *small* points $q_{ab}$ and $u_{ab}$, $a,b\in\{0,1\}$;
- 44 *big* points $z_{ab}^{\beta,m}$: $a,b\in\{0,1\}$, $\beta\in\{11,10,01\}$, and $m=\emptyset$ or, only for $\beta=11$, $m$ one of the eight small points.

The first index $a$ says whether the point has an arrow to $x_0$, the second whether it has one to $r$; $\beta$ says whether it has arrows to $s_1$ and to $s_0$; $m$ is the small point it has no arrow to. The arrows:

- $x_0\to r,s_1,s_0$ and all big points; no others (not to itself, not to a small point);
- $r\to$ all small and all big points; no others;
- $s_1\to x_0$, the four $q_{ab}$ and all big points; $s_0\to$ the four $q_{ab}$ and all big points; no others;
- $q_{ab}\to x_0$ iff $a=1$, $\to r$ iff $b=1$, to all small and all big points, not to $s_1,s_0$;
- $u_{ab}$: the same, and also $\to s_1,s_0$;
- $z_{ab}^{\beta,m}\to x_0$ iff $a=1$, $\to r$ iff $b=1$, $\to s_1,s_0$ according to $\beta$, to all small points except $m$, and to all big points.

The central point is $z_{11}^{11,\emptyset}$. There are 56 points, and 128 absent arrows among the 55 non-central ones.

**Theorem 212.** (a) The point $x_0$ of $\mathcal F_x$ has the type $T_3$ under the valuation true at $r,s_1,s_0$ and the four $u_{ab}$, and the type $T_4$ under the valuation true at $r$ and the four $u_{ab}$.

(b) Along the sizes $n_k=\lceil5.2\,k\,2^k\rceil$ the probability that a random frame has an $\mathcal F_x$-partition is at least $\frac1{64}-o(1)$. So $\mathcal F_x$ is not absent.

(c) Hence $\varphi_{T_3},\varphi_{T_4}\notin\Lambda$, in agreement with $\varphi_{T_3},\varphi_{T_4}\notin ML^{as}$ (Theorem 211). Of the four 3-types of $K_5$ that no frame with at most six points that is not absent realises (up to exchanging the colours), the three that random frames almost surely realise ($t$, $T_3$, $T_4$) are each realised on a finite frame that is not absent: on these test cases $ML^{as}$ and the logic of its finite frames do not differ.

Not shown: that $\mathcal F_x$ is present (a limit $1$ along all sizes).

## Proof of (a)

Under the first valuation: the big points and the $q_{ab}$ have the colour $0$ and arrows to the central point and to a point $u_{ab}$ (a big point misses at most one small point): type $g_0$; so has $x_0$ (arrows to $r$ and to the big points). $r$ and the $u_{ab}$ have the colour $1$ and arrows to $u_{11}$ and to the central point: $g_1$. $s_1,s_0$ have the colour $1$ and arrows only to $x_0$, the $q_{ab}$ and big points: $d_1$. The successors of $x_0$: $r$, with successors of the types $g_0,g_1$ only (2-type $B$); $s_1,s_0$, with successors of type $g_0$ only ($C$); the big points, each with the colour $0$ and arrows to $s_1$ or $s_0$ ($d_1$), to some $u_{ab}$ ($g_1$) and to the central point ($g_0$) ($A$). So $x_0$ has the type $(0,\{A,B,C\})=T_3$. Under the second valuation $s_1,s_0$ have the colour $0$ and the type $e_0$, and the same verification gives $A',B,C'$. **Q.E.D.**

## Proof of (b)

Let $n=n_k$. Then $u:=n2^{-k}\in[5.2k,5.2k+2^{-k}]$ and $n2^{-k-1}<2.6(k+1)$, so $k$ is the parameter of Theorems 207 and 211 for this $n$, with $\theta=u/k\to5.2$; by Theorem 211, $E[Z]\to\infty$ and $E[Z^2]\le(1+o(1))E[Z]^2$ ($f(5.2)>0.048$, $h(5.2)>0.65$).

**The blocks.** Fix a triple $\sigma=(S,x_0,r)$. Put $S_1=\{s\in S:s\to x_0\}$, $S_0=S\setminus S_1$. For $v\notin S\cup\{x_0,r\}$ let $c(v),a(v),b(v)\in\{0,1\}$ say whether $x_0\to v$, $v\to x_0$, $v\to r$; $\beta(v)\in\{11,10,01,00\}$ whether $v$ has an arrow into $S_1$ and into $S_0$; $e(v)$ whether $v$ receives an arrow from $S$. Put

- $Q_{ab}=\{v:c=0,\ \beta=00,\ a(v)=a,\ b(v)=b\}$;
- $U_{ab}=\{v:c=0,\ e=0,\ \beta\ne00,\ a(v)=a,\ b(v)=b\}$;
- for the other points $v$ let $m(v)$ be the set of the eight sets above that $v$ has no arrow into, and $Z_{ab}^{\beta,m}=\{v:a(v)=a,\ b(v)=b,\ \beta(v)=\beta,\ m(v)=\{m\}\}$, respectively $m(v)=\emptyset$.

On $D_\sigma$ no point with $c=1$ has $\beta=00$. Let $H_\sigma$ be the event:

- (p) $x_0\not\to x_0$, $r\not\to r$, $r\not\to x_0$;
- (s) $S_1,S_0\ne\emptyset$ and $x_0$ has an arrow into each;
- (h0) every point of the sets $U_{ab}$ has $\beta=11$;
- (h1) every point outside $S\cup\{x_0,r\}$ that is in none of the eight small sets has $|m(v)|\le1$, and $m(v)=\emptyset$ if $\beta(v)\ne11$; the points of the eight small sets and $r$ have an arrow into each of the eight small sets;
- (h2) every point has an arrow into each of the 44 sets $Z_{ab}^{\beta,m}$;
- (h3) every point of $S$ has an arrow into each $Q_{ab}$.

**Lemma 2.** *On $D_\sigma\cap H_\sigma$ the clusters $\{x_0\}$, $\{r\}$, $S_1$, $S_0$, $Q_{ab}$, $U_{ab}$, $Z_{ab}^{\beta,m}$ for the points $x_0,r,s_1,s_0,q_{ab},u_{ab},z_{ab}^{\beta,m}$ are an $\mathcal F_x$-partition.*

*Proof.* By (h1) the sets cover all points; they are non-empty by (s), (h1) for $r$, and (h2). *$x_0$:* arrow to $r$ ($X$), into $S_1,S_0$ (s), into the 44 big sets (h2); none to itself (p); none into $Q_{ab},U_{ab}$ ($c=0$ there). *$r$:* none to itself or $x_0$ (p), none into $S$ ($R$); into all small sets (h1) and big sets (h2). *$S_1$, $S_0$:* a point of $S$ has no arrow into $S$ ($A_S$), none to $r$ ($R$), none into $U_{ab}$ ($e=0$ there); it has one to $x_0$ iff it is in $S_1$; one into each $Q_{ab}$ (h3) and each big set (h2). *$Q_{ab}$:* arrows to $x_0$, $r$ by the indices; none into $S$ ($\beta=00$); into all small sets (h1) and big sets (h2). *$U_{ab}$:* the same, and arrows into $S_1$ and $S_0$ (h0). *$Z_{ab}^{\beta,m}$:* arrows to $x_0$, $r$, into $S_1$, $S_0$ by the indices; into every small set except $m$, by the definition of $m(v)$ and (h1); into all big sets (h2). These are the arrows of $\mathcal F_x$ and no others; $Z_{11}^{11,\emptyset}$ has arrows into every cluster and receives one from every point (h2). **Q.E.D.**

**$P(H_\sigma\mid D_\sigma)\to\frac18$.** Condition on $D_\sigma$ (the conditional law is in Theorem 211: for $v\notin S\cup\{r\}$ the arrow $x_0\to v$ and the arrows from $v$ into $S$ are uniform on the $2^{k+1}-1$ combinations other than "$x_0\to v$ and none into $S$", independently for different $v$; all other arrows that are not fixed are independent fair coins, among them those from $S$ to $x_0$, from and to $r$ outside $S$, from $S$ to the outside, and all arrows to $x_0$).

- *(p)* has the probability $\frac{2^k}{2^{k+1}-1}\cdot\frac14\to\frac18$ (for $v=x_0$: the combinations without the loop). The rest is shown to have conditional probability tending to $1$; the events below do not involve the three arrows of (p), except that (s) is considered given $x_0\not\to x_0$, where the arrows from $x_0$ into $S$ are fair coins.
- *(s) and the sizes of $S_1,S_0$.* $|S_1|$ is binomial with $k$ trials and probability $\frac12$: $0.46k\le|S_1|\le0.54k$ outside an event of probability $2e^{-0.0032k}$ (Hoeffding), and then $x_0$ misses $S_1$ or $S_0$ with probability at most $2\cdot2^{-0.46k}$.
- *The small sets.* For $v\notin S\cup\{x_0,r\}$: $P(v\in Q_{ab})=\frac14\cdot\frac1{2^{k+1}-1}$, and $P(v\in U_{ab})=\frac14\cdot2^{-k}\cdot\frac{2^k-1}{2^{k+1}-1}$ (the arrows from $S$ to $v$ are fair coins, independent of the rest), independently for different $v$. Both are $(1+o(1))2^{-k-3}$, so each of the eight sizes is binomial with mean $(1+o(1))\,0.65k$, and for each of the eight sets it lies in $[0.55k,0.75k]$ outside an event of probability $e^{-0.0076k}+e^{-0.0050k}$ (Chernoff, $\delta=0.153$). Call this and the bounds for $|S_1|$ *the sizes*.
- *(h0).* Given the sizes of $S_1,S_0$, a point with $c=0$, $e=0$ has $\beta\in\{10,01\}$ with probability at most $2\cdot2^{-0.46k}\cdot2^{-k}$; the expected number is at most $2u2^{-0.46k}\to0$.
- *(h1).* The eight small sets are determined by the arrows with an end in $S\cup\{x_0,r\}$; the arrows among the points outside $S\cup\{x_0,r\}$, and from $r$ to them, are fair coins independent of these. Given the sizes: a point has no arrow into two given small sets with probability at most $2^{-1.1k}$, so some point has $|m(v)|\ge2$ with probability at most $28n2^{-1.1k}=28u2^{-0.1k}$. A point with $\beta\in\{10,01\}$ (probability at most $2\cdot2^{-0.46k}$) has no arrow into a given small set with probability at most $2^{-0.55k}$, independently: expected number at most $16n2^{-1.01k}=16u2^{-0.01k}$. The at most $6k+1$ points of the small sets and $r$: at most $8(6k+1)2^{-0.55k}$.
- *(h2).* Given the small sets and the sizes: a point $v$ outside the small sets with given $a,b$ has $\beta=11$ with probability at least $\frac12$ and then $m(v)=\{m\}$ with probability at least $\frac122^{-0.75k}$, or $m(v)=\emptyset$ with probability at least $\frac12$; and $\beta=10$ (or $01$) and $m(v)=\emptyset$ with probability at least $\frac142^{-0.54k}$; independently for different $v$. So each of the 44 sets has at least $N:=n2^{-0.75k}/40\ge2^{0.25k}$ points with $c=1$, outside an event of probability $44e^{-N/40}$ (the probability per point is at least $2^{-0.75k}/32$, so the mean is at least $1.2N$; Chernoff) ($c$ is a fair coin given $\beta\ne00$, independent of $a,b,\beta,m$; a point with $c=1$ is in no small set). The arrows from a point $w\notin S\cup\{x_0\}$ to the points of a big set are fair coins given all the sets (an arrow $w\to v$ enters the definition of the sets only if $v$ is in a small set): $w$ misses a big set with probability at most $2^{-N}$. A point $s\in S$: its arrows to the points $v$ with $c(v)=1$ are fair coins given the sets and the values $c(v)$ (for these $e(v)$ does not enter): at most $2^{-N}$. The point $x_0$: it has arrows to the points with $c=1$. So (h2) fails with probability at most $44e^{-N/40}+44n2^{-N}$.
- *(h3).* The sets $Q_{ab}$ do not depend on the arrows from $S$: at most $4k2^{-0.55k}$.

All these bounds tend to $0$, so $P(H_\sigma\mid D_\sigma)=\frac18+o(1)$.

**Conclusion.** Let $Z^*\le Z$ be the number of triples with $D_\sigma\cap H_\sigma$. Then $P(Z^*>0)\ge E[Z^*]^2/E[Z^{*2}]\ge E[Z]^2P(H_\sigma\mid D_\sigma)^2/E[Z^2]\to\frac1{64}$, and by Lemma 2 a frame with $Z^*>0$ has an $\mathcal F_x$-partition. A frame is absent if the probability of a partition tends to $0$; so $\mathcal F_x$ is not absent. **Q.E.D. (b)**

## Proof of (c)

$\mathcal F_x$ has a central point and is not absent, so it is one of the frames of $\Lambda$; $\varphi_{T_3}$ and $\varphi_{T_4}$ fail at $x_0$ by (a). For $t$ see Theorem 208(c). **Q.E.D.**

## Remarks

- **Why 56 points, and why only some sizes.** In Theorem 208 the independent set $S$ is one cluster apart from the point $w$, because $w$ lies in $S$ and the arrows between $w$ and the rest of $S$ are absent at no extra cost. Here $x_0$ and $r$ are outside $S$. Prescribing the arrows from $S$ to $x_0$ would cost $2^{-k}$, and the exponent of the first moment would become that of the critical type $T_2$ ($g(\theta)\le0$, [Theorem 209](209-a-critical-type.md); the first moment itself is larger by a factor of order $k$); so $S$ falls into two clusters. And the points outside are sorted by their arrows to $x_0$ and to $r$ as well, so the smallest blocks have $u/8$ points on average instead of $u/2$; since $u<5.36k$ is needed for the first moment ($f(\theta)=1+\ln\theta-\theta/2$ has its zero at $5.357$), they have fewer than $0.67k<\log n$ points, and some points have no arrow into one of them. The frame therefore has the points $z^{11,m}$. For the sizes $n_k$ a small block has between $0.55k$ and $0.75k$ points: more than $k/2$, so no point misses two of them, and none misses one and one of $S_1$, $S_0$ as well. Where $u/8$ is near $k/2$ (that is, $\theta$ near $4$) or below it, points that miss two small blocks appear, in numbers that are neither large nor zero at the threshold; a frame for all sizes would have to deal with this, and we do not know whether $\mathcal F_x$, or any frame that realises $T_3$, is present.
- **The constant $\frac1{64}$** comes from the three arrows of (p), which are free in $D_\sigma$, and the Cauchy-Schwarz step. Putting them into the event that is counted should give a limit $1$ along $n_k$ (the proof of Theorem 211 with three more prescribed arrows); this is not needed for (b) and was not done. The margins are small ($f(5.2)=0.049$; exponents $0.0032k$ and $0.01k$), so (b) is a statement about very large $n$ only.
- **For the finite frame property.** Together with Theorem 208 this removes the last candidates among the 3-types of $K_5$: a formula of depth 3 with one variable that fails with probability bounded away from $0$ and holds on all finite frames of $ML^{as}$ would have to come from a 3-type that is consistent with $ML^r\oplus\kappa$ through another frame than $K_5$. The fourth type $T_2$ is of another kind: by the corollary of Theorem 209 no present frame realises it; its formula is outside $ML^{as}$ too ([Theorem 213](213-the-critical-type-at-the-critical-sizes.md)), and a frame with 16 points that is not absent realises it ([Theorem 214](214-an-oscillating-frame-for-the-critical-type.md); that frame oscillates).
- **The second valuation is not a new frame.** $T_3$ and $T_4$ come from the same configuration, as in Theorem 211.

## Check

- [`scripts/thm212_check.py`](../scripts/thm212_check.py) (standard library): the frame from its definition (56 points, 128 absent arrows, the central point); (a) with the types computed from the definition ($T_3$ at $x_0$ and at no other point under that valuation); Lemma 2 on 40 random graphs with a planted partition (164 points: three for each cluster other than $x_0$, $r$): $D_\sigma$ and $H_\sigma$ hold and the blocks recomputed from the definitions of the proof are the planted ones (in the planted graphs a point of a big cluster that $x_0$ does not see is given an arrow from $S$, since otherwise the definitions put it into a set $U_{ab}$; Lemma 2 is a sufficient condition only); on 40 more with a few arrows among the outside points changed, $H_\sigma$ holds exactly when the recomputed blocks are a partition. The limit in (b) cannot be simulated ($k$ would have to be in the hundreds). The constants.
- Scratch program (partition refinement in Python, the classifier in Java; not kept): 913 congruences of $\mathcal F_x$ with at most eight blocks, found from random starting partitions, give 211 classes of images with 2 to 8 points; the classifier calls none of them absent, oscillating or almost absent (all present, except two with eight points that it leaves open), and none realises $t$, $T_2$, $T_3$ or $T_4$. So the classifier does not contradict (b).
- Checked by a second AI session, not reviewed by a person. Verdict: correct with corrections of constants and wording (made); no gap in (a), Lemma 2, $P(H\mid D)\to\frac18$, the conclusion or (c). The referee rebuilt the frame (56 points, 128 absent arrows) and the types, confirmed that $k$ is the parameter of Theorem 211 at the sizes $n_k$, went through all pairs of kinds of clusters in Lemma 2 and every item of the conditional probability (the membership probabilities of the small sets are exact; the union bounds "given the sizes" are sound). Its own programs: 600 graphs with a planted partition, cluster sizes 1 to 3 and up to five arbitrary arrows changed, also at $S$, $x_0$, $r$: in the 248 cases with $D$ and $H$ the recomputed blocks are an $\mathcal F_x$-partition and equal the planted ones, and no case with $D$, a complete labelling and $H$ false had a partition; 287 quotients of $\mathcal F_x$ with at most 8 points by partition refinement: the classifier calls none absent, oscillating or almost absent (one with 8 points is open). Not rechecked: the count of four types.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S212.S212a_T3`, `S212a_T4`, `S212b`, `S212b_not_absent`, `S212c_T3`, `S212c_T4`, `lemma2` (`Maths/Statements/S212.lean`, `Maths/Random/S212*.lean`), at p = 1/2, with the constant 1/16640 instead of 1/64 for all large k (no explicit threshold); every margin of the proof holds, including κ + L ≥ 1.01k. No error found. Only the standard axioms; the Lean statement was read by the author.
