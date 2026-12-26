# Theorem 230: Frames that realise $\tau_2$ and are not absent; $\tau_2$ is not a counterexample to the finite frame property

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. The frames read off from the configuration of [Theorem 229](229-the-bounded-type-is-realised-with-positive-probability.md), as $\mathcal F_2$ of [Theorem 214](214-an-oscillating-frame-for-the-critical-type.md) was read off from Theorem 213, with the bulk sorted by the small classes it misses, as in [Theorem 224](224-frames-for-the-realisation-criterion.md). Not reviewed by a person. [Index and notation](README.md).*

Let $p=\frac12$, logarithms to base 2, types as in [Proposition 219](219-the-three-types-with-one-variable.md), and $\tau_2=(0,\{A,(0,\{g_0\})\})$ with $A=(0,\{g_0,d_1,e_0\})$ (Theorems 228 and 229). Index the four pairs $(\alpha,\beta)\in\{0,1\}^2$ by $\{0,1,2,3\}$. A *borderline pair* is a pair $(M_D,M_E)$ of subsets of $\{0,1,2,3\}$ with $|M_D|+|M_E|=4$ and $|M_D|,|M_E|\le3$; there are 68, in 34 complementary pairs $M$, $M^c=(\{0,1,2,3\}\setminus M_D,\{0,1,2,3\}\setminus M_E)$. A *sign pattern* $\sigma$ assigns to each borderline pair a value in $\{0,1\}$, with $\sigma(M^c)=1-\sigma(M)$; that is, it chooses one member of each complementary pair.

**The frames $\mathcal F_\sigma$.** The points are:
- $\hat r$ and $\hat y$;
- $\hat D_{\alpha\beta}$ and $\hat E_{\alpha\beta}$ for $(\alpha,\beta)\in\{0,1\}^2$;
- $\hat T_{c,\alpha,\beta,M_D,M_E}$ for $c,\alpha,\beta\in\{0,1\}$ and $M_D,M_E\subseteq\{0,1,2,3\}$ with $|M_D|\le3$, $|M_E|\le3$, and either $|M_D|+|M_E|\le3$, or $(M_D,M_E)$ borderline with $\sigma(M_D,M_E)=1$.

The arrows are the following, and no others:
- $\hat r\to\hat y$, and $\hat r\to\hat T_{1,\dots}$;
- $\hat y\to$ every $\hat T$;
- $\hat D_{\alpha\beta}$ and $\hat E_{\alpha\beta}$: arrows to $\hat r$ iff $\alpha=1$ and to $\hat y$ iff $\beta=1$, and arrows to every $\hat E$ and every $\hat T$;
- $\hat T_{c,\alpha,\beta,M_D,M_E}$: arrows to $\hat r$ iff $\alpha=1$, to $\hat y$ iff $\beta=1$, to $\hat D_i$ iff $i\notin M_D$, to $\hat E_i$ iff $i\notin M_E$, and to every $\hat T$.

The valuation is true exactly at the $\hat D_{\alpha\beta}$.

**Theorem 230.** (a) For every $\sigma$, $\mathcal F_\sigma$ has a central point, and $\hat r$ has the type $\tau_2$.

(b) Let $n^*_k=\lceil2k2^k\rceil$. Then
$$\liminf_k\,P\big(\mathcal G_{n^*_k}\text{ has an }\mathcal F_\sigma\text{-partition for some }\sigma\big)\ \ge\ \min_{0.11\le a\le0.22}R(a)=0.0098\ldots,$$
where
$$R(a)=\frac{N(a)^2}{S_0(a)+S_0(a)^2},\qquad N(a)=\frac1{4\pi}\sum_{j\ge0}a2^{-j}e^{-4a2^{-j}},\qquad S_0(a)=\frac a{2\pi}.$$

(c) Consequently, for some sign pattern $\sigma$ the frame $\mathcal F_\sigma$ is not absent: its partition probability has upper limit at least $0.0098/N_\Sigma>0$, with $N_\Sigma\le2^{34}$ the number of sign patterns that can occur (see the proof). It is not present (corollary of Theorem 228), so it oscillates. Hence $\neg\hat\tau_2\notin\Lambda$: $\tau_2$ is realised by a frame that is not absent, so it is not a counterexample to the finite frame property ([Proposition 218](218-the-finite-frame-property-type-by-type.md)). For the formula $\neg\hat\tau_2$, $ML^{as}$ and $\Lambda$ agree: it lies in neither.

## Proof of (a)

The point $\hat T_{1,1,1,\emptyset,\emptyset}$ is central. It has arrows to $\hat r$, $\hat y$, every $\hat D$, every $\hat E$ and every $\hat T$, including itself. Every point has an arrow to it: $\hat r$ because $c=1$, and $\hat y$, the $\hat D$, the $\hat E$ and the $\hat T$ because they see every $\hat T$.

Types under the valuation:
- The $\hat D$ have the colour 1 and see only the $\hat E$, the $\hat T$, and possibly $\hat r,\hat y$, all of colour 0: type $d_1$.
- The $\hat E$, $\hat r$ and $\hat y$ have the colour 0 and see no $\hat D$: type $e_0$.
- A $\hat T$ has the colour 0, sees a $\hat D$ (as $|M_D|\le3$) and a $\hat T$: type $g_0$.

The successors of $\hat r$ are $\hat y$ and the $\hat T_{1,\dots}$. $\hat y$ sees only the $\hat T$, so its 2-type is $(0,\{g_0\})$. A $\hat T_{1,\dots}$ sees a $\hat D$ ($d_1$), an $\hat E$ ($e_0$, as $|M_E|\le3$) and the $\hat T$ ($g_0$), so its 2-type is $A$. Both kinds occur, and $\hat r$ has the colour 0. **Q.E.D.**

## Proof of (b)

Let $n=n^*_k$ and $u=n2^{-k}$. Let $m_0=\lceil\log(n/0.22)\rceil$, so $a_0=n2^{-m_0}\in(0.11,0.22]$. Use the triples $\tau=(D,r,y)$ and the conditions (C1)–(C4), (W) of Theorem 229 with this $m_0$. The proof of Lemma 3 there uses only $m_0\ge\log n-O(1)$, so it applies; Lemma 2 holds for $a<2$. For a triple, put $E^-=E\setminus\{r,y\}$ and split by the arrows to $r$ and to $y$:
$$D_{\alpha\beta}=\{d\in D:[d\to r]=\alpha,[d\to y]=\beta\},\qquad E_{\alpha\beta}=\{v\in E^-:[v\to r]=\alpha,[v\to y]=\beta\}.$$
For $v\in T=V\setminus(D\cup E)$, let $c=[r\to v]$, $\alpha=[v\to r]$, $\beta=[v\to y]$, $M_D(v)$ the set of the $D$-classes $v$ has no arrow into, and $M_E(v)$ likewise for the $E$-classes. Let $T_{c,\alpha,\beta,M_D,M_E}$ be the set of the $v$ with these values. Since $v\in T$ has an arrow into $D$, $|M_D(v)|\le3$. For $M=(M_D,M_E)$ write
$$s(M)=\sum_{i\in M_D}|D_i|+\sum_{i\in M_E}|E_i|.$$

Consider the following *shape* conditions on a triple:
- (S0) $|E|\le\log n+\log k$, that is, $a=n2^{-|E|}\ge1/k$;
- (S1) $r$ has no arrow into $E^-$;
- (S3) every $v\in T$ has an arrow into $E^-$;
- (S4) $|s(M)-\log n|\ge2\log k$ for every borderline $M$;
- (S5) every class $T_{c,\alpha,\beta,M}$ with $|M_D|+|M_E|\le3$, or with $M$ borderline and $s(M)<\log n$, has more than $2\log n$ points. Every other class $T_{c,\alpha,\beta,M}$ is empty. All eight classes $D_{\alpha\beta},E_{\alpha\beta}$ have at least $k/5$ points;
- (S6) $y$, every point of $D$ and every point of $E^-$ has an arrow into every nonempty class $T_{c,\alpha,\beta,M}$. Every point of $D\cup E^-$ has an arrow into every $E_{\alpha\beta}$. Every point of $T$ has an arrow into every nonempty $T$-class.

Let $\sigma_\tau(M)=1$ iff $s(M)<\log n$.

**Lemma 1.** *If $\tau$ satisfies (C1)–(C4), (W), (S0), (S1), (S3), (S4), (S5) and (S6), then the clusters $\{r\}\mapsto\hat r$, $\{y\}\mapsto\hat y$, $D_{\alpha\beta}\mapsto\hat D_{\alpha\beta}$, $E_{\alpha\beta}\mapsto\hat E_{\alpha\beta}$ and $T_{c,\alpha,\beta,M}\mapsto\hat T_{c,\alpha,\beta,M}$ form an $\mathcal F_{\sigma_\tau}$-partition.*

*Proof.* (S1) and (C3) make $\{v\in E:r\to v\}=\{y\}$, so the clusters partition $V$. By (S3), no $T$-class has $|M_E|=4$. By (S5), the nonempty $T$-classes are exactly those of $\mathcal F_{\sigma_\tau}$, and the $D$- and $E$-classes are nonempty. So the map is onto. For each pair of clusters $X,Y$ we need: if $\hat X\to\hat Y$, every point of $X$ has an arrow into $Y$; otherwise no point of $X$ has one.
- From $\{r\}$: to $y$ by (C3); to $T_{c,\dots}$ iff $c=1$, by definition; no arrow to $r$, $D$ (C2) or $E^-$ (S1).
- From $\{y\}$: none to $D$ (C2), none to $E\ni r,y$ (C3), and to every $T$-class by (S6).
- From $D_{\alpha\beta}$: to $r$ iff $\alpha$ and to $y$ iff $\beta$, by definition; none to $D$ (C1); to every $E$- and $T$-class by (S6).
- From $E_{\alpha\beta}$: the same, with "none to $D$" by the definition of $E$.
- From $T_{c,\alpha,\beta,M}$: to $r$, $y$, the $D$-classes and the $E$-classes as its label says, by definition; to every $T$-class by (S6). **Q.E.D.**

So it suffices to show that with probability at least $R(a_0)-o(1)$ some triple satisfies all the conditions. Let $Z_{\rm all}$ be the number of such triples. Then $Z_{\rm all}\le Y_0$, so $E[Z_{\rm all}^2]\le E[Y_0^2]\le E[Y_0]+(1+o(1))E[Y_0]^2+o(1)$ by Theorem 229, Lemma 3.

*The first moment.* Condition on (C1)–(C4), (W) and the patterns.
- The arrows from points of $T$ into $E^-$ are then fair coins. So (S3) has probability $(1-2^{-(m-2)})^{|T|}$, and $P(\text{(C1)–(C4)},(W),(S3))=\sum_{m\ge m_0}e_{k,m}\beta_m^{-(n-k-m)}(1-2^{2-m})^{n-k-m}$. As in Lemma 2 of Theorem 229, this is $N(a_0)+o(1)$: the factor is $e^{-4a}(1+o(1))$. (S3) implies (C5).
- The other conditions hold with conditional probability $1-o(1)$ given these:
  - *(S0):* it removes the terms with $a<1/k$, which sum to $O(1/k)$ (Theorem 229, Lemma 2).
  - *(S1):* given (C4), each $v\in E^-$ has $r\to v$ with probability at most $2^{-m}$, so the failure probability is at most $m2^{-m}$.
  - *(S4):* the arrows from $D$ and from $E^-$ to $r$ and $y$ are fair coins, and not constrained by (C1)–(C4), (W) or (S3), apart from the arrows from points $v$ with $r\to v$, which (S1) excludes. So $(|D_i|)_i$ and $(|E_i|)_i$ are independent multinomials with $k$ and $m-2$ trials and probabilities $\frac14$. For a borderline $M$ the variance of $s(M)$ is at least $3k/16$. By the local limit theorem, the probability that $s(M)$ falls in an interval of length $4\log k$ is $O(\log k/\sqrt k)$; take the union over the 68 pairs.
  - *(S5):* given the part sizes and (S4), a class $T_{c,\alpha,\beta,M}$ has a binomial number of points with mean between $2^{\log n-s(M)-3}\cdot0.9$ and $2^{\log n-s(M)-3}$. The true factor is $1-O(2^{-k/5})$: it comes from the other classes that must be hit, and from the division by $1-2^{-k}$ and by $1-2^{2-m}$. ((S3) is imposed on all of $T$ and implies (C5), so the classes with $c=1$ get no extra conditioning.)
    - If $|M_D|+|M_E|\le3$, then $s(M)\le\frac34\log n+O(\sqrt{k\log k})$ with probability $1-o(1)$, so the mean is at least $n^{1/5}$.
    - If $|M_D|+|M_E|\ge5$, then $s(M)\ge\frac54k-O(\sqrt{k\log k})$, so the mean tends to 0.
    - If $M$ is borderline, (S4) gives a mean at least $k^2/8\cdot0.9$ or at most $1/(8k^2)$. (By (S0), $m=\log n+O(\log k)$, which the first two cases also use.)

    By Chernoff and a union bound over the at most $2^{11}$ classes, (S5) fails with probability $o(1)$; the $D$- and $E$-classes are similar.
  - *(S6):* given everything so far, the arrows into the $T$-classes from $y$, $D$, $E^-$ and $T$ are fair coins, and so are the arrows into the $E$-classes from $D$ and from $E^-$ (by (S1), (C4) does not constrain them). A class of more than $2\log n$ points is missed by a given point with probability below $n^{-2}$. An $E$-class has at least $k/5$ points, and there are fewer than $3k$ points in $D\cup E^-$.

So $E[Z_{\rm all}]=N(a_0)-o(1)$, and $P(Z_{\rm all}>0)\ge E[Z_{\rm all}]^2/E[Y_0^2]\ge R(a_0)-o(1)$, with $E[Y_0]=S_0(a_0)+o(1)$ (Theorem 229, Lemma 2). **Q.E.D.**

## Proof of (c)

$\sigma_\tau$ is determined by the signs of the 68 numbers $s(M)-\log n$, and it is a sign pattern: $s(M)+s(M^c)=k+m-2=2\log n-\log k-\log a-3+o(1)$, which for $1/k\le a\le0.22$ (by (S0) and (W)) lies in $[2\log n-\log k-0.82,\,2\log n-3]$. With (S4), $s(M)<\log n-2\log k$ forces $s(M^c)>\log n+\log k-0.82$, and $s(M)>\log n+2\log k$ forces $s(M^c)<\log n-2\log k-3$. So exactly one of $M,M^c$ has $s<\log n$, and $N_\Sigma\le2^{34}$. By (b), for each large $k$ some $\sigma$ has partition probability at least $(0.0098-o(1))/N_\Sigma$. Since there are finitely many $\sigma$, one of them does so for infinitely many $k$. By the corollary of Theorem 228, every frame that realises $\tau_2$ has partition probability tending to 0 along $\lceil2\sqrt2\,k2^k\rceil$. So that $\mathcal F_\sigma$ is neither present nor absent. $\mathcal F_\sigma$ is a finite frame with a central point that is not absent, and by (a) it refutes $\neg\hat\tau_2$. So $\neg\hat\tau_2\notin\Lambda$ by the definition of $\Lambda$ ([Proposition 203](203-between-two-logics.md)), and $\tau_2$ is realised by a frame that is not absent ([Proposition 218](218-the-finite-frame-property-type-by-type.md)). **Q.E.D.**

## Remarks

- **Size.** Each $\mathcal F_\sigma$ has 1,026 points: 10 for $\hat r,\hat y$ and the $D$- and $E$-classes, and $8\cdot(93+34)$ $T$-classes, since a sign pattern picks exactly one member of each of the 34 complementary pairs. ((a) holds for any assignment of the 68 values, which would give between 754 and 1,298 points.)
- **Which $\sigma$.** Sampling the Gaussian limit of $(x,y)$ 3,000 times gives 2,843 distinct patterns, so the bound $0.0098/N_\Sigma$ is extremely small, and which $\mathcal F_\sigma$ works depends on $k$. All of them realise $\tau_2$ and have the same shape. Read as a statement about the finite frame property, (c) says only that one of these explicit finite frames is not absent.
- **Slow convergence.** (S4) holds with probability $1-O(\log k/\sqrt k)$. Sampling the part sizes gives a failure probability of about $1.0$, $1.0$, $0.92$, $0.27$ and $0.05$ at $k=10^3$, $10^4$, $10^6$, $10^8$ and $10^{10}$. So the theorem describes sizes far beyond any computation, like Theorems 213 and 224.
- **Why the bulk must be sorted.** $r$ and $y$ are almost surely the only points of their 2-types in the configuration, so in any partition realising $\tau_2$ they form singleton clusters, and every cluster splits by its arrows to them. That splits $D$ and $E^-$ into four classes each, of about $k/4$ points. The bulk misses such a class with probability about $2^{-k/4}$, so it must be sorted by the classes it misses, and the pairs that miss four classes in all have expected size near the threshold. The fluctuations of the class sizes, of order $\sqrt k$, decide which of those exist: this is the genericity of Theorem 224, here supplied by the random part sizes.

## Check

- [`scripts/thm230_check.py`](../scripts/thm230_check.py) (standard library, about 20 seconds).
  - The frames $\mathcal F_\sigma$ for 40 sign patterns drawn from the Gaussian limit: in all of them $\hat r$ has the type $\tau_2$ (computed from the definitions) and there is a central point.
  - The number of distinct patterns in 3,000 samples.
  - The failure probability of (S4) at $k=10^3$ to $10^{10}$.
  - The constant $0.0098$, and the exact first moments at $n^*_k$: the bound $E[Z_{\rm all}]^2/(E[Y_0]+E[Y_0]^2)$ is $0.0070$, $0.0096$ and $0.0103$ at $k=100,400,800$, where (S4) is not yet in force.
- Nothing can be simulated at these sizes.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with minor corrections (made): the condition (S0) $a\ge1/k$, which the size estimates and the complement argument need (it costs $O(1/k)$); the complement argument by the exact identity $s(M)+s(M^c)=k+m-2$; a sign pattern defined as a choice from each of the 34 complementary pairs (so that the frames have 1,026 points); the threshold of the slow-convergence numbers ($2\log k$, as in (S4)); the wording of (S5), (S6) and of the conclusion from Proposition 203. The referee computed the types with its own code for three patterns (all-0, all-1, random), and tested Lemma 1 by blowing every cluster of $\mathcal F_\sigma$ up to 2 or 3 points with random arrows wherever $\mathcal F_\sigma$ has an arrow and recomputing every class label from the definitions; it checked every pair of cluster kinds and every probability step by hand, and reran the script.
- *Lean: verified for a larger family of frames (21 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S230.S230a`, `S230a_book`, `S230b`, `S230c`, `S230_notMem_Lam` (`Maths/Statements/S230.lean`, `Maths/Random/S230*.lean`), at p = 1/2: every admissible frame (the 𝓕_σ here among them) realises τ₂; one admissible frame is not absent, with the constant e^(−36)/64, so ¬τ̂₂ ∉ Λ. **Not verified:** that this frame is an 𝓕_σ with 1,026 points (the sign-pattern argument of (S5)), the constant 0.0098. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the book's frames verified (26 December 2026)* (`Maths/Statements/S230SigmaFrame.lean`, `Maths/Random/S230SigmaCond.lean`, `Maths/Random/S230SigmaLim.lean`, `Maths/Statements/S230Sigma.lean`; theorems `S230sg`, `S230sg_card`): for some sign pattern σ the frame 𝓕_σ, with exactly 1,026 points, realises τ₂ at r̂ and is neither absent nor present at p = 1/2, with the constant e^{−36}/64 and k ≥ 2^64. Not verified: the constant 0.0098 (it rests on the sharp moments of Theorem 229); a numerical recomputation agrees with it. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
