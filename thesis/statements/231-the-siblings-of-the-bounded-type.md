# Theorem 231: The two siblings of $\tau_2$: realised with probability at least $0.0725$ inside the window, and by frames that are not absent

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. Theorems [229](229-the-bounded-type-is-realised-with-positive-probability.md) and [230](230-frames-that-realise-the-bounded-type.md) for the other two types of [Theorem 228](228-three-types-with-a-bounded-first-moment.md). The frames need a second level of sorting. Not reviewed by a person. [Index and notation](README.md).*

Let $p=\frac12$, logarithms to base 2, types as in [Proposition 219](219-the-three-types-with-one-variable.md), $A=(0,\{g_0,d_1,e_0\})$, and

$$\tau_2'=(0,\{A,(1,\{g_0\})\}),\qquad\tau_2''=(1,\{A,(0,\{g_0\})\}).$$

By Theorem 228(a) a point $r$ of one of these types comes with an independent set $D$ (the colour-1 points) and a point $y$ such that:
- for $\tau_2'$: $y\in D$, $r\notin D\cup E$;
- for $\tau_2''$: $r\in D$, $y\in E$.

So one of $r,y$ lies in $D$; call it $d^*$. The other lies outside $D$; call it $o^*$. Let $n^*_k=\lceil2k2^k\rceil$, and let $S_1,S_0$ be as in Theorem 229.

**Theorem 231.** For $\tau\in\{\tau_2',\tau_2''\}$:

(a) $\liminf_kp_{n^*_k}(\tau)\ge\min_{1\le a\le2}S_1(a)^2/(S_0(a)+S_0(a)^2)=0.0725\ldots$ So $\neg\hat\tau\in ML^d\setminus ML^{as}$, and $P_n(\neg\hat\tau)$ has no limit.

(b) There are finite frames $\mathcal H^\tau_\sigma$ (below; $82+8\cdot\#\{\text{keys with }\sigma=1\}$ points, so 82 to 290) with a central point, on which $\hat r$ has the type $\tau$. Along $n^*_k$ the probability that $\mathcal G_n$ has an $\mathcal H^\tau_\sigma$-partition for some $\sigma$ has lower limit at least $c_\tau$, with $c_{\tau_2'}=0.0402$ and $c_{\tau_2''}=0.0213$. So some $\mathcal H^\tau_\sigma$ is not absent. It is not present (corollary of Theorem 228), so it oscillates. Hence $\neg\hat\tau\notin\Lambda$: neither sibling is a counterexample to the finite frame property.

With Theorems 229 and 230, all three types of Theorem 228 are realised by frames that are not absent. Their formulae lie in $ML^d\setminus ML^{as}$, and in no case do $ML^{as}$ and $\Lambda$ differ.

## The configurations

For $\tau_2'$ a triple is $(D,r,y)$ with $|D|=k$, $y\in D$ and $r\notin D$. Let $E$ be the set of the points outside $D$ with no arrow into $D$, and $T=V\setminus(D\cup E)$. The conditions are:
- (C1) no arrow inside $D$;
- (C2$'$) $r\to y$ and $r\not\to r$;
- (C3$'$) $y$ and $r$ have no arrow into $E$;
- (C4$'$) every $d\in D\setminus\{y\}$ with $r\to d$ has no arrow into $E$;
- (W) $m_0\le|E|\le3k$;
- (C5$'$) every $v\in T\setminus\{r\}$ with $r\to v$ has an arrow into $E$.

(Note that $r\in T$, since $r\to y\in D$.) The expected number of triples with (C1)–(C5$'$) and $|E|=m$ is $e^{\tau_2'}_{k,m}$ of Theorem 228(b).

For $\tau_2''$ a triple is $(D,r,y)$ with $r\in D$ and $y\notin D$. The conditions are:
- (C1) no arrow inside $D$;
- (C2$''$) $y$ has no arrow into $D$ (so $y\in E$), and $r\to y$;
- (C3$''$) $y$ has no arrow into $E$;
- (C4$''$) every $v\in E\setminus\{y\}$ with $r\to v$ has no arrow into $E$;
- (W);
- (C5$''$) every $v\in T$ with $r\to v$ has an arrow into $E$.

The expected number is $e^{\tau_2''}_{k,m}$.

In both cases, with $a=n2^{-m}$, $e_{k,m}=(1+o(1))\,ae^{-a/2}/4\pi$ and $e_{k,m}\beta_m^{-(\cdot)}=(1+o(1))\,a/4\pi$, uniformly for $k^{-1}\le a<2$. This is the computation of Theorem 229, Lemma 2. Without the factor $\beta_m^{(\cdot)}$ the term is $(1+o(1))\frac{u^ke^{-u}}{k!}\,w\,c\,\frac{(u/4)^j}{j!}$, with $(w,c,j)=(2ku,\frac14,m)$ for $\tau_2'$ and $(ku,\frac14,m-1)$ for $\tau_2''$. At $u=2k$, Stirling gives $\frac{u^ke^{-u}}{k!}\frac{(u/4)^j}{j!}=(1+o(1))\frac{2^{-(j-k)}}{2\pi k}$, with $2^{-(j-k)}=a/2k$ for $\tau_2'$ and $a/k$ for $\tau_2''$. So the term is $k^2\cdot\frac a{2k}\cdot\frac1{2\pi k}$, respectively $\frac{k^2}2\cdot\frac ak\cdot\frac1{2\pi k}$, which is $a/4\pi$ in both cases. The check script computes the ratio to $ae^{-a/2}/4\pi$: $0.92$ to $0.96$ at $k=800$, rising.

Under the valuation true on $D$, (C1)–(C5) together with (G), "every point has an arrow into $T\setminus\{r\}$", give $r$ the type. (This is Lemma 1 of Theorem 229, with the changes forced by the position of $d^*$.)
- For $\tau_2'$: $y$ and the successors of $r$ in $D$ see only $T$, so their 2-type is $(1,\{g_0\})$. $r$ itself has the 1-type $g_0$, since it sees $y$ and $T$. The successors of $r$ in $T$ have the 2-type $A$. $r$ has no successor in $E$.
- For $\tau_2''$: $r\in D$ has the colour 1. $y$ and its companions see only $T$, so their 2-type is $(0,\{g_0\})$. The successors in $T$ have the 2-type $A$.

## Proof of (a)

As in Theorem 229, it suffices to prove Lemma 3 of Theorem 229 for the counts $Y_0^\tau$ of triples with (C1)–(C4) and (W). Then the bound follows as there, since $E[Z]$ and $E[Y_0]$ have the same limits $S_1(a_0)$ and $S_0(a_0)$. The proof of Lemma 3 carries over: all its conditions except (C5) are again patterns or conditions "has no arrow into $E$", now on the rows of $r$, $y$ and the points that $r$ sees in $D$ (for $\tau_2'$) or in $E$ (for $\tau_2''$). The changes are these.

- *(i) $D'=D$.*
  - *$\tau_2'$, $r'\ne r$.* The point $r'$ must have no arrow into $E$ (probability $2^{-m}$). It must also satisfy (C4$'$) at each $d\in D\setminus\{y'\}$ that $r$ does not see; given $\mathcal E_\tau$, that is almost every $d$. This costs $(\frac12+2^{-m})^{k-2}$. If $y'=y$ nothing more is needed; each of the $k$ choices $y'\ne y$ costs a further $2^{-m}$ ($y'$ misses $E$). So the $n$ choices of $r'$ contribute $O(n2^{-m}2^{-k})=O(a2^{-k})\to0$.
  - *$\tau_2'$, $r'=r$, $y'\ne y$.* As in Theorem 229: $k2^{-m}\to0$.
  - *$\tau_2''$, $r'\ne r$.* Here $r'\in D$, so there are $k$ choices. It must satisfy (C4$''$) at almost every point of $E$, which costs $O(2^{-m})$. So the contribution is $O(k2^{-m})\to0$.
  - *$\tau_2''$, $r'=r$, $y'\ne y$.* As in Theorem 229.
- *(ii) $i>i_0$.* $B$, $E^B$, $\mathcal E^B_\tau$ and the $D'$-part of $F$ are as in Theorem 229, and so is the factor $(ku2^{-k+l})^l$.
  - *$\tau_2''$.* $r'\in D'$ gives at most $k$ choices, and $y'\notin D'$ with no arrow into $D'$ gives at most $2u$, as there.
  - *$\tau_2'$.* $y'\in D'$ gives $k$ choices. Let $X=|E'\setminus(D\cup E)|$. For $r'\notin D$, put into $F$ two conditions:
    - for $d\in D'\setminus\{y'\}$, "$r'\not\to d$, or $d$ has no arrow into $E'\setminus(D\cup E)$";
    - "$r'$ has no arrow into $E'\setminus(D\cup E)$".

    The arrows into $E'\setminus(D\cup E)$ have their heads outside $D\cup E^B$ and their tails at $r'$ or at points of $D'$, so they are fresh. Given the patterns, the two conditions have probability $(\frac12(1+2^{-X}))^{k-1-l}\,2^{-X}$, and the expectation must be taken jointly. $X$ is a sum of independent indicators: each point outside $D$ that hits $D$ only in $D\setminus D'$ lies in $E'$ with probability $2^{-l}$. Its mean is at least $u/2\approx k$.
    - On $X\ge\log k$ the first factor is at most $e\,2^{-(k-1-l)}$, and $E[2^{-X}]\le\exp(-u(1-2^{-l})/2)\le e^{-k/2}$. So the $n$ choices of $r'$ contribute at most $C\,u\,2^le^{-k/2}$.
    - $P(X<\log k)\le e^{-k+O(\log^2k)}$, and $n\,e^{-k+O(\log^2k)}\le2k(2/e)^ke^{O(\log^2k)}\to0$.

    So the sum over $l\le2\log k+1$ still tends to 0. Two further cases:
    - $r'\in D\setminus D'$: this forces $y'\in D'\setminus D$, so there are only $l$ choices, at a cost of at most 1.
    - $r\in D'\setminus D$: this forces $y\notin D'$. The arrows from $r$ into $D\cap D'$ are not prescribed absent but constrained by (C4$'$). As in Theorem 229, at most $i+1$ arrows are lost from $F$, against a factor $l/n$ for the choice of $D'$, so the same bound holds.
- *(iii) $i\le i_0$.* The same weakening to the head sets $H_1,H_2$ applies. The tails of the conditions are $r$, $y$ and the points that $r$ sees (in $D$ or in $E$), and conditions with disjoint head sets are independent given the patterns, whatever their tails.
  - For $\tau_2'$, $y'\in D'$ is not put into $H_2$. The loops $r\not\to r$ and $r'\not\to r'$ have their heads in $T$ and are separate fresh arrows. The factor $f$ now contains $((1+2^{-x})/2)^{k-1}$, which adds a factor $\exp(k2^{X-m+1})=1+o(1)$ to the bound by $16^X$.
  - Being in $D\cap D'$ ($y'$ for $\tau_2'$, $r$ for $\tau_2''$) needs no absorbing, since the head sets stay disjoint. For $\tau_2'$, $y'\in D\cap D'$ has probability $i/k$, which only occurs for $i\ge1$ and is absorbed by $\pi_i2^{i^2}\le u^{-i}$.
  - The coincidences are as there, except that for $\tau_2''$ with $r'=r\in D\cap D'$, and for $\tau_2'$ with $y'=y$, the ratio is $O(1/k)$ rather than $O(2^i/n)$. It still tends to 0.

**Q.E.D.**

## The frames $\mathcal H^\tau_\sigma$

Split $D\setminus\{d^*\}$ and $E^-$ by their arrows to $o^*$, giving $D_0,D_1$ and $E_0,E_1$. Here $E^-=E$ for $\tau_2'$ and $E\setminus\{y\}$ for $\tau_2''$. Points of $D$ have no arrow to $d^*$ (C1), and points of $E$ have none, since $d^*\in D$. A point $v$ of the bulk ($T$, without $r$ for $\tau_2'$) has the label $(c,\alpha,\beta,M_D,M_E,M_K)$:
- $c=[r\to v]$, $\alpha=[v\to o^*]$ and $\beta=[v\to d^*]$;
- $M_D\subseteq\{0,1\}$ and $M_E\subseteq\{0,1\}$ are the $D$- and $E$-classes $v$ misses;
- $M_K$ is the set of the classes $K_{c',\alpha'}$ (below) that $v$ misses.

Every bulk point sees $D$, so $\beta=1$ or $M_D\ne\{0,1\}$. The bulk points that see $D$ only through $d^*$, with $M_E=\emptyset$, form four classes
$$K_{c,\alpha}=\{v:\ \text{label }(c,\alpha,1,\{0,1\},\emptyset,\cdot)\}$$
of about $n2^{-k-2}=u/4\approx k/2$ points each: fewer than $\log n$. So every other point must be sorted by which of them it misses, which is the second level.

The *borderline keys* are 26:
- $(M_D,M_E)$ with $|M_D|=|M_E|=1$ (4 keys);
- $M_K$ with $|M_K|=2$ (6 keys);
- $(X,K)$ with $X$ one $D$- or $E$-class and $K$ one $K$-class (16 keys).

A sign pattern $\sigma$ assigns 0 or 1 to each key. The points of $\mathcal H^\tau_\sigma$ are:
- $\hat o$, $\hat d$, $\hat D_0$, $\hat D_1$, $\hat E_0$, $\hat E_1$;
- the bulk labels $(c,\alpha,\beta,M_D,M_E,M_K)$ with $\beta=1$ or $M_D\ne\{0,1\}$, $M_E\ne\{0,1\}$, and one of the following:
  - $M_K=\emptyset$, and either $|M_D|+|M_E|\le1$, or the label is a $K$-class, or $|M_D|=|M_E|=1$ with $\sigma(M_D,M_E)=1$;
  - the label is not a $K$-class, $|M_D|+|M_E|=0$, and either $|M_K|=1$, or $|M_K|=2$ with $\sigma(M_K)=1$;
  - $|M_D|+|M_E|=1$, $|M_K|=1$ and $\sigma(X,K)=1$.

The arrows:
- A bulk point sees $\hat o$ iff $\alpha$, $\hat d$ iff $\beta$, the $D$- and $E$-classes not in $M_D,M_E$, and every bulk point except the $K$-classes in $M_K$.
- $\hat D_i$ and $\hat E_i$ see $\hat o$ iff $i=1$, both $E$-classes, and every bulk point.
- For $\tau_2'$ ($\hat o=\hat r$, $\hat d=\hat y$): $\hat r$ sees $\hat y$ and the bulk points with $c=1$. $\hat y$ sees every bulk point, and sees $\hat r$ in one variant of the frame and not in the other (a free arrow, recorded as a further parameter).
- For $\tau_2''$ ($\hat d=\hat r$, $\hat o=\hat y$): $\hat r$ sees $\hat y$ and the bulk points with $c=1$, and $\hat y$ sees every bulk point.

The valuation is true at $\hat d$ and the $\hat D_i$.

*Type and central point.* The bulk label $(1,1,1,\emptyset,\emptyset,\emptyset)$ is central. Under the valuation:
- $\hat d$ and the $\hat D_i$ have the type $d_1$;
- the $\hat E_i$ have the type $e_0$, and so does $\hat y$ for $\tau_2''$;
- the bulk points have the type $g_0$, and so does $\hat r$ for $\tau_2'$.

The successors of $\hat r$ are $\hat y$, which sees only bulk points, and the bulk points with $c=1$, which see a $D$-class or $\hat d$, an $E$-class and the bulk. So $\hat r$ has the type $\tau$. The check script verifies this for sampled patterns, from the definitions.

## Proof of (b)

As in Theorem 230, add shape conditions to a triple.
- (S0) $a\ge1/k$.
- (S1) $r$ sees no point of $D\setminus\{y\}$ (for $\tau_2'$), or no point of $E^-$ (for $\tau_2''$).
- (S3) Every bulk point has an arrow into $E^-$. Given (C1)–(C4) and (W), this has probability $(1-2^{-|E^-|})^{|T|}$, that is $e^{-a}$ for $\tau_2'$ and $e^{-2a}$ for $\tau_2''$ asymptotically, and it implies (C5).
- (S4) $|s-\log n|\ge2\log k$ for the size $s$ of every borderline key, where $s$ is the sum of the sizes of the classes it misses.
- (S5) The present classes have more than $2\log n$ points, the $K$-classes and the $D$- and $E$-classes have at least $k/5$, and the others are empty.
- (S6) Every point required to see a class sees it.

*Sizes.* A bulk class has a binomial size with mean $(1+O(2^{-k/5}))\,2^{\log n-s-3}$. For the second level, $s$ includes the sizes of the $K$-classes it misses.
- $D$- and $E$-classes have about $k/2$ points; $K$-classes have binomial sizes with mean $u/4$.
- Missing one class of about $k/2$ points gives a mean of order $n^{1/2}$.
- Missing classes of total size about $\frac32k$ gives a mean tending to 0.
- The keys are exactly the combinations of total size near $\log n$: two classes of about $k/2$, or a $D$- or $E$-class and a $K$-class, or two $K$-classes.

Each borderline $s$ is a sum of class sizes with variance of order $k$:
- the $D$- and $E$-splits are binomial with $\pm\sqrt k$ fluctuations;
- given the splits, each $|K|$ is binomial with mean $(1+O(2^{-k/5}))u/4$, because membership of a $K$-class requires missing all of $D\setminus\{d^*\}$, whose size $k-1$ is fixed (and seeing both $E$-classes, which holds with probability $1-O(2^{-k/5})$).

So (S4) holds with probability $1-O(\log k/\sqrt k)$, as in Theorem 230.

*(S6).* The $K$-classes have about $k/2$ points, so they are seen by every point of $D\cup E^-\cup\{d^*,o^*\}$ that must see them: $|D\cup E^-|\le4k$ by (W), so the failure probability is at most $16k2^{-k/5}$. Among the $K$-points, each sees every $K$-class, with failure probability at most $k^22^{-k/5}$. The bulk points that miss a $K$-class have been sorted into their own classes. The rest is as in Theorem 230.

*Partition.* With these conditions the clusters $\{r\}$, $\{y\}$, $D_i$, $E_i$ and the bulk classes form an $\mathcal H^\tau_{\sigma_\tau}$-partition. The check of every pair of cluster kinds is that of Theorem 230, Lemma 1, with the $K$-classes as further bulk classes. Each pair is decided by a label, by (C1)–(C4), (S1) and (S3), or by (S6).

*Probability.* $E[Z_{\rm all}]=N_\tau(a_0)-o(1)$, where
$$N_\tau(a)=\frac1{4\pi}\sum_{j\ge0}a2^{-j}e^{-\gamma a2^{-j}},\qquad \gamma=1\ (\tau_2'),\quad\gamma=2\ (\tau_2'').$$
Also $Z_{\rm all}\le Y^\tau_0$, so $P(Z_{\rm all}>0)\ge N_\tau(a_0)^2/(S_0(a_0)+S_0(a_0)^2)-o(1)$. Choose $m_0$ so that $a_0$ lies in $(0.5515,1.103]$ for $\tau_2'$ and in $(0.2945,0.589]$ for $\tau_2''$. The minimum over these windows is $c_\tau$ (check script).

*The pattern.* There are finitely many patterns (at most $2^{26}$, times 2 for the arrow $\hat y\to\hat r$ of $\tau_2'$). So some $\mathcal H^\tau_\sigma$ has partition probability at least $c_\tau/2^{27}$ for infinitely many $k$. Being finite with a central point, not absent, and refuting $\neg\hat\tau$, it shows $\neg\hat\tau\notin\Lambda$ (definition of $\Lambda$, [Proposition 203](203-between-two-logics.md)). **Q.E.D.**

## Remarks

- **Why a second level here and not for $\tau_2$.** For $\tau_2$ both special points lie outside $D$, so $D$ splits into four classes, and a bulk point must see one of them. Here one special point lies in $D$. A bulk point may see $D$ only through it, and those points form classes of about $k/2$ points, too few to be seen by everyone. Sorting the bulk by them repeats the mechanism of Theorem 230 one level down. The sizes of these classes are again random with fluctuations of order $\sqrt k$, which decides the new borderline cases.
- **The constants.** The realisation bound, $0.0725$, is the same as for $\tau_2$, because the first moments have the same limit. The frame bounds are better than that of Theorem 230 ($0.0098$; $0.0110$ with the best window $(0.153,0.306]$), because the bulk must see a set of $m$ or $m-1$ points rather than $m-2$, which gives the factors $e^{-a}$ and $e^{-2a}$ instead of $e^{-4a}$.

## Check

- [`scripts/thm231_check.py`](../scripts/thm231_check.py) (standard library, a few seconds).
  - The frames $\mathcal H^\tau_\sigma$ for 30 sampled patterns of each type, with both values of the free arrow for $\tau_2'$: $\hat r$ has the type, computed from the definitions, and there is a central point. Their sizes are 146 to 242 and 122 to 242 points (82 to 290 over all patterns).
  - 1,744 and 1,765 distinct patterns in 2,000 samples.
  - The ratios $e_{k,m}/(ae^{-a/2}/4\pi)$ at $k=100,400,800$: $0.92$ to $0.96$ at $k=800$, rising. The realisation bound computed exactly: $0.070$ and $0.071$ at $k=800$.
  - The frame constants $0.0402$ and $0.0213$, with the windows that maximise the minimum.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with corrections (made): in (a)(ii) for $\tau_2'$, the head set $E'\setminus(D\cup E)$ instead of $E'\setminus E$, the expectation taken jointly with a split at $X=\log k$, and the cases $r'\in D\setminus D'$ and $r\in D'\setminus D$; the changes in (a)(i) and (a)(iii) spelled out; the frame sizes (82 to 290 over all patterns); the (S6) bound; the conditional independence of the sizes of the $K$-classes; better windows for the constants ($0.0402$ and $0.0213$ instead of $0.0356$ and $0.0189$). The referee checked the configurations, the type lemma and the asymptotics by hand, recomputed the first moments, built the frames with its own code for all-0, all-1 and 40 random patterns (both values of the free arrow), tested the partition lemma by blowing every cluster up to 1 to 3 points and recomputing all labels from the graph, and confirmed that the list of 26 borderline keys is complete.
- *Corrected 12 December 2026, from the referee of chapter 14 of the monograph (an AI session):* the constant for $\tau_2''$ was given as $0.0214$; the minimum of the function over the window is $0.021354\ldots$, so the proved bound is $0.0213$ (as Theorem 238 writes for the same function). The conclusion is unchanged.
- *Lean: verified in a weaker form (21 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S231.S231_229'`, `S231_229''`, `S231_notMem'`, `S231_notMem''`, `S231b`, `S231c`, `S231_tau2'`, `S231_tau2''`, `S231_agree'`, `S231_agree''` (`Maths/Statements/S231.lean`, `Maths/Random/S231*.lean`), at p = 1/2: both siblings realised with probability at least e^(−28)/448 along 2k2^k; for each, some frame of a family built from the construction of Theorem 238 (not the frames 𝓗^τ_σ here) is neither absent nor present, so ¬τ̂ ∉ Λ. **Not verified:** the constants 0.0725, 0.0402, 0.0213; the frames 𝓗^τ_σ with their keys and partition lemma; the τ₂′ case of (a)(ii). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: a corollary of Theorem 225 (23 December 2026)*, `Modal.S225Cor` (`Maths/Statements/S225Cor.lean`): the formulae of τ₂′ and τ₂″ are in ML^d and not in L (`S225Cor_tau2'`, `S225Cor_tau2''`). By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the book's frames, deterministic part (26 December 2026)* (`Maths/Random/S231SigmaFrame.lean`, `S231SigmaPart.lean`; theorems `s231sg_card_points`, `s231sg_type'`, `s231sg_type''`, `s231sg_central`, `s231sg_partition`, `s231sg_SL_eq`): the frames 𝓗^τ_σ (26 keys, 82 + 8N_σ points, 82 to 290), their central point, the type at r̂ for both siblings, the partition lemma and the deterministic step of the sign pattern. Not verified: that some 𝓗^τ_σ is not absent (the probability chain); in Lean (b) still rests on other frames. No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the book's frames verified (26 December 2026)* (`Maths/Random/S231Sigma*.lean`, `Maths/Statements/S231Sigma.lean`; theorems `S231sg_tau2''`, `S231sg_tau2'`, `S231sg_c`): for both siblings some frame 𝓗^τ_σ, with 82 + 8N_σ points, realises the type at r̂ and is neither absent nor present at p = 1/2, with the constant e^{−36}/1024; for τ₂′ with the free arrow ŷ → r̂ absent. Not verified: the constants 0.0402 and 0.0213. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
