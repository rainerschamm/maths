# Theorem 234: Frames that realise $\psi_1$ and $\psi_2$ and are not absent

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. The frames read off from the configurations of [Theorem 233](233-two-types-without-g1-realised-at-all-sizes.md), in the manner of Theorems [230](230-frames-that-realise-the-bounded-type.md) and [231](231-the-siblings-of-the-bounded-type.md). Since the first moment is exponentially large, $|E|$ can be taken near $\frac98k$ instead of near $\log n$; then no union of classes has about $\log n$ points, and the sign patterns of Theorem 230 are not needed. Not reviewed by a person. [Index and notation](README.md).*

Let $p=\frac12$, logarithms to base 2, and types and notation as in Theorem 233: $A=(0,\{g_0,d_1,e_0\})$,
$$\psi_1=(0,\{A,(0,\{g_0\}),(1,\{g_0,e_0\})\}),\qquad\psi_2=(0,\{A,(1,\{g_0,e_0\}),(1,\{g_0\})\}).$$
Partitions are as in the [notation](README.md). For a finite set $M$ of classes, $s(M)$ is the total number of points in them.

## The frames

**$\mathcal F^1_\rho$, for $\rho=(\rho_r,\rho_y)\in\{0,1\}^2$.** Index the eight triples $(\gamma,\alpha,\beta)\in\{0,1\}^3$ by $I_D$ and the four pairs $(\alpha,\beta)$ by $I_E$. Give each $i\in I_D$ the weight $w(i)=\frac18$ and each $j\in I_E$ the weight $w(j)=\frac9{32}$. A set $M=(M_D,M_E)$ with $M_D\subsetneq I_D$, $M_E\subseteq I_E$ is *admissible* if
$$w(M)=\tfrac18|M_D|+\tfrac9{32}|M_E|<1,$$
equivalently $4|M_D|+9|M_E|\le31$. There are 1,725 admissible sets. The points are:
- $\hat r$, $\hat y$;
- $\hat D_i$ for $i\in I_D$, and $\hat E_j$ for $j\in I_E$;
- $\hat T_{c,\alpha,\beta,M}$ for $c,\alpha,\beta\in\{0,1\}$ and $M$ admissible.

That is $2+8+4+8\cdot1{,}725=13{,}814$ points. The arrows are the following, and no others:
- $\hat r\to\hat y$; $\hat r\to\hat D_{1\alpha\beta}$; $\hat r\to\hat T_{1,\dots}$; $\hat r\to\hat r$ iff $\rho_r=1$;
- $\hat y\to$ every $\hat T$; $\hat y\to\hat r$ iff $\rho_y=1$;
- $\hat D_{\gamma\alpha\beta}$ and $\hat E_{\alpha\beta}$: to $\hat r$ iff $\alpha=1$, to $\hat y$ iff $\beta=1$, and to every $\hat E$ and every $\hat T$;
- $\hat T_{c,\alpha,\beta,M}$: to $\hat r$ iff $\alpha=1$, to $\hat y$ iff $\beta=1$, to $\hat D_i$ iff $i\notin M_D$, to $\hat E_j$ iff $j\notin M_E$, and to every $\hat T$.

The valuation is true exactly at the $\hat D_i$.

**$\mathcal F^2_\rho$, for $\rho\in\{0,1\}$.** Index the four pairs $(\gamma,\alpha)$ by $I_D$ (weight $\frac14$ each), the two values of $\alpha$ by $I_E$ (weight $\frac9{16}$ each), and the four pairs $(c,\alpha)$ by $I_K$ (weight $0.6$ each). A set $M=(M_D,M_E,M_K)$ with $M_D\subsetneq I_D$ is *admissible* if $w(M)=\frac14|M_D|+\frac9{16}|M_E|+0.6|M_K|<1$. There are 45 admissible sets. The points are:
- $\hat r$, $\hat y$;
- $\hat D_i$ ($i\in I_D$), $\hat E_j$ ($j\in I_E$), $\hat K_l$ ($l\in I_K$);
- $\hat T_{c,\alpha,\beta,M}$ for $c,\alpha,\beta\in\{0,1\}$ and $M$ admissible.

That is $2+4+2+4+8\cdot45=372$ points. The arrows are the following, and no others:
- $\hat r\to\hat y$; $\hat r\to\hat D_{1\alpha}$; $\hat r\to\hat K_{1\alpha}$; $\hat r\to\hat T_{1,\dots}$;
- $\hat y\to$ every $\hat K$ and every $\hat T$; $\hat y\to\hat r$ iff $\rho=1$;
- $\hat D_{\gamma\alpha}$ and $\hat E_\alpha$: to $\hat r$ iff $\alpha=1$, and to every $\hat E$, $\hat K$ and $\hat T$;
- $\hat K_{c\alpha}$: to $\hat r$ iff $\alpha=1$, to $\hat y$, and to every $\hat E$, $\hat K$ and $\hat T$;
- $\hat T_{c,\alpha,\beta,M}$: to $\hat r$ iff $\alpha=1$, to $\hat y$ iff $\beta=1$, to $\hat D_i$ iff $i\notin M_D$, to $\hat E_j$ iff $j\notin M_E$, to $\hat K_l$ iff $l\notin M_K$, and to every $\hat T$.

The valuation is true exactly at $\hat y$ and the $\hat D_i$.

**Theorem 234.** (a) Every $\mathcal F^1_\rho$ and every $\mathcal F^2_\rho$ has a central point. In $\mathcal F^1_\rho$ the point $\hat r$ has the type $\psi_1$, and in $\mathcal F^2_\rho$ the type $\psi_2$.

(b) Let $n_k=\lceil2.4\,k2^k\rceil$. As $k\to\infty$, the probability that $\mathcal G_{n_k}$ has an $\mathcal F^1_\rho$-partition for some $\rho$ tends to 1, and so does the probability that it has an $\mathcal F^2_\rho$-partition for some $\rho$.

(c) Consequently, for some $\rho$ the frame $\mathcal F^1_\rho$ is not absent, since its partition probability has upper limit at least $\frac14$; and for some $\rho$ the frame $\mathcal F^2_\rho$ is not absent, with upper limit at least $\frac12$. So $\neg\hat\psi_1,\neg\hat\psi_2\notin\Lambda$: neither type is a counterexample to the finite frame property ([Proposition 218](218-the-finite-frame-property-type-by-type.md)). For these two formulae $ML^{as}$ and $\Lambda$ agree: by Theorem 233 they lie in neither.

Whether these frames are present is not shown. The construction fits only sizes near $\theta k2^k$ for $\theta$ in a range where all the margins below are positive.

## Proof of (a)

*Central point.* $\hat T_{1,1,1,\emptyset}$ (with $M=\emptyset$) has arrows to $\hat r$, $\hat y$, every class point and every $\hat T$, including itself. Every point has an arrow to it: $\hat r$ because $c=1$, and all others because they see every $\hat T$.

*$\mathcal F^1_\rho$.* The 1-types:
- the $\hat D_i$ have the colour 1 and see only points of colour 0: type $d_1$;
- the $\hat E_j$ and $\hat y$ have the colour 0 and see no $\hat D$: type $e_0$;
- $\hat r$ and the $\hat T$ have the colour 0 and see a $\hat D$ ($M_D\ne I_D$) and a point of colour 0: type $g_0$.

The successors of $\hat r$ and their 2-types:
- $\hat y$ sees only $\hat T$ and possibly $\hat r$, all of type $g_0$: $(0,\{g_0\})$;
- each $\hat D_{1\alpha\beta}$ sees the $\hat E$ ($e_0$), the $\hat T$ ($g_0$), and possibly $\hat r$ ($g_0$) and $\hat y$ ($e_0$): $(1,\{g_0,e_0\})$;
- each $\hat T_{1,\dots}$ sees a $\hat D$ ($d_1$), an $\hat E$ ($e_0$, since $|M_E|=4$ gives $w(M)\ge\frac98$), and the $\hat T$ ($g_0$): $A$;
- if $\rho_r=1$, $\hat r$ itself sees $\hat y$ ($e_0$), a $\hat D$ ($d_1$) and the $\hat T$ ($g_0$): $A$.

So $\hat r$ has the type $(0,\{A,(0,\{g_0\}),(1,\{g_0,e_0\})\})=\psi_1$.

*$\mathcal F^2_\rho$.* The 1-types:
- $\hat y$ and the $\hat D_i$ have the colour 1 and see only points of colour 0: type $d_1$;
- the $\hat E_j$ have the colour 0 and see no point of colour 1: type $e_0$;
- $\hat r$, the $\hat K$ and the $\hat T$ have the colour 0 and see a point of colour 1 ($\hat y$, or a $\hat D$ since $M_D\ne I_D$) and one of colour 0: type $g_0$.

The successors of $\hat r$ (it has no loop) and their 2-types:
- $\hat y$ sees the $\hat K$, the $\hat T$ and possibly $\hat r$, all of type $g_0$: $(1,\{g_0\})$;
- each $\hat D_{1\alpha}$ sees the $\hat E$, $\hat K$ and $\hat T$: $(1,\{g_0,e_0\})$;
- each $\hat K_{1\alpha}$ sees $\hat y$ ($d_1$), the $\hat E$ ($e_0$) and the $\hat K$, $\hat T$ ($g_0$): $A$;
- each $\hat T_{1,\dots}$ sees a point of type $d_1$, an $\hat E$ (since $|M_E|=2$ gives $w(M)\ge\frac98$) and the $\hat T$: $A$.

There is no successor of colour 0 outside $A$. So $\hat r$ has the type $(0,\{A,(1,\{g_0,e_0\}),(1,\{g_0\})\})=\psi_2$.

*The counts.* For $\mathcal F^1$, the admissible $(|M_D|,|M_E|)$ are those with $4|M_D|+9|M_E|\le31$ and $|M_D|\le7$:
- $|M_E|=0$: $\sum_{t\le7}\binom8t=255$;
- $|M_E|=1$: $4\sum_{t\le5}\binom8t=876$;
- $|M_E|=2$: $6\sum_{t\le3}\binom8t=558$;
- $|M_E|=3$: $4\sum_{t\le1}\binom8t=36$.

Total 1,725. For $\mathcal F^2$:
- with $M_E=M_K=\emptyset$: the 15 sets $M_D$ with at most three elements;
- with $|M_E|=1$, $M_K=\emptyset$: $|M_D|\le1$, giving $2\cdot5=10$;
- with $|M_K|=1$, $M_E=\emptyset$: $|M_D|\le1$, giving $4\cdot5=20$.

Everything else has $w\ge1$. Total 45. **Q.E.D.**

## Proof of (b)

Let $n=n_k$, so $u=n2^{-k}$ and $\theta=u/k\to2.4$. Put $m_a=\lceil\frac98k\rceil$ and $W'=[m_a,m_a+\lceil k^{0.6}\rceil]$. Use the configurations $\tau=(D,r,y)$ and the conditions (C1), (P), (C3), (C4) of Theorem 233, with the window $W'$ in place of $[m_1,3k]$; let $Y_0'$ be their number.

**Step 1: the second moment.** Lemma 3 of Theorem 233 holds for $Y_0'$. Its proof uses about the window only that its lower end is at least $m_1=\log n+\log k$ (here $m_a-m_1=\frac k8-O(\log k)$) and its upper end at most $3k$. It uses about the first moment only:
- $E[Y_0']\ge e^{ck}$ for some $c>0$;
- the ratios of consecutive terms are bounded below the window and below 1 above its lower end.

At $m=m_a$, the computation of Lemma 2(a) of Theorem 233 gives $\ln e_{k,m}=k\,\Phi(\theta,\frac18)-O(\log k)$ for both types, where
$$\Phi(\theta,\delta)=1+\ln\theta+(1+\delta)\Big(1+\ln\frac\theta{1+\delta}\Big)-\theta+\ln2-2(1+\delta)\ln2,$$
and $\Phi(2.4,\frac18)=0.586$. The ratios are $e_{k,m+1}/e_{k,m}\to\theta/(4(1+\delta))=0.53$ near $m_a$, and $e_{k,m-1}/e_{k,m}\le(1+o(1))\,4m/u\le1.9$ for $m\le m_a$. So $E[Y_0'^2]=(1+o(1))E[Y_0']^2$.

**Step 2: the shape conditions.** For a configuration put $E^-=E\setminus\{y\}$ for $\psi_1$, and $D^-=D\setminus\{y\}$ for $\psi_2$. Define the classes as follows.
- *$\psi_1$:* $D_{\gamma\alpha\beta}=\{d\in D:[r\to d]=\gamma,[d\to r]=\alpha,[d\to y]=\beta\}$, and $E_{\alpha\beta}=\{v\in E^-:[v\to r]=\alpha,[v\to y]=\beta\}$.
- *$\psi_2$:* $D_{\gamma\alpha}=\{d\in D^-:[r\to d]=\gamma,[d\to r]=\alpha\}$; $E_\alpha=\{v\in E:[v\to r]=\alpha\}$; $K$ is the set of the points of $T\setminus\{r\}$ whose only arrow into $D$ goes to $y$; and $K_{c\alpha}=\{v\in K:[r\to v]=c,[v\to r]=\alpha\}$.

For a point $v$ of the bulk ($T\setminus\{r\}$ for $\psi_1$, $T\setminus(\{r\}\cup K)$ for $\psi_2$), let:
- $c=[r\to v]$, $\alpha=[v\to r]$, $\beta=[v\to y]$;
- $M(v)$ be the set of the $D$-, $E$- (and $K$-) classes into which $v$ has no arrow.

$T_{c,\alpha,\beta,M}$ is the set of the bulk points with these values. A bulk point has an arrow into $D$, and for $\psi_2$ one into $D^-$, so $M_D\ne I_D$. The shape conditions are:
- (S1) for $\psi_1$: $r$ has no arrow into $E^-$;
- (S2) *sizes:* every $D$-class has $k\,w(i)\pm k^{0.6}$ points, every $E$-class $m\,w'(j)\pm k^{0.6}$ points (with $w'=\frac14$ for $\psi_1$ and $\frac12$ for $\psi_2$, and $m=|E|$), and for $\psi_2$ every $K$-class $\frac u4\pm k^{0.6}$ points;
- (S3) every class $T_{c,\alpha,\beta,M}$ with $M$ admissible has more than $2^{k/40}$ points, and every other class $T_{c,\alpha,\beta,M}$ is empty;
- (S4) *arrows into the large classes:*
  - every point of $D$ and of $E^-$ ($\psi_1$), or of $D^-$, $E$ and $K$ ($\psi_2$), has an arrow into every $E$-class;
  - for $\psi_2$, every point of $D^-$, $E$, $K$ and $y$ has an arrow into every $K$-class;
  - $y$, every class point and every bulk point has an arrow into every nonempty $T$-class.

**Lemma 1.** *If $\tau$ satisfies (C1), (P), (C3), (C4), (S1)–(S4) and $|E|\in W'$, then the clusters $\{r\},\{y\}$, the classes and the nonempty $T$-classes form an $\mathcal F^1_\rho$-partition with $\rho=([r\to r],[y\to r])$ ($\psi_1$), or an $\mathcal F^2_\rho$-partition with $\rho=[y\to r]$ ($\psi_2$).*

*Proof.* *Clusters and onto.*
- For $\psi_1$: by (C3) and (S1), $y$ is the only point of $E$ that $r$ sees. The points outside $D\cup E$ other than $r$ are the bulk.
- For $\psi_2$: $D=D^-\cup\{y\}$, and $T\setminus\{r\}$ is the bulk together with $K$.

So the clusters partition $V$. The $D$-, $E$- and $K$-classes are nonempty by (S2). The nonempty $T$-classes are exactly the admissible ones: for an admissible $M$ the class has more than $2^{k/40}$ points by (S3), and the others are empty. So the map is onto.

*The arrows.* For each pair of clusters $X,Y$ we need: if $\hat X\to\hat Y$, every point of $X$ has an arrow into $Y$; if not, no point of $X$ has one.

*$\psi_1$.*
- From $\{r\}$: to $y$ by (C3); to $D_{\gamma\alpha\beta}$ iff $\gamma=1$ and to $T_{c,\dots}$ iff $c=1$, by definition; to $r$ iff $\rho_r=1$; none into $E^-$ by (S1).
- From $\{y\}$: none into $D$ (P); none into $E\ni y$ (C3); to $r$ iff $\rho_y=1$; into every $T$-class (S4).
- From $D_{\gamma\alpha\beta}$: to $r$ iff $\alpha$, to $y$ iff $\beta$ (definition); none into $D$ (C1); into every $E$-class and $T$-class (S4).
- From $E_{\alpha\beta}$: the same, with "none into $D$" by the definition of $E$.
- From $T_{c,\alpha,\beta,M}$: to $r$, $y$, the $D$-classes and the $E$-classes as its label says (definition); into every $T$-class (S4).

*$\psi_2$.*
- From $\{r\}$: to $y$ (P); to $D_{\gamma\alpha}$, $K_{c\alpha}$, $T_{c,\dots}$ iff $\gamma=1$, resp. $c=1$ (definition); no loop and none into $E$ (C3).
- From $\{y\}$: none into $D$ (C1), none into $E$ (C3), to $r$ iff $\rho=1$, into every $K$- and $T$-class (S4).
- From $D_{\gamma\alpha}$: to $r$ iff $\alpha$; none into $D\ni y$ (C1); into every $E$-, $K$- and $T$-class (S4).
- From $E_\alpha$: to $r$ iff $\alpha$; none into $D$ (definition of $E$); into every $E$-, $K$- and $T$-class (S4).
- From $K_{c\alpha}$: to $r$ iff $\alpha$; to $y$ and none into $D^-$ (definition of $K$); into every $E$-, $K$- and $T$-class (S4).
- From $T_{c,\alpha,\beta,M}$: as its label says (definition), and into every $T$-class (S4). **Q.E.D.**

**Step 3: the shape conditions hold with conditional probability $1-o(1)$.** Fix $\tau$ and condition on $\mathcal E_\tau$ (the event of $Y_0'$) and on the set $E$ (not on the individual patterns into $D$). Then the patterns into $D$ of the points of $T\setminus\{r\}$ (other than $y$) are independent and uniform on the nonzero patterns, and independent of the bits $[r\to d]$, $[d\to r]$, $[d\to y]$ that define the $D$-classes. After (S2), condition also on the classes and on $K$. Then a bulk point's pattern is uniform on the patterns that hit $D$ ($\psi_1$), resp. that hit $D^-$ ($\psi_2$, with $[v\to y]=\beta$ a free coin). As in the proof of Theorem 233, the only arrows with heads outside $D$ that $\mathcal E_\tau$ constrains are:
- for $\psi_1$: $r\to y$, the arrows from $y$ into $E$, and for each $v\in E^-$ the pair ($r\to v$, the arrows from $v$ into $E$), uniform on the combinations other than "$r\to v$ and $v$ has an arrow into $E$";
- for $\psi_2$: the arrows from $y$ and $r$ into $E$, and the loop at $r$.

Everything else is a fair coin: the arrows from $r$ into $D$ (for $\psi_1$, conditioned on not all being absent), the arrows from $D$, from $T$ and from $y$ to points outside $D\cup E$, and the arrows from $T\setminus\{r\}$ into $E$.

- *(S1).* For $v\in E^-$, $P(r\to v\mid\mathcal E_\tau)=2^{-m-1}/\frac{1+2^{-m}}2\le2^{-m}$, so (S1) fails with probability at most $m2^{-m}\to0$. Given (S1), the arrows from the points of $E^-$ into $E$ are fair coins.
- *(S2).* Each class size is a sum of independent indicators with the stated mean:
  - the bits $[d\to r]$, $[d\to y]$ (for $\psi_1$, $y\in E$; these arrows have tails in $D$), $[r\to d]$, $[v\to r]$, $[v\to y]$ ($v\in E^-$, given (S1));
  - for $K$: each point of $T\setminus\{r\}$ has its pattern into $D$ uniform on the nonzero patterns, independently, so it lies in $K$ with probability $1/(2^k-1)$; the bits $[r\to v]$, $[v\to r]$ are fair.

  Hoeffding's inequality for the $D$- and $E$-classes (over $O(k)$ trials), and a multiplicative Chernoff bound for the $K$-classes (mean about $0.6k$, deviation $k^{0.6}$), give failure probability $e^{-\Omega(k^{0.2})}$ for each of the finitely many classes. (For $[r\to d]$ in $\psi_1$, the conditioning on "not all absent" changes the law by a factor $1+O(2^{-k})$.)
- *(S3).* Given (S2), the classes and $K$, a bulk point lies in $T_{c,\alpha,\beta,M}$ independently of the others, with probability
  $$\tfrac18\cdot2^{-s(M)}\prod_{C\notin M}(1-2^{-|C|})\cdot(1+O(2^{-k}))$$
  (the factor for its pattern into $D$ conditioned on being nonzero; for $\psi_2$ also on not being that of $K$). By (S2), $s(M)=k\,w(M)+O(k^{0.6})$, using $m=\frac98k+O(k^{0.6})$ by (W') and $u=2.4k+o(1)$. Also $\log n=k+O(\log k)$.
  - For $\psi_1$, the distance of $w(M)$ from 1 is at least $\frac1{32}$ for every $M$, since $4|M_D|+9|M_E|$ is never 32 when $|M_D|\le7$.
  - For $\psi_2$, the values $\frac14j+\frac9{16}i+0.6\,l$ with $j\le3$ stay at least $\frac1{16}$ from 1.

  So an admissible class has expected size at least $2^{k/32-o(k)}$, and Chernoff gives more than $2^{k/40}$ points. A class that is not admissible has expected size at most $2^{-k/32+o(k)}$, and the union over finitely many classes is $o(1)$. The bulk points that miss every $E$-class have $s\ge m-O(k^{0.6})\ge\frac98k-o(k)$ and are covered by this.
- *(S4).* The arrows into the $E$-classes from the points listed are fair coins: from $D$ and $D^-$ (tails in $D$), from $K$ (tails in $T$), and from $E^-$ given (S1). For $\psi_2$, those from $E$ are fair because $\mathcal E_\tau$ constrains only the arrows from $y$ and $r$ into $E$. An $E$-class has at least $\frac m4-k^{0.6}$ points, so (S4) fails here with probability at most $(k+m+u)\cdot4\cdot2^{-m/4+k^{0.6}}\to0$. The same holds for the $K$-classes (at least $0.6k-k^{0.6}$ points). The arrows into $T$ are fair coins, except the loop at $r$ for $\psi_2$. A nonempty $T$-class has more than $2^{k/40}$ points, so the failure probability is at most $n\cdot8\cdot1{,}725\cdot2^{-2^{k/40}}$.

So $P(\text{(S1)–(S4)}\mid\mathcal E_\tau)\ge1-o(1)$, uniformly in $\tau$.

**Step 4: conclusion.** Let $Z'$ be the number of configurations with $\mathcal E_\tau$ and (S1)–(S4). Then $E[Z']\ge(1-o(1))E[Y_0']$ and $E[Z'^2]\le E[Y_0'^2]=(1+o(1))E[Y_0']^2$. So $P(Z'>0)\to1$, and by Lemma 1 a frame with $Z'>0$ has an $\mathcal F^1_\rho$-partition ($\psi_1$), or an $\mathcal F^2_\rho$-partition ($\psi_2$), for the $\rho$ read off from the configuration. **Q.E.D.**

## Proof of (c)

There are four values of $\rho$ for $\mathcal F^1$. The probability that some $\mathcal F^1_\rho$-partition exists tends to 1 along $n_k$, so for some $\rho$ the probability of an $\mathcal F^1_\rho$-partition is at least $\frac14-o(1)$ along infinitely many $k$. That frame is not absent. The same holds for $\mathcal F^2$ with two values and $\frac12$. By (a) and [Proposition 218](218-the-finite-frame-property-type-by-type.md), $\neg\hat\psi_i\notin\Lambda$. **Q.E.D.**

## Remarks

- **Why no sign patterns.** In Theorem 230 the configuration had to use $|E|\approx\log n$: the first moment was of order 1, and the factor $e^{-a/2}$ forbade larger $|E|$ only weakly. Then $|D|+|E|\approx2\log n$, the classes have sizes that are fixed fractions of $\log n$, and some unions of classes have about $\log n$ points. Whether such a union is missed by some bulk point depends on the fluctuations of the class sizes; that is the sign pattern. Here the first moment is about $e^{0.59k}$, and it can pay for $|E|\approx\frac98k$, which costs a factor of about $e^{-0.071k}$ ($\Phi(2.4,0)-\Phi(2.4,\frac18)=0.658-0.586$). With $\theta=2.4$ and $|E|=\frac98k$, every union of classes is at least $\frac k{32}$ ($\psi_1$) or $\frac k{16}$ ($\psi_2$) points away from $\log n$. So which classes are nonempty is decided with probability tending to 1, and the frame is fixed.
- **The size of $\mathcal F^1$.** It has 13,814 points because $D$ must be split three ways: by the arrows from $r$, to $r$ and to $y$, which a partition needs to be uniform. That gives eight classes of about $k/8$ points each, and the bulk is sorted by up to seven of them. In $\mathcal F^2$ the point $y$ lies in $D$, so the arrows from $D$ to $y$ are all absent, $D$ splits only four ways, and the frame has 372 points. In exchange it needs the second level $K$ of Theorem 231: the points that see $D$ only through $y$ are about $u=2.4k$ in number; split by the arrows to and from $r$ into four classes of about $0.6k$ points, each is too small to be seen by every point, so they form classes of their own.
- **Margins.** The margins $\frac k{32}$ and $\frac k{16}$ must beat the $O(\log k)$ and $O(k^{0.6})$ corrections. So the argument is asymptotic, and says nothing about sizes that can be simulated. At those sizes the classes have a few points each.
- **The table.** With Theorems 233 and 234, $\psi_1$ and $\psi_2$ move from "unclassified" to "realised by a frame that is not absent" in the table of [logic.md](../logic.md), section 7: now 5,828 never, 34,923 not absent, 25,010 unclassified. Of the nine types without $g_1$ that were unclassified after Theorem 227, six are now settled ($\tau_2,\tau_2',\tau_2'',\upsilon_1,\psi_1,\psi_2$). Three are left: $\upsilon_2$ and $\upsilon_3$ (Theorem 232: their formulae are in $ML^d$, and whether they are in $ML^{as}$ is open) and $\psi_3$. (*Added 11 December 2026:* these were the counts after this theorem. [Theorem 235](235-the-last-three-types-without-g1-are-realised.md) shows that the formulae of all three are outside $ML^{as}$, and [Theorem 238](238-frames-for-the-last-three-types-without-g1.md) gives frames that are not absent, so every type without $g_1$ is classified; the current counts are in [logic.md](../logic.md), section 7.)

## Check

- [`scripts/thm234_check.py`](../scripts/thm234_check.py) (standard library, under a second).
  - The frames $\mathcal F^1_\rho$ (13,814 points) and $\mathcal F^2_\rho$ (372 points) for every $\rho$: the type of $\hat r$ is computed from the definitions, by blocks, and is $\psi_1$, resp. $\psi_2$; there is a central point; no point has the type $g_1$.
  - The number of admissible sets, 1,725 and 45, and the margins $\frac1{32}$ and $\frac1{16}$, by enumerating all sets of classes.
  - $\Phi(2.4,\frac18)=0.5864$, and the exact first moment over the window $W'$ divided by $k$: $0.652$ and $0.621$ at $k=50$, $0.595$ and $0.593$ at $k=800$, for $\psi_1$ and $\psi_2$.
  - Not tested: the partition lemma on planted configurations. The margins need $k$ far beyond what can be planted.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with corrections (made): in Step 3 the conditioning, now on the set $E$ only, so that the patterns of the bulk points into $D$ stay independent and uniform and independent of the bits that define the $D$-classes (as first written, conditioning on all patterns made the class memberships depend on the shared split of $D$); $K$ defined inside $T\setminus\{r\}$; the list of fair coins; a false sentence in the remarks (only six of the nine types without $g_1$ are settled, not eight); the cost $e^{-0.071k}$; the description of the $K$-classes. The referee built both frames point by point with its own code and exact weights and computed the types from scratch for every $\rho$, checked the counts and the margins by hand, rederived $\Phi$ and the transfer of Lemma 3 of Theorem 233 case by case, checked the partition lemma for every pair of clusters, and reran `depth3_table.py` (5,828 / 34,923 / 25,010).
- *Corrected 12 December 2026, from the referee of chapter 14 of the monograph (an AI session):* for the $K$-classes Hoeffding's inequality over about $n$ trials does not give $e^{-\Omega(k^{0.2})}$; a multiplicative Chernoff bound does. The conclusion is unchanged.
- *Lean: verified (21 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S234.S234₁`, `S234₂`, `S234a₁/₂`, `S234b₁/₂`, `S234_agree₁/₂` (`Maths/Statements/S234.lean`, `Maths/Random/S234*.lean`), at p = 1/2, the limit only, for the explicit frames (for ψ₁ those without a loop at r̂), with |E| = ⌈9k/8⌉ exactly; the margins confirmed. **Not verified:** the point counts 13,814 and 372, the constant 0.586, the upper limits in (c). No error found. Only the standard axioms; the Lean statement is still to be read by the author.
