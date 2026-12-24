# Theorem 118: A mutual pair, a third point, and points that differ only at the third point

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

In [Theorem 79](079-mutual-pair-frames-present.md) (type A) the cluster $T$ has about $L$ points, so that $V=Z(T)$ has about $L$ points too. That is not necessary: $V$ only has to receive an arrow from every point, and a larger $V$ does that more easily. If $T$ is given $0.4L$ points, $Z(T)$ has about $n^{0.6}$ points, and there is room in it, and next to it, for further clusters, cut out of *pools* as in [Theorem 112](112-seed-class-and-typed-points.md). The second moment is needed only for the triple $(R,Q,T)$, and it is the core of the second moment of Theorem 79.

**The frames.** Let $\mathcal F$ have central point $x$ and non-central points $r$, $q'$, $t$ and the points of a set $Y$ (the *further points*), all with loops, such that:

- (M1) there are no arrows between $r$ and $q'$, and none from $t$ to $q'$;
- (M2) every other absent arrow joins $t$ and a point of $Y$ (in one direction or both);
- (M3) some point $f\in Y$ has no arrow to $t$ and receives one from $t$.

So the arrows $r\to t$, $q'\to t$, $t\to r$, all arrows between $\{r,q'\}$ and $Y$, and all arrows among the points of $Y$ are present. Give a further point $u$ the *type*

| Type | $u\to t$ | $t\to u$ |
|---|---|---|
| Z | absent | present |
| B | absent | absent |
| D | present | absent |
| N | present | present |

Then $N_r=\{q'\}$, $N_{q'}=\{r,t\}$, $N_t$ consists of the points of types Z and B, $N_u=\{t\}$ for $u$ of type B or D, and $N_u=\emptyset$ for $u$ of type Z or N. By [Lemma 38](038-set-equations.md), with $R,Q,T$ the clusters of $r,q',t$, a partition is a cover with

$$
Z(R)=Q,\qquad Z(Q)=R\cup T,\qquad Z(T)=\bigcup_{u\text{ of type Z or B}}P_u,\qquad Z(P_u)=\begin{cases}T&u\text{ of type B or D}\\ \emptyset&\text{otherwise,}\end{cases}\qquad Z(A)=\emptyset .
$$

**Theorem 118.** For $p=\tfrac12$, a frame with (M1) to (M3) is present.

With five non-central points these are four classes, one for each type of the second further point: 24625023 (Z, N), which is frame 46973 with a complete point; 24625019 (Z, Z), [Theorem 115](115-mutual-pair-doubled.md); 20905711 (Z, D), [Theorem 117](117-mutual-pair-both-types.md); and **20445039** (Z, B; absent arrows 15, 23, 32, 45, 53, 54, with $r=y_2$, $q'=y_3$, $t=y_5$), which was open. Frame 46973 itself is the case $Y=\{f\}$. So for $p=\frac12$ the theorem contains Theorem 79 for type A and Theorems 115 and 117, with another construction.

Without (M3) the statement is false in general: with $Y$ a single point of type B the frame is absent (frame 38893). (With $Y$ empty it is frame 347, which is present by the anchor construction, and with $Y$ a single point of type D it is frame 40699, present by Theorem 79, type B; the proof here covers neither.)

Notation as in Theorem 79: $L=\log_2n$; $q$ denotes the size of $Q$ (and $\frac12$ is written out).

### Sizes and configurations

$r$, $q=r-1$, $\rho=n2^{-r}\in(\frac L{\sqrt2},\sqrt2L]$ and $\varsigma=n2^{-q}=2\rho$ are as in Theorem 79. **Change:** $t=\lfloor0.4L\rfloor$. Put $M=L+1$; then $r,q,t\le M$ and $2^{-r},2^{-q}\le3L/n$.

A **configuration** is a triple $\omega=(R,Q,T)$ of disjoint sets of sizes $r,q,t$; $\mathcal U$ is their union, $s=r+q+t$. $G_\omega$ is the event that

- (f) there is no arrow from $R$ to $Q$, from $Q$ to $R$, or from $T$ to $Q$;
- (d1) every point outside $Q$ sends an arrow into $R$;
- (d2) every point outside $R\cup T$ sends an arrow into $Q$.

All these arrows end in $R$ or in $Q$. Sorting them by the set in which they end,

$$
\pi=P(G_\omega)=2^{-F}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t},\qquad F=2rq+tq .
$$

Let $W''$ be the number of configurations for which $G_\omega$ holds; $E[W'']=N\pi$ with $N=\dfrac{n!}{r!\,q!\,t!\,(n-s)!}$. If $G_\omega$ holds then $Q=Z(R)$ and $T=Z(Q)\setminus R$: *$R$ determines the configuration.*

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{0.3L}$ for large $n$.

As in Theorem 79, $N\ge\frac12n^{s}/(r!q!t!)$, $n^{q}2^{-rq}=\rho^{q}$, $n^{r+t}2^{-(r+t)q}=\varsigma^{r+t}$, so

$$
E[W'']\ge C_0\cdot\frac{\rho^{q}e^{-\rho}}{q!}\cdot\frac{\varsigma^{r+t}e^{-\varsigma}}{(r+t)!}\cdot\binom{r+t}r .
$$

- The first factor is at least $L^{-C_1}e^{-0.068L}$, as there.
- $r+t$ differs from $1.4L$ by at most $\log_2L+3$. With $\varsigma=\zeta L$, $\zeta\in(\sqrt2,2\sqrt2]$, the second factor is at least $L^{-C_1}\exp\big(L\,h(\zeta)\big)$ with $h(\zeta)=1.4-\zeta+1.4\ln\frac\zeta{1.4}$. $h$ is concave with its maximum at $\zeta=1.4<\sqrt2$, so it decreases on the interval: $h(\sqrt2)=-0.0001$ and $h(2\sqrt2)=-0.444$. (The smallest value is at $\rho=\sqrt2L$, the same end as the $-0.068$ of the first factor, so the sum below is attained.) (The change of $r+t$ by $O(\log L)$ changes the factor by at most $L^{C}$, because $\varsigma/(r+t)$ is bounded and bounded away from $0$.)
- $\binom{r+t}r\ge L^{-C_1}\exp\big(L\,(1.4\ln1.4-0.4\ln0.4)\big)=L^{-C_1}e^{0.837L}$.

The exponents add up to at least $0.837-0.068-0.444=0.325$.

### Step 2: the second moment of $W''$

This is step 2 of the proof of Theorem 79 for configurations without the fourth set. Near, swapped and far pairs are defined as there, with the nine cells $x_{XY'}$, $X,Y\in\{R,Q,T\}$.

**Lemma 80 without $V$.** [Lemma 80](080-coinciding-arrows-mutual-pair.md) holds for the forbidden pairs $R\to Q$, $Q\to R$, $T\to Q$ alone: this is its statement (either type) for configurations with $V=V'=\emptyset$, where $\Lambda=\Lambda_{\rm core}$.

**The far pairs.**

- *One pair.* A point $y\notin\mathcal U\cup\mathcal U'$ has two requirements for $\omega$: an arrow into $R$ and one into $Q$. With $e_0=P(E_y)=(1-2^{-r})(1-2^{-q})$, $\pi\ge2^{-F}e_0^{\,n}$. In the bound for $P(\neg E_y\wedge\neg E'_y)$ the sum runs over the four pairs $X\in\{R,Q\}$, $X'\in\{R',Q'\}$, and each term is at most $\frac{3L}n2^{-(|X'|-|X\cap X'|)}$. A *large overlap* is defined with these sets. Then (1) of Theorem 79 holds (all requirements are for arrows that leave $y$, so the term $C_3L^{2}/n^{2}$ does not occur).
- *Counting* and *summing* are as there, with nine cells: at most $(a+1)^{9}$ patterns with a given $a$, and $a\le3M$. In the second alternative $(2M^{2})^{3M}2^{-M^{2}/8}e^{C_4L}\le n^{-L/9}$.

**The device.** Unchanged ($U$ has at most $4M$ points and two requirements for each, so at most $8M$ factors are dropped).

**The near pairs.** As there, word for word: the argument concerns arrows between $Q$ and points outside $R$, between $R$ and points outside $Q$, and at points of $O$, and uses of $t$ only that $t\le M$ (in $t\varsigma+\varsigma^{2}\le13L^{2}$). The near pairs contribute at most $27L^{3}n^{-1}E[W'']$.

**The swapped pairs.** As there, with (W2) for the points of $J'\cap T$, $J'\cap Q$ and $J'\cap O$ (there is no set $V$, so the middle term in the sum over $J'$ is $q\,4^{-(r-m')}$ in place of $2M4^{-(r-m')}$); $|R'|=r>q=|Q|$ gives $m'\ge1$ as before. The swapped pairs contribute at most $17L^{3}n^{-1}E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Step 3: given a good triple, the rest works with probability near 1

Fix $\omega=(R,Q,T)$ and condition on $G_\omega$. This involves only arrows that end in $R$ or $Q$. Let $O$ be the set of points outside $\mathcal U$ and $m$ the number of points of $\mathcal F$.

**Stage 0.** Every point of $R\cup Q\cup T$ sends an arrow into $T$ (these arrows end in $T$), except with probability $3M\,2^{-t}\le6M\,n^{-0.4}$.

**Stage 1 (the pools).** Divide $O$, in the order of the points, into $|Y|+1$ blocks of equal size (up to one point): $W_u$ for $u\in Y$, and $W_0$. Look at the arrows from $O$ to $T$, and let $Z_T$ be the set of points of $O$ that send none. For $u$ of type B or D look also at the arrows from $T$ to $W_u$. The *pool* $\Pi_u$ of $u\in Y$ is the set of points $w\in W_u$ with

- type Z: $w\in Z_T$;
- type B: $w\in Z_T$, and $w$ receives no arrow from $T$;
- type D: $w\notin Z_T$, and $w$ receives no arrow from $T$;
- type N: $w\notin Z_T$.

A point of $W_u$ lies in $\Pi_u$ with probability at least $2^{-2t}\ge n^{-0.8}$, independently; so $|\Pi_u|\ge n^{0.19}$ for every $u$ outside an event of probability $e^{-n^{0.1}}$. The arrows looked at so far are those that end in $R$, $Q$ or $T$, and those from $T$ to the blocks of the points of types B and D. No arrow between two points of $O$ has been looked at, no arrow from $R\cup Q$ to $O$, and no arrow from $T$ into the block of a point of type Z or N, or into $W_0$.

**Stage 2 (the clusters).**

- For $u$ of type B, D or N, $P_u$ is the set of the first $\lceil2L\rceil$ points of $\Pi_u$.
- Let $f_1,\dots,f_j$ be the points of type Z ($j\ge1$ by (M3)). $P_{f_i}=\Pi_{f_i}$ for $i\ge2$, and $P_{f_1}$ is the set of all points of $Z_T$ that are in no other cluster; it contains $\Pi_{f_1}$.
- $A$ is the set of all points of $O$ outside $Z_T$ that are in no cluster. It contains the points of $W_0$ outside $Z_T$, at least $n/(2m)$ of them outside an event of probability $e^{-cn}$.

**The arrows that must be present.** Outside an event of probability $O(1/n)$:

- *Into $P_u$, $u$ of type B, D or N, from a point outside $T$.* These arrows begin in $O\cup R\cup Q$ and end in $O$; they have not been looked at, and $P_u$ was chosen by arrows to and from $T$ only. A given point sends none with probability $2^{-\lceil2L\rceil}\le n^{-2}$.
- *Into $P_u$, $u$ of type N, from a point of $T$.* Not looked at; the same bound.
- *Into $P_{f_i}$ and into $A$.* $P_{f_i}$ contains $\Pi_{f_i}$, at least $n^{0.19}$ points of $W_{f_i}$ selected by their own arrows to $T$; $A$ contains at least $n/(2m)$ points of $W_0$ selected in the same way. No arrow into these blocks has been looked at. So every point sends an arrow into $P_{f_i}$ and into $A$, except with probability $2n2^{-n^{0.19}}$.
- *Into $R$, $Q$ and $T$.* By $G_\omega$, every point outside $Q$ sends an arrow into $R$ and every point outside $R\cup T$ sends one into $Q$. A point of $O$ sends an arrow into $T$ exactly if it is not in $Z_T$; the points of $\mathcal U$ do by stage 0.

**It is a partition.** The sets $R$, $Q$, $T$, $P_u$ ($u\in Y$) and $A$ are disjoint, non-empty and cover all points. By Lemma 38:

- $Z(R)=Q$ and $Z(Q)=R\cup T$: (f), (d1), (d2).
- $Z(T)=Z_T$ (stage 0), and $Z_T$ is the union of the clusters of types Z and B: these lie in $Z_T$ by their pools, the clusters of types D and N and $A$ lie outside it, and $P_{f_1}$ takes all remaining points of $Z_T$.
- $Z(P_u)=T$ for $u$ of type B or D: the points of $T$ send no arrow into $P_u$ by the pool, every other point sends one.
- $Z(P_u)=\emptyset$ for $u$ of type Z or N, and $Z(A)=\emptyset$.

So with $W$ the number of configurations for which $G_\omega$ holds and stages 0 to 2 succeed, $E[W]\ge(1-\varepsilon_n)E[W'']$, hence, since $E[W'']\to\infty$ by step 1, $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$ and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** Steps 1 and 3 in full. Step 2 as a list of changes to Theorem 79, which only remove things: the fourth set and its requirements.
- **Why $t=0.4L$.** A point of type B needs a pool of points with no arrows to or from $T$, about $n^{1-2t/L}$ of them, so $t<\frac12L$. A smaller $T$ makes the binomial factor $\binom{r+t}r$ smaller; at $t=0.4L$ the exponent is still $0.325$.
- **The exact expected number.** $\ln E[W'']=\ln(N\pi)$ from the formulas above, over the sizes with $L_0\le L<L_0+5$ (the size $t=\lfloor0.4L\rfloor$ has period $2.5$ in $L$; the referee's computation): its smallest value is $-9.7$, $-5.1$, $5.9$, $29.8$, $79.7$, $181.7$ for $L_0=20,40,80,160,320,640$ and its largest $10.6$, $25.8$, $56.6$, $119.4$, $246.3$, $501.5$. So at the worst positions of $n$ the expected number exceeds $1$ only from about $L=62.5$, and the smallest value is $0.283L$ at $L\approx640$, approaching the bound $0.325L$ slowly. This is a smaller expected number than in Theorems 79, 115 and 117 (about $e^{L}$): the price of the smaller $T$. Nothing was simulated.
- **The classifier.** `CentralFrames.mutualPairTyped` recognises these frames (status MOMENT); among the frames with at most six points they are 46973 and the four six-point classes above, none of them absent by any rule.
- Checked by a second AI session, not reviewed by a person. It went through step 2 of Theorem 79 line by line for triples and found that every step survives and that nothing there depends on $t$ being close to $L$; it tested Lemma 80 with $V=V'=\emptyset$ and unequal sizes on 305,000 patterns; it checked every "not looked at" claim of step 3; and its own test of (M1) to (M3) found the same five classes, none absent by any rule. It found no error, and extended the scan of the expected number to a full period of $t$ (my figures, over one unit of $L$, were slightly too favourable).

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: step 2 for triples and step 3 line by line (every "not looked at" claim is right; $T\to W_u$ is examined only for types B and D). Smallest $\ln E/L$: $-0.120$, $0.184$, $0.283$, $0.320$, $0.325$ at $L\approx40,\dots,40000$.
- *Lean: verified (24 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S118`, `S118_chi`, `S118_six` (`Maths/Statements/S118.lean`, `Maths/Random/S118*.lean`): the theorem under (M1)–(M3) as stated, at p = 1/2, limit only, with frame 46973 and the classes 24625023, 24625019, 20905711, 20445039 checked by `decide`; the second moment of Theorem 79 with the triples as its 4-tuples, sizes of frame 30639, first moment with constant 0.23 instead of 0.325, step 3 by a global event; the remarks not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
