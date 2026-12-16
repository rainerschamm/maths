# Theorem 178: Two leaves, one of them hosted, are present (seven-point classes 33817100283 and 38621150199)

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. From the one-point extensions of the axiom frame 16241663 ([Proposition 177](177-frame-29951-has-no-axiom-extension.md), remarks). [Index and notation](README.md).*

*In the classifier since 11 December 2026: rule `HostedLeafFrames.imageOfHostedLeafFrame` (status MOMENT, placed after the rule of Theorem 210), the images of $\mathcal F_A$ and $\mathcal F_C$; it settles exactly the two classes of the title, which until then were still counted as open.*

**The frame.** $\mathcal F_A$ has the central point $x$ and the non-central points $s,c,b,l_1,l_2,w$. Every arrow is present except

$$
s\not\to s,\quad c\not\to s,\quad b\not\to c,\quad b\not\to l_1,\quad b\not\to l_2,\quad w\not\to l_1 .
$$

So the sets of [Lemma 38](038-set-equations.md) are

$$
N_s=\{s,c\},\quad N_c=\{b\},\quad N_{l_1}=\{b,w\},\quad N_{l_2}=\{b\},\quad N_b=N_w=N_x=\emptyset .
$$

Without $w$ and $l_1$ this is frame 30639 ([Theorem 62](062-frames-30639-16239-present.md)); without $w$ it is the axiom frame 16241663, which is absent at $p=\tfrac12$ through a tie ([Theorem 106](106-two-leaves-tie.md)); and $w$ is a host for $l_1$. In the labels of 16241663 (absent arrows 31 32 34 45 55: $s=y_5$, $c=y_4$, $b=y_3$, $l_1=y_1$, $l_2=y_2$) it is the one-point extension with $w=y_6$ and the further absent arrow 61. Its class is 33817100283 in the list [seven-point-unsettled.txt](../seven-point-unsettled.txt) (missing arrows 13 42 43 45 56 66 there), which also contains the extension with absent arrow 62 (the two leaves are symmetric).

**The second frame.** $\mathcal F_C$ has the central point $x$ and the non-central points $r,q,b,l_1,l_2,w$; every arrow is present except

$$
r\not\to q,\quad q\not\to r,\quad b\not\to q,\quad b\not\to l_1,\quad b\not\to l_2,\quad w\not\to l_1,
$$

so $N_r=\{q\}$, $N_q=\{r,b\}$, $N_{l_1}=\{b,w\}$, $N_{l_2}=\{b\}$, $N_b=N_w=N_x=\emptyset$. Without $w$ and $l_1$ it is frame 40699 (type B of [Theorem 79](079-mutual-pair-frames-present.md), with $t=b$ and the leaf $v=l_2$); without $w$ it is the axiom frame 18841591, absent at $p=\tfrac12$ through a tie ([Theorem 145](145-mutual-pair-two-leaves-tie.md); absent arrows 14 41 52 53 54, $r=y_1$, $q=y_4$, $b=y_5$, $l_1=y_2$, $l_2=y_3$). It is the extension of 18841591 with the further absent arrow 62 (or, symmetrically, 63): class 38621150199 of [seven-point-unsettled.txt](../seven-point-unsettled.txt).

**Theorem 178.** Let $p=\tfrac12$. (a) The probability that a random frame has an $\mathcal F_A$-partition tends to $1$. (b) The same holds for $\mathcal F_C$.

**The idea.** In 16241663 the clusters $L_1,L_2$ of the two leaves must both lie among the points that receive no arrow from the cluster $B$ of $b$, and each must receive an arrow from every point outside $B$, so each needs about $L$ points. There are only just enough such points, and the powers of $n$ cancel. With the host $w$, the cluster $L_1$ only has to receive an arrow from the points of the small clusters: the points that send no arrow into $L_1$ go to the cluster of $w$. So $L_1$ can have about $3\log_2L$ points, and the configurations are those of frame 30639 with the leaf cluster enlarged by these points. The enlargement costs a factor $L^{-O(1)}$ in the expected number, against $e^{0.42L}$.

## Proof of (a)

Throughout $q=\tfrac12$ and $L=\log_2n$. Let $k,c,b$ and $j=\lceil L\rceil$ be the sizes of [Theorem 62](062-frames-30639-16239-present.md) for frame 30639, with $\gamma=n2^{-k}/L$, $\beta'=n2^{-c}/L$ and $\beta=n2^{-b}/L\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$. Let $j_1=\lceil3\log_2L\rceil$ and fix an order of the $n$ points.

**Configurations.** For disjoint sets $S,C,B,P$ of sizes $k,c,b,j+j_1$, let $L_1$ be the first $j_1$ points of $P$ in the fixed order and $L_2=P\setminus L_1$, and let $O$ be the remaining points. Let $G'_\omega$ be the event of Theorem 62 for frame 30639, with the one change in italics:

- no arrow from $C$ to $S$, from $B$ to $C$, or from $B$ to $P$;
- every point outside $S\cup C$ sends an arrow into $S$; every point outside $B$ sends an arrow into $C$; every point sends an arrow into $B$; *every point outside $B$ sends an arrow into $L_2$*;
- every point of $O$ receives an arrow from $B$.

As in Theorem 62, $C=Z(S)\setminus S$, $B=Z(C)$, and $P$ is the set of points outside $S\cup C\cup B$ that receive no arrow from $B$. So $S$ determines $P$, and hence $L_1$ and $L_2$, and at most one configuration has first set $S$. Call an independent $k$-set $S$ *good* if $G'_\omega$ holds for some configuration $\omega$ with first set $S$, and let $W'$ be the number of good sets.

**First moment.** Compare with the configurations of Theorem 62, where $|P|=j$ and every point outside $B$ sends an arrow into $P$. For a fixed $S$, the number of configurations and their probability change as follows:

- the number of choices of $P$ gains a factor $\binom{n'}{j+j_1}/\binom{n'}{j}$, with $n'=n-k-c-b$;
- the $j_1$ extra points of $P$ add $j_1b$ arrows from $B$ that must be absent;
- the $j_1$ extra points no longer need an arrow from $B$;
- the requirement on arrows into $L_2$ is the same as the old one into $P$, since $|L_2|=j$.

The requirements of the points of $S\cup C\cup P$ change by a factor $1+O(L^2/n)$. So

$$
\frac{E[W']}{E[W]}=(1+o(1))\prod_{t=1}^{j_1}\frac{n'-j-t+1}{j+t}\cdot\frac{2^{-b}}{1-2^{-b}}\ \ge\ \Big(\frac{\beta L(1-o(1))}{L+j_1+1}\Big)^{j_1}\ \ge\ (2\sqrt2+o(1))^{-j_1}\ \ge\ L^{-5}
$$

for large $n$, where $W$ is the count of Theorem 62. By Theorem 62, $E[W]\ge L^{-C}e^{0.42L}$, so $E[W']\ge L^{-C-5}e^{0.42L}\to\infty$. Also, as there, $\sigma'\ge n^{-C}$ for the probability $\sigma'$ that a given independent $k$-set is good.

**Second moment.** The proof of Theorem 62 goes through for $W'$, with the following checks.

- *$i\le\varepsilon L$ ([Lemma 63](063-determined-few-common.md)).* The pairs of clusters without arrows are the same ($C\to S$, $B\to C$, $B\to P$, $S\to S$), so $\Lambda$ is given by the same formula. In the bound for the products, the second factors count points of $C\cup P$, of $S'$ or of $S$, at most $2L+j_1+2$ instead of $2L+1$. So the products are at most $\frac23(L+j_1+2)\,a$, and $q^{-\Lambda}\le n^{(\frac23+2\varepsilon+o(1))a}$.
- *Steps 1 to 3 of [Lemma 48](048-frame-215-few-common.md)* bound the requirements of the points outside all eight sets. A requirement into $L_2$ (a set of $j$ points with $n2^{-j}\le1$) is of the same kind as the requirement into $P$ there. The count of pairs with given overlaps is $N_\omega^2(10L^2/n)^a$, since all sets have at most $L+j_1+1$ points.
- *$\varepsilon L<i\le L/2$.* There is at most one configuration per set $S$, and $\sigma'\ge n^{-C}$.
- *$i>L/2$.* The argument of [Lemma 49](049-frame-215-many-common.md) uses only that the clusters have $O(L)$ points.

Hence $E[W'^2]/E[W']^2\to1$, and by Chebyshev's inequality $P(W'<\frac12E[W'])\to0$.

**The cluster $L_1$.** Call a good set $S$ *fit* if in addition

- (e1) every point of $S\cup C\cup P$ sends an arrow into $L_1$.

Fix a configuration $\omega$. The event $G'_\omega$ and the independence of $S$ do not involve any arrow from $S\cup C\cup P$ into $L_1$:

- the absent arrows of $G'_\omega$ start in $C$ or $B$ and end in $S$, $C$ or $P$, and those ending in $L_1$ start in $B$;
- the required arrows from points of $S\cup C\cup P$ go into $S$, $C$, $B$ or $L_2$;
- the arrows of the last condition start in $B$;
- independence concerns arrows inside $S$.

So, given $G'_\omega$, (e1) fails with probability at most $(k+c+j+j_1)\,2^{-j_1}\le4L\cdot L^{-3}$. Hence the expected number of good sets that are not fit is at most $4L^{-2}E[W']$. By Markov's inequality it exceeds $\frac12E[W']$ with probability at most $8L^{-2}$. So with probability tending to $1$ there is a fit set.

**Two uniform facts.** With probability tending to $1$:

- (u1) for every set $T$ of $j_1$ points, $|Z(T)|\le n/4$, and every point $u$ sends an arrow into $V(\mathcal G)\setminus(Z(T)\cup X)$ for every set $X$ of at most $6L$ points;
- (u2) for every set $T$ of $j_1$ points, $|Z(T)|\ge(n-j_1)2^{-j_1}/2$, and every point $u$ sends an arrow into $Z(T)\setminus X$ for every set $X$ of at most $6L$ points.

Fix $T$ and $u$. For (u1): $|Z(T)|$ is binomial with mean at most $n/L^3$, so $P(|Z(T)|>n/4)\le e^{-cn}$. Whether a point $v\notin T\cup\{u\}$ lies outside $Z(T)$ depends only on its arrows into $T$, so, given $Z(T)$, the arrows from $u$ to the at least $3n/4-j_1-1$ points of $V(\mathcal G)\setminus(Z(T)\cup T\cup\{u\})$ are independent fair coins, and $u$ misses all but $6L$ of them with probability at most $\binom n{6L}2^{-(n/2)}$. For (u2): $|Z(T)|$ is binomial with mean at least $(n-j_1)2^{-j_1}\ge n/(2L^3)$, so it is smaller than half of that with probability at most $e^{-n/(16L^3)}$. Whether a point $v\notin T\cup\{u\}$ lies in $Z(T)$ depends only on the arrows from $v$ into $T$. So, given $Z(T)$, the arrows from $u$ to the points of $Z(T)\setminus\{u\}$ are independent fair coins. Then $u$ misses all but $6L$ of them with probability at most $\binom{n}{6L}2^{-(n/(4L^3)-6L-1)}$. A union bound over the at most $n^{j_1+1}=2^{O(L\log L)}$ choices of $T$ and $u$ completes (u1) and (u2).

**The partition.** Let $S$ be fit, with configuration $(S,C,B,P)$, $P=L_1\cup L_2$. Put

$$
P_w=Z(L_1)\cap O,\qquad A=O\setminus P_w .
$$

Both are non-empty for large $n$: $|P_w|\ge|Z(L_1)|-6L$ by (u2), and $A=O\setminus Z(L_1)$ contains all but at most $6L$ points of $V(\mathcal G)\setminus Z(L_1)$, which has at least $3n/4$ points by (u1). Now check the equations of Lemma 38.

- $Z(S)=S\cup C$, $Z(C)=B$, $Z(B)=\emptyset$: from $G'_\omega$, as for frame 30639.
- $Z(L_2)=B$: $B$ sends no arrow into $P\supseteq L_2$, and every point outside $B$ sends one into $L_2$.
- $Z(L_1)=B\cup P_w$:
  - $B$ sends no arrow into $L_1$;
  - the points of $S\cup C\cup P$ send one, by (e1);
  - a point of $O$ sends none exactly when it is in $P_w$.
- $Z(P_w)=\emptyset$, by (u2) with $T=L_1$ and $X=S\cup C\cup B\cup P$.
- $Z(A)=\emptyset$, by (u1) with $T=L_1$ and $X=S\cup C\cup B\cup P$, since $A=V(\mathcal G)\setminus(Z(L_1)\cup X)$.

(The term $i=k$ of the second moment, $1/E[W']$, is as in Theorem 62.)

So $(A,P_s=S,P_c=C,P_b=B,P_{l_1}=L_1,P_{l_2}=L_2,P_w)$ is an $\mathcal F_A$-partition. **Q.E.D.** for (a).

## Proof of (b)

The same construction on top of Theorem 79, type B. Let $r,q,t,v$ (sizes) and $\rho,\varsigma,\tau$ be as there for type B, so $\tau=n2^{-t}\in(\frac L{2\sqrt2},\frac L{\sqrt2}]$ and $v=\lceil L\rceil$. Let $j_1=\lceil3\log_2L\rceil$ and $M=L+j_1+1$.

**Configurations.** $\omega=(R,Q,T,V)$ with $|V|=v+j_1$; $V_1$ is the first $j_1$ points of $V$ in a fixed order, $V_2=V\setminus V_1$. $G'_\omega$ is the event (f), (d1) to (d5) of Theorem 79 for type B, with (d4) replaced by "every point outside $T$ sends an arrow into $V_2$". As there:

- $Q=Z(R)$, $T=Z(Q)\setminus R$;
- $V$ is the set of points outside $R\cup Q\cup T$ that receive no arrow from $T$, by (f) and (d5);
- so $R$ determines the configuration, $V_1$ and $V_2$ included.

Let $W'$ be the number of configurations for which $G'_\omega$ holds.

**First moment.** Compared with Theorem 79 the leaf class has $j_1$ more points, which receive no arrow from $T$ (forbidden) and need none, and the requirement into $V_2$ ($|V_2|=v$) replaces the one into $V$. As in (a), $E[W']/E[W]\ge(\tau(1-o(1))/(v+j_1+1))^{j_1}\ge(2\sqrt2+o(1))^{-j_1}\ge L^{-5}$. So $E[W']\ge L^{-5}e^{0.4L}$ by step 1 of Theorem 79.

**Second moment.** Step 2 of Theorem 79 goes through with $M=L+j_1+1$ in place of $L+1$:

- [Lemma 80](080-coinciding-arrows-mutual-pair.md) assumes only that all eight sets have at most $M$ points, so it holds as stated.
- *Far pairs.* The count of pairs is $N(M^2/n)^a$. The first alternative gives the factor $(M^2n^{-1}2^{\frac34M})^a\le(M^2(4L^3)^{3/4}n^{-1/4})^a$, since $2^M\le4L^3n$. In the second alternative, $2^M/n\le4L^3$ replaces $2^M/n=2$, and $(4L^3M^2)^{4M}2^{-M^2/8}e^{C_4L}\le n^{-L/9}$ still holds. The requirements of the outside points into $V_2$ are of the same kind as those into $V$.
- *Near pairs.* $m=r-x_{RR'}<r-\frac34M<L/4$, and the estimates use only $|R|,|Q|$, $t\varsigma+\varsigma^2\le13L^2$ and $4M\cdot4^m\le n$.
- *Swapped pairs.* The same: only $R$, $Q$, $T$ enter, and $2M$ in place of the bound on $|Q\cup V|$ in $\gamma''$.

So $E[W'^2]\le(1+o(1))E[W']^2+(1+o(1))E[W']$, and $W'\ge\frac12E[W']$ with probability tending to $1$.

**The cluster $V_1$.** Call a good configuration *fit* if every point of $R\cup Q\cup V$ sends an arrow into $V_1$. The event $G'_\omega$ does not involve these arrows:

- the forbidden arrows into $V_1$ start in $T$;
- (d1) to (d4) concern arrows into $R$, $Q$, $T$ and $V_2$;
- (d5) concerns arrows from $T$.

So a good configuration fails to be fit with probability at most $3M\cdot2^{-j_1}\le4L^{-2}$, and as in (a) a fit configuration exists with probability tending to $1$.

**The partition.** Put $P_w=Z(V_1)\cap O$ and $A=O\setminus P_w$. With (u1), (u2) of (a) (with $6M$ for $6L$), check the equations of Lemma 38:

- $Z(R)=Q$, $Z(Q)=R\cup T$ and $Z(T)=\emptyset$, as in Theorem 79;
- $Z(V_2)=T$: by (f) and the new (d4);
- $Z(V_1)=T\cup P_w$: $T$ sends no arrow into $V\supseteq V_1$, the points of $R\cup Q\cup V$ send one (fit), and a point of $O$ sends none exactly when it is in $P_w$;
- $Z(P_w)=Z(A)=\emptyset$, by (u2) and (u1) with $T=V_1$ and $X=R\cup Q\cup T\cup V$.

The points of $P_w$ lie in $O$, so they send arrows into $R$, $Q$, $T$ and $V_2$, as $w$ requires. **Q.E.D.**

## Remarks

- **What it rests on.** (a): Theorem 62 with Lemmas 63, 47 to 49 and the first-moment bound of Lemma 46 as adapted there. (b): Theorem 79 with Lemma 80. All for $p=\tfrac12$. The proofs change only the size of the leaf cluster and the set into which the requirement goes.
- **Why the host is needed.** In (a), without $w$ the points that send no arrow into $L_1$ have nowhere to go, so $L_1$ needs about $L$ points like $L_2$, and the two leaves together need about $2L$ points among those that receive no arrow from $B$. That is the tie of Theorem 106; in (b) it is the tie of Theorem 145.
- **For the extensions of 16241663 and 18841591** ([Proposition 177](177-frame-29951-has-no-axiom-extension.md), remarks). (a) settles two of the three labelled extensions of 16241663 that were open (absent arrow 61 or 62 added): they are present. The third (absent arrow 64, a host for $c$) is not treated here. (b) settles both open extensions of 18841591 (absent arrow 62 or 63). So **18841591 has no one-point extension that is an axiom frame** at $p=\tfrac12$: its other 2,046 labelled extensions are present (3: with absent arrow 61 or 64 by [Theorem 58](058-anchored-out-seed.md), with 65 by Theorem 118, $p=\tfrac12$) or have an absent image (2,043), by the classifier.
- Checked by a second AI session, not reviewed by a person. Correct for (a), (b) and the remark on 18841591 (recomputed: 2,043 extensions with an absent image, 3 present, the 2 open ones are $\mathcal F_C$ and its twin). It found one gap, now fixed: the first uniform fact was stated for all large sets, which is false; it is now stated for the complements of the sets $Z(T)$, which is what the partition uses.
- *Lean: verified conditionally (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S178.S178a_of_fit`, `S178c_of_fit`, `s178_notE_tendsto` (`Maths/Statements/S178.lean`): the partitions and the uniform facts; presence assumes a fit good configuration with probability → 1. **Not verified:** the first and second moments of W′. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S178.S178a`, `S178c` (`Maths/Statements/S178B.lean`, `Maths/Random/S178B*.lean`), at p = 1/2, the limit only, unconditionally: |L₂| enlarged by j₁ points so that the second moments of Theorems 62 and 79 apply unchanged; L₁ a fixed j₁-subset of P. No error found. Only the standard axioms; the Lean statement is still to be read by the author.
