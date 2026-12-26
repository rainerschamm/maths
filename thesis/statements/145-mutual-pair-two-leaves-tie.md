# Theorem 145: A mutual pair, a node and two leaves, at the margin of the criterion

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This is [Theorem 106](106-two-leaves-tie.md) with the head of the chain changed. In Theorem 106 the chain is a point $s$ without a loop and a point $c$ hanging on it; here it is a *mutual pair* $r,q$ (no arrows between them in either direction). As there, the criterion of Theorems [88](088-first-moment-criterion.md) and [90](090-criterion-with-leaves.md) fails for exactly one set $S_0$ of five points, at a tie: the powers of $n$ cancel and four factors $(\log n)^{-1/2}$ decide.

## Statement

**Theorem 145.** Let $p=\tfrac12$ and let $\mathcal F$ be a frame with a central point. Suppose there is a set $S_0=\{r,q,b,l_1,l_2\}$ of five points such that

1. $S_0$ is not excluded, and all five of its points are forced;
2. there is no arrow between $r$ and $q$ in either direction; an arrow between $q$ and $b$ is absent (in at least one direction); the arrows $b\to l_1$ and $b\to l_2$ are absent;
3. every $S\subsetneq V$ other than $S_0$ is excluded, crudely bounded, or sharply bounded with leaves (for $p=\tfrac12$).

Then, for a constant $C$ and all large $n$,

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le\frac C{(\log n)^{2}} .
$$

In particular $\mathcal F$ is absent for $p=\tfrac12$.

**Corollary 145.** The six-point class 18841591 (absent arrows 14 41 52 53 54) is absent for $p=\tfrac12$.

*Proof of the corollary.* Take $r=y_1$, $q=y_4$, $b=y_5$, $l_1=y_2$, $l_2=y_3$: there is no arrow between $y_1$ and $y_4$ (14, 41), $y_5\not\to y_4$ (54), and $y_5\not\to y_2$, $y_5\not\to y_3$ (52, 53). `CentralFrames.pairTwoLeafTie` checks hypotheses 1 to 3: the only set not covered by Theorems 88 and 90 (`CentralFrames.criterionRule(e, mask) == 0`) is $S_0=\{y_1,\dots,y_5\}$; it is not excluded (the only large point is the central one, which has arrows to and from every point), and all five of its points are forced (the only pattern of a large point is $S_0$ itself). **Q.E.D.**

In the notation of Lemma 38 the clusters are $R=P_1$, $Q=P_4$, $T=P_5$, $V_1=P_2$, $V_2=P_3$ with $Z(R)=Q$, $Z(Q)=R\cup T$, $Z(T)=\emptyset$, $Z(V_1)=Z(V_2)=T$: the class is frame 40699 (type B of [Theorem 79](079-mutual-pair-frames-present.md)) with the point $v$ doubled, and $T$ small.

## Proof

Notation as in the proofs of Theorems 88, 91 and 106: $L=\log_2n$, $M=|V|$, the thresholds $b_j=B_j$, the good configurations ($k_t\ge K_1$ for forced $t$), $\tau$, $K=\lfloor L-\log_2L\rfloor$, $A=K-K_1$ with $2\le A\le c_0\log_2L$, $u_t=n2^{-t}$, $\Lambda=u_K\in[L,2L)$, $\mu=\Lambda/K\in[1,2.1]$, $\chi(w)=w-1-\ln w\ge0$, and $g(z,t)=z^{t}/t!$.

By (1) of Theorem 88 the probability of a partition is at most the sum over $j$ and $S$ of the probabilities that a partition has exactly the small clusters of $S$. For $S\ne S_0$ these are at most $L^{C}n^{-\varepsilon}$ by hypothesis 3 and the proofs of Theorems 88 and 90. So let $S=S_0$, fix $j$; the bad configurations contribute at most $n^{-Mb_j}$. In a good configuration all five clusters have at least $K_1$ and at most $b_j=L^{O(1)}$ points (all five points are forced); write $r'=|P_r|$, $q'=|P_q|$, $b'=|P_b|$. Since all five points are forced and $S_0$ is not excluded, the pattern of every large point contains $S_0$ (hypothesis 1 and the remark after the definition of forced points in Theorem 88): every point outside the five small clusters lies in a large cluster whose point has arrows to all points of $S_0$.

### Reduction to a sum over three clusters

This is the reduction of Theorem 106 with $(P_s,P_c,P_b)$ replaced by $(P_r,P_q,P_b)$. If a partition has the small clusters $P_r,P_q,P_b,P_{l_1},P_{l_2}$, let $R$ be the set of points outside $P_r\cup P_q\cup P_b$ that receive no arrow from $P_b$. Then:

- (n1) no arrow from $P_r$ to $P_q$, none from $P_q$ to $P_r$, and none between $P_q$ and $P_b$ in the absent direction (if both arrows between $q$ and $b$ are absent, we use one of them);
- (n2') every point outside $P_r\cup P_q\cup P_b\cup R$ sends an arrow into each of $P_r$, $P_q$, $P_b$ (such a point is not in a small cluster, since the leaves lie in $R$ (as $b\not\to l_1,l_2$), so it is in a large cluster, whose pattern contains $S_0$);
- (n3) $P_{l_1},P_{l_2}$ are disjoint subsets of $R$ with at least $K_1$ points each, and every point outside the five small clusters sends an arrow into each of them.

Fix $P_r,P_q,P_b$ and condition on the arrows out of $P_b$ to points outside $P_r\cup P_q\cup P_b$; they determine $R$. Given $R$, (n1) concerns arrows inside $P_r\cup P_q\cup P_b$, (n2') arrows into these sets from points outside them and outside $R$, and (n3) arrows into points of $R$ from points outside $P_r\cup P_q\cup P_b$. These are three disjoint sets of arrows, and none of them is an arrow from $P_b$ to a point outside $P_r\cup P_q\cup P_b$ (an arrow of (n1) from $P_b$ to $P_q$, used when $b\not\to q$, ends inside $P_q$, so it is not used to define $R$). So, given $R$, the three events are independent and independent of the conditioning; by Markov's inequality the probability of (n3) is at most $\min(1,N_2(R))$ with $N_2$ as in Theorem 106 (the expected number of ordered pairs of disjoint subsets of $R$ with at least $K_1$ points each, each reached by the $n-O(b_j)$ outside points; $N_2$ depends only on $|R|$). By (3) of Theorem 88, $P(\text{n2'}\mid R)\le2e^{-u_{r'}-u_{q'}-u_{b'}}e^{3|R|\tau/n}$, and $|R|$ is binomial with mean at most $u_{b'}\le\tau$, so $|R|\le\sqrt n$ except with probability $e^{-\sqrt n}$ (negligible even after the union over the at most $n^{3b_j}$ triples), and then the last factor is $1+o(1)$. Also $P(\text{n1})=2^{-2r'q'-q'b'}$. The number of triples $(P_r,P_q,P_b)$ with these sizes is at most $n^{r'+q'+b'}/(r'!\,q'!\,b'!)$, and

$$
n^{r'}2^{-r'q'}=u_{q'}^{r'},\qquad n^{q'}2^{-r'q'}=u_{r'}^{q'},\qquad n^{b'}2^{-q'b'}=u_{q'}^{b'} .
$$

So the contribution of the good configurations is at most $2T(1+o(1))$, with

$$
T=\sum_{r',q',b'\ge K_1}g(u_{q'},r')\,g(u_{r'},q')\,e^{-u_{r'}-u_{q'}}\ g(u_{q'},b')\,e^{-u_{b'}}\ m(b'),\qquad m(b')=E\big[\min(1,N_2(R_{b'}))\big],
$$

$R_{b'}$ binomial with mean at most $u_{b'}$.

**Claim.** $T\le C_0K^{-2}$.

Given the claim, the $M+1$ values of $j$ and the other contributions give the theorem.

### The leaves

$m(b')$ is exactly the quantity of Theorem 106, and its bounds (a) (small regions, $|R|\le2K-2$, used when $u_{b'}\le1.9K$) and (b) (large regions, $P(R\ge2K-1)\le21\,g(u_{b'},2K-1)e^{-u_{b'}}(1+o(1))$ when $u_{b'}\le1.9K$; $m(b')\le1$ when $u_{b'}>1.9K$) apply without change: they use only that $R$ is binomial with mean at most $u_{b'}$ and the definition of $N_2$. So $T\le T_{\rm a}+T_{\rm b}+T_{\rm c}$ as there.

### The head: what changes

Write $r'=K+a$, $q'=K+\ell$, $b'=K+i$ with $a,\ell,i\ge-A$, and

$$
x=u_{r'}/K=\mu2^{-a},\qquad w=u_{q'}/K=\mu2^{-\ell},\qquad y=u_{b'}/K=\mu2^{-i}.
$$

By (1) of Theorem 91 and Stirling's bound,

$$
g(u_{q'},r')\le\frac{(ew)^{K}}{\sqrt{2\pi K}}w^{a},\qquad g(u_{r'},q')\le\frac{(ex)^{K}}{\sqrt{2\pi K}}x^{\ell},\qquad g(u_{q'},b')\le\frac{(ew)^{K}}{\sqrt{2\pi K}}w^{i}.
$$

The factor of the head and of $b$ in a term of $T$ is therefore at most $(2\pi K)^{-3/2}w^{a+i}x^{\ell}e^{KH}$ with

$$
H=(1+\ln w)+(1+\ln x)+(1+\ln w)-x-w-y=-\chi(x)+\Big(2\ln2-2\chi\big(\tfrac w2\big)\Big)-y, \tag{h}
$$

using $1+\ln x-x=-\chi(x)$ and $2+2\ln w-w=2\ln2-2\chi(\frac w2)$. In Theorem 106 the same factor is $(2\pi K)^{-3/2}x^{a+\ell}w^{i}e^{KH'}$ with $H'=(2\ln2-2\chi(\frac x2))-\chi(w)-y$. The two have the same form: $2\ln2-y$ minus a sum of two non-negative terms that vanish together at one point of the lattice ($x=1$, $w=2$ here; $x=2$, $w=1$ there). Every estimate of Theorem 106 that concerns the head uses only $H'\le2\ln2-y$, the location of its zero, and the size of the prefactors; we check these for $H$.

*$T_{\rm b}$ (the main term).* With (b), a term of $T_{\rm b}$ is at most

$$
\frac{C}{K^{2}}\cdot\frac1y\cdot e^{-K(\chi(x)+2\chi(w/2)+2\chi(y))}\ w^{a+i}x^{\ell}, \tag{c}
$$

because $H+(2+2\ln\frac y2-y)=-\chi(x)-2\chi(\frac w2)-2\chi(y)$ (the second bracket is the exponent of $g(u_{b'},2K-1)e^{-u_{b'}}$ per $K$, as in Theorem 106: $2+2\ln\frac y2-2y+y=-2\ln2-2\chi(y)+y$). The exponent is $0$ only for $x=1$, $w=2$, $y=1$, that is $\mu=1$ with $(a,\ell,i)=(0,-1,0)$ or $\mu=2$ with $(a,\ell,i)=(1,0,1)$; this is the tie. The sum over $a,\ell,i\ge-A$ of $e^{-K(\cdots)}w^{a+i}x^{\ell}/y$ is bounded by a constant:

- Lower bounds on the lattice ($\mu\in[1,2.1]$): $\chi(\mu2^{-a})\ge|a|/5$ for $a\le-1$ or $a\ge3$; $\chi(\mu2^{-i})\ge|i|/5$ for $i\le-1$ or $i\ge3$; $2\chi(\mu2^{-\ell-1})\ge2|\ell+1|/5$ for $\ell\le-2$ or $\ell\ge2$. (For index $j\le-1$ the argument is at least $2^{|j|}$ and $\chi(2^{|j|})=2^{|j|}-1-|j|\ln2\ge|j|/5$, with $\chi(2)=0.307$; for index $3$ the argument is at most $2.1/8$ and $\chi(2.1/8)=0.600$; for index $j\ge4$, $\chi(z)\ge\ln(1/z)-1\ge j\ln2-\ln2.1-1\ge j/5$.) These are the bounds of Theorem 106, with $\ell+1$ in place of $\ell$.
- Prefactors. Each of $w^{a}$, $w^{i}$, $x^{\ell}$ has the form $\beta^{j}$ with $\beta=\mu2^{-k}$ for two indices $j,k\ge-A$. It exceeds $1$ only if $\beta>1$ and $j>0$, which needs $k\le1$, so $|k|\le A+1$ and $\beta^{j}\le2^{(A+2)j}$; or if $\beta<1$ and $j<0$, so $|j|\le A$ and $\beta^{j}\le2^{A|k|}$. In both cases $\beta^{j}\le2^{(A+2)(|j|+|k|)}$, and $1/y\le2^{|i|+1}$. So the prefactor of a term is at most $2^{3(A+2)(|a|+|\ell|+|i|)+|i|+1}=e^{O(\log L)(|a|+|\ell|+|i|)}$.
- Call an index *out of range* if $a\notin\{0,1,2\}$, $\ell\notin\{-1,0,1\}$, $i\notin\{0,1,2\}$ respectively. If at least one index is out of range, $\chi(x)+2\chi(\frac w2)+2\chi(y)\ge\sigma/5$, where $\sigma\ge1$ is the sum of the absolute values of the out-of-range indices (with $|\ell+1|$ for $\ell$), while the prefactor is at most $e^{O(\log L)(\sigma+6)}$ because the in-range indices are bounded. As $K/5\gg\log L$, these terms add up to $o(1)$. The $27$ terms with all indices in range have exponent $\le0$ and bounded prefactors.

Hence $T_{\rm b}\le C_0K^{-2}/3$.

*$T_{\rm c}$ ($u_{b'}>1.9K$, $m(b')\le1$).* A term is at most the prefactor times $e^{KH}$, and $H\le2\ln2-y<2\ln2-1.9<-0.51$. With the prefactors handled as above, $T_{\rm c}\le e^{-0.5K}$.

*$T_{\rm a}$ (small regions).* By (a) of Theorem 106, a term is at most the prefactor times $L^{O(1)}$ times $e^{K(H-4+2(1+\ln y))}$, and $H-4+2+2\ln y\le2\ln2-y+2\ln y-2\le4\ln2-4<-1.2$ (maximum at $y=2$). So $T_{\rm a}\le e^{-K}$.

So $T\le C_0K^{-2}$, which is the claim. **Q.E.D.**

## Remarks

- **Why it is a tie.** The mutual pair $R,Q$ with $|R|\approx K$, $|Q|\approx K-1$ (so $u_{|R|}\approx K$, $u_{|Q|}\approx2K$) costs nothing at the exponential scale, and the region $Z(Q)\setminus R$, of mean $u_{|Q|}\approx2K$, must be exactly the cluster $T$; the cheapest is $|T|\approx K$ (a lower deviation of $Z(Q)\setminus R$, cost $e^{-K\chi(2)}$ hidden in $-2\chi(w/2)$ after the gain $g(u_{q'},b')$), and then $T$, of size about $K$, must leave room for two leaves of about $K$ points each in the set of points that receive no arrow from it, which has mean about $K$: $|R|$ twice its mean. The exponents add up to exactly $0$ at one position of $n$ per period ($\mu=1$), and to a negative multiple of $L$ elsewhere. What is left are the four factors $K^{-1/2}$ of the prescribed sizes $r',q',b'$ and $|R|\approx2K$.
- **The direction of the absent arrow between $q$ and $b$ does not matter**, as in Theorem 106: the count uses only $2^{-q'b'}$, and an arrow from $P_b$ into $P_q$ is not used to define $R$.
- **Numerics.** `scripts/thm145_expected.py` computes, for class 18841591 with exact binomials and all sizes, the capped sum (with $E[\min(1,N_2(R))]$), the main term with $P(R\ge2K-1)$, and the uncapped expected number. Natural logarithms, maximum (minimum) over 16 positions of $n$ per period (8 at $L=128$):

  | $L$ | $K$ | capped max (min) | main term max (min) | uncapped max |
  |---|---|---|---|---|
  | 16 | 12 | −9.57 (−11.14) | −6.14 (−8.05) | 46.5 |
  | 32 | 27 | −11.46 (−17.12) | −7.92 (−14.10) | 86.9 |
  | 64 | 58 | −12.93 (−27.82) | −9.41 (−24.83) | 171.3 |
  | 128 | 121 | −14.35 (−48.04) | −10.86 (−45.07) | 346.9 |

  The maximum of the main term falls by $1.45$ to $1.8$ per doubling of $L$ ($K^{-2}$ gives $\ln4=1.39$); the minimum falls linearly in $L$ (the positions away from the tie). The uncapped expected number grows roughly like $n^{4}$: it counts the pairs of leaves inside one large region $R$.
- **The sibling class 20904703** (absent arrows 24 31 42 53 54) looks similar (frame 40699 with a point missed by $v$), but it is **not** covered and the method fails there: its leaf $V\subseteq\{\text{points receiving no arrow from }T\}$ must in turn leave room for a leaf $X$ of its own, so $V$ is a free subset of that region, not just a size condition on it. The capped first moment over $(R,Q,T)$ and $V$ (with $X$ only through $P(|\{\text{non-receivers of }V\}|\ge K_1)$) *grows*: its leading exponent is between $0.29K$ and $0.46K$ at every position of $n$ (`scripts/class20904703_exponent.py`), and exactly (`scripts/class20904703_capped.py`) its logarithm is at most $-1.0$, $4.6$, $17.4$, $44.9$ (maximum over 8 positions) at $L=16,32,64,128$. A smaller estimate (which falls) is obtained only by putting the whole region into $V$, which a partition does not need: points of that region may lie in the central cluster or in $X$.
- **New axiom.** If the classifier gives the class the status TIE (it is now OPEN, so it has no kernel and no smaller absent p-morphic image: KERNEL and TRANSFER do not apply), it is an irredundant axiom ([Corollary 12](012-minimal-absent-frames.md); [axioms.md](../axioms.md)), like the two classes of Theorem 106.
- **Which frames the hypotheses accept.** `CentralFrames.pairTwoLeafTie` accepts no frame with four or five points, and with six points 18841591 (OPEN) and 186,787 classes that are already absent (59,395 KERNEL, 106,169 TRANSFER, 21,223 SPARSE); no present or oscillating class (`predicate-run.txt`).
- **Precisions from the check.** (i) For 18841591 every set $S\ne S_0$ is *excluded* by Theorem 88 (36 by (E1), 13 by (E2), 13 by (E3)); none needs the crude or sharp bounds, leaves, or Theorems 108 to 110, and the corollary depends only on Theorem 88, section 3, for those sets. The predicate uses `criterionRule`, which includes Theorems 108 to 110; no accepted class needs them (the counts are the same with `jointAllowed` and `pinnedAllowed` switched off). (ii) For $S_0$ the good configurations are bounded directly by a union over the triples $(P_r,P_q,P_b)$ with the leaves inside one event, as in Theorem 106; Theorem 90 allows (1) to be taken over any covering family. (iii) In the bounds for $T_c$ and $T_a$ the decay in $i$ comes from $-Ky$ with $y\ge2^{|i|}$ (for $T_c$) and from $2K\ln y$ as $y\to0$ (for $T_a$).
- Checked by a second AI session, not reviewed by a person. It found no mathematical error; it verified the reduction to $S_0$ mask by mask with its own implementation, that Theorem 106's leaf bounds apply unchanged, every exponent and the lattice and prefactor bounds, and recomputed the table independently (also at $L=256$: $-16.33$; $\ln(K^{2}T_{\max})$ stays between $-5.3$ and $-4.6$ from $L=16$ to $256$, consistent with $K^{-2}$). No presence or oscillation rule of the classifier holds for the class, and none for any frame the predicate accepts.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the bound holds at every $n$; at the worst positions ($u_{r'}=K(1+o(1))$) the capped sum is $T\cdot K^2\to0.0089$, so the rate $K^{-2}$ is sharp. In the earlier check note, the value at $L=256$ is $-15.76$ at the true worst position ($-17.17$ at $512$, $-18.56$ at $1024$), and $\ln(K^2T_{\max})$ lies in $[-4.87,-4.72]$, essentially constant (the figures $-16.33$ and $-5.3$ to $-4.6$ were grid artefacts). The classifier rule now allows only Theorems 88 and 90 for the other sets, as the statement says.
- *Lean: verified (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S145` and its corollary (18841591); `Maths/Statements/S091.lean`, `Maths/Random/S091*.lean`, at p = 1/2, with a weaker rate than the book's (extra log log n factors); the sets other than S₀ must satisfy the criterion of Theorem 90 (not 108–110). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the addendum (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S145A` (`Maths/Statements/S091Add.lean`): the other sets may satisfy the refined criterion (Theorems 90, 108–110, 144). Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claims of the TIE classes verified (26 December 2026)* (`Maths/Statements/S091AxData.lean`, `S091Ax.lean`; theorems `S091Ax_axiom`, `S091Ax_images`, `S091Ax_independent`): all 23 TIE classes (Theorems 91, 106, 145, 111 and the addendum) are axiom frames at p = 1/2, every proper congruence certified by a map from a frame proved present. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
