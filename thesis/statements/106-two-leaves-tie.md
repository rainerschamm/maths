# Theorem 106: Two leaves in one region, at the margin of the criterion

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Like [Theorem 91](091-chain-with-hosted-point.md), this treats a frame for which the criterion of Theorems [88](088-first-moment-criterion.md) and [90](090-criterion-with-leaves.md) fails for exactly one set $S_0$, at a tie: the powers of $n$ cancel, and the powers of $\log n$ decide. Here $S_0$ consists of five points, a chain of three clusters and two *leaves* that must both fit into the set of points that receive no arrow from the last cluster of the chain.

## Statement

**Theorem 106.** Let $p=\tfrac12$ and let $\mathcal F$ be a frame with a central point. Suppose there is a set $S_0=\{s,c,b,l_1,l_2\}$ of five points such that

1. $S_0$ is not excluded, and all five of its points are forced;
2. $s$ has no loop; an arrow between $c$ and $s$ is absent (in at least one direction); an arrow between $c$ and $b$ is absent (in at least one direction); the arrows $b\to l_1$ and $b\to l_2$ are absent;
3. every $S\subsetneq V$ other than $S_0$ is excluded, crudely bounded, or sharply bounded with leaves (for $p=\tfrac12$).

Then, for a constant $C$ and all large $n$,

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le\frac C{(\log n)^{2}} .
$$

In particular $\mathcal F$ is absent for $p=\tfrac12$.

**Corollary 106.** The six-point classes 16118783 (absent arrows 31 32 43 45 55) and 16241663 (absent arrows 31 32 34 45 55) are absent for $p=\tfrac12$.

*Proof of the corollary.* In both, take $s=y_5$, $c=y_4$, $b=y_3$, $l_1=y_1$, $l_2=y_2$: $y_5$ has no loop, $y_4\not\to y_5$, an arrow between $y_3$ and $y_4$ is absent ($y_4\not\to y_3$ in the first, $y_3\not\to y_4$ in the second), and $y_3\not\to y_1$, $y_3\not\to y_2$. `CentralFrames.twoLeafTie` checks hypotheses 1 to 3: for both classes the only set not covered by Theorems 88 and 90 is $S_0=\{y_1,\dots,y_5\}$, all five of its points are forced, and it is not excluded. **Q.E.D.**

(In the language of [Theorem 105](105-tree-frames.md) these are the two open tree frames that fail condition (C2): the cluster of $y_3$ must host two leaf clusters.)

## Proof

Notation as in the proofs of Theorems 88 and 91: $L=\log_2n$, $M=|V|$, the thresholds $b_j=B_j$, the good configurations ($k_t\ge K_1$ for forced $t$), $K=\lfloor L-\log_2L\rfloor$, $A=K-K_1$ with $2\le A\le c_0\log_2L$, $u_t=n2^{-t}$, $\Lambda=u_K\in[L,2L)$, $\mu=\Lambda/K\in[1,2.1]$, $\chi(w)=w-1-\ln w\ge0$, and $g(z,t)=z^{t}/t!$.

By (1) of Theorem 88 the probability of a partition is at most the sum over $j$ and $S$ of the probabilities that a partition has exactly the small clusters of $S$. For $S\ne S_0$ these are at most $L^{C}n^{-\varepsilon}$ by hypothesis 3 and the proofs of Theorems 88 and 90. So let $S=S_0$, fix $j$, and let $b_j$ be the threshold; the bad configurations contribute at most $n^{-Mb_j}$. In a good configuration all five clusters have at least $K_1$ points (all five points are forced) and at most $b_j=L^{O(1)}$; write $k=|P_s|$, $c=|P_c|$, $b'=|P_b|$. Since all five points are forced and $S_0$ is not excluded, the pattern of every large point contains $S_0$: every point outside the five small clusters lies in a large cluster whose point has arrows to all points of $S_0$. (With $P(|R|\ge\sqrt n)\le(e\tau/\sqrt n)^{\sqrt n}\le e^{-\sqrt n}$ below, the exceptional event is negligible even after the union over the at most $n^{3b_j}$ choices of the three clusters.) For $S_0$ we bound the probability that some good configuration occurs directly (a union over the leaf clusters inside one event), not through the sum over full configurations.

### Reduction to a sum over three clusters

If a partition has these small clusters $P_s,P_c,P_b,P_{l_1},P_{l_2}$, let $R$ be the set of points outside $P_s\cup P_c\cup P_b$ that receive no arrow from $P_b$. Then:

- (n1) no arrow inside $P_s$, none between $P_c$ and $P_s$ in the absent direction, none between $P_c$ and $P_b$ in the absent direction;
- (n2') every point outside $P_s\cup P_c\cup P_b\cup R$ sends an arrow into each of $P_s$, $P_c$, $P_b$ (such a point is not in a small cluster, since the leaves lie in $R$, so it is in a large cluster);
- (n3) $P_{l_1},P_{l_2}$ are disjoint subsets of $R$ with at least $K_1$ points each, and every point outside the five small clusters sends an arrow into each of them.

Fix $P_s,P_c,P_b$ and condition on the arrows out of $P_b$, which determine $R$. Given $R$, (n1) concerns arrows inside $P_s\cup P_c\cup P_b$, (n2') arrows into these sets from points outside them and outside $R$, and (n3) arrows into points of $R$ from points outside $P_s\cup P_c\cup P_b$: three disjoint sets of arrows, none of them out of $P_b$ (the arrows of (n1) between $P_c$ and $P_b$ go out of $P_b$ only in the direction $b\to c$, which is not used to define $R$). So, given $R$, the three events are independent; by Markov's inequality the probability of (n3) is at most $\min(1,E[N_2(R)\mid R])$, where

$$
N_2(r)=\sum_{x_1,x_2\ge K_1}\binom r{x_1}\binom{r-x_1}{x_2}e^{-u_{x_1}(1-O(b_j/n))-u_{x_2}(1-O(b_j/n))},
$$

because a leaf of $x$ points must receive an arrow from each of the $n-O(b_j)$ outside points. By (3) of Theorem 88, $P(\text{n2'}\mid R)\le2e^{-u_k-u_c-u_{b'}}e^{3|R|\tau/n}$, and $|R|$ is binomial with mean at most $u_{b'}\le\tau$, so $|R|\le\sqrt n$ except with probability $e^{-\sqrt n}$, and then the last factor is $1+o(1)$. Also $P(\text{n1})=2^{-k^{2}-ck-cb'}$. The number of choices of $(P_s,P_c,P_b)$ with these sizes is at most $n^{k+c+b'}/(k!\,c!\,b'!)$, and $n^{k}2^{-k^{2}}=u_k^{k}$, $n^{c}2^{-ck}=u_k^{c}$, $n^{b'}2^{-cb'}=u_c^{b'}$. So the contribution of the good configurations is at most $2T(1+o(1))$, with

$$
T=\sum_{k,c,b'\ge K_1}g(u_k,k)e^{-u_k}\ g(u_k,c)e^{-u_c}\ g(u_c,b')e^{-u_{b'}}\ m(b'),\qquad m(b')=E\big[\min(1,N_2(R_{b'}))\big],
$$

$R_{b'}$ binomial with mean at most $u_{b'}$.

**Claim.** $T\le C_0K^{-2}$.

Given the claim, the $M+1$ values of $j$ and the other contributions give the theorem.

### The leaves: $m(b')$

**(a) Small regions.** Let $r\le2K-2$. In a term of $N_2(r)$ write $x_1=K-i_1$, $x_2=K-i_2$; then $i_1+i_2\ge2$. For $i\ge0$, $e^{-u_{K-i}}=e^{-\Lambda2^{i}}\le e^{-K2^{i}}$, and for $i<0$ the factor is at most $1$; if one of $i_1,i_2$ is negative, the other is at least $2$ more than its absolute value. In all cases $e^{-u_{x_1}-u_{x_2}}\le e^{-K\,2^{(i_1+i_2)/2+1}}\le e^{-4K}e^{-K(i_1+i_2-2)}$ (by $2^{i}+2^{i'}\ge2\cdot2^{(i+i')/2}$ when both are non-negative). By the factorial moments of the binomial distribution, $E\big[\binom R{x_1}\binom{R-x_1}{x_2}\big]\le g(u_{b'},x_1)\,g(u_{b'},x_2)$, so

$$
E\big[N_2(R)\mathbf 1(R\le2K-2)\big]\le\sum_{i_1+i_2\ge2}g(u_{b'},x_1)\,g(u_{b'},x_2)\,e^{-4K-K(i_1+i_2-2)}(1+o(1))\le e^{-4K}\,g(2u_{b'},2K-2)\,L^{O(1)}, \tag{a}
$$

using $g(z,x_1)g(z,x_2)\le g(2z,x_1+x_2)$ (as $\binom{x_1+x_2}{x_1}\le2^{x_1+x_2}$), $g(2z,2K-s)\le g(2z,2K-2)(K/z)^{s-2}$ (as $N!/(N-t)!\le N^{t}$), the factor $e^{-K(s-2)}$ absorbing $(K/z)^{s-2}$ for $z\ge Ke^{-K}$, and at most $L^{O(1)}$ pairs $(x_1,x_2)$ for each $s=i_1+i_2$ (for $z<Ke^{-K}$ the whole term is at most $(2z)^{2K_1}$, negligible). This is used only when $u_{b'}\le1.9K$; for $u_{b'}>1.9K$ we use $m(b')\le1$.

**(b) Large regions.** For $r\ge2K-1$ use $\min(1,\cdot)\le1$. If $u_{b'}\le1.9K$, then by the standard bound for binomial tails above the mean,

$$
P(R\ge2K-1)\le\frac{2K-1}{2K-1-u_{b'}}\,P(R=2K-1)\le21\,g(u_{b'},2K-1)\,e^{-u_{b'}}(1+o(1)). \tag{b}
$$

If $u_{b'}>1.9K$, use $P(R\ge2K-1)\le1$.

So $m(b')\le$ (a) $+$ (b) when $u_{b'}\le1.9K$ and $m(b')\le1$ otherwise, and $T\le T_{\rm a}+T_{\rm b}+T_{\rm c}$ for the three parts.

### The main term $T_{\rm b}$

Write $k=K+a$, $c=K+\ell$, $b'=K+i$ with $a,\ell,i\ge-A$, and $x=u_k/K=\mu2^{-a}$, $w=u_c/K=\mu2^{-\ell}$, $y=u_{b'}/K=\mu2^{-i}$. By (1) of Theorem 91 and Stirling's bound,

$$
g(u_k,k)\le\frac{(ex)^{K}}{\sqrt{2\pi K}}x^{a},\quad g(u_k,c)\le\frac{(ex)^{K}}{\sqrt{2\pi K}}x^{\ell},\quad g(u_c,b')\le\frac{(ew)^{K}}{\sqrt{2\pi K}}w^{i},\quad g(u_{b'},2K-1)\le\frac{(ey/2)^{2K}}{\sqrt{4\pi K}}\cdot\frac{2K}{u_{b'}}\cdot e^{2}.
$$

Multiplying by $e^{-u_k-u_c-2u_{b'}}$ (the factor $e^{-u_{b'}}$ of $T$ and the one in (b)) and collecting the exponent,

$$
K\big[(2+2\ln x-x)+(1+\ln w-w)+(2+2\ln\tfrac y2-2y)\big]=-K\Big(2\chi\big(\tfrac x2\big)+\chi(w)+2\chi(y)\Big),
$$

because $2+2\ln x-x=2\ln2-2\chi(\frac x2)$, $1+\ln w-w=-\chi(w)$ and $2+2\ln\frac y2-2y=-2\ln2-2\chi(y)$. So the term of $T_{\rm b}$ is at most

$$
\frac{C}{K^{2}}\cdot\frac1y\cdot e^{-K(2\chi(x/2)+\chi(w)+2\chi(y))}\ x^{a+\ell}\,w^{i}. \tag{c}
$$

The exponent is $0$ only for $x=2$, $w=1$, $y=1$; this is the tie. The sum over $a,\ell,i\ge-A$ of $e^{-K(\cdots)}x^{a+\ell}w^{i}/y$ is bounded by a constant, as in step 3 of the proof of Theorem 91 but with three indices. Indices beyond $A$ have base below $1$ in the corresponding power, except that $w^{i}$ couples $\ell$ and $i$: for $\ell>A$ and $i<0$, $w^{i}\le2^{\ell A}$, which $e^{-K\ell/5}$ absorbs since $A=O(\log L)$; for $i>A$ and $\ell\le0$, $w^{i}\le2^{(|\ell|+1)i}$, which $e^{-2Ki/5}$ absorbs; near the minimum only finitely many terms remain, with bounded prefactors. The lower bounds used: on the lattice $x=\mu2^{-a}$ the term $2\chi(x/2)$ is at least $|a|/2$ for $|a|\ge3$, and $\chi(w)\ge|\ell|/5$ for $\ell\le-1$ or $\ell\ge3$, $\chi(y)\ge|i|/5$ for $i\le-1$ or $i\ge3$ (since $\mu\in[1,2.1]$: $w\ge2$ for $\ell\le-1$ and $w\le2.1/8$ for $\ell\ge3$, where $\chi(2.1/8)=0.600$, so the bound is tight there); the prefactors are at most $2^{(|a|+1)(|a|+|\ell|)}2^{(|\ell|+1)|i|}$, which is $e^{o(K)\cdot(|a|+|\ell|+|i|)}$ for $|a|,|\ell|,|i|\le A$, and for larger indices the base of the power is below $1$; $1/y\le2^{|i|+1}$ is absorbed in the same way. Hence $T_{\rm b}\le C_0K^{-2}/3$.

### The remaining terms

*$T_{\rm c}$ ($u_{b'}>1.9K$, $m(b')\le1$).* With $u_{b'}=yK>1.9K$, $g(u_c,b')e^{-u_{b'}}\le\frac{(ew)^{K}}{\sqrt{2\pi K}}w^{i}e^{-yK}$, so up to the same prefactors the exponent of a term is $K$ times $(2+2\ln x-x)+(1+\ln w-w)-y\le2\ln2-2\chi(\frac x2)-\chi(w)-1.9\le-0.51-2\chi(\frac x2)-\chi(w)$. So $T_{\rm c}\le e^{-0.5K}$ for large $n$.

*$T_{\rm a}$ (small regions).* By (a), up to the same prefactors and $L^{O(1)}$, the exponent of a term is $K$ times $(2+2\ln x-x)+(1+\ln w-w)-y+2(1+\ln y)-4$; without the restriction $y\le1.9$ its maximum is at $x=2$, $w=1$, $y=2$, where it equals $2\ln2+0-2+2+2\ln2-4=4\ln2-4\approx-1.23$, an upper bound for the range $y\le1.9$ that is used. With the prefactors handled as above, $T_{\rm a}\le e^{-K}$.

So $T\le C_0K^{-2}$, which is the claim. **Q.E.D.**

## Remarks

- **Why it is a tie.** A random frame has about $e^{K\Phi_1(x)}$ chains $S\to C\to X$ of three clusters of about $L$ points; the cluster $X$ of $b$ has, among the other points, a set $R$ of about $u_{b'}$ points that receive no arrow from it. Two leaves of about $L$ points each fit into $R$ only if $|R|\ge2K-O(1)$, and the cheapest way is $u_{b'}\approx K$ with $|R|$ twice its mean. The exponents of the three clusters and of that deviation add up to exactly $0$ at one position of the lattice ($x=2$, $w=1$, $y=1$), and to a negative multiple of $L$ at the others. What is left are the four factors $K^{-1/2}$ of the four prescribed sizes.
- **Numerics.** `scripts/two_leaves_expected.py` computes the capped count, which is $T$ with exact binomials and with all sizes: its maximum over 32 positions is $e^{-13.7}$ at $L=64$ and $e^{-15.2}$ at $L=128$, a factor $2^{-2.2}$ per doubling of $L$, in line with $K^{-2}$. The expected number of partitions grows like $n^{2.5}$: it counts the pairs of leaves inside one large $R$.
- **New axioms.** Neither class has a kernel or a smaller absent p-morphic image (the classifier gives them the status TIE, not KERNEL or TRANSFER), so both are irredundant axioms ([Corollary 12](012-minimal-absent-frames.md); [axioms.md](../axioms.md)).
- *Checked by a second AI session, not reviewed by a person.* The check found that hypothesis 1 needed all five points of $S_0$ to be forced (first stated for $s,c,b$ only; the leaves must be forced so that every outside point is in a large cluster with arrows to them), and that the factorisation needed (n2) restricted to points outside $R$; both fixed, and a second check confirmed the corrected version. The corollary was not affected.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the bound holds at every $n$; at the worst positions ($n2^{-k}=2K(1+o(1))$) the proof's capped sum is $T\cdot K^2\to0.0045$, so the rate $K^{-2}$ is sharp (there is no single-point cluster, hence no polynomial gain, and four pinned quantities). The essential step, capping the number of leaves at $1$ conditionally on $R$, and the conditional independence it needs were checked. Precisions: in the summation paragraph for $T_b$, "for larger indices the base of the power is below $1$" is false for $x^\ell$ with $\ell>A$ and $a\le1$; it is harmless, since $x^\ell\le2^{(A+2)\ell}$ is absorbed by $e^{-K\ell/5}$ (the argument of Theorem 145 for the prefactors is the complete form). The constant $21$ in (b) needs large $n$ ($K\gtrsim200$). At the true worst positions $T\cdot K^2$ is constant, so the factor per doubling is $2^{-2.0}$, not $2^{-2.2}$ (a grid effect). The classifier rule now allows exactly Theorems 88, 90, 108 and 109 for the other sets.
- *Lean: verified (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S106` and its corollary (16118783, 16241663); `Maths/Statements/S091.lean`, `Maths/Random/S091*.lean`, at p = 1/2, with a weaker rate than the book's (extra log log n factors); the sets other than S₀ must satisfy the criterion of Theorem 90 (not 108–110). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the addendum (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S106A` (`Maths/Statements/S091Add.lean`): the other sets may satisfy the refined criterion (Theorems 90, 108–110, 144). Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claims of the TIE classes verified (26 December 2026)* (`Maths/Statements/S091AxData.lean`, `S091Ax.lean`; theorems `S091Ax_axiom`, `S091Ax_images`, `S091Ax_independent`): all 23 TIE classes (Theorems 91, 106, 145, 111 and the addendum) are axiom frames at p = 1/2, every proper congruence certified by a map from a frame proved present. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
