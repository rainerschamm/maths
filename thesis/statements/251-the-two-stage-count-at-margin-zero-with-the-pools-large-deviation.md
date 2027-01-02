# Theorem 251: The two-stage count at margin 0 with the pool's large deviation: a first stage at a pool-LD tangency, and one inert witness that thins the pool by one point

*New statement (1 January 2027); it had no earlier name. Range of $p$: p = 1/2. [Theorem 244](244-the-two-block-criterion-counted-in-two-stages.md) (the two-stage count) with its first stage at a **pool-LD** tangency, counted as in [Theorem 249](249-the-two-block-criterion-at-margin-zero-at-the-edge-of-the-pool.md)(B) (the pool made large by its large deviation, to $\log n+\log\log k+O(1)$ points, at polynomial precision), and its second stage as in [Theorem 250](250-the-two-stage-count-at-margin-zero.md) (one inert witness whose candidates are conditionally independent). This is recommendation 2 of the scoping [depth3-critical-457-scoping.md](../depth3-critical-457-scoping.md): the 40 types whose best split at 0 has a pool-LD first stage, which Theorem 250 leaves. Proof by an AI session; refereed by an independent AI session (1 January 2027; correct with fixes, F1–F7 applied); not reviewed by a person. [Index and notation](README.md).*

Notation as in Theorems 240 to 244, 247, 249 and 250: $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $\frac12$; logarithms to base 2 unless written $\ln$; 1-types $g_0,g_1,d_1,e_0$; 2-types $(c,X)$; 3-types $\tau=(c,T)$; $n=\theta k2^k$. From [Theorem 240](240-a-two-block-realisation-criterion.md), with the extended schemes of [Theorem 242](242-the-two-block-criterion-with-self-designation.md): schemes $\Sigma$, admissibility, the special points $P$ ($|P|=s$, $r$ first), $T_2(\Sigma)$, $\lambda,q_D$, the pool fraction $q$, the configuration $Z=(S,P)$, the event $D_Z$, the pool $G$, the overlap patterns $\mu$ with $C(\mu)$, $\lambda_2(\mu)$ and $\Psi(\mu,\theta)=\log(e\theta)-\theta\lambda_2(\mu)/\ln2-C(\mu)$, the clusters $S_I,N_A,G_A,V_{K,A,M}$ and the frames of Theorem 240(c) with the weight of $G$ pinned (Theorem 241(c)); from Theorem 244: inert witnesses, splits $P=X\cup E$, $\Sigma_X$ and Lemma I, candidates, $\mathcal F_1$, spread tuples (s1) to (s4), the typical first stage (A1) to (A5); from Theorem 249(B): the pool tail $\tau_0(x)=(\ln\frac1x-1+x)/\ln2$ ($0<x\le1$), the exponent $f(\mu,\theta)=\Psi(\mu,\theta)-\tau_0(\theta q)$, *LD-tangent* patterns, the order $a$ (Theorem 247's, over the LD-tangent patterns), $a_L=a-\frac12-\log\frac1{x^*}$, Lemmas 0ᴸ, D, 1ᴸ, 2ᴸ; from Theorem 250: the spread conditions (s6) to (s8), the borderline pairs and the family $\mathcal F_B$.

## The setting

Let $\tau=(c,T)$ and let $\Sigma$ be an admissible extended scheme for $\tau$ with

- (K0) $q_D>\frac12$;
- (K1) $T_2(\Sigma)=T$;

and a split $P=X\cup\{w\}$ with **one** inert witness $w$. By Lemma I of Theorem 244, $\Sigma_X$ is an admissible extended scheme with the same $\lambda$, $q_D$, $w_G$, the same colours, 1-types, blocks and costs on $X$, and pool fraction $q_X=2q$; its patterns are the partial injections from $X$ to $X$. Let $\theta^*$ be rational and $x^*=\theta^*q_X$.

## The theorem

**Theorem 251.** Let $\tau$, $\Sigma$ and the split be as above, with $x^*<1$, and suppose

- (K2ᴸ) for every pattern $\mu$ of $\Sigma_X$, $f_X(\mu,\theta^*)=\Psi_X(\mu,\theta^*)-\tau_0(x^*)\ge0$; every pattern with $f_X(\mu,\theta^*)=0$ is LD-tangent ($\theta^*(\lambda_2(\mu)+q_X)=2$ and $\theta^{*2}q_X=2^{C(\mu)}$); and there is at least one ((K2ᴸ) of Theorem 249 for $\Sigma_X$);
- (K3ᴸ) $a_L:=a(\Sigma_X,\theta^*)-\frac12-\log\frac1{x^*}>0$.

**(a) Random frames in a window.** Let $0\le c_0<\sqrt{a_L}$. Uniformly for $n$ with $|n/(\theta^*k2^k)-1|\le c_0\sqrt{\ln k/k}$, the probability that $\mathcal G_n$ realises $\tau$ is at least $1-O(k^{c_0^2-a_L+o(1)})-O(1/\log k)-o(1)$, and so tends to 1 as $k\to\infty$. So $\neg\hat\tau\notin ML^{as}$.

**(b) Frames.** Give the classes $G_A$ of $\Sigma$ the weights $\omega(G_A)/q$ (the weight of the pool pinned at 1) and put $\delta_0(K,M)=\sum_{I\notin K}w_I+\theta^*\sum_{N_A\in M}\omega(N_A)+\sum_{G_A\in M}\omega(G_A)/q$. Let $\mathfrak B$ be the set of the *borderline* pairs: $\delta_0(K,M)=1$, $M\ne\emptyset$, $(K,M)\ne(\text{all parts},\{\text{all }G_A\})$. For $B\subseteq\mathfrak B$ let $\mathcal F_B$ be the frame of Theorem 240(c) for $\Sigma$ whose bulk points are the $v_{K,A,M}$ with $\delta_0(K,M)<1$ or $(K,M)\in B$. Along every sequence of sizes in the window of (a), the probability that $\mathcal G_n$ has an $\mathcal F_B$-partition for some $B\subseteq\mathfrak B$ tends to 1. So some $\mathcal F_B$ has partition probability at least $2^{-|\mathfrak B|}-o(1)$ along infinitely many sizes and is not absent. Every $\mathcal F_B$ realises $\tau$ at $r$ under the valuation $V$ of Theorem 240 and has a central point. So $\neg\hat\tau\notin\Lambda$, and $\tau$ is not a counterexample to the finite frame property ([Proposition 218](218-the-finite-frame-property-type-by-type.md)). ($\mathcal F_\emptyset$ is the frame $\mathcal F_{\Sigma,\theta',\beta}$ of Theorem 241(c) for $(\theta',\beta)$ near $(\theta^*,0)$ with $\theta'>\theta^*$, $\beta>0$, as in Theorem 249(B)(b).)

**(c) Counts.** The hypotheses are decided in exact rational arithmetic (`thesis/scripts/thm251_check.py`) on the best split at 0 of each of the 40 types of the group R1 of the scoping whose best split has a pool-LD first stage (section 2b there; the split recomputed with `depth3_critical_457.seeded_zero_splits`, the same as in Theorem 250's cache for all 40). **All 40 pass, all new**, all among the 301 critical types without a zero scheme left after Theorem 250 (34 of R1-244, 6 of R1-other).

- $x^*=\frac12$ for all; $\theta^*=4$ (22, $q_X=\frac18$) or $8$ (18, $q_X=\frac1{16}$); $q_D=1$ for all.
- $a=\frac52$ (10), $\frac72$ (24), $\frac92$ (6), so $a_L=1$, $2$, $3$; in every case $a_L$ equals the scoping's heuristic order.
- $\Sigma$ has 4 to 10 special points; $\rho_S/\rho_G$: none/excl 6, none/part 16, part/excl 6, part/part 12; 6 with a loop at $r$.
- The LD-tangent kind tables number 1 (6 schemes), 2 (10), 5 (4), 17 (16), 27 (4); the order is the minimum over all of them. The binding pattern has $(C_{\rm int},m,\lambda_2)=(1,0,\frac38)$ for the 22 with $\theta^*=4$ and $(2,1,\frac3{16})$ for the 18 with $\theta^*=8$.
- The smallest certified lower bound of $f_X$ over the patterns that are not LD-tangent is $0.0569$ nats $=0.0820$ bits ($\theta^*=8$; $0.25$ nats at $\theta^*=4$). The scoping had checked this positivity in floating point only.
- $\theta^*$ equals the critical size $\theta_{\rm up}$ of the heuristic three-block upper bound for 22 and $2\theta_{\rm up}$ for 18 (the same sizes up to a factor $1+O(1/k)$, as in Theorem 250).
- So the table of [logic.md](../logic.md), section 7, moves from 22,498 / 42,618 / 645 to **22,498 / 42,658 / 605** (unclassified: 261 critical without a zero scheme, the 9 of R1 without a split at 0 and the 252 of R2, and the 344 open types). Adopted after the referee (1 January 2027; `depth3_table.py` re-certifies each of the 40 in exact arithmetic with `decide` and the type at $r$).

The same holds for the types with the colours exchanged.

**Not proved: $ML^d$.** As for Theorems 247, 249 and 250: whether $\neg\hat\tau\in ML^d$, whether $\tau$ is realised outside the windows of (a), and whether $\neg\hat\tau$ has a limiting probability are **open** for all 40. All are critical for the three-block upper bound of [depth3-g1-upper-scoping.md](../depth3-g1-upper-scoping.md) (exponent exactly 0 at the same sizes); if that bound were a theorem at polylogarithmic precision, the windows would be the only sizes where they are realised and the frames would oscillate, as in Theorems 213 and 214. [Theorems 239](239-a-three-block-first-moment-criterion.md) and [246](246-the-three-block-first-moment-without-a-forced-block.md) prove only its negative part.

## Example

$\tau_L=(1,\{(0,\{g_0,d_1,e_0\}),(0,\{g_0,g_1,d_1,e_0\}),(0,\{g_0,g_1,d_1\}),(0,\{g_0,e_0\}),(0,\{g_0\}),(0,\{g_0,g_1\}),(1,\{g_0,g_1,e_0\})\})$, one of the 40, with the smallest scheme. Scheme: $\rho_S=\mathrm{none}$, $\rho_G=\mathrm{excl}$, no auxiliary $z$, a loop at $r$, $W=\{(0,\{g_0\}),(0,\{g_0,e_0\}),(0,\{g_0,d_1,e_0\})\}$. The special points:

- $r$: colour 1, a loop, no arrows into $S$, excluded; 1-type $g_1$, block 2;
- $v_1=w_{(0,\{g_0\})}$ and $v_2=w_{(0,\{g_0,e_0\})}$: colour 0, no arrows into $S$, excluded; 1-type $e_0$, block 1;
- $w=w_{(0,\{g_0,d_1,e_0\})}$: colour 0, arrows into $S$, excluded: inert, 1-type $g_0$, cost 0.

$\lambda=\frac38$, $q=\frac1{16}$, $q_D=1$; $X=\{r,v_1,v_2\}$, $E=\{w\}$, $q_X=\frac18$, $\theta^*=4$, $x^*=\frac12$. The pattern table of $\Sigma_X$ has the single Pareto pattern $(C_{\rm int},m,\lambda_2,q_{11})=(1,0,\frac38,\frac18)$, the identity: it is LD-tangent, $(\frac38+\frac18)\cdot4=2$ and $4^2\cdot\frac18=2=2^1$, and indeed
$$f_X(\mathrm{id},4)=\Big(2+\tfrac1{\ln2}\Big)-\tfrac{3/2}{\ln2}-1-\Big(1-\tfrac1{2\ln2}\Big)=0 .$$
There is one LD-tangent kind table (two LD-tangent partial injections), with $|\operatorname{dom}\mu|=3$ and no free pair, point or role, so $a=\frac52$ and $a_L=\frac52-\frac12-1=1$; every other pattern has $f_X\ge\frac14$ nat. So (a) holds for $c_0<1$. The pool $G_X$ of the first stage has about $\frac12\log n$ points on average and is made to have $\lceil\log n+\log\log k\rceil+1$; the second stage chooses the point of $w$ among about $n$ candidates, each of which keeps a given point of $G_X$ with probability $\frac12$, and needs one that keeps all but at most one of them. The full scheme has $\theta^*q=\frac14$. $\mathcal F_\emptyset$ has $6{,}494{,}650{,}668$ points (exact count; too many to build), realises $\tau_L$ at $r$ (compressed computation), and has borderline pairs of all three kinds (with classes $N_A$ only, with classes $G_A$ only, with both).

## Proof

Fix the data, with $\theta=n/(k2^k)$, $x=\theta q_X$, $|\theta/\theta^*-1|\le c_0\sqrt{\ln k/k}$ (so $x\to x^*$). Put
$$h=\lceil\log n+\log\log k\rceil,\qquad h_1=h+1,\qquad T_X=\{|G_X|\ge h_1\}.$$
$h$ is the target of the second stage (the final pool), $h_1$ that of the first. As in Theorem 244, for a configuration $Z_X=(S,X)$ of $\Sigma_X$ let $\mathcal F_1$ be generated by the arrows with at least one end in $S\cup X$; $D_{Z_X}$, $G_X$ and $T_X$ are $\mathcal F_1$-measurable, and the arrows with both ends outside $S\cup X$ are independent of $\mathcal F_1$.

### Stage 1: Theorem 249(B) for $\Sigma_X$

Let $Y_1$ count the configurations $Z_X$ with $D_{Z_X}\cap T_X$.

**Lemma 1.** Under (K0), (K2ᴸ), (K3ᴸ), for $0\le c_0<\sqrt{a_L}$, uniformly in the window: $E[Y_1^2]/E[Y_1]^2\le1+O(k^{c_0^2-a_L+o(1)})+O(k^{-1})$, and $E[Y_1]\to\infty$.

*Proof.* This is Lemma 1ᴸ of Theorem 249 for the scheme $\Sigma_X$, with $h_1$ in place of $h$. What that proof uses:

- Lemma 0ᴸ. With $h_1=k+d$, $d=\log(\theta k)+\log\log k+O(1)$, the Stirling computation is unchanged; the extra point multiplies the bound on $1/\pi$ by at most $\frac1x(1+o(1))$, a constant. So $1/\pi\le C\,k^{\frac12+\log\frac1x}(\log k)^{\log\frac1x}2^{k\tau_0(x)}$ still holds.
- Lemma D of Theorem 241. It uses $h$ only through (T1) and (T2), and (T2) needs $\Lambda\le L_0=2+\frac2x$, true as $h_1=(1+o(1))k$ and $N_0p^+=(1+o(1))xk$.
- Lemma 1⁰ of Theorem 247 for $\Sigma_X$, with its slack decomposition, and (K0), (K2ᴸ), (K3ᴸ) for $\Sigma_X$.

None of these uses (K1): as in Theorem 250, Lemma 1, they concern $D_{Z_X}\cap D_{Z'_X}$ ((Y1) to (Y5)), the pool of the scheme and its tail, the bad sets $A$ (which depend on $T$ only through the small 2-types $s(A)$, the same in $\Sigma_X$ and $\Sigma$ by Lemma I), the costs and the numbers $\beta_p$, never the 2-types of the successors of $r$. $\Sigma_X$ is an admissible extended scheme (Lemma I). $E[Y_1]\to\infty$ because the term $Z'_X=Z_X$ of the second moment is $1/E[Y_1]$. **Q.E.D.**

**Lemma 2 (the typical first stage).** Given $D_{Z_X}\cap T_X$, with probability $1-o(1)$ uniformly in $Z_X$ and in the window, $\mathcal F_1$ is *typical*:

- (A1ᴸ) $h_1\le|G_X|\le h_1+\log k$, and for every $A\subseteq X$ and $\epsilon_r\in\{0,1\}$ the class of the points of $G_X$ with profile $A$ on $X$ and $[r\to v]=\epsilon_r$ has $|G_X|$ times its weight (relative to $q_X$) points, to within $\pm k^{0.6}$;
- (A2) to (A5) of Lemma 3 of Theorem 244 for $Z_X$ and $E=\{w\}$;
- (A6) for every $A'\subseteq X$ the class $N_{A'}$ of the small points with profile $A'$ on $X$ has $\theta k\,\omega(N_{A'})\pm k^{0.6}$ points;
- all but a fraction $o(1)$ of the candidates $u$ for $w$ are *spread*: (s1) to (s4) of Theorem 244, (s6) to (s8) of Theorem 250 for every borderline pair of $\mathfrak B$, and (s9) below.

For (s9), call a pair $(K,M)\in\mathfrak B$ *decided by the first stage* if, for every class $c$ of (A1ᴸ), $M$ contains both or neither of the two classes $G_A$ into which the bit $v\to u$ splits $c$, and for every class $N_{A'}$ of (A6), both or neither of the two classes $N_A$ into which the bit $y\to u$ splits it. For such a pair, let $C_M$ be the union of the classes $c$ of (A1ᴸ) with both halves in $M$ and $N_M$ the union of the classes $N_{A'}$ with both halves in $M$, and put
$$W_1(K,M;u)=s_K(u)+|N_M|+|G_X\cap C_M|,\qquad s_K(u)=\sum_{I\notin K}|S_I|$$
($S_I$, $I\subseteq X_0\cup\{u\}$, the refined classes of Theorem 244, (A4)). $W_1$ is $\mathcal F_1$-measurable. The condition is:

- (s9) for every pair of $\mathfrak B$ decided by the first stage, $|W_1(K,M;u)-\log n|\ge5\log k$.

*Proof.* As Lemma 3 of Theorem 244 (given $D_{Z_X}\cap T_X$, with the law of Lemma 2′ of Theorem 241: the patterns of the outside points are independent, each conditioned on "not forbidden", independent of the pairs at the points of $S$, and $T_X$ is an event on the count $|G_X|$), with the level $a\log n$ replaced by $h_1$.

(A1ᴸ). For the upper end, Lemma 2ᴸ of Theorem 249 (the ratio $P(|G_X|=g+1)/P(|G_X|=g)\le x(1+o(1))<1$ for $g\ge h_1$, as $x<1$) gives $P(|G_X|>h_1+\log k\mid T_X)\le(x+o(1))^{\log k}\to0$. Given $|G_X|$, the class sizes are multinomial, and Chernoff gives each within $\pm k^{0.6}$ with failure probability $e^{-\Omega(k^{0.2})}$.

(A2) to (A5) and (s1) to (s4): the proofs in Theorem 244, which use the level only through (A1) (the classes of $G_X$ have $\Theta(k)$ points, true here).

(A6): given the set $G_X$ and the patterns of its points, the other outside points are independent with the law conditioned on "not in $G_X$" (Theorem 244, proof of (A2)); $|N_{A'}|$ is a sum of independent indicators with mean $\theta k\omega(N_{A'})(1+O(k2^{-k}))$, and Chernoff applies.

(s6) to (s8): the proofs in Theorem 250, Lemma 2, with the product structure obtained as in (A6). Conditioning on $T_X$ makes the patterns of the outside points dependent, so condition further on the set $G_X$ and the patterns of its points: then the other outside points are independent, each with the law conditioned on "not in $G_X$", which is within total variation $O(2^{-k})$ of the law given $D_{Z_X}$ alone, and independent of the pairs at the points of $S$. The proofs of (s6) to (s8) use only this product structure (their targets are points outside $G_X$), so they go through with an extra $O(2^{-k})$ per point in the failure probabilities.

(s9). Fix a candidate $u$ and a pair $(K,M)\in\mathfrak B$ decided by the first stage. We show $P(|W_1-\log n|<5\log k)=O(\log k/\sqrt k)$ under the law given $D_{Z_X}\cap T_X$.

- *Case $K\ne$ all parts.* Work given that $u$ is a candidate, and condition on the patterns of all outside points other than the arrows $x\to u$, $x\in S$. Since the candidate $u$ is not in $G_X$, this fixes $G_X$ (so $T_X$ is decided by the other points), its classes and $N_M$; it leaves the pairs at the points of $S$ (their arrows to and from $X$) and the bits $x\to u$. Whether $u\in G_X$ can depend on the bits $x\to u$, but only through an event of probability $O(2^{-k})$ (conditioning on $T_X$ at most roughly doubles its weight), so given that $u$ is a candidate the bits are still fair up to total variation $O(2^{-k})$. The pairs are independent over $x\in S$ (Theorem 240, Lemma 2, given $D_{Z_X}$; $T_X$ does not involve them). The bits $x\to u$ are, up to a total variation distance $O(2^{-k})$, i.i.d. fair coins (Theorem 244, proof of (A4)). By Lemma I the weights factor, $w_I=w_{I\cap X}/2$ (the $S$-type depends only on $I\cap X$). So $s_K(u)$ is, up to total variation $O(2^{-k})$, $\mathrm{Bin}(k,w_K)$ with $w_K=\sum_{I\notin K}w_I$. Here $w_K>0$ because $K\ne$ all parts and every $w_I>0$, and $w_K<1$ because $K\ne\emptyset$. The point probabilities of this binomial are $O(k^{-1/2})$, and the rest of $W_1$ is fixed.
- *Case $K=$ all parts.* Then $s_K=0$. $M$ has a class $N_A$: otherwise $\delta_0(K,M)$ is the pinned weight of $C_M$, which is 1 only if $C_M$ is everything, and that is the excluded pair. Since $(K,M)$ is decided by the first stage, $N_M$ is a non-empty union of classes $N_{A'}$. Condition on the set $G_X$ and the patterns of its points: this fixes $|G_X\cap C_M|$. The other outside points are independent, each in $N_M$ with the same probability $p_N$, where $(n-O(k))p_N=\theta k\,\omega(N_M)(1+o(1))=\Theta(k)$. So $|N_M|$ is binomial with variance $\Theta(k)$, and its point probabilities are $O(k^{-1/2})$. Here $W_1$ does not depend on $u$, so (s9) for this pair is an event of $\mathcal F_1$ alone, holding for all candidates or for none; the Markov step below still applies, as its probability of failure is $O(\log k/\sqrt k)$.

In both cases an interval of length $10\log k+1$ has probability $O(\log k/\sqrt k)$; there are finitely many pairs. So the expected number of candidates that are not spread is at most $n\cdot o(1)$, while there are at least $c_1n$ candidates by (A2) (Theorem 244's constant $c_0=2^{-O(s)}$ of (A2), written $c_1$ here, as $c_0$ is the window constant). Markov's inequality gives the last item with probability $1-o(1)$. **Q.E.D.**

### Stage 2: one candidate

A candidate $u$ *succeeds* if $u\not\to u$ and $|G_X\setminus N^+(u)|\ge h$. By Lemma 2 of Theorem 244, on $D_{Z_X}$ the configuration $Z=(S,X\cup\{u\})$ of $\Sigma$ satisfies $D_Z$ iff $u$ is a candidate and $u\not\to u$, and its pool is $G_Z=G_X\setminus N^+(u)$. Let $N$ be the number of successful candidates.

**Lemma 3.** Uniformly over typical $\mathcal F_1$: $E[N\mid\mathcal F_1]\ge c_1(h+2)/(8\log k)\to\infty$ and $\operatorname{Var}(N\mid\mathcal F_1)\le E[N\mid\mathcal F_1]$.

*Proof.* Let $g=|G_X|\ge h_1$. Given $\mathcal F_1$, the loop $u\to u$ and the arrows $u\to v$ ($v\in G_X$) are fair coins independent of $\mathcal F_1$, disjoint for different candidates. So the successes are independent given $\mathcal F_1$, each with probability
$$\pi_2=\tfrac12P(\mathrm{Bin}(g,\tfrac12)\ge h)\ \ge\ \tfrac12P(\mathrm{Bin}(h+1,\tfrac12)\ge h)=\frac{h+2}{2^{h+2}},$$
and $\operatorname{Var}(N\mid\mathcal F_1)\le E[N\mid\mathcal F_1]=|C_w|\pi_2$. By (A2), $|C_w|\ge c_1n$, with $c_1=2^{-O(s)}>0$ the constant of (A2). Since $h<\log n+\log\log k+1$, we have $2^h<2n\log k$, so $E[N\mid\mathcal F_1]\ge c_1n(h+2)/(8n\log k)$, which is of order $k/\log k$. **Q.E.D.**

**Lemma 4 (the successful candidate is good).** Let $\mathcal F_1$ be typical and $u$ a spread candidate. Given $\mathcal F_1$ and that $u$ succeeds, with probability $1-o(1)$ uniformly:

- (B1) $h\le|G_Z|\le h_1+\log k$, and $|G_X\setminus G_Z|\le1+\log k$;
- (B2) (W1): every point other than the points of $S$ and the excluded special points of $Z$ has an arrow into $G_Z$;
- (B3) (W2) for $G_Z$ and (S1) for $Z$;
- (B4) the frame properties (P1), (P2′) (the weight of $G_Z$ pinned at 1), (P3), and (P5), (P6) for the clusters $V_{K,A,M}$ with $\delta_0(K,M)\ne1$;
- (B5) the cluster of (all parts, all $G_A$) is empty, and for every $(K,M)\in\mathfrak B$ the cluster $V_{K,A,M}$ is empty or has at least $k^3/2^{s+4}$ points outside $U(S)$, every point of the frame (of its other clusters, of the cluster itself, of $S$ and of $Z$) seeing one of its points.

*Proof.* Given $\mathcal F_1$ and the success of $u$, the kept set $G_Z\subseteq G_X$ is, given its size, a uniform subset of $G_X$. The arrows not between $S\cup X$ and the rest, not the loop and not from $u$ into $G_X$ are fair coins independent of all this.

(B1): by (A1ᴸ) and $G_Z\subseteq G_X$.

(B2), (B3), (B4): Lemma 5 of Theorem 244 with $e=1$, word for word, as in Theorem 250, Lemma 4:

- an outside point misses $G_Z$ with probability $2^{-|G_Z|}\le2^{-h}$, and $n2^{-h}\le1/\log k$;
- the points of $X$ that are not excluded and not $r$ see $G_Z$ by (A5) and Harris' inequality; $r$, if not excluded, by (B3);
- (P2′) with $|G_Z|=k+O(\log k)$, that is, the weight pinned at 1. The classes $G_A$ of $G_Z$ are within $O(k^{0.6})$ of $k$ times their pinned weights, because $G_Z$ misses at most $1+\log k$ points of $G_X$ and the bits $v\to u$ are fair coins independent of the thinning. The classes $N_A$ are within $O(k^{0.6})+O(\sqrt{k\ln k})$ of $\theta^*k\,\omega(N_A)$ (the second term from the window). So for a pair with $|\delta_0-1|\ge4\eta$ at $\theta^*$ the number of points to be missed differs from $\log n$ by at least $3\eta k$, and the proof of Lemma B′ of Theorem 241 applies (at least $n^\eta$ points, or none).

(B5). *The pair (all parts, all $G_A$):* its points miss $G_Z$, and there are none by (B2).

*A pair $(K,M)\in\mathfrak B$.* Let $W=s_K(u)+\sum_{N_A\in M}|N_A|+\sum_{G_A\in M}|G_A|$, the number of points a point of $V_{K,A,M}$ must miss. We first show $P(|W-\log n|<3\log k)=o(1)$.

- If the pair is decided by the first stage, then $W=W_1(K,M;u)-H$, where $H=|(G_X\setminus G_Z)\cap C_M|\in[0,1+\log k]$ by (B1). By (s9), $|W-\log n|\ge5\log k-1-\log k>3\log k$.
- Otherwise some class $c$ of (A1ᴸ) or $N_{A'}$ of (A6) has exactly one of its two halves in $M$. If it is a class $c$: given everything else, $W$ contains $\mathrm{Bin}(|G_Z\cap c|,\frac12)$, from the bits $v\to u$. These are fair coins independent of the thinning, which uses $u\to v$, and $|G_Z\cap c|\ge|G_X\cap c|-1-\log k=\Theta(k)$. If it is a class $N_{A'}$: $W$ contains $\mathrm{Bin}(|N_{A'}|,\frac12)$, from the bits $y\to u$, stage-2 coins, with $|N_{A'}|=\Theta(k)$ by (A6). (If several halves are split, condition on all but one.) Either way an interval of length $6\log k+1$ has probability $O(\log k/\sqrt k)$.

Now argue as in Theorem 250, Lemma 4, (B5) in (II):

- If $W\ge\log n+3\log k$, the expected number of points of the cluster outside $U(S)$ is at most $B_K(u)2^{-(W-s_K(u))}\le kn2^{-W}\le k^{-2}$ by (s6). The $O(k)$ bulk points inside $U(S)$ contribute $o(1)$. So the cluster is empty with probability $1-o(1)$.
- If $W\le\log n-3\log k$, each point counted by (s7) for the profile $A'=A\cap X$ lies in $V_{K,A,M}$ independently with probability at least $\frac12\cdot2^{-(W-s_K(u))}(1-o(1))$. It needs its bit $y\to u$ as $A$ prescribes, no arrow to any point of the classes of $M$ (stage-2 coins, not used by the thinning nor by the selection of the classes), and an arrow into every other class. So the cluster has at least $2^{-s-3}n2^{-W}\ge2^{-s-3}k^3$ points outside $U(S)$ in mean, hence at least $k^3/2^{s+4}$ with probability $1-o(1)$.
- (P6) for such a cluster: by (s8) for the sources in $S\cup X$ (whose arrows are fixed by $\mathcal F_1$), by fair stage-2 coins for the other sources, and by the coins $u\to y$ for $u$. Each source misses the cluster with probability $e^{-\Omega(k^3)}$; take a union bound over the $n+O(k)$ sources.

In Theorem 250 the pairs with a class $N_A$ were emptied by the upward shift; here they are borderline like the others and are decided by the same anti-concentration. **Q.E.D.**

### Proof of (a)

Let $Y_1^*$ count the configurations $Z_X$ with $D_{Z_X}\cap T_X$ and $\mathcal F_1$ typical. For such a $Z_X$ let $N^*$ be the number of spread successful candidates with (B1) to (B3), and also (B4), (B5) for (b).

- By Lemma 2, $E[Y_1^*]=(1-o(1))E[Y_1]$. Since $Y_1^*\le Y_1$, Lemma 1 gives $\operatorname{Var}(Y_1^*)/E[Y_1^*]^2\le O(k^{c_0^2-a_L+o(1)})+O(1/\log k)+o(1)$. So $P(Y_1^*\le\frac12E[Y_1^*])\to0$ by Chebyshev's inequality.
- Given a typical $\mathcal F_1$, every candidate succeeds with the same probability, all but a fraction $o(1)$ are spread, and Lemma 4 holds for each spread one. So $E[N^*\mid\mathcal F_1]\ge(1-o(1))E[N\mid\mathcal F_1]$. With Lemma 3,
$$P(N^*=0\mid\mathcal F_1)\le\frac{E[N]+E[N]^2}{(1-o(1))^2E[N]^2}-1=O\Big(\frac{\log k}k\Big)+o(1),$$
uniformly.
- The number $B$ of the $Z_X$ counted by $Y_1^*$ with $N^*=0$ has $E[B]=o(E[Y_1^*])$, because "counted by $Y_1^*$" is $\mathcal F_1$-measurable. So with probability $1-o(1)$ some $Z_X$ counted by $Y_1^*$ has $N^*>0$.
- The configuration $Z=(S,X\cup\{u\})$ then satisfies $D_Z$, $|G_Z|\ge h$, (W1) and (W2) for $G_Z$, and the properties of Lemma 2′ of Theorem 241 ((S1) by (B3) and (s4); (S2), (S5), (S6) by (A3); (S6) for $\Sigma$ needs only the $S$-types, which depend on $I(x)\cap X$). The proof of Theorem 241(a) (Theorem 240(a) with (W1′), and Theorem 242 for an extended scheme) shows that under the valuation true on $S\cup G_Z\cup P_1$ the point $r$ has the 3-type $\tau$, by (K1). **Q.E.D.**

### Proof of (b)

Count as in (a) with (B4) and (B5). With probability $1-o(1)$ this gives a configuration $Z$ with the following properties:

- $D_Z$, and $|G_Z|=k+O(\log k)$ (weight pinned at 1);
- the clusters with $\delta_0\ne1$ as in Theorem 241(c);
- the cluster of (all parts, all $G_A$) empty;
- every cluster of $\mathfrak B$ either empty or non-empty with (P6).

Let $B$ be the set of the pairs of $\mathfrak B$ whose clusters are non-empty. Lemma A of Theorem 240(c) gives an $\mathcal F_B$-partition: its covering step uses only that every bulk point lies in a non-empty cluster and that the row of $v_{K,A,M}$ is as defined. So $P(\bigcup_B\{\mathcal F_B\text{-partition}\})\to1$. There are $2^{|\mathfrak B|}$ sets $B$, so for every $k$ some $B_k$ has probability at least $2^{-|\mathfrak B|}(1-o(1))$, and some $B$ occurs infinitely often; that $\mathcal F_B$ is not absent.

*The type at $r$ on every $\mathcal F_B$* (as in Theorem 249(B)(b)). A pair of $\mathfrak B$ has $M\not\supseteq\{\text{all }G_A\}$, since otherwise $\delta_0\ge1+\sum_{I\notin K}w_I+\theta^*\sum_{N_A\in M}\omega(N_A)>1$. So its points see a class $\gamma_A$, and they have the 1-type $g_0$ and the bulk 2-type of $A$, which $v_{\text{all},A,\emptyset}$ also has. Every point sees every $v$. So adding or removing borderline points changes no 1-type and no 2-type, and every $\mathcal F_B$ has the 3-type of $\mathcal F_\emptyset$ at $r$. $\mathcal F_\emptyset$ is $\mathcal F_{\Sigma,\theta',\beta}$ of Theorem 241(c) just above $(\theta^*,0)$, whose 2-types at $r$ are $T_2(\Sigma)=T$ by (K1). $v_{\text{all},P,\emptyset}$ is a central point. **Q.E.D.**

## How the splits were found

They are those of the scoping [depth3-critical-457-scoping.md](../depth3-critical-457-scoping.md), part 2b (`depth3_critical_457.seeded_zero_splits`, imported): for each type of R1, the seeded schemes of `depth3_critical_scoping.all_schemes` with the builder of Theorem 242, every split into $X$ and inert witnesses, Theorem 244's value function maximised over $\theta$ and the level, the splits at 0 with an exact tangency, the best kept (interior before boundary before pool-LD). 40 types have a pool-LD best split; the check recomputes them (the same as in the caches of the scoping and of Theorem 250). How the splits were found does not matter for the theorem: each scheme and split is checked in full.

## Remarks

1. *What is new.* The scoping expected the pool-LD first stage to cost about $2^{-(j_2+m)}$, a polylogarithmic factor, for the extra points that the thinning removes, paid against $k^a$. It costs only a constant. Theorem 249(B)'s target $h=\lceil\log n+\log\log k\rceil$ already exceeds $\log n$ by $\omega(1)$, so the first stage needs just **one** point more than the final pool. Given a pool of $h+1$ points, a candidate keeps $h$ of them with probability $(h+2)2^{-h-1}$, and among about $n$ candidates the expected number of successes is of order $k/\log k$. The extra point costs the factor $1/x^*=2$ in the first moment of stage 1 (Lemma 0ᴸ), so the order $a_L$ of Theorem 249(B) is unchanged. So the stage that Theorem 244 makes strictly negative at every level $a>1$ ("about $-(a-1)$" in the scoping) is not needed at a level at all.
2. *A new spread condition.* In Theorem 250(II) the thinning removes about $\varepsilon_kk$ points, and its hypergeometric randomness gives the anti-concentration of the borderline weights. Here it removes at most $1+\log k$ points, so for the borderline pairs that no bit $v\to u$ or $y\to u$ splits, the anti-concentration must come from the first stage. It is put into the spread condition (s9): it is proved over the randomness of $\mathcal F_1$ for a fixed candidate, with the binomial $s_K(u)$ or $|N_M|$, and then averaged over the candidates by Markov's inequality. This is the device of Theorem 244's (A4).
3. *The positivity of the other patterns* is now certified in rational arithmetic (`thm249_check.certify` in mode L on $\Sigma_X$, all kind tables, up to 448,912 per scheme). The scoping had checked it in floating point only. The smallest margin is $0.0569$ nats.
4. *Any fixed number $m\ge1$ of extra points* would do: stage 2 then has mean of order $k^m/\log k$, and stage 1 pays $(1/x^*)^m$.
5. *What is left.* Of the 645 unclassified types after Theorem 250, 605 remain: 261 critical without a zero scheme (the 9 of R1 without a split at 0 and the 252 of R2, recommendation 3 of the scoping, a new configuration), 316 open of pattern (B) and 28 open of pattern (A). $ML^d$ is open for all 40. (*Later, 1 January 2027:* 124 of the 252 of R2, those that need no truncation, are realised by [Theorem 252](252-a-critical-independent-set-with-a-steered-colour-one-block.md), a critical independent set with a colour-1 block steered afterwards; 481 remain, 137 of them critical: the 9 of R1 without a split at 0 and the 128 of R2 that need the truncation of Theorem 229. Then 64 of the 128 by [Theorem 253](253-a-truncated-second-moment-for-the-critical-independent-set.md), a second moment truncated at $N_S\ge k$; 417 remained, 73 of them critical: the 9 and the 64 of R2 that need a bounded $E$. Then those 64 by [Theorem 254](254-a-single-point-of-type-e0-for-the-critical-independent-set.md), a single point of type $e_0$; 353 remained, 9 of them critical: the 9 of R1. Then those 9 by [Theorem 255](255-the-critical-independent-set-with-the-whole-pool-of-colour-one.md), the whole pool of colour 1; 344 remain, none of them critical.)
6. *Frames.* The frames are very large: the smallest $\mathcal F_\emptyset$ has $6.49\cdot10^9$ points, the others up to about $10^{447}$. The bulk is sorted by the sets $M$ of the many small classes. None was built; the type at $r$ is computed exactly from the arrow table (the compressed computation of Theorem 240).

## Points of doubt for the referee

- Lemma 1: that Lemma 1ᴸ of Theorem 249 holds for $\Sigma_X$ without (K1), with $h+1$ in place of $h$ (Lemma 0ᴸ and Lemma D as stated above).
- Lemma 2: that Lemma 3 of Theorem 244 holds with the level $a\log n$ replaced by $h_1=\log n+O(\log\log k)$. In particular (A1ᴸ)'s upper end comes from $x<1$, not $x_X<a$, and (A2) to (A5) and (s1) to (s4) use the level only through $\Theta(k)$ class sizes. Also that (s6) to (s8) of Theorem 250 hold given $D_{Z_X}\cap T_X$.
- (s9): the conditioning in the case $K\ne$ all parts (the bits $x\to u$ up to total variation $O(2^{-k})$; the factorisation $w_I=w_{I\cap X}/2$; the independence from $G_X$ and $N_M$). In the case $K=$ all parts: that the pair must contain an $N$-class, and that $|N_M|$ is binomial given the set $G_X$.
- Lemma 3: the conditional mean is only of order $k/\log k$ (times $c_1=2^{-O(s)}$); Chebyshev needs only that it tends to infinity.
- Lemma 4, (B5): the decomposition $W=W_1-H$ with $0\le H\le1+\log k$, and the stage-2 binomials for the undecided pairs.
- (b): the reading that "some $\mathcal F_B$ is not absent" suffices for $\neg\hat\tau\notin\Lambda$ (as in Theorems 230, 238, 249(B), 250(II)).

## Check

`thesis/scripts/thm251_check.py` (standard library only; imports `thm250_check.py`, `thm249_check.py`, `thm247_check.py`, `thm244_check.py`, `thm242_check.py`, `thm240_check.py`, `depth3_critical_457.py`, and for the controls `thm239_check.py` and the stored results of `thm246_check.py`; needs the caches of Theorems 249 and 250 and those they need; cache `t251/` (`results.pkl`, `thm251_passed.pkl`); by an AI session, not reviewed by a person). It checks:

0. The table after Theorem 250: 22,498 / 42,618 / 645, asserted from the caches. The 645 are 301 critical without a zero scheme, 316 open (B) and 28 open (A). Among them are the 40 types of R1 whose best split has a pool-LD first stage (34 R1-244, 6 R1-other).
1. The splits of the 40, recomputed in 2 processes: the same as in Theorem 250's cache for all 40. Then the criterion: (K0) and (K1) on $\Sigma$; one inert witness and $q_X=2q$; $x^*<1$; (K2ᴸ) and the order $a$ by `thm249_check.certify(Σ_X, θ*, 'L')` (all overlap patterns as kind tables, exact coins, LD-tangency as an equality of rationals, the other patterns by rational lower bounds of the logarithms); (K3ᴸ) exactly ($1/x^*<2^{a-1/2}$). 40 pass; the counts of (c).
2. Controls:
   - no proved-never type (by source: 215, 220, 221, 232, 236, 239, 246, kernel) and none of the 11,422 heuristic nevers passes;
   - every passing type is among the 645 and the 457, and none was realised before (Theorems 223 of the pattern-(B) step, 247, 248, 249, 250, the witness search, the table);
   - Theorem 250's own decision on the 40 is "pool-LD (not treated)";
   - Lemma I for all 40 ($\Sigma_X$ rebuilt from scratch);
   - the certificate function recertifies Theorem 249(B)'s 20 new pool-LD types (full schemes, the same $a$);
   - Theorem 239 (recomputed exactly) and Theorem 246 (stored, $M=16$) declare none of the 40 never.
3. Brute force on $\Sigma_X$:
   - all partial injections (`thm249_check.patterns_brute_LD`) for the 18 schemes with at most 6 special points in $\Sigma_X$ agree with the certificate (LD-tangent patterns exist, the same $a$, all others positive); LD-tangent partial injections 2 (6), 4 (8), 26 (4);
   - all shapes $(J,X,\mu)$ of Lemma 1⁰ with $|F|=\max(0,|X|-|J|)$ (the restriction of Theorems 249 and 250's checks) with the pool tail subtracted (`shapes_brute_LD`) for the 10 schemes with at most 4 special points in $\Sigma_X$ (23,292 shapes): $E-\tau_0\ge0$, slack $\ge0$, every zero shape LD-tangent, and the largest polynomial exponent of a zero shape exactly $-a$.
4. Frames:
   - the 3-type at $r$, compressed, is $\tau$ on $\mathcal F_\emptyset$ for all 40;
   - control: on Theorem 240's frame at $\theta^*$ with the pool's own weight $\theta^*q=\frac14$ the type differs for all 40;
   - the raw weights are dyadic, and borderline pairs of all three kinds exist for all 40;
   - the number of points of $\mathcal F_\emptyset$, counted exactly (two dynamic programmes over subset sums; the counter agrees with a frame built in full, the 465,007-point frame of Theorem 250): from $6.49\cdot10^9$ (4 special points) up to about $10^{447}$ (10 special points). None is built.
5. The second stage:
   - the exact $\log_2$ of $\frac n2P(\mathrm{Bin}(h+1,\frac12)\ge h)$ for $\theta^*=4,8$ and $k=20$ to $640$: $0.28$, $1.02$, $1.86$, $1.77$, $2.71$, $3.68$ at $\theta^*=4$, growing like $\log(k/\log k)$;
   - the price of the extra point in stage 1, $P(\mathrm{Po}(k/2)\ge h+1)/P(\mathrm{Po}(k/2)\ge h)$: $0.388$, $0.458$, $0.487$ at $k=40,160,640$, tending to $x^*=\frac12$.
6. The example $\tau_L$.

Runtime (1 January 2027, 2 processes): about 150 s from scratch (the split search about 20 s, the criterion about 60 s, Theorem 239 about 45 s, the brute force about 40 s), 123 s with `--reuse`. Not checked by the computer: Lemmas 1 to 4 as written (only the consequences of Lemma 1ᴸ on finite shapes, item 3), the anti-concentration and the spread conditions.

## Referee

1 January 2027: an independent AI session refereed the statement and the script: **correct with fixes** (no error, no gap). It reran `thm251_check.py` from scratch (141 s) and reproduced all counts; checked $\tau_L$ by hand, including its own brute force over the partial injections of $\Sigma_X$ (2 LD-tangent: the identity and $v_1\leftrightarrow v_2$; smallest other $f_X$ 0.2500 nats); checked the LD-tangency algebra; reviewed the code of `decide`. Findings, applied: F1 (notation) the candidate constant of (A2) renamed $c_1$ (it clashed with the window constant $c_0$); F2 (s6) to (s8) given $D_{Z_X}\cap T_X$ now argued by conditioning on the set $G_X$, as in (A6); F3 in (s9), case $K\ne$ all parts, the argument is made given that $u$ is a candidate (the bits $x\to u$ fair up to total variation $O(2^{-k})$); F4 in (s9), case $K=$ all parts, $W_1$ does not depend on $u$, noted; F5 (wording, inherited from Theorem 250) in (B5) the points of the cluster itself must see it too, fixed here, in Theorem 250 and in the monograph; F6 the shape check is restricted to $|F|=\max(0,|X|-|J|)$, now stated; F7 (outside the statement) the scoping of the 457 had $\frac12-\log_2(1/x)$ for $\frac12+\log_2(1/x)$, corrected there. Not rerun by the referee: the certificates for $\Sigma_X$ with more than 6 special points, an independent reimplementation of the compressed type computation. Not reviewed by a person.
