# Theorem 254: A single point of type e_0 for the critical independent set: the last 64 critical types of the group R2 realised in windows around 2k2^k

*New statement (2 January 2027); it had no earlier name. Range of $p$: p = 1/2. Recommendation 2 of the scoping [depth3-truncation-scoping.md](../depth3-truncation-scoping.md): the 64 types that it passed only in its model "closure B", with a bounded set $E$. The core and its truncated second moment are those of [Theorem 253](253-a-truncated-second-moment-for-the-critical-independent-set.md), unchanged. The steering of [Theorem 252](252-a-critical-independent-set-with-a-steered-colour-one-block.md) is replaced: the colour-1 block $G$ has $3\lceil\log k\rceil$ points and is chosen so that **exactly one** point $\varepsilon$ without an arrow into $S$ misses it. Then $E=\{\varepsilon\}$, each point of $S$ sees $\varepsilon$ with probability $\frac12$, and $S$ gives both 2-types $(1,\{g_0,e_0\})$ and $(1,\{g_0\})$. The model's closure becomes the closure of a configuration (with the points of $G$ seen by $r$ replaced by witnesses of cut 1). New: the steering lemma (a second moment over $G$ with an explicit pair bound, at a polynomial cost $k^{-2}$), and the frame $\mathcal F_B^+$, in which $S$, $G$ and the points that miss $S$ are split by their arrow to $\varepsilon$. Proof by an AI session; refereed by an independent AI session (2 January 2027, verdict correct with wording fixes F1–F8, applied); **not reviewed by a person.** [Index and notation](README.md).*

Notation as in Theorems 252 and 253: $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $\frac12$; logarithms are to base 2 unless written $\ln$; 1-types $g_0=(0,\{0,1\})$, $g_1=(1,\{0,1\})$, $d_1=(1,\{0\})$, $e_0=(0,\{0\})$; 2-types $(c,X)$; 3-types $\tau=(c,T)$; $n=\theta k2^k$, $x=\theta/2$, $L=\lceil\log k\rceil$. "$v$ sees $B$" means that $v$ has an arrow into $B$, "$v$ misses $B$" that it has none.

## Schemes

A *scheme* for $\tau=(0,T)$ is a set $W\subseteq T$ of 2-types $\sigma=(c_\sigma,X_\sigma)$, each with $g_0\in X_\sigma$ and not of colour 0 with $d_1\in X_\sigma$. It is the scheme $(r_S,r_G,W)=(1,0,W)$ of Theorem 252 with $r$ of colour 0:

- *Special points:* $P=\{r\}\cup\{w_\sigma:\sigma\in W\}$, $s=|P|$; $P_0\ni r$ and $P_1$ those of colour 0 and 1.
- *Flags:* $r$ has free arrows into $S$ and none into $G$. $w_\sigma$ has free arrows into $S$ iff $d_1\in X_\sigma$ (none otherwise), sees all of $G$ iff $g_1\in X_\sigma$ (none of it otherwise), and sees $\varepsilon$ iff $e_0\in X_\sigma$. Write $Q^w=\{w_\sigma:g_1\in X_\sigma\}$ and $P_e=\{w_\sigma:e_0\in X_\sigma\}$.
- *Cuts and directions:* as in Theorem 253: $\operatorname{cut}(r)=0$, $\operatorname{cut}(w_\sigma)=[c_\sigma=1]+[d_1\notin X_\sigma]\in\{1,2\}$.
- *1-types:* $t(r)=g_0$, $t(w_\sigma)=(c_\sigma,\{0\}\cup\{1:d_1\in X_\sigma\text{ or }g_1\in X_\sigma\})$; $t(A)=\{t(p):p\in A\}$.
- *The closure* $T'_B(W)$ is the union of
  - the *bulk 2-types* of Theorem 252: for every $A\subseteq P$, the 2-types $(0,\{g_0,d_1\}\cup t(A)\cup Y)$ for every $Y\subseteq\{g_1,e_0\}$ that contains $g_1$ if $g_1\in t(A)$ and $e_0$ if $e_0\in t(A)$;
  - $(1,\{g_0,e_0\})$ and $(1,\{g_0\})$ (the points of $S$ that $r$ sees: those that see $\varepsilon$, and those that do not);
  - $W$.

## The theorem

**Theorem 254.** Let $\tau=(0,T)$ and let $W$ be a scheme for it with

- (K1ᴮ) $T'_B(W)=T$;
- (P) exactly two witnesses have cut 2, and every other witness has cut 1 (with $\operatorname{cut}(r)=0$ this is (P) of Theorem 253).

Put $\theta^*=2$. The core $Z=(S,P)$, its event $D_Z$, $N_S$, $T_S=\{N_S\ge k\}$ and $Y_{tr}$ are those of Theorem 253.

**(a) Random frames in a two-sided window.** Let $0\le c_0<\sqrt5$, $0\le c_0'<\sqrt2$ and
$$W_k=\Big\{n:\ -c_0'\sqrt{\ln k/k}\ \le\ \frac n{\theta^*k2^k}-1\ \le\ c_0\sqrt{\ln k/k}\Big\}.$$
As $k\to\infty$, the probability that $\mathcal G_n$ realises $\tau$ tends to 1, uniformly for $n\in W_k$. So $\neg\hat\tau\notin ML^{as}$.

**(b) A frame that is not absent.** The frame $\mathcal F_B^+$ defined in the proof (part (b)) realises $\tau$ at $r$ under the valuation true on the points $\delta_{A',b}$, $\gamma_0$, $\gamma_1$ and $P_1$, and has a central point. Let $n_k=\lceil\theta^*(1+\varepsilon_k)k2^k\rceil$ with $\varepsilon_k>0$, $\varepsilon_k\sqrt k\to\infty$ and $\varepsilon_k\le c_0\sqrt{\ln k/k}$, $c_0<\sqrt5$. Then $\mathcal F_B^+$ has a partition with probability tending to 1 along $n_k$. So it is not absent, $\neg\hat\tau\notin\Lambda$, and $\tau$ is not a counterexample to the finite frame property ([Proposition 218](218-the-finite-frame-property-type-by-type.md)). No frame is claimed below $\theta^*$.

**(c) Counts.** (K1ᴮ) and (P) are decided exactly (`thesis/scripts/thm254_check.py`). Over all 65,761 normal forms a scheme with (K1ᴮ) and (P) exists for **1,024**: exactly the normal forms that the truncation scoping's model closure B passes. Of the 417 unclassified after Theorem 253 (22,498 never, 42,846 realised) it exists for exactly **64**: all critical types without a zero scheme, and exactly the 64 of the group R2 that were left. Each has one scheme. For all 64 the two cut-2 witnesses are $(1,\{g_0,g_1,e_0\})$ and $(1,\{g_0,g_1\})$, and $(1,\{g_0\})\in T$; removing $(1,\{g_0\})$ from $T$ gives one of the 64 types of Theorem 253. They have 3 to 9 special points (3: 1 type, 4: 6, 5: 15, 6: 20, 7: 15, 8: 6, 9: 1). So the table of [logic.md](../logic.md), section 7, moves from 22,498 / 42,846 / 417 to **22,498 / 42,910 / 353** (unclassified: the 9 critical types of R1 and the 344 open types; *later, 2 January 2027:* those 9 by [Theorem 255](255-the-critical-independent-set-with-the-whole-pool-of-colour-one.md), the truncated core with $\varepsilon$ as a special point and the whole pool of colour 1, so 344 remain, none of them critical). Adopted after the referee (2 January 2027; `depth3_table.py` recomputes the schemes, compares them with the search over every $W\subseteq T$, re-certifies the scheme of each of the 64 by count matrices and by Theorem 253's brute force over all partial injections in exact arithmetic, and computes the type at $r$ on $\mathcal F_B^+$ from its rows). The other 960 normal forms with a scheme were realised before (640 by Theorem 223, 178 by 242 to 244, 77 by 241, 50 by 245, 11 by 240, 4 by 227); none is proved never or a heuristic never (Check).

The same holds for the type with the colours exchanged: this is the substitution $p\mapsto\neg p$, that is, the complementary valuation on the same frame, which exchanges the two colours in every 1-, 2- and 3-type and uses nothing about $p=\frac12$ beyond what is proved for $\tau$.

**Not proved.**
- *$ML^d$.* As for Theorems 247 and 249 to 253: whether $\neg\hat\tau\in ML^d$, whether $\tau$ is realised outside the windows of (a), and whether $\neg\hat\tau$ has a limiting probability are **open** for all 64. All are critical for the heuristic three-block upper bound, with $\theta_{up}=2=\theta^*$ (Check).
- *Finite $k$.* Everything is asymptotic. The core is Theorem 253's, so its Remark 2 applies: near the edges of the window the second moment says nothing at any tested $k$. The steering needs $k\gg4^s\log^2k$ (Check, section 4: for $s=9$ the bound is useful from about $k=2^{30}$), and the statement (H3) about the classes of $G$ that part (b) uses holds with probability only $1-2k^{-0.06}-O(k^{-1/4})$ (two classes, each too small with probability at most $e^{-L/24}\le k^{-0.06}$, plus the union over the points of $M\setminus\{\varepsilon\}$ and of $G$); it still tends to 1. (H1) needs $k\gg2^{|P_0|+4}$: the points of $S$ with no arrow into $P_0$ that $r$ sees and that miss $\varepsilon$ number about $k2^{-|P_0|-2}$. In the referee's own planted test with free coins $(1,\{g_0\})$ was missing at $k=14$ for schemes with witnesses of type $e_0$ in $P_0$ and present at $k=60$.
- *The 9 of R1* and the 344 open types are not touched: no scheme here (Check).

## Example

Let $\tau_{254}=(0,T)$ with
$$T=\{(0,\{g_0,d_1\}),(0,\{g_0,d_1,e_0\}),(0,\{g_0,g_1,d_1\}),(0,\{g_0,g_1,d_1,e_0\}),(1,\{g_0\}),(1,\{g_0,e_0\}),(1,\{g_0,g_1,e_0\}),(1,\{g_0,g_1\})\},$$
the example of Theorem 253 with $(1,\{g_0\})$ added; the only one of the 64 with 3 special points. $W=\{w_1=(1,\{g_0,g_1,e_0\}),\,w_2=(1,\{g_0,g_1\})\}$; $r$ has colour 0, $w_1,w_2$ colour 1 and the 1-type $g_1$; cuts $0,2,2$. The bulk gives the four 2-types of colour 0, $S$ gives $(1,\{g_0\})$ and $(1,\{g_0,e_0\})$, and $W$ the last two. The core is that of Theorem 253's example: an independent set $S$ of $k$ points, $r$ with free arrows to and from $S$, $w_1,w_2$ cut off from $S$ in both directions, $r\to w_1,w_2$, and $r$ sees no point outside the core that misses $S$. So $E[Y]=(1+o(1))k^{5/2}/(64\sqrt{2\pi})$ and $P(T_S\mid D_Z)\to\frac12$ at $n=\lceil2k2^k\rceil$, with 34 patterns, 2 tangent and 2 sloped. In a realisation, $G$ is a set of $3L$ points of colour 1 that see $S$, are not seen by $S$ or by $r$, and are all seen by $w_1$ and $w_2$. Of the about $k$ points that miss $S$, exactly one, $\varepsilon$, misses $G$; $w_1$ sees $\varepsilon$ and $w_2$ does not. About half of the points of $S$ that $r$ sees have an arrow to $\varepsilon$ and the 2-type $(1,\{g_0,e_0\})$; the others have $(1,\{g_0\})$. $\mathcal F_B^+$ has 30,617,434 points (Check, section 6).

In Theorem 252's closure this type needs $(1,\{g_0\})$ as a third witness of cut 2, which makes the first moment $2^{-k+O(\log k)}$ (the scoping, §1).

## Proof

Throughout $\theta=n/(k2^k)$, $x=\theta/\theta^*$ and $n\in W_k$. Every constant depends only on $W$. "With high probability" (whp) means with probability $1-o(1)$, uniformly in the configuration and in the window.

### The core

The core $Z=(S,P)$, the event $D_Z$ ((C1) to (C4) of Theorem 252), the first moment, the truncation and Lemma T are those of Theorem 253. Its hypothesis (P) holds, and neither its Lemma 1ᵗʳ nor Lemma D mentions $G$, $E$ or the closure. So:

**Lemma 1ᵗʳ (Theorem 253).** Under (P), uniformly for $n\in W_k$, $E[Y_{tr}^2]/E[Y_{tr}]^2\to1$, and $\pi_1=P(T_S\mid D_Z)\ge\frac12$ for $x\ge1$, $\pi_1\ge k^{-c^2/2-o(1)}$ for $x=1-c\sqrt{\ln k/k}$.

(The check certifies the three kinds of patterns for the schemes here, which have up to 9 special points, by count matrices and by brute force.)

### Lemma 2ᴮ: the structure given $D_Z$

Given $D_Z$, as in Theorem 252: the *pattern* of a point $v\notin Z$ (its arrows into $S$ and into $P$, and the arrows from $P$ to $v$) is uniform on the patterns that are not forbidden, independently over $v$; the arrows from $S$ to $P_0$ and the arrows $R_Z$ from the special points with free arrows into $S$ are fair coins; every other arrow that $D_Z$ does not prescribe is a fair coin, independent of all this. $A(v)\subseteq P$ are the special points $v$ sees, $Q(v)\subseteq P\setminus\{r\}$ the witnesses that see $v$ (defined for every $v\notin Z$; whether $r\to v$ is recorded separately, and for $v\in M$ it never does, by (C4)), $U$ the points outside $Z$ that see $S$, $M$ those that miss $S$, $S_{A'}$ ($A'\subseteq P_0$) the points of $S$ whose arrows into $P_0$ go exactly to $A'$. Put
$$C_2=\{v\in U:\ \text{no arrow from }S\text{ to }v,\ A(v)=\emptyset,\ Q(v)=Q^w,\ r\not\to v\},\qquad M_\varepsilon=\{v\in M:\ A(v)=\emptyset,\ Q(v)=P_e,\ v\not\to v\}.$$

**Lemma 2ᴮ.** Given $D_Z$, with probability $1-e^{-\Omega(k^{1/3})}$:

- (S1) every part $S_{A'}$ has $k2^{-|P_0|}\pm k^{2/3}$ points, and at least $k2^{-|P_0|-2}$ of them are seen by $r$, and as many by each witness with free arrows into $S$;
- (S2) for all $A\subseteq P$ and $Q\subseteq P\setminus\{r\}$, the number of $v\in M$ with $A(v)=A$, $Q(v)=Q$ is $(1\pm\frac1{10})\theta k2^{-2s}$; $|M|\le1.2k$; $|M_\varepsilon|\ge\frac25\theta k4^{-s}$;
- (S3) $|C_2|\ge\frac12\theta k4^{-s}$.

And with probability $1-2^{-\Omega(k)}$: every point has an arrow to a point of colour 0 of $U\setminus C_2$ (Lemma 2 of Theorem 252). Along the sizes $n_k$ of part (b), moreover, whp:

- (S4) $|S_{A'}|=k2^{-|P_0|}\pm\omega_k\sqrt k$ and $|\{v\in M:A(v)=A\}|=xk2^{-s}\pm\omega_k\sqrt k$ for all $A'\subseteq P_0$, $A\subseteq P$, where $\omega_k=(\varepsilon_k\sqrt k)^{1/2}\to\infty$.

*Proof.* As Lemma 2 of Theorem 252: $P(v\in M)=2^{-k-1}/(1-q_0)$, and given $v\in M$ the arrows $v\to P$, $w\to v$ ($w\ne r$) and the loop at $v$ are fair; $P(v\in C_2)=2^{-k}4^{-s}(1+O(2^{-k}))$. A point of $S$ lies in $S_{A'}$ and is seen by $r$ with probability $2^{-|P_0|-1}$, independently (the arrows from $S$ to $P_0$, which include those to $r$, and the arrows from $r$ into $S$ are free, as $r$ has colour 0 and cut 0); the same for a witness with free arrows into $S$. Chernoff bounds with means $\Theta(k)$; for (S4), binomials with means $\Theta(k)$ and deviations $\omega_k\sqrt k$. **Q.E.D.**

### Lemma 3ᴮ: steering $G$ so that one point misses it

Let $h=3L$. Let $\mathcal G_5$ be the σ-field generated by $D_Z$, the set $M$ with the patterns of its points and their loops, the set $C_2$, the arrows from $S$ to $P_0$, and $R_Z$. (It is coarser than the σ-field of Theorem 252's Lemma 3: the patterns of the points of $U$ are not in it.) Given $\mathcal G_5$:

- the arrows between two different points outside $Z$, and the arrows from $S$ to $M$, are independent fair coins;
- the points of $U\setminus C_2$ have independent patterns and arrows from $S$, with the law given $v\in U\setminus C_2$; a point of $C_2$ has arrows into $S$ uniform on the non-empty sets.

(S1) to (S4) and $T_S=\{|M|+\alpha_Z\ge k\}$ are $\mathcal G_5$-measurable ($\alpha_Z$, the number of special points that miss $S$, is a function of $R_Z$).

For an $h$-set $G\subseteq C_2$ let $A_G$ be the event that **exactly one point of $M$ misses $G$, and it lies in $M_\varepsilon$**; call it $\varepsilon_G$. Given $A_G$ put, for $b\in\{0,1\}$: $\gamma_b=\{g\in G:[g\to\varepsilon_G]=b\}$; $S_{A',b}=\{y\in S_{A'}:[y\to\varepsilon_G]=b\}$; $M_{A,b}=\{v\in M\setminus\{\varepsilon_G\}:A(v)=A,\ [v\to\varepsilon_G]=b\}$.

**Lemma 3ᴮ.** Given $\mathcal G_5$, on (S1) to (S3), with probability $1-o(1)$ (uniformly) there is an $h$-set $G\subseteq C_2$ with $A_G$ and:

- (H1) for every $A'\subseteq P_0$ and $b$, at least $k2^{-|P_0|-4}$ points of $S_{A',b}$ are seen by $r$;
- (H2) for every $A\subseteq P$ and $y_G,y_E\in\{0,1\}$ there is $v\in U\setminus C_2$ with $r\to v$, $A(v)=A$, such that $v$ sees $G$ iff $y_G=1$ and $v\to\varepsilon_G$ iff $y_E=1$;
- (H3) $|\gamma_0|,|\gamma_1|\ge\frac54L$; every point of $G$ and every point of $M\setminus\{\varepsilon_G\}$ sees $\gamma_0$ and $\gamma_1$;
- (H4) $|S_{A',b}|=k2^{-|P_0|-1}\pm2k^{2/3}$ and $|M_{A,b}|=\frac12|\{v\in M:A(v)=A\}|\pm k^{2/3}$; every point of $S$, of $G$ and of $M$ sees every $M_{A,b}$, and for every witness $w$ every $M_{A,b}$ has a point $v$ with $w\in Q(v)$; every point of $G$ and every witness with arrows into $S$ sees every $S_{A',b}$.

(Part (a) uses $A_G$, (H1) and (H2) only.)

*Proof.* Fix the values of $\mathcal G_5$, with (S1) to (S3). Let $N=|C_2|$, $m=|M|$, $m_\varepsilon=|M_\varepsilon|$, and let $Y_G$ be the number of $h$-sets $G\subseteq C_2$ with $A_G$.

*The first moment.* A point of $M$ misses $G$ with probability $2^{-h}$, independently over the points (the arrows from $M$ to $C_2$ are free). So
$$p_G:=P(A_G)=m_\varepsilon2^{-h}(1-2^{-h})^{m-1},\qquad E[Y_G]=\binom Nhp_G .$$
(Here $2^{-h}\le k^{-3}$, so $p_G=\Theta(k^{-2})$: a polynomial cost, paid by the count $\binom Nh=2^{(3-o(1))L^2}$.)

*The pairs.* Let $|G\cap G'|=i$. If $A_G$ and $A_{G'}$ both hold, then either $\varepsilon_G=\varepsilon_{G'}=v$ for some $v\in M_\varepsilon$, which misses the $2h-i$ points of $G\cup G'$; or $\varepsilon_G=v\ne v'=\varepsilon_{G'}$, where $v$ misses $G$ and $v'$ misses $G'$, two events on disjoint sets of arrows. So
$$P(A_G\cap A_{G'})\le m_\varepsilon2^{-2h+i}+m_\varepsilon^22^{-2h},\qquad\frac{P(A_G\cap A_{G'})}{p_G^2}\le\Big(1+\frac{2^i}{m_\varepsilon}\Big)(1-2^{-h})^{-2m}.$$
For a fixed $G$ and $G'$ uniform among the $h$-sets, $I=|G\cap G'|$ is hypergeometric, and $E[2^I]\le(1+h/N)^h\le e^{h^2/N}$ (Hoeffding: the hypergeometric law is below the binomial law $\operatorname{Bin}(h,h/N)$ in the convex order). Hence
$$\frac{E[Y_G^2]}{E[Y_G]^2}\le\Big(1+\frac{e^{h^2/N}}{m_\varepsilon}\Big)(1-2^{-h})^{-2m}=1+O\big(4^s/k\big),$$
by (S2), (S3): $h^2/N=O(4^sL^2/k)\to0$, $m_\varepsilon=\Omega(k4^{-s})$ and $m2^{-h}\le1.2k^{-2}$. (The diagonal $G'=G$ is the term $i=h$.)

*(H1) to (H4) given $A_G$.* Fix $G$. The event $A_G$ concerns only the arrows from $M$ to $G$. Given $A_G$ these arrows are: none from $\varepsilon_G$, and from every other point of $M$ a uniform non-empty set, independently. All other free arrows keep their law. Write $\varepsilon=\varepsilon_G$.

- (H1): by (S1) at least $k2^{-|P_0|-2}$ points of $S_{A'}$ are seen by $r$, and each has an arrow to $\varepsilon$ with probability $\frac12$, independently (arrows from $S$ to $M$). It fails with probability $2^{-\Omega(k)}$.
- (H2): given $\mathcal G_5$ and the arrows from $M$ to $G$, a point of $U\setminus C_2$ has $r\to v$ and $A(v)=A$ with probability at least $2^{-s-2}$, and then the required arrows into $G$ and to $\varepsilon$ with probability at least $2^{-h-1}$, independently over the at least $n/2$ points. It fails with probability $\exp(-n^{1-o(1)})$.
- (H3): the arrows from $G$ to $\varepsilon$ are $h=3L$ fair coins, so $P(|\gamma_b|<\frac54L)\le e^{-L/24}$ (Hoeffding). Given the classes, a point of $G$ misses $\gamma_b$ with probability at most $2^{-5L/4}$ (arrows among the points of $G$), and a point $v\in M\setminus\{\varepsilon\}$ with probability $(2^{h-|\gamma_b|}-1)/(2^h-1)\le2^{-5L/4}$ (its arrows into $G$ are uniform on the non-empty sets). There are at most $h+1.2k$ such points, and $k\cdot k^{-5/4}\to0$.
- (H4): the arrows to $\varepsilon$ from $S$ and from $M\setminus\{\varepsilon\}$ are fair coins, and the classes have $\Theta(k)$ candidates each, also with a given $Q(v)$ (S2); the arrows into a class $M_{A,b}$ from $S$, $G$ and $M$ are fair coins that its definition does not involve (it is defined by arrows *out of* its points); a point of $G$ has arrows into $S$ uniform on the non-empty sets, so it sees at least a quarter of each part $S_{A'}$ with probability $1-2^{-\Omega(k)}$, and a witness with free arrows into $S$ does by (S1); the points seen then have an arrow to $\varepsilon$ or not by fair coins, so each class $S_{A',b}$ is missed with probability $2^{-\Omega(k)}$. All fail with probability $e^{-\Omega(k^{1/3})}$.

So $P(\text{(H1) to (H4)}\mid A_G)=1-o(1)$, uniformly in $G$ and in the values of $\mathcal G_5$. Let $Y^*\le Y_G$ count the $G$ with $A_G$ and (H1) to (H4). Then $E[Y^*]=(1-o(1))E[Y_G]$, and $P(Y^*>0)\ge E[Y^*]^2/E[Y_G^2]\to1$. **Q.E.D.**

*Under the truncation.* As in Theorem 253: $T_S$ is $\mathcal G_5$-measurable, and Lemma 3ᴮ is uniform over the values of $\mathcal G_5$ with (S1) to (S3). So $P(\text{Lemma 3ᴮ fails}\mid D_Z\cap T_S)\le P(\text{(S1) to (S3) fail}\mid D_Z)/\pi_1+o(1)=e^{-\Omega(k^{1/3})}k^{O(1)}+o(1)$, on both sides of the window ($\pi_1\ge k^{-1}$ there). The other statement of Lemma 2ᴮ that part (a) uses fails with probability $2^{-\Omega(k)}$ given $D_Z$, so it too survives the division by $\pi_1$. (S4) is used only on the upper side, where $\pi_1\ge\frac12$.

### Proof of (a)

Let $Y^*$ count the cores with $D_Z$, $T_S$, Lemma 2ᴮ and the existence of $G$ as in Lemma 3ᴮ with $A_G$, (H1), (H2). Then $Y^*\le Y_{tr}$ and $E[Y^*]=(1-o(1))E[Y_{tr}]$, so by Lemma 1ᵗʳ $P(Y^*>0)\ge E[Y^*]^2/E[Y_{tr}^2]\to1$, uniformly for $n\in W_k$. Take such a core and $G$, write $\varepsilon=\varepsilon_G$, and let $V$ be the valuation true exactly on $S\cup G\cup P_1$.

*1-types.*

- A point of $S$ has colour 1 and sees no point of colour 1 ((C1), (C2); $G\subseteq C_2$ has no arrows from $S$); it sees colour 0 (Lemma 2ᴮ): $d_1$.
- A point of $G$ has colour 1 and sees $S$ and colour 0: $g_1$.
- A point of $U\setminus G$ has colour 0 and sees $S$: $g_0$.
- A point of $M\setminus\{\varepsilon\}$ has colour 0 and sees $G$: $g_0$.
- $\varepsilon$ has colour 0; it misses $S$ (it is in $M$), $G$, and $P$ ($A(\varepsilon)=\emptyset$), so it sees no colour 1, and it sees colour 0: $e_0$.
- A special point $p$ has the 1-type $t(p)$: $r$ sees $S$; a witness sees colour 1 iff it sees $S$ or $G$, and it sees no special point.

So the points of type $e_0$ are $\varepsilon$ and the special points with $t(p)=e_0$ (witnesses of colour 0 that miss $G$).

*The successors of $r$.* By (C3), (C4) and the definition of $C_2$ they are the witnesses, points of $S$, and points of $U\setminus C_2$.

- $v\in U\setminus C_2$ with $A(v)=A$: it sees $S$ ($d_1$), points of $U\setminus G$ ($g_0$), the points of $A$ ($t(A)$), $g_1$ iff it sees $G$ or $g_1\in t(A)$, $e_0$ iff $v\to\varepsilon$ or $e_0\in t(A)$; the points of $M\setminus\{\varepsilon\}$ it may see have type $g_0$. So its 2-type is a bulk 2-type of $A$, and by (H2) every bulk 2-type of every $A$ occurs.
- $y\in S$ with $r\to y$, in the part $S_{A'}$: it sees points of $U\setminus G$ and of $M\setminus\{\varepsilon\}$ ($g_0$), the points of $A'\subseteq P_0$ ($g_0$ or $e_0$), and $\varepsilon$ or not. So its 2-type is $(1,\{g_0,e_0\})$ if $y\to\varepsilon$ or $A'$ contains a point of type $e_0$, and $(1,\{g_0\})$ otherwise. By (H1) with $A'=\emptyset$ both occur.
- $w_\sigma$: it sees $g_0$ (Lemma 2ᴮ), $d_1$ iff $d_1\in X_\sigma$ (its only successors of type $d_1$ are in $S$), $g_1$ iff $g_1\in X_\sigma$ (it sees all of $G$ if $w_\sigma\in Q^w$ and no point of $C_2$ otherwise), and $e_0$ iff $e_0\in X_\sigma$ ($Q(\varepsilon)=P_e$, and it sees no special point): $\sigma$.

So the set of the 2-types of the successors of $r$ is $T'_B(W)=T$ by (K1ᴮ), and $r$ has the type $\tau$. **Q.E.D.**

### Part (b): the frame

*The frame $\mathcal F_B^+$.* Its points are:

- the special points;
- $\delta_{A',b}$ for $A'\subseteq P_0$, $b\in\{0,1\}$ (the parts of $S$; $b=1$: they see $\varepsilon$);
- $\gamma_0,\gamma_1$ (the two classes of $G$) and $\varepsilon$;
- $m_{A,b}$ for $A\subseteq P$, $b\in\{0,1\}$ (the points that miss $S$ and see $G$);
- $v_{K,A,\mathcal M}$ for $\emptyset\ne K\subseteq\{\delta_{A',b}\}$, $A\subseteq P$ and $\mathcal M\subseteq\{\gamma_0,\gamma_1,\varepsilon\}\cup\{m_{A,b}\}$ with $\delta(K,\mathcal M)<1$, where
$$\delta(K,\mathcal M)=\frac{\#\{\delta_{A',b}\notin K\}}{2^{|P_0|+1}}+\frac{|\mathcal M\cap\{m_{A,b}\}|}{2^{s+1}}.$$

Its arrows:

| from | to |
|---|---|
| $r$ | every witness; every $\delta_{A',b}$; every $v$ |
| $w_\sigma$ | every $\delta_{A',b}$ iff $d_1\in X_\sigma$; $\gamma_0,\gamma_1$ iff $g_1\in X_\sigma$; $\varepsilon$ iff $e_0\in X_\sigma$; every $m_{A,b}$; every $v$ |
| $\delta_{A',b}$ | the special points in $A'$; $\varepsilon$ iff $b=1$; every $m_{A,b}$; every $v$ |
| $\gamma_b$ | every $\delta_{A',b'}$; $\gamma_0,\gamma_1$; $\varepsilon$ iff $b=1$; every $m_{A,b'}$; every $v$ |
| $\varepsilon$ | every $m_{A,b}$; every $v$ |
| $m_{A,b}$ | the special points in $A$; $\gamma_0,\gamma_1$; $\varepsilon$ iff $b=1$; every $m_{A',b'}$; every $v$ |
| $v_{K,A,\mathcal M}$ | the parts in $K$; the special points in $A$; $\gamma_0,\gamma_1,\varepsilon$ and the $m_{A',b}$ outside $\mathcal M$; every $v$ |

The valuation is true on the $\delta_{A',b}$, $\gamma_0$, $\gamma_1$ and $P_1$. The point $v_{\text{all},P,\emptyset}$ exists ($\delta=0$) and is central: it sees every part, every special point, $\gamma_0,\gamma_1,\varepsilon$, every $m_{A,b}$ and every $v$ (itself included), and every row contains "every $v$".

*The clusters.* In a realisation as in Lemma 3ᴮ: the special points; the sets $S_{A',b}$; $\gamma_0,\gamma_1$; $\{\varepsilon\}$; the sets $M_{A,b}$; and $V_{K,A,\mathcal M}$, the points of $U\setminus G$ that see exactly the sets $S_{A',b}$ in $K$, with $A(v)=A$, and that miss exactly the classes in $\mathcal M$. Every point lies in exactly one cluster.

Let $\eta>0$ be such that $|\delta(K,\mathcal M)-1|\ge4\eta$ whenever $\delta(K,\mathcal M)\ne1$.

**Lemma Bᴮ.** Along $n_k$ as in (b), for every fixed $h$-set $G$: given $\mathcal G_5$ with (S1) to (S4), and given $A_G$ and (H1) to (H4), whp: every cluster $V_{K,A,\mathcal M}$ with $\delta(K,\mathcal M)<1$ has at least $n^\eta$ points, and contains a point that $r$ sees and, for each witness, one that it sees; every cluster with $\delta(K,\mathcal M)\ge1$ is empty; and every point has an arrow into every non-empty $V$-cluster.

*Proof.* As Lemma B of Theorem 252. Condition also on the arrows into $\varepsilon$ from $S$, $G$ and $M$ and on the arrows from $M$ to $G$, which fix all the classes. The arrows from the bulk to $\varepsilon$ are not conditioned on, so that a bulk point's arrow to the class $\{\varepsilon\}$ is a fair coin as well. By (S4) and fair coins for the arrows to $\varepsilon$, whp $|S_{A',b}|=k2^{-|P_0|-1}+O(\omega_k\sqrt k)$ and $|M_{A,b}|=xk2^{-s-1}+O(\omega_k\sqrt k)$ (removing the one point $\varepsilon$ changes a size by at most 1). A point $v$ of $U\setminus C_2$ has $A(v)=A$ with probability $2^{-s}$, and then lies in $V_{K,A,\mathcal M}$ with probability between $2^{-\mathcal W-2}$ and $2^{-\mathcal W}(1+o(1))$, independently over $v$ (its arrows into $S$ are uniform on the non-empty sets, up to the factor $1+O(2^{-k})$ of the condition $v\notin C_2$; its arrows to the classes are fair coins; the classes outside $\mathcal M$ other than $\{\varepsilon\}$ have at least $\frac54L$ points). Here $\mathcal W$ is the number of points it must miss:
$$\mathcal W=\sum_{S_{A',b}\notin K}|S_{A',b}|+\sum_{Y\in\mathcal M}|Y|=k\,\delta(K,\mathcal M)+\varepsilon_kk\,\frac{|\mathcal M\cap\{m_{A,b}\}|}{2^{s+1}}+O(\omega_k\sqrt k)+O(L),$$
since $x=1+\varepsilon_k+O(2^{-k})$, $|\gamma_b|\le3L$ and $|\{\varepsilon\}|=1$. **There are no classes of an intermediate size.** So $n2^{-\mathcal W}=2^{k(1-\delta)+o(k)}$: at least $n^{2\eta}$ if $\delta<1$, at most $n^{-2\eta}$ if $\delta>1$. If $\delta=1$, then $\mathcal M$ contains some $m_{A,b}$ (as $K\ne\emptyset$), and $\varepsilon_kk=\omega_k\cdot\omega_k\sqrt k\gg\omega_k\sqrt k+L$ gives $\mathcal W\ge k+\varepsilon_kk2^{-s-2}$, so $n2^{-\mathcal W}\le\theta k2^{-\varepsilon_kk2^{-s-2}}\to0$. So whp the clusters with $\delta<1$ have at least $n^\eta$ points and those with $\delta\ge1$ are empty (there is a bounded number of clusters). The $O(k)$ points of $C_2\setminus G$ have $A(v)=\emptyset$ and arrows into $S$ uniform on the non-empty sets; each lies in a given cluster with probability at most $2^{-\mathcal W}(1+o(1))$, which for $\delta\ge1$ is at most $2^{-k}$; in all $O(k2^{-k})$. A cluster is defined by arrows out of its points, so the arrows into its points are not involved in its definition. They are fair coins given $\mathcal G_5$, with one exception, which is harmless: a point $v\in U\setminus C_2$ with $A(v)=\emptyset$, $Q(v)=Q^w$ and $r\not\to v$ is outside $C_2$ only because some point of $S$ sees it, so its arrows from $S$ are conditioned to be not all absent, and for such $v$ the arrows from $P$ are fixed. Each arrow from a point of $S$ to such a $v$ then has probability at least $\frac12$, and for every other $v\in U\setminus C_2$ the arrows from $S$ and from $P$ are fair coins up to a factor $1+O(2^{-k})$ (the condition $v\notin C_2$). A cluster with $\delta<1$ has at least $n^\eta$ points. The exceptional points occur only in clusters with $A=\emptyset$, and there each point is exceptional with probability at most $2^{-s}(1+o(1))$, independently, since the arrows from $P$ to $v$ are independent of the arrows out of $v$. So whp at least half of the points of every cluster are not exceptional, and among them the cluster has a point that $r$ sees and one that each witness sees, and every point of $S$, $G$, $M$ and of the bulk has an arrow into it, with failure probability $2^{-\Omega(n^\eta)}$ for each of the $n$ points and the bounded number of clusters. **Q.E.D.**

*Proof of (b).* Along $n_k$, $\pi_1\ge\frac12$. Let $Y^{**}$ count the cores with $D_Z$, $T_S$, Lemma 2ᴮ, and an $h$-set $G$ with $A_G$, (H1) to (H4) and the statements of Lemma Bᴮ. In the proof of Lemma 3ᴮ, add the statements of Lemma Bᴮ to those required of $G$: they hold whp given $A_G$ and (H1) to (H4), for every fixed $G$, so $E[Y^*]=(1-o(1))E[Y_G]$ still. Hence $E[Y^{**}]=(1-o(1))E[Y_{tr}]$ and $P(Y^{**}>0)\to1$ by Lemma 1ᵗʳ.

On that event the map sending each cluster to its point is a p-morphism onto $\mathcal F_B^+$.

- *Every arrow of $\mathcal G_n$ follows a row.* $r$ sees the witnesses and no other special point (C3), no point of $M$ (C4) and no point of $C_2\supseteq G$. A witness sees no special point, points of $S$ only by its flag, all of $G$ or no point of $C_2$, and $\varepsilon$ iff it is in $Q(\varepsilon)=P_e$. A point of $S_{A',b}$ sees no point of $S$, $P_1$ or $G$, exactly $A'$ in $P_0$, and $\varepsilon$ iff $b=1$. A point of $\gamma_b$ sees no special point. $\varepsilon$ sees no point of $S$, $P$ or $G$ and has no loop ($\varepsilon\in M_\varepsilon$). A point of $M_{A,b}$ sees no point of $S$ and exactly $A$ in $P$. The rows of the bulk hold by the definition of its clusters.
- *Every point has a successor in every cluster of its row.* $r$: (H1), Lemma Bᴮ. Witnesses: (H4), $Q^w$, $Q(\varepsilon)$, Lemma Bᴮ. Points of $S$: $A'$, $b$, (H4), Lemma Bᴮ. Points of $G$: (H3), (H4), Lemma Bᴮ. $\varepsilon$: (H4) (it is a point of $M$), Lemma Bᴮ. Points of $M_{A,b}$: (H3), (H4), Lemma Bᴮ. The bulk: by definition and Lemma Bᴮ.

So $\mathcal F_B^+$ is not absent. The valuation of (a) is the preimage of the valuation on $\mathcal F_B^+$, so $r$ has the type $\tau$ in $\mathcal F_B^+$ ([Theorem 224](224-frames-for-the-realisation-criterion.md)(b)); this is also computed from the rows (Check). **Q.E.D.**

## How the schemes were found, and why the model's closure is exact

- The bulk gives only 2-types of colour 0 with $d_1$; $S$ gives $(1,\{g_0\})$ and $(1,\{g_0,e_0\})$. So (K1ᴮ) forces $W$ to contain every other 2-type of $T$, and the search is exhaustive (checked against the search over every $W\subseteq T$ on the 417).
- The scoping's closure B let $G$ be "steered to see $E$, to miss it, or both", for the 2-types $(1,\{g_0,g_1,d_1,e_0\})$ and $(1,\{g_0,g_1,d_1\})$ of points of $G$ that $r$ sees. Here $r$ sees no point of $G$. These 2-types are given by witnesses of colour 1 with free arrows into $S$ that see $G$ and see, or do not see, $\varepsilon$. Such a witness has cut 1 and the 1-type $g_1$, which the two cut-2 witnesses have already, so it changes neither $\sum_p(\operatorname{cut}(p)-1)$ nor the bulk. The passing normal forms are the same 1,024, and the model's schemes with $r_G=0$ are exactly the schemes here (Check).
- The model assumed that a bounded $E$ leaves the bulk unchanged (W5 of the scoping). With $E=\{\varepsilon\}$ this is true: a bulk point sees $\varepsilon$ or not, and sees $G$ or not, independently, each combination with probability at least $2^{-h-1}$, which is (H2).

## Remarks

1. *What is new.*
   - The set $E$ is one point. Its size is not steered to a bounded range: the event "exactly one point of $M$ misses $G$" has probability $\Theta(k^{-2})$ for a fixed $G$ of $3L$ points, and the count of $G$ pays for it. The event is stronger than (a) needs (there any number of points of $M$ of type $e_0$ would do, as long as the witnesses see them as prescribed), but it is what the frame needs: a single cluster $\{\varepsilon\}$ with $Q(\varepsilon)=P_e$.
   - The pair bound is explicit: two sets $G,G'$ either share their point $\varepsilon$ (a factor $2^{|G\cap G'|}/|M_\varepsilon|$) or have different ones (then the two events are on disjoint arrows). There is no case distinction by the overlap.
   - The steering needs only $k\gg4^s\log^2k$, not $\log k\gg2^{s+|P_{\neg e}|}$ as in Theorems 252 and 253.
2. *Why $G$ has $3L$ points and not about $\log k$.* With $h\approx\log k$ a bounded number of points of $M$ miss $G$ with probability bounded below, which would give part (a) by independent trials over disjoint sets $G$. But for the frame the points of $G$ are split by their arrow to $\varepsilon$ into two classes of about $h/2$ points, and about $k2^{-h/2}\approx\sqrt k$ points of $M$ would see only one of them. These would be further classes of $M$, of a size comparable to the shift $\varepsilon_kk$ that decides the borderline clusters of Lemma B, and their points are missing from the classes of linear size. With $h=3L$ both classes of $G$ have at least $\frac54L$ points, every point of $M$ but $\varepsilon$ sees both, and the frame has no classes of intermediate size.
3. *The frame.* $\mathcal F_B^+$ has $s+2^{|P_0|+1}+3+2^{s+1}$ points outside the bulk (26 for the example, 1,052 for $s=9$) and a bulk of $2^s$ times the number of admissible pairs $(K,\mathcal M)$: 30,617,434 points for the example, about $10^{316}$ for $s=9$. None is built as a Kripke frame; the type at $r$ is computed from the rows (Check, section 5).
4. *Below $\theta^*$.* No frame is claimed there, for the reason of Theorem 253's Remark 3. Part (a) holds on both sides.
5. *Theorem 253 with $r_G=0$.* The 32 types of Theorem 253 with $r_G=1$ could use a witness $(1,\{g_0,g_1,d_1,e_0\})$ of cut 1 in the same way. This changes nothing there.
6. *What is left.* After this theorem the critical types without a zero scheme are the 9 of R1, which need a colour-1 block of about $\log n$ points with a boundary pool and the truncated core (the scoping, §3). The 344 open types (316 of pattern (B), 28 of (A)) are a different question. *Later (2 January 2027):* the 9 are realised by [Theorem 255](255-the-critical-independent-set-with-the-whole-pool-of-colour-one.md), just above $2k2^k$: the point $\varepsilon$ is a special point of the truncated core and $G$ is the whole pool, handled after the second moment; no critical type is left.
7. *Other $p$.* Not worked out, as in Theorem 253.

## Points of doubt for the referee

All six were examined by the referee (2 January 2027).

1. Lemma 3ᴮ: the σ-field $\mathcal G_5$ (coarser than Theorem 252's, so that the bulk's patterns stay random for (H2) and Lemma Bᴮ), and that the arrows from $M$ to $C_2$, from $S$ to $M$ and among the points of $M$ are free given it. The loops of the points of $M$ are in $\mathcal G_5$, so "no loop at $\varepsilon$" is part of $M_\varepsilon$. *Checked by the referee; $Q(v)$ is now defined for every $v\notin Z$ (F3).*
2. The pair bound: the case $\varepsilon_G\ne\varepsilon_{G'}$ uses only "$v$ misses $G$" and "$v'$ misses $G'$" for $v\ne v'$; the convex-order bound for the hypergeometric moment generating function. *Checked by the referee; $|M|\le1.2k$ in (S2) (F4).*
3. (H3) and (H4) given $A_G$: the arrows from $M\setminus\{\varepsilon\}$ into $G$ are uniform on the non-empty sets; the arrows to $\varepsilon$ are not involved in $A_G$. *Checked by the referee; the probability of (H3) is stated correctly now (F5).*
4. Lemma Bᴮ: that there is no class of intermediate size, so that the argument of Theorem 252's Lemma B for the borderline clusters applies with $\varepsilon_k>0$; the sizes at precision $O(\omega_k\sqrt k)$ ((S4)) under $T_S$ on the upper side; the points of $C_2\setminus G$, which are bulk points. *Checked by the referee, with two wording fixes: what is conditioned on (F1), and the arrows from $S$ into the bulk points that are outside $C_2$ only because $S$ sees them (F2).*
5. "The same holds for the type with the colours exchanged." *Closed (F7): it is the substitution $p\mapsto\neg p$.*
6. The core is used by reference to Theorem 253; its Lemma 1ᵗʳ is not re-proved. The schemes here have up to 9 special points (Theorem 253: up to 8); the lemma does not depend on $s$. *Checked by the referee.*

## Check

`thesis/scripts/thm254_check.py` (standard library only). It imports `thm253_check.py` (the brute-force certificate, the finite-$k$ table), `thm252_check.py` (special points, cuts, first moment), `depth3_truncation.py` (the count-matrix certificate, the shapes), `thm251_check.py` (the state), `thm240_check.py` and `thm239_check.py`; it copies none of them. It reads the caches of Theorems 250 to 253, `c457/results.pkl` and `trunc/results.pkl`, and writes `t254/results.pkl`, `t254/brute.pkl` and `t254/thm254_passed.pkl` in the scratch directory. It checks:

1. **The table and the criterion.**
   - The table after Theorem 253 (22,498 / 42,846 / 417, asserted).
   - The criterion over all 65,761 normal forms: 1,024 pass. The fast search agrees with the search over every $W\subseteq T$ on the 417. The passing normal forms are those of the scoping's model closure B, and the model's schemes with $r_G=0$ are exactly the schemes here, on all normal forms.
   - The passing unclassified types are exactly 64, all critical without a zero scheme, and exactly the 64 of R2 that were left.
   - Every scheme of every passing unclassified type by count matrices (64 schemes): $\Psi_{tr}\ge0$, zeros only at $(f,C)=(\frac12,1)$ and $(\frac14,2)$.
   - The scheme of each type by Theorem 253's brute force over all partial injections (34 to 17,572,114 patterns; 28,477,336 in all): every pattern positive, tangent or sloped; $a=\frac52$, $b=2$ for all; the smallest positive untruncated value $\frac1{2\ln2}$.
2. **Controls.**
   - No type proved never (by source: Theorems 215, 220, 221, 232, 236, 239, 246, the kernel types) and none of the 11,422 heuristic nevers passes.
   - The 64 are among the 417, and none was passed by Theorems 250 to 253.
   - The 124 of Theorem 252 and the 64 of Theorem 253 have no scheme here, and the new 64 have no scheme of Theorem 252 or 253: the three sets are disjoint, and nothing in the earlier certificates is touched.
   - $(1,\{g_0\})\in T$ for all of the new 64 and for none of the 124 and the 64; removing it gives one of the 64 of Theorem 253 for each.
   - Theorem 239 (recomputed; none of the 64 is in its scope) and Theorem 246 (stored) declare none never. $\theta_{up}=2$ for all.
3. **The shapes of Lemma 1⁰ with $l\ge1$** for the cut and direction profiles with at most 5 special points (858 to 64,688 shapes): the smallest value is exactly $-1+\frac3{4\ln2}=0.082021$ bits, as in Theorem 253.
4. **The steering at finite $k$** (expected sizes; floating point): $\log E[Y_G]$, the excess $E[Y_G^2]/E[Y_G]^2-1$ from the closed form of the pair probability, and the bound of the proof. For $s=3$: excess $0.093$ at $k=2^{14}$, $7\cdot10^{-6}$ at $2^{20}$. For $s=9$: too few candidates up to $k=2^{20}$; $4\cdot10^{-4}$ at $2^{30}$. The excess is below the bound in every row. The probability that both classes of $G$ have at least $\frac54L$ points: $0.72$, $0.84$, $0.95$, $0.997$ at $k=2^{14},2^{20},2^{40},2^{100}$.
5. **Frames and planted realisations.**
   - $\mathcal F_B^+$ for all 64: the 3-type at $r$ computed from the rows is $\tau$; the central point exists; the number of points is counted exactly (30,617,434 to about $10^{316}$). The computation groups the pairs $(K,\mathcal M)$ by what the 2-type and $\delta$ depend on; it does not build a Kripke frame.
   - Planted realisations from raw arrows ($k=12$, $h=6$, one point $\varepsilon$, two seeds, 410 to 5,960 points): the 3-type of $r$ is $\tau$ for 128 of 128; the blocks have the 1-types of the proof; every arrow out of a point outside the bulk follows its row in the table (the first half of the p-morphism; the second half is asymptotic and is not tested). The script *plants* two points of $S$ with $A'=\emptyset$ that $r$ sees, one with an arrow to $\varepsilon$ and one without, so this test does not show that (H1) holds at $k=12$ with free coins: (H1) needs $k\gg2^{|P_0|+4}$ (the referee's test with free coins: $(1,\{g_0\})$ missing at $k=14$ for schemes with witnesses of type $e_0$ in $P_0$, present at $k=60$).
   - A control: without the arrows from $S$ to $\varepsilon$ the 2-type $(1,\{g_0,e_0\})$ is lost, or comes only from a special point of type $e_0$ in $P_0$.
6. **The example.** The first moment against $k^{5/2}/(64\sqrt{2\pi})$ and $\pi_1$ (Theorem 253's functions); $\mathcal F_B^+$ enumerated over every pair $(K,\mathcal M)$ one by one: 30,617,434 points and 734,248 borderline pairs, equal to the grouped count; $\tau$ at $r$.

Running time: about 105 s from scratch with 2 processes, about 90 s with `--reuse` (2 January 2027); the two runs print the same results.

Not checked by the computer: Lemma 2ᴮ, Lemma 3ᴮ beyond the finite-$k$ table of its second moment, Lemma Bᴮ, the second half of the p-morphism, and everything taken from Theorem 253 (Lemma T, Lemma D, Lemma 1ᵗʳ as written).

## Referee

2 January 2027, an independent AI session: **correct, with wording fixes**; F1–F8 applied (F1 Lemma Bᴮ conditions on the arrows into $\varepsilon$ from $S$, $G$ and $M$ only; F2 the arrows from $S$ into a bulk point that is outside $C_2$ only because $S$ sees it are not fair coins, harmlessly; F3 $Q(v)$ defined for every $v\notin Z$; F4 $|M|\le1.2k$; F5 the probability of (H3); F6 the finite-$k$ requirement of (H1) and what the planted test plants; F7 the colours exchanged; F8 Remark 1 on the event $A_G$). Not reviewed by a person.
