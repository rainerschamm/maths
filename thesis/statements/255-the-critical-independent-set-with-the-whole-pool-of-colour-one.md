# Theorem 255: The critical independent set with the whole pool of colour 1: the 9 critical types of the regime R1 realised just above 2k2^k

*New statement (2 January 2027); it had no earlier name. Range of $p$: p = 1/2. Recommendation 3 of the scoping [depth3-truncation-scoping.md](../depth3-truncation-scoping.md) and Remark 6 of [Theorem 254](254-a-single-point-of-type-e0-for-the-critical-independent-set.md): the 9 critical types of the group R1 of [depth3-critical-457-scoping.md](../depth3-critical-457-scoping.md) without a split at 0. They are the types of Theorem 254 with one or both of the 2-types $(0,\{g_0,d_1\})$, $(0,\{g_0,d_1,e_0\})$ removed, so that (almost) every successor of $r$ must see the colour-1 block $G$, which then needs more than $k$ points. The core and its truncated second moment are those of [Theorem 253](253-a-truncated-second-moment-for-the-critical-independent-set.md) with one more special point $\varepsilon$ of type $e_0$ and other arrows among the special points. New: $G$ is not steered among many small sets; it is the **whole pool** (the points that see $S$ and are seen neither by $S$ nor by $\varepsilon$), whose size given the core is binomial with mean $xk$; just above $2k2^k$ it exceeds $(1+\varepsilon_k/2)k$ with high probability, so the pool needs no joint treatment with the truncation. For six of the nine, one bulk point $\nu$ with few arrows into the pool is chosen and its successors are removed from $G$. Proof by an AI session; refereed by an independent AI session (2 January 2027, verdict correct with wording fixes F1–F6, applied); **not reviewed by a person**; adopted in the table after the referee (2 January 2027). [Index and notation](README.md).*

Notation as in Theorems 252 to 254: $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $\frac12$; logarithms are to base 2 unless written $\ln$; 1-types $g_0=(0,\{0,1\})$, $g_1=(1,\{0,1\})$, $d_1=(1,\{0\})$, $e_0=(0,\{0\})$; 2-types $(c,X)$; 3-types $\tau=(c,T)$; $n=\theta k2^k$, $\theta^*=2$, $x=\theta/2$. "$v$ sees $B$" means that $v$ has an arrow into $B$, "$v$ misses $B$" that it has none.

## The nine types

Let
$$K=\{(0,\{g_0,g_1,d_1\}),\ (0,\{g_0,g_1,d_1,e_0\}),\ (1,\{g_0\}),\ (1,\{g_0,e_0\}),\ (1,\{g_0,g_1,d_1\}),\ (1,\{g_0,g_1,d_1,e_0\}),\ (1,\{g_0,g_1\}),\ (1,\{g_0,g_1,e_0\})\},$$
and let $\mathsf A\in\{\emptyset,\ \{(0,\{g_0,d_1,e_0\})\},\ \{(0,\{g_0,d_1\})\}\}$ and $\mathsf B\in\{\emptyset,\ \{(0,\{g_0,e_0\})\},\ \{(0,\{g_0\})\}\}$. The nine types are
$$\tau_{\mathsf A,\mathsf B}=(0,\ K\cup\mathsf A\cup\mathsf B).$$
The Check asserts that these are exactly the 9 critical types left unclassified after Theorem 254. (With $\mathsf A=\{(0,\{g_0,d_1,e_0\}),(0,\{g_0,d_1\})\}$ the type is one of Theorem 254's, for each $\mathsf B$.)

## The theorem

**Theorem 255.** Let $\tau=\tau_{\mathsf A,\mathsf B}$ be one of the nine types. Let $(\varepsilon_k)$ be a sequence with $\varepsilon_k>0$, $\varepsilon_k\sqrt k\to\infty$, and let $0<c_0<\sqrt5$.

**(a) Random frames just above $2k2^k$.** Let
$$W_k^+=\Big\{n:\ \varepsilon_k\ \le\ \frac n{2k2^k}-1\ \le\ c_0\sqrt{\ln k/k}\Big\}.$$
As $k\to\infty$, the probability that $\mathcal G_n$ realises $\tau$ tends to 1, uniformly for $n\in W_k^+$. So $\neg\hat\tau\notin ML^{as}$.

**(b) A frame that is not absent.** The frame $\mathcal F_\tau$ defined in the proof (part (b)) realises $\tau$ at $r$ under the valuation true on the points $\delta_{A'}$, $\gamma_A$, $w_1$, $w_2$, and has a central point. Let $n_k=\lceil2(1+\varepsilon_k)k2^k\rceil$ with $\varepsilon_k\le c_0'\sqrt{\ln k/k}$ for some $c_0'<c_0$ (so that $n_k\in W_k^+$ for large $k$ in spite of the ceiling, which adds $O(2^{-k}/k)$; as $c_0<\sqrt5$ is arbitrary this is no restriction; F3 of the referee). Then $\mathcal F_\tau$ has a partition with probability tending to 1 along $n_k$. So it is not absent, $\neg\hat\tau\notin\Lambda$, and $\tau$ is not a counterexample to the finite frame property ([Proposition 218](218-the-finite-frame-property-type-by-type.md)). One frame for each type; no family.

**(c) Counts.** The table of [logic.md](../logic.md), section 7, moves from 22,498 / 42,910 / 353 to **22,498 / 42,919 / 344**: no critical type is left unclassified, and the unclassified types are the 344 open ones (316 of pattern (B), 28 of (A)). Adopted after the referee (2 January 2027; `depth3_table.py` reads the stored results of the check script and re-certifies each of the nine: the type against the closed form, the closure, the cut profile of the core, the certificate by count matrices and Theorem 253's brute force over all 209 partial injections, and the type at $r$ on $\mathcal F_\tau$ from its rows with the numbers of points; a row of their own; option `--fresh255`). With this all 1,173 critical types of the three-block scoping are realised by frames that are not absent (602 by Theorem 247, 10 by the witness search at margin 0, 104 by Theorem 249, 156 by Theorem 250, 40 by Theorem 251, 124 by Theorem 252, 64 by Theorem 253, 64 by Theorem 254, 9 here), each shown to be realised by random frames only along sizes of density 0.

**Not proved.**
- *At $2k2^k$ and below.* Part (a) is stated only for $n/(2k2^k)-1\ge\varepsilon_k$. At $x=1$ the pool has the required size with probability about $\frac12$ given the core, and below it the probability falls; a proof there needs the pool event inside the second moment (a Lemma D for the pool on pairs that overlap little), which is not written. See Remark 3.
- *$ML^d$.* As for Theorems 247 and 249 to 254: whether $\neg\hat\tau\in ML^d$, whether $\tau$ is realised outside the sizes of (a), and whether $\neg\hat\tau$ has a limiting probability are **open** for all 9. All are critical for the heuristic three-block upper bound, with $\theta_{up}=2=\theta^*$ (Check).
- *Finite $k$.* Everything is asymptotic, and slow: given the core, the pool is too small with probability about $\Phi(-\varepsilon_k\sqrt k/2)$, and $\varepsilon_k\sqrt k\le c_0\sqrt{\ln k}$ in the window, so the failure probability is at least of order $k^{-c_0^2/8}$ (Check, section 3: $0.03$ at $k=2^{20}$ for $\varepsilon_k=\sqrt{\ln k/k}$). The core is Theorem 253's, so its Remark 2 applies as well.
- *The 344 open types* are not touched.

## Example

$\tau_{\emptyset,\emptyset}=(0,K)$, the smallest of the nine (eight 2-types). The core is an independent set $S$ of $k$ points, $r$ of colour 0 with free arrows to and from $S$, two points $w_1,w_2$ of colour 1 cut off from $S$ in both directions, a point $\varepsilon$ of colour 0 with no arrow into $S$ and no arrow to $r,w_1,w_2$, with $r\to w_1$, $r\to w_2$, $w_1\to\varepsilon$ and no other arrow among $r,w_1,w_2,\varepsilon$; and $r$ sees no point outside the core that misses $S$. At $n=\lceil2k2^k\rceil$,
$$E[Y]=(1+o(1))\frac{(2k)^4}{2^{16}\sqrt{2\pi k}}$$
(Check: $\log E[Y]=1.795,\,8.799,\,15.801$ against $1.801,\,8.801,\,15.801$ at $k=20,80,320$). $G$ is the set of *all* points outside the core that see $S$ and are seen neither by $S$ nor by $\varepsilon$: about $xk$ points. The valuation is true on $S\cup G\cup\{w_1,w_2\}$. Then $S$ is the set of points of type $d_1$, $\varepsilon$ is the only point of type $e_0$, and once $|G|\ge(1+\varepsilon_k/2)k$ every point outside $G$ sees $G$. The successors of $r$ are $w_1$ (2-type $(1,\{g_0,g_1,e_0\})$), $w_2$ ($(1,\{g_0,g_1\})$), points of $S$ ($(1,\{g_0,e_0\})$ or $(1,\{g_0\})$ by their arrow to $\varepsilon$), points of $G$ ($(1,\{g_0,g_1,d_1,e_0\})$ or $(1,\{g_0,g_1,d_1\})$) and points of colour 0 that see $S$ and $G$ ($(0,\{g_0,g_1,d_1,e_0\})$ or $(0,\{g_0,g_1,d_1\})$). $\mathcal F_\tau$ has 40 points outside the bulk and 45,128,470,704 in it.

For $\mathsf B\ne\emptyset$, $r\to\varepsilon$ is added (and the loop at $\varepsilon$ for $(0,\{g_0,e_0\})$). For $\mathsf A\ne\emptyset$, one point $\nu$ that $r$ sees misses $G$ and $w_1,w_2$; it sees $\varepsilon$ for $(0,\{g_0,d_1,e_0\})$ and does not for $(0,\{g_0,d_1\})$.

## Proof

Throughout $x=n/(2k2^k)$ with $\varepsilon_k\le x-1\le c_0\sqrt{\ln k/k}$ (so $\varepsilon_k\le c_0\sqrt{\ln k/k}$; if $W_k^+$ is empty there is nothing to prove). Constants are absolute. "With high probability" (whp) means with probability $1-o(1)$, uniformly in the configuration and in $n\in W_k^+$. Put
$$g=\lceil(1+\varepsilon_k/2)k\rceil,\qquad\omega_k=(\varepsilon_k\sqrt k)^{1/2}\to\infty,\quad\text{so}\quad\omega_k\sqrt k=o(\varepsilon_kk).$$

### The core

The special points are $P=\{r,w_1,w_2,\varepsilon\}$, $s=4$; $P_0=\{r,\varepsilon\}$ have colour 0 and $P_1=\{w_1,w_2\}$ colour 1. A *core* is $Z=(S,P)$: a set $S$ of $k$ points and four distinct points outside $S$ for the roles. Its event $D_Z$:

- (C1) no arrow between two points of $S$ (loops included);
- (C2) no arrow from $S$ to $w_1$ or $w_2$; no arrow from $w_1$, $w_2$ or $\varepsilon$ into $S$. (The arrows between $r$ and $S$, and the arrows from $S$ to $\varepsilon$, are free.) So $\operatorname{cut}(r)=0$, $\operatorname{cut}(w_1)=\operatorname{cut}(w_2)=2$, $\operatorname{cut}(\varepsilon)=1$: the profile (P) of Theorem 253;
- (C3′) among the points of $P$ (loops included) exactly the following arrows are present: $r\to w_1$, $r\to w_2$, $w_1\to\varepsilon$; $r\to\varepsilon$ iff $\mathsf B\ne\emptyset$; $\varepsilon\to\varepsilon$ iff $\mathsf B=\{(0,\{g_0,e_0\})\}$;
- (C4) no point $v\notin Z$ is *forbidden*: $v$ is forbidden if it misses $S$ and $r\to v$.

This is the core of Theorems 252 and 253 for the special points $r$, two witnesses of cut 2 and one witness of colour 0 without arrows into $S$ (there: the witness $(0,\{g_0,e_0\})$), **except that (C3) is replaced by (C3′)**: another fixed prescription of the $s^2$ arrows among the special points. $N_S$ (the number of points outside $S$ that miss $S$), $T_S=\{N_S\ge k\}$, $Y$ (the number of cores with $D_Z$) and $Y_{tr}$ (those with $D_Z\cap T_S$) are as in Theorem 253. As there,
$$P(D_Z)=2^{-k^2-5k-16}(1-2^{-k-1})^{n-k-4},\qquad E[Y]=(1+o(1))\frac{(\theta k)^4}{2^{16}\sqrt{2\pi k}}e^{-k(x-1-\ln x)},\qquad E[Y_{tr}]=\pi_1E[Y],$$
with $\pi_1=P(T_S\mid D_Z)\ge\frac12$ for $x\ge1$ ((T5) of Theorem 253).

**Lemma 1′ (Theorem 253's Lemma 1ᵗʳ for (C3′)).** Uniformly for $1\le x\le1+c_0\sqrt{\ln k/k}$, $E[Y_{tr}^2]/E[Y_{tr}]^2\to1$.

*Proof.* This is Lemma 1ᵗʳ of Theorem 253 on the upper side of its window; its hypothesis (P) holds (exactly two special points of cut 2, $r$ of cut 0, the other of cut 1), and the Check certifies the three kinds of patterns for this profile (209 partial injections: 4 tangent with $|\operatorname{dom}|\ge3$, 4 sloped with $|\operatorname{dom}|\ge2$, all others at least $\frac1{2\ln2}$ bits; shapes with $l\ge1$ at least $0.0820$ bits). It remains to see that its proof, and the steps of Theorem 252's Lemma 1 that it uses, do not depend on *which* arrows among the special points are prescribed. (C3) enters them in exactly these places:

- $P(D_Z)$: the factor $2^{-s^2}$, the same for any fixed prescription of the $s^2$ arrows.
- Theorem 252, Lemma 1, Steps 1 and 2: the arrows prescribed by both cores among the points of $P\cup P'\cup J\cup K$ are bounded by their number, $O((s+l)^2)$ (resp. $O(i+q)$ at the special points), which gives the constants $C_s2^{c_s(1+|F|)^2}$ and $2^{i^2+O(i+q)}$. If the two prescriptions disagree at an arrow the pair has probability 0, which is below any bound. For the upper bound: the prescribed arrows with both ends in $P\cup P'$ are at most $2s^2$ in number, so any two prescriptions change the ratio $P(D_Z\cap D_{Z'})/P(D_Z)P(D_{Z'})$ by at most the constant $2^{s^2}$ that is already in $C_s$ (F4 of the referee).
- The probability $2^{-(k+l)}f_\pi$ that an outside point is forbidden for both cores, the counts of $Z'$, the blocks between $S$ and the special points (the overlaps $|D(\rho)\cap D(y)|$, hence $C(\mu)$ and $\Psi$), Lemma T, and the tilts in Step 3 of Theorem 253: (C3) does not occur.
- Theorem 253, Step 0 and Lemma D: the arrows considered there are arrows *into $S$* or $S'$ from points outside them, and the arrows of outside points; the check "condition by condition" lists (C1), (C2), (C4), and (C3), (C3′) concern only arrows with both ends in $P$ (resp. $P'$), which are none of these; the set $R_Z$ of arrows from $P$ into $S$ occurs in $D_Z$ only in (C2), as before. $2\le\alpha_Z\le s$ holds ($w_1,w_2,\varepsilon$ miss $S$).

So the proof of Lemma 1ᵗʳ applies verbatim. **Q.E.D.**

### Lemma 2: the structure given $D_Z$

Given $D_Z$ (as in Theorem 252): the *pattern* of a point $v\notin Z$ (its arrows into $S$ and into $P$, and the arrows from $P$ to $v$) is uniform on the patterns that are not forbidden, independently over $v$; every other arrow that $D_Z$ does not prescribe is a fair coin, independent of the patterns: the arrows from $S$ to the points outside $Z$, the arrows among the points outside $Z$ (loops included), the arrows from $S$ to $r$ and to $\varepsilon$, and the arrows from $r$ into $S$. For $v\notin Z$: $A(v)\subseteq P$ are the special points that $v$ sees, $Q(v)\subseteq P$ those that see $v$. $U$ are the points outside $Z$ that see $S$, $M$ those that miss $S$ (for them $r\notin Q(v)$, by (C4)). For $A'\subseteq P_0$, the *part* $S_{A'}$ is the set of the points of $S$ whose arrows into $P_0$ go exactly to $A'$. The **pool** is
$$C=\{v\in U:\ \text{no arrow from }S\text{ to }v,\ \varepsilon\notin Q(v)\},$$
and the *bulk* is $B=U\setminus C$.

Let $\mathcal G$ be the σ-field generated by $D_Z$, the sets $M$ and $C$, the patterns of the points of $M\cup C$, the arrows from $S$ to $P_0$ and the arrows from $r$ into $S$. Given $\mathcal G$:

- (i) the points $u\in B$ are independent, and the pair (pattern of $u$, arrows from $S$ to $u$) has its law given $u\in B$. Since $P(u\in C\mid u\in U)=2^{-k-1}$, every event about this pair has a conditional probability within a factor $1\pm2^{-k}$ of, and within $2^{-k}$ of, its probability given $u\in U$ with fair arrows from $S$;
- (ii) the arrows between two points outside $Z$ (loops included) and the arrows from $S$ to $M$ are independent fair coins, independent of (i).

$T_S=\{|M|+3+[r\text{ misses }S]\ge k\}$ is $\mathcal G$-measurable.

**Lemma 2.** Given $D_Z$, with probability $1-o(1)$ (uniformly):

- (S1) every part $S_{A'}$ has $k/4\pm\omega_k\sqrt k$ points, at least $k/10$ of them seen by $r$;
- (S2) $|M|=xk\pm\omega_k\sqrt k$, and for every $A\subseteq P$ the number of $v\in M$ with $A(v)=A$ is $xk/16\pm\omega_k\sqrt k$; for every $A\subseteq P$ and $Q\subseteq\{w_1,w_2,\varepsilon\}$ at least $k2^{-8}$ points $v\in M$ have $A(v)=A$, $Q(v)=Q$;
- (S3) $|C|=xk\pm\omega_k\sqrt k$; hence $j:=|C|-g$ satisfies $\varepsilon_kk/4\le j\le2c_0\sqrt{k\ln k}$ for large $k$; for every $A\subseteq P$ the number of $v\in C$ with $A(v)=A$ is $|C|/16\pm\omega_k\sqrt k$; for every $A\subseteq P$ and $Q\subseteq\{r,w_1,w_2\}$ at least $k2^{-8}$ points $v\in C$ have $A(v)=A$, $Q(v)=Q$; every point of $C$ sees at least $k/10$ points of every part;
- (S4) $|B|\ge n/2$.

All four are $\mathcal G$-measurable.

*Proof.* Given $D_Z$ the points outside $Z$ are independent; $P(v\in M)=2^{-k-1}/(1-2^{-k-1})$, and given $v\in M$ the arrows $v\to P$ and $w_1,w_2,\varepsilon\to v$ are fair; $P(v\in C)=2^{-k-1}(1-2^{-k})/(1-2^{-k-1})$ (the arrows from $S$ to $v$ are free, $\varepsilon\to v$ is fair and independent of whether $v$ is forbidden), and given $v\in C$ the arrows $v\to P$ and $r,w_1,w_2\to v$ are fair and the arrows of $v$ into $S$ are uniform on the non-empty sets. So $|M|$ and $|C|$ are binomial with means $xk+O(1)$, and the classes with means $xk/16+O(1)$ and at least $xk2^{-7}-1$: Chebyshev's inequality for the deviations $\omega_k\sqrt k$ ($\omega_k\to\infty$), Chernoff bounds for the others. A point of $S$ lies in $S_{A'}$ with probability $\frac14$ and is seen by $r$ with probability $\frac12$, independently. For $j$: $|C|-g\ge(1+\varepsilon_k)k-\omega_k\sqrt k-(1+\varepsilon_k/2)k-1\ge\varepsilon_kk/4$ and $|C|-g\le(x-1)k+\omega_k\sqrt k\le2c_0\sqrt{k\ln k}$, as $\omega_k\sqrt k=o(\varepsilon_kk)$ and $\omega_k\le(c_0\sqrt{\ln k})^{1/2}$. **Q.E.D.**

(The rate of (S3), $P(|C|<g+1\mid D_Z)\approx\Phi(-\varepsilon_k\sqrt k/2)$, is what makes the convergence slow.)

### Lemma 3: the block $G$ and the point $\nu$

*Case $\mathsf A=\emptyset$.* Put $G=C$; there is no $\nu$.

*Case $\mathsf A\ne\emptyset$.* Let $A_\nu=\{\varepsilon\}$ if $\mathsf A=\{(0,\{g_0,d_1,e_0\})\}$ and $A_\nu=\emptyset$ if $\mathsf A=\{(0,\{g_0,d_1\})\}$. Fix the values of $\mathcal G$, with (S1) to (S4), and $j=|C|-g\ge1$. For $u\in B$ and $A'\subseteq P_0$, $b\in\{0,1\}$ put $S_{A',b}(u)=\{y\in S_{A'}:[y\to u]=b\}$. Call $u\in B$ a *candidate* if

- (N1) $r\to u$, $A(u)=A_\nu$ and $Q(u)=\{r\}$ (so $u$ has no arrow to $r,w_1,w_2$, and none from $w_1,w_2,\varepsilon$);
- (N2) every $S_{A',b}(u)$ has $k/8\pm2\omega_k\sqrt k$ points, at least $k/40$ of them seen by $r$; $u$ sees every $S_{A',b}(u)$; every point of $C$ sees every $S_{A',b}(u)$;
- (N3) $u$ has exactly $j$ arrows into $C$, and no loop.

Let $\mathcal V$ be the set of candidates, $\nu$ its first point in a fixed order of the points, $J=\{v\in C:\nu\to v\}$ and $G=C\setminus J$. So $|G|=g$, and $\nu$ misses $G$.

**Lemma 3.** Given $\mathcal G$ with (S1) to (S4), with probability $1-o(1)$ (uniformly): $\mathcal V\ne\emptyset$ (if $\mathsf A\ne\emptyset$), and, in both cases,

- (G1) every point outside $Z\cup G$ other than $\nu$ sees $G$; every point of $G$ sees $G$;
- (G2) every point of $\mathcal G_n$ has an arrow to a point of $B$;
- (G3) $r$ sees a point of $B$ that sees $\varepsilon$ and one that does not;
- (G4) for every $A\subseteq P$ and $Q\subseteq\{r,w_1,w_2\}$ at least $k2^{-9}$ points $v\in G$ have $A(v)=A$, $Q(v)=Q$.

*Proof.* *Candidates exist.* By (i), a point $u\in B$ satisfies (N1) with probability at least $2^{-9}$ ($r\to u$; four arrows $u\to P$; three arrows from $w_1,w_2,\varepsilon$; then $u\notin C$ means that $S$ sees $u$, of probability $1-2^{-k}$). Given (N1), (N2) holds with probability $1-o(1)$: the arrows from $S$ to $u$ are fair coins conditioned not to be all absent, so each $|S_{A',b}(u)|$ is binomial up to that conditioning, with mean $|S_{A'}|/2$ and deviation at most $\omega_k\sqrt k$ with probability $1-o(1)$; among the at least $k/10$ points of $S_{A'}$ that $r$ sees, at least $k/40$ fall on each side with probability $1-2^{-\Omega(k)}$; the arrows of $u$ into $S$ are uniform on the non-empty sets and independent of the arrows from $S$ to $u$, so $u$ misses some $S_{A',b}(u)$ with probability $2^{-\Omega(k)}$; and a point of $C$, which sees at least $k/10$ points of $S_{A'}$ by (S3), misses $S_{A',b}(u)$ with probability at most $2^{-k/10}$, and $|C|\le2k$. (N3) concerns the arrows from $u$ into $C$ and the loop at $u$, fair coins by (ii), independent of (N1), (N2): probability $\frac12p_j$ with $p_j=\binom{|C|}j2^{-|C|}$. So $P(u\in\mathcal V\mid\mathcal G)\ge2^{-11}p_j$, independently over $u\in B$, and
$$|B|\,2^{-11}p_j\ \ge\ \frac n{2^{12}}\binom{g+j}j2^{-g-j}\ \ge\ \frac{k}{2^{11}}\,2^{k-g}\Big(\frac{g+j}{2j}\Big)^j\ \ge\ \frac k{2^{12}}\,2^{-\varepsilon_kk/2}\Big(\frac{\sqrt k}{4c_0\sqrt{\ln k}}\Big)^{\varepsilon_kk/4}\ \longrightarrow\ \infty,$$
by (S3) ($\varepsilon_kk/4\le j\le2c_0\sqrt{k\ln k}$; $y\mapsto(c/2y)^y$ is increasing for $y<c/2e$) and since $\frac14\log\frac{\sqrt k}{4c_0\sqrt{\ln k}}>\frac12$ for large $k$. So $P(\mathcal V=\emptyset\mid\mathcal G)\le\exp(-|B|2^{-11}p_j)\to0$.

*The law given $\nu$.* Condition further on $\{\nu=u_0\}$, on the pattern of $u_0$, the arrows from $S$ to $u_0$ and the set $J$. This event is the intersection of an event about $u_0$ (its pattern, the arrows from $S$ to it, its arrows into $C$ and its loop) with the events $E_u=\{u\notin\mathcal V\}$ for the points $u\in B$ before $u_0$. By (i) and (ii), given all this: $J$ is a uniform $j$-subset of $C$; the points $u\in B\setminus\{u_0\}$ are still independent, and the arrows of $u$ (its pattern, the arrows from $S$ to $u$, its arrows into $C$ and its loop) have their law given $\mathcal G$, conditioned on $E_u$ if $u$ is before $u_0$; all other free arrows keep their law. As $P(E_u^c\mid\mathcal G)\le p_j\le|C|^j2^{-|C|}=2^{-k+o(k)}$, conditioning on $E_u$ changes the probability of any event by at most a factor $(1-p_j)^{-1}\le2$ upwards and by at most $p_j$ downwards. In the case $\mathsf A=\emptyset$ nothing is conditioned on beyond $\mathcal G$.

*(G1).* A point $u\in B\setminus\{\nu\}$ misses $G$ with probability at most $2\cdot2^{-|G|}$ (its arrows into $C$ are fair coins, conditioned on $E_u$ or not), a point of $M$, of $J$ or of $G$ with probability at most $2^{-|G|+1}$ (arrows among outside points; for $g\in G$: into $G\setminus\{g\}$). In all at most $4n2^{-g}\le16k2^{-\varepsilon_kk/2}\to0$; if $\mathsf A=\emptyset$, $|G|=|C|\ge g$ by (S3) and the same bound holds.

*(G2).* For a point outside $Z$: its arrows to the at least $n/2$ points of $B$ are fair coins (for $u\in B$ before $\nu$, conditioned on $E_u$, which does not involve arrows into $B$). For a point $y\in S$ and $u\in B$: by (i) $y\to u$ has probability at least $\frac12-2^{-k}$, independently over $u$ up to the conditioning on $E_u$ (at most $p_j$ each). For a special point $p$ and $u\in B$: $p\to u$ is part of the pattern of $u$, of probability at least $\frac12-2^{-k}$ ($\frac12$ for $r$ given $u\in U$; the condition $u\notin C$ only favours $\varepsilon\to u$), independently over $u$, again up to the conditioning on $E_u$ (which involves the pattern of $u$ and the arrows from $S$ to $u$, at most $p_j$ each). So each of the $n$ points misses $B$ with probability $2^{-\Omega(n)}$.

*(G3).* Given $u\in B$, $r\to u$ and $u\to\varepsilon$ are fair up to $2^{-k}$; at least $n/2$ independent points.

*(G4).* If $\mathsf A=\emptyset$ this is (S3). Otherwise $J$ is a uniform $j$-subset of $C$ with $j=o(k)$, and each class of (S3) has at least $k2^{-8}$ points, so it keeps at least half of them. **Q.E.D.**

### Proof of (a)

Let $Y^*$ count the cores with $D_Z$, $T_S$, (S1) to (S4), $\mathcal V\ne\emptyset$ (if $\mathsf A\ne\emptyset$) and (G1) to (G4). Lemmas 2 and 3 hold with probability $1-o(1)$ given $D_Z$, $T_S$ is $\mathcal G$-measurable and $\pi_1\ge\frac12$, so $P(\text{they fail}\mid D_Z\cap T_S)\le2P(\text{they fail}\mid D_Z)=o(1)$ and $E[Y^*]=(1-o(1))E[Y_{tr}]$. As $Y^*\le Y_{tr}$, Lemma 1′ gives $P(Y^*>0)\ge E[Y^*]^2/E[Y_{tr}^2]\to1$, uniformly for $n\in W_k^+$. Take such a core, with $G$ (and $\nu$), and let $V$ be the valuation true exactly on $S\cup G\cup\{w_1,w_2\}$.

*1-types.*

- A point of $S$ has colour 1 and sees no point of colour 1: none of $S$ (C1), of $w_1,w_2$ (C2), of $G\subseteq C$ (no arrows from $S$ into $C$). It sees colour 0 (G2): $d_1$.
- A point of $G$ has colour 1 and sees $S$ ($G\subseteq U$) and colour 0: $g_1$.
- A point of $U\setminus G$ ($\nu$ and the points of $J$ included) has colour 0 and sees $S$: $g_0$.
- A point of $M$ has colour 0 and sees $G$ (G1): $g_0$.
- $\varepsilon$ has colour 0 and sees no point of colour 1: none of $S$ (C2), of $w_1,w_2$ (C3′), of $G\subseteq C$ (definition of $C$). It sees colour 0 (G2): $e_0$.
- $r$ has colour 0 and sees $w_1$: $g_0$. $w_1,w_2$ have colour 1 and see points of $G$ ((G4) with $Q\ni w_i$): $g_1$.

So $S$ is the set of the points of type $d_1$, and $\varepsilon$ is the only point of type $e_0$.

*The successors of $r$.* By (C3′) and (C4) they are: $w_1$, $w_2$; $\varepsilon$ iff $\mathsf B\ne\emptyset$; points of $S$; points of $U$.

- $w_1$ sees $g_0$ (G2), $g_1$ (points of $G$), $e_0$ ($\varepsilon$), and no point of $S$: $(1,\{g_0,g_1,e_0\})$. $w_2$ the same without $\varepsilon$ ((C3′): $w_2\not\to\varepsilon$): $(1,\{g_0,g_1\})$.
- $\varepsilon$ (if $\mathsf B\ne\emptyset$): it sees only points of colour 0, of type $g_0$ (G2), and the only point of type $e_0$ is itself. So its 2-type is $(0,\{g_0,e_0\})$ if it has a loop and $(0,\{g_0\})$ if not: the element of $\mathsf B$, by (C3′).
- $y\in S$ with $r\to y$: it sees only points of colour 0; they have type $g_0$ (G2), except $\varepsilon$. So $(1,\{g_0,e_0\})$ if $y\to\varepsilon$ and $(1,\{g_0\})$ otherwise; both occur, by (S1) with $A'=\{\varepsilon\}$ and $A'=\emptyset$.
- $v\in G$ with $r\to v$: it sees $S$ ($d_1$), $g_0$ (G2), $G$ ($g_1$; (G1)), and $e_0$ iff $v\to\varepsilon$: $(1,\{g_0,g_1,d_1,e_0\})$ or $(1,\{g_0,g_1,d_1\})$; both occur by (G4) ($Q=\{r\}$, $A=\{\varepsilon\}$ and $A=\emptyset$).
- $v\in U\setminus G$, $v\ne\nu$, with $r\to v$: colour 0; it sees $S$, $g_0$, $G$ (G1), and $e_0$ iff $v\to\varepsilon$: $(0,\{g_0,g_1,d_1,e_0\})$ or $(0,\{g_0,g_1,d_1\})$; both occur (G3).
- $\nu$ (if $\mathsf A\ne\emptyset$; $r\to\nu$ by (N1)): colour 0; it sees $S$ (it is in $U$), $g_0$ (G2), no point of $G$ and not $w_1,w_2$ (N1), so no point of type $g_1$; and $e_0$ iff $\nu\to\varepsilon$ iff $A_\nu=\{\varepsilon\}$. So its 2-type is the element of $\mathsf A$.

So the set of the 2-types of the successors of $r$ is $K\cup\mathsf A\cup\mathsf B$, and $r$ has the type $\tau$. **Q.E.D.**

### Part (b): the frame

Put $P^+=P\cup\{\nu\}$ and $P_0^+=P_0\cup\{\nu\}$ if $\mathsf A\ne\emptyset$, and $P^+=P$, $P_0^+=P_0$ otherwise; $s^+=|P^+|\in\{4,5\}$, $p_0^+=|P_0^+|\in\{2,3\}$.

*The frame $\mathcal F_\tau$.* Its points are:

- the points of $P^+$;
- $\delta_{A'}$ for $A'\subseteq P_0^+$ (the parts of $S$);
- $\gamma_A$ and $m_A$ for $A\subseteq P^+$ (the classes of $G$ and of $M$);
- $v_{\mathcal K,A,\mathcal M}$ for $\mathcal K\subseteq\{\delta_{A'}\}$, $A\subseteq P^+$ and $\mathcal M\subseteq\{\gamma_A\}\cup\{m_A\}$ with $\delta(\mathcal K,\mathcal M)<1$, where
$$\delta(\mathcal K,\mathcal M)=\frac{\#\{\delta_{A'}\notin\mathcal K\}}{2^{p_0^+}}+\frac{|\mathcal M|}{2^{s^+}}$$
(so $\mathcal K\ne\emptyset$).

Its arrows:

| from | to |
|---|---|
| $r$ | $w_1$, $w_2$; $\varepsilon$ iff $\mathsf B\ne\emptyset$; $\nu$; every $\delta_{A'}$; every $\gamma_A$; every $v$ |
| $w_1$ | $\varepsilon$; every $\gamma_A$; every $m_A$; every $v$ |
| $w_2$ | every $\gamma_A$; every $m_A$; every $v$ |
| $\varepsilon$ | itself iff $\mathsf B=\{(0,\{g_0,e_0\})\}$; every $m_A$; every $v$ |
| $\nu$ | $\varepsilon$ iff $A_\nu=\{\varepsilon\}$; every $\delta_{A'}$; every $m_A$; every $v$ |
| $\delta_{A'}$ | the points of $A'$; every $m_A$; every $v$ |
| $\gamma_A$ | the points of $A$; every $\delta_{A'}$; every $\gamma_{A''}$; every $m_{A''}$; every $v$ |
| $m_A$ | the points of $A$; every $\gamma_{A''}$; every $m_{A''}$; every $v$ |
| $v_{\mathcal K,A,\mathcal M}$ | the parts in $\mathcal K$; the points of $A$; the classes outside $\mathcal M$; every $v$ |

The valuation is true on the $\delta_{A'}$, the $\gamma_A$, $w_1$ and $w_2$. The point $v_{\text{all},P^+,\emptyset}$ ($\delta=0$) is central: it sees every point, and every row contains "every $v$". A bulk point with $\delta<1$ cannot have all $\gamma_A$ in $\mathcal M$ (that alone is $\delta=1$), so it sees a point of type $g_1$; the 3-type at $r$ computed from the rows is $\tau$ (Check, section 4). $\mathcal F_\tau$ has 40 points outside the bulk and 45,128,470,704 in it if $\mathsf A=\emptyset$, and 77 and about $1.18\cdot10^{21}$ otherwise.

*The clusters.* In a realisation as in the proof of (a): the special points and $\nu$; for $A'\subseteq P_0^+$ the points $y\in S$ whose arrows into $P_0^+$ go exactly to $A'$ (for $\mathsf A\ne\emptyset$: $S_{A'\cap P_0,b}(\nu)$ with $b=[\nu\in A']$); for $A\subseteq P^+$ the set $G_A$ of the points of $G$, and $M_A$ of the points of $M$, whose arrows into $P^+$ go exactly to $A$; and $V_{\mathcal K,A,\mathcal M}$, the points of $U\setminus(G\cup\{\nu\})$ that see exactly the parts in $\mathcal K$, whose arrows into $P^+$ go exactly to $A$, and that miss exactly the classes in $\mathcal M$. Every point lies in exactly one cluster.

**Lemma B.** Along $n_k$ (so $x=1+\varepsilon_k+O(2^{-k})$), given $\mathcal G$ with (S1) to (S4) and, if $\mathsf A\ne\emptyset$, given $\nu$, its arrows and $J$ as in Lemma 3, whp:

- (B1) every part has $k2^{-p_0^+}\pm2\omega_k\sqrt k$ points; every $G_A$ has at least $(1+\varepsilon_k/2)k2^{-s^+}-3\omega_k\sqrt k$ points and every $M_A$ at least $(1+\varepsilon_k)k2^{-s^+}-3\omega_k\sqrt k$; every $G_A$ and every $M_A$ has at most $(1+c_0\sqrt{\ln k/k})k2^{-s^+}+3\omega_k\sqrt k$ points (from (S2), (S3) and $x-1\le c_0\sqrt{\ln k/k}$; F1 of the referee);
- (B2) every point of $S$, $G$, $M$, and $w_1,w_2,\varepsilon,\nu$, sees every $M_A$; every point of $G$ and $M$, and $r,w_1,w_2$, sees every $G_A$; every point of $G$, and $r$ and $\nu$, sees every part;
- (B3) every cluster $V_{\mathcal K,A,\mathcal M}$ with $\delta(\mathcal K,\mathcal M)<1$ has at least $n^{\eta}$ points ($\eta=2^{-s^+-2}$), and every point of $\mathcal G_n$ has an arrow into it; every cluster with $\delta(\mathcal K,\mathcal M)\ge1$ is empty.

*Proof.* (B1): the parts by (S1) and, for $\mathsf A\ne\emptyset$, (N2). $G_A$: by (S3) the points of $C$ with $A(v)=A\cap P$ number $|C|/16\pm\omega_k\sqrt k$; if $\mathsf A=\emptyset$, $|C|\ge(1+\varepsilon_k)k-1-\omega_k\sqrt k$. Otherwise $J$ is a uniform $j$-subset of $C$ with $j\le2c_0\sqrt{k\ln k}$, so it takes $j/16\pm\omega_k\sqrt k$ of them whp (a hypergeometric variable of variance at most $j$), leaving $g/16\pm2\omega_k\sqrt k$; the arrows from these points to $\nu$ are fair coins by (ii) (arrows *into* $\nu$; the choice of $\nu$ involves only arrows out of the candidates and their patterns), so each half has $g/32\pm3\omega_k\sqrt k$ points whp. $M_A$: the same from (S2). The upper bounds: $|C|,|M|\le xk+\omega_k\sqrt k$ by (S2), (S3), $|G|\le|C|$, and the same splitting.

(B2): every class has at least $k2^{-s^+-1}$ points. The arrows from $S$ to $M$, and the arrows among the points outside $Z$, are fair coins that the definitions of the classes do not involve (a class is defined by arrows out of its points into $P^+$; for $u$ before $\nu$ the conditioning on $E_u$ does not concern the points of $S$, $G$, $M$). So a point of $S$, $G$, $M$ or $\nu$ misses a class of $M$, and a point of $G$ or $M$ a class of $G$, with probability $2^{-\Omega(k)}$; there are $O(k)$ such points. For a special point $p\in\{w_1,w_2,\varepsilon\}$ and a class $M_A$: by (S2) at least $k2^{-8}$ points of $M$ have the required arrows into $P$ and $p\in Q(v)$, and then the arrow to $\nu$ by a fair coin; the same for $r,w_1,w_2$ and $G_A$ by (G4). The parts: $r$ and $\nu$ by (S1), (N2); a point of $G\subseteq C$ by (S3), (N2).

(B3): as Lemma Bᴮ of Theorem 254. Condition also on the arrows into $\nu$ from $S$, $G$ and $M$, which fix the classes; the arrows from the bulk to $\nu$ are not conditioned on. A point $u\in B\setminus\{\nu\}$ lies in $V_{\mathcal K,A,\mathcal M}$ with probability between $2^{-s^+-\mathcal W-2}$ and $2^{-s^+-\mathcal W+2}$, independently over $u$: its arrows into $P^+$ are fair coins (up to $1\pm2^{-k}$, by (i)); its arrows into $S$ are uniform on the non-empty sets and independent of them; its arrows into $G$ and $M$ are fair coins, conditioned on $E_u$ if $u$ is before $\nu$ (a change of at most $p_j=2^{-k+o(k)}$ and a factor 2); and every class has at least $k2^{-s^+-1}$ points, so "sees the classes outside $\mathcal M$ and the parts in $\mathcal K$" costs a factor $1-o(1)$. Here $\mathcal W$ is the number of points it must miss, and by (B1)
$$\mathcal W\ \ge\ k\,\delta(\mathcal K,\mathcal M)+\frac{\varepsilon_kk}{2}\cdot\frac{|\mathcal M|}{2^{s^+}}-O(\omega_k\sqrt k),\qquad\mathcal W\le k\,\delta(\mathcal K,\mathcal M)+O(\sqrt{k\ln k}).$$
If $\delta<1$ then $\delta\le1-2^{-s^+}$ and $n2^{-s^+-\mathcal W-2}\ge2^{k2^{-s^+}-o(k)}\ge n^{2\eta}$, which also exceeds $p_j$ by a factor $2^{\Omega(k)}$; the cluster has at least $n^\eta$ points whp. If $\delta>1$ then $\delta\ge1+2^{-s^+}$ and $n2^{-\mathcal W}\to0$ exponentially. If $\delta=1$ then $\mathcal M\ne\emptyset$ (as $\mathcal K\ne\emptyset$), so $\mathcal W\ge k+\varepsilon_kk2^{-s^+-1}-O(\omega_k\sqrt k)\ge k+\omega_k\sqrt k$ for large $k$ (as $\varepsilon_kk=\omega_k^2\sqrt k$), and $n2^{-\mathcal W}\le4k2^{-\omega_k\sqrt k}\to0$. **No borderline cluster is undecided**: every class that is not a part of $S$ has its weight raised by at least $\varepsilon_k/2$, and the parts of $S$ alone never reach $\delta=1$. The points of $J$ (at most $2c_0\sqrt{k\ln k}$; they are in $U\setminus G$) see every part by (S3), (N2), and their arrows into $G$ and $M$ are fair coins; so one of them lies in a cluster with $\delta\ge1$ with probability at most $2^{-k-\omega_k\sqrt k+O(1)}$. There is a bounded number of clusters. Finally, a cluster is defined by arrows out of its points; the arrows into a point $u\in B$ from the points outside $Z$ are fair coins, and from $S$ and from the special points they have probability at least $\frac12-2^{-k}$ each, independently over $u$ (as in (G2); the events $E_u$ cost at most $p_j$, far below the probability of the cluster). So every one of the $n$ points misses a cluster of at least $n^\eta$ points with probability $2^{-\Omega(n^\eta)}$. **Q.E.D.**

*Proof of (b).* Along $n_k$, $\pi_1\ge\frac12$. Let $Y^{**}$ count the cores with $D_Z$, $T_S$, Lemmas 2 and 3 and the statements of Lemma B. As in (a), $E[Y^{**}]=(1-o(1))E[Y_{tr}]$ and $P(Y^{**}>0)\to1$ by Lemma 1′. On that event the map sending each cluster to its point is a p-morphism from $\mathcal G_n$ onto $\mathcal F_\tau$:

- *Every point of $\mathcal F_\tau$ has a non-empty cluster:* (B1), (B3).
- *Every arrow of $\mathcal G_n$ follows a row.* $r$: (C3′); no point of $M$ (C4); $\nu$, points of $S$, $G$ and the bulk are in its row. $w_1,w_2$: no point of $S$ (C2), special points by (C3′), not $\nu$ ($Q(\nu)=\{r\}$). $\varepsilon$: no point of $S$ (C2), no special point but itself by (C3′), no point of $C\supseteq G$, not $\nu$. $\nu$: no point of $G$, no special point but $\varepsilon$ iff $A_\nu=\{\varepsilon\}$, no loop (N1), (N3). A point of $S$: no point of $S$, $w_1$, $w_2$ or $C\supseteq G$; in $P_0^+$ exactly $A'$. A point of $G_A$ or $M_A$: in $P^+$ exactly $A$; a point of $M$ sees no point of $S$. The rows of the bulk hold by the definition of its clusters.
- *Every point has a successor in every cluster of its row.* $r$: (C3′), (N1), (B2), (B3). $w_1,w_2,\varepsilon$: (C3′), (B2), (B3). $\nu$: (N1), (B2), (B3). Points of $S$: $A'$, (B2), (B3). Points of $G$ and $M$: $A$, (B2), (B3). The bulk: by definition and (B3).

So $\mathcal F_\tau$ is not absent. The valuation of (a) is the preimage of the valuation on $\mathcal F_\tau$, so $r$ has the type $\tau$ in $\mathcal F_\tau$ ([Theorem 224](224-frames-for-the-realisation-criterion.md)(b)); this is also computed from the rows (Check). **Q.E.D.**

## Why the earlier criteria fail, and why this one does not need them

- *Theorems 252 to 254.* There $G$ has $O(\log k)$ points, so about $n2^{-|G|}$ bulk points that $r$ sees miss $G$ and give both $(0,\{g_0,d_1\})$ and $(0,\{g_0,d_1,e_0\})$. The nine types lack one or both (the scoping, §3). So $G$ must be missed by at most one successor of $r$, which needs $|G|\ge\log n-O(1)=k+\log k+O(1)$.
- *The pool.* A point of colour 1 outside $S$ must not be seen by $S$ (else $S$ is not of type $d_1$) nor by a point of type $e_0$. With one such point $\varepsilon$ the candidates number about $n2^{-k-1}=xk$: the "boundary pool, $x=\theta q=1$, $E$ of one point" of the 457 scoping's regime `('b',(1,64),1)`. A second point of type $e_0$ would halve the pool ($xk/2<k$). This is why $w_1$ sees the special point $\varepsilon$ itself, and why for $\mathsf B\ne\emptyset$ the point of type $e_0$ that $r$ sees is again $\varepsilon$ (with its loop for $(0,\{g_0,e_0\})$): (C3′) instead of (C3).
- *Theorems 249(A), 250(II).* Their two-stage count has no split at 0 for the nine, because the core needs the truncation of Theorem 253 (the failing pattern: $S$ and $w_1,w_2$ shared, $r$ not). Here the truncation is used only through Lemma 1′, which concerns the core alone; the pool is handled *after* the second moment, in the conditional space given the core, where for $x\ge1+\varepsilon_k$ it is large enough whp. No pool event enters the second moment, and no joint treatment of the pool and $N_S$ is needed: given $D_Z$ and the set $M$, $|C|$ is binomial over the points of $U$.
- *The requirement points.* For $\mathsf A\ne\emptyset$ exactly one successor of $r$ must miss $G$. A point that misses a *given* set of $g$ points does not exist ($n2^{-g}\to0$); but the number of bulk points with exactly $j=|C|-g$ arrows into $C$ is superpolynomial, and removing the $j$ successors of one of them from the pool leaves a set $G$ of $g$ points that no second point misses (the thinning of Theorem 250(II), here by the successors of one point).

## Remarks

1. *What is new.* (a) The colour-1 block is the whole pool, or the pool minus the successors of one point; nothing is steered by a second moment. (b) The upward shift of the sizes (Theorem 213, Theorem 249(A)) is used twice: it makes the pool exceed $g=(1+\varepsilon_k/2)k$, and, since $g$ is itself above $k$ by $\varepsilon_kk/2\gg\omega_k\sqrt k$, it decides every borderline cluster of the frame (every class of $G$ and of $M$ is heavier than its nominal weight), so that one frame suffices and no family and no anti-concentration are needed. (c) (C3′): the point of type $e_0$ is a special point of the core, seen by $w_1$ and, where the type asks for it, by $r$.
2. *The order.* $E[Y]\asymp k^{7/2}$ at $2k2^k$ ($s=4$); the 457 scoping's union-bound order for the nine is $3.5$ (one enumerated point of $E$), its `a_model` $2.5$.
3. *At and below $2k2^k$.* For $\mathsf B=\emptyset$ the point $\varepsilon$ need not be special: with the core of Theorem 253's example ($r,w_1,w_2$) any of the about $k/16$ points $\varepsilon'$ of $M$ that $w_1$ sees and $w_2$ does not could serve, each with its own pool of size $|C_0|/2\pm\sqrt{k/2}\,N(0,1)$ (independent given the set $C_0$ of the points of $U$ that $S$ does not see), so the best of them has about $xk+\sqrt{k\ln k}$ points. This suggests that $\tau_{\mathsf A,\emptyset}$ is realised whp on $x\ge1-c\sqrt{\ln k/k}$ for $c<1$. Not proved, and no claim is made; for $\mathsf B\ne\emptyset$ the pool event would have to go into the second moment.
4. *$ML^d$ and oscillation.* If the three-block upper bound were a theorem at polylogarithmic precision, the nine would be realised only near $2k2^k$ and $\mathcal F_\tau$ would oscillate, as in Theorems 213 and 214. Open.
5. *Other $p$.* Not worked out.

## Points of doubt for the referee

All seven were examined by the referee (2 January 2027).

1. **Lemma 1′.** The claim that Lemma 1ᵗʳ of Theorem 253 (with Steps 1 to 3 of Theorem 252's Lemma 1, Lemma T and Lemma D) holds verbatim when (C3) is replaced by another fixed prescription of the arrows among the special points, in particular with a loop at $\varepsilon$, with $w_1\to\varepsilon$, and with $r\not\to\varepsilon$ for $\mathsf B=\emptyset$ (a special point that $r$ does not see). The list of the places where (C3) enters should be checked against the two proofs line by line. Nothing is re-proved here. *Checked by the referee line by line against Theorems 252 and 253: correct; one sentence added for the upper bound (F4).*
2. **The σ-field $\mathcal G$** and the claims (i), (ii): that given $D_Z$, $M$, $C$ and the patterns of $M\cup C$ the bulk points are independent with the stated law (the condition $u\notin C$ couples the arrows from $S$ to $u$ with $\varepsilon\to u$, at a cost $2^{-k}$), and that $T_S$ is $\mathcal G$-measurable, so that the pool needs no joint treatment with the truncation. *Checked by the referee: correct.*
3. **The choice of $\nu$ as the first candidate** and the conditional law given it: independent points, each conditioned on its own event $E_u$ of probability at least $1-p_j$, $p_j=2^{-k+o(k)}$; that this is negligible against every probability used (at least $2^{-k(1-2^{-s^+})}$ in (B3), and union bounds in (G1)). That $J$ is uniform. *Checked by the referee: correct.*
4. **(N2) and (B1)**: that restricting the candidates to those whose arrows from $S$ split every part evenly (within $2\omega_k\sqrt k$) costs only $o(1)$ of the candidates and gives the precision $O(\omega_k\sqrt k)$ that (B3) needs; that all class sizes are at that precision. *Checked by the referee: correct; (B1) made two-sided (F1).*
5. **(B3), the borderline clusters**: that $\delta=1$ forces $\mathcal M\ne\emptyset$, that every class in $\mathcal M$ has weight at least $(1+\varepsilon_k/2)2^{-s^+}$, and that no class of intermediate size exists (all parts and classes are of linear size; $\{\nu\}$ and $\{\varepsilon\}$ enter through $A\subseteq P^+$, not through $\mathcal M$). The cluster that would contain $\nu$ (all $\gamma_A\in\mathcal M$) has $\delta\ge1$ and is empty once $\nu$ is taken out, by (G1). *Checked by the referee: correct.*
6. **The rows of $\mathcal F_\tau$**, in particular those of $\varepsilon$ and $\nu$, and that the frame is the same for every admissible sequence $(\varepsilon_k)$. *Checked by the referee: correct.*
7. **Uniformity** in $n\in W_k^+$: $g$ depends on $\varepsilon_k$ only, $j$ on $|C|$; the bounds of Lemmas 2 and 3 are uniform for $\varepsilon_k\le x-1\le c_0\sqrt{\ln k/k}$. *Checked by the referee: correct; the ceiling in $n_k$ handled by $c_0'<c_0$ (F3).*

## Check

`thesis/scripts/thm255_check.py` (standard library only). It imports `thm254_check.py` (the special points), `thm253_check.py` (the brute-force certificate), `thm252_check.py` (first moment, exact signs), `depth3_truncation.py` (the count-matrix certificate, the shapes), `thm251_check.py` (the state), `thm240_check.py` and `thm239_check.py`; it copies none of them. It reads the caches of Theorems 250 to 254 and `c457/results.pkl`, and writes `t255/results.pkl` in the scratch directory. It checks:

0. **The table and the nine.** The table after Theorem 254 (22,498 / 42,910 / 353, asserted from the caches): 9 critical types without a zero scheme, all of R1-other without a split at 0. They are exactly the nine types $\tau_{\mathsf A,\mathsf B}$. For all nine the 457 scoping has the regime `('b',(1,64),1)`, $\theta_{up}=2$, `a_model` 2.5, union-bound order 3.5.
1. **The closure and the certificate.** The 2-types of the successors of $r$ as listed in the proof (transcribed by hand into `closure()`; not computed) equal $T$ for 9 of 9; the tests of that list are sections 5 (planted realisations) and 4 (the rows of the frame). The core's profile (cuts 0, 2, 2, 1; the cut-1 point of colour 0 without arrows into $S$): by count matrices (68), $\Psi_{tr}\ge0$ with zeros exactly at $(f,C)=(\frac12,1)$ and $(\frac14,2)$, the failing untruncated value $-1+\frac1{2\ln2}$; by Theorem 253's brute force over all 209 partial injections, every pattern positive (smallest $0.7213$ bits), tangent (4, $|\operatorname{dom}|\ge3$) or sloped (4, $|\operatorname{dom}|\ge2$): $a=\frac52$, $b=2$; 8,520 shapes of Lemma 1⁰, those with $l\ge1$ at least $0.082021$ bits.
2. **Controls.** None of the nine is proved never (22,498 normal forms, all sources) or a heuristic never (11,422); all nine are unclassified, none passed by Theorems 250 to 254, none has a scheme of Theorem 252, 253 or 254; adding both $(0,\{g_0,d_1,e_0\})$ and $(0,\{g_0,d_1\})$ gives a type of Theorem 254 for 9 of 9; Theorem 239 (recomputed; all nine in its scope) and Theorem 246 (stored) declare none never; the heuristic verdict is critical with $\theta_{up}=2$ for all.
3. **Finite $k$** (floating point): $\log E[Y]$ against $\log\big((2k)^4/(2^{16}\sqrt{2\pi k})\big)$ for $k=20$ to $320$ (difference at most $0.006$); for $\varepsilon_k=c\sqrt{\ln k/k}$, $c=1,2$ and $k=2^8$ to $2^{60}$: $P(|C|\ge g+1)$ by a normal approximation ($0.856$, $0.968$, $0.989$, $0.9994$ at $k=2^8,2^{20},2^{30},2^{60}$ for $c=1$; $0.979$ to $1.000$ for $c=2$), the expected number of candidates, with the proof's lower bound $n2^{-12}p_j$ (at least $2^{57}$; F6 of the referee), and the bound $2n2^{-g}$ (at most $2^{-8.8}$).
4. **The frame.** For each of the nine, the 3-type at $r$ computed from the rows of $\mathcal F_\tau$ is $\tau$; the 1-types of the special points; the exact number of points (40 + 45,128,470,704 for $\mathsf A=\emptyset$; 77 + 1,177,877,934,050,237,533,024 otherwise) and of pairs with $\delta=1$ (all with $\mathcal M\ne\emptyset$). The frame is not built as a Kripke frame; the bulk enters through what its 2-type depends on.
5. **Planted realisations from raw arrows** ($k=9$, $n=4000$, $|G|=24$, two seeds, all nine types): the core, the pool and $\nu$ are planted, every other arrow is a fair coin. The 3-type of $r$ is $\tau$ for 18 of 18; the blocks have the 1-types of the proof and $\varepsilon$ is the only point of type $e_0$; every arrow from a point outside the bulk to a point outside the bulk follows its row of $\mathcal F_\tau$ (the first half of the p-morphism, for those arrows). The sizes are not those of the theorem ($n\ne2k2^k$; the pool is planted), so this tests the closure and the rows, not the probabilities. The second half of the p-morphism (every point has a successor in every cluster of its row) and the rows of the bulk are not tested by computer.
   - *The referee's independent natural-pool test* (2 January 2027; its own script, importing nothing from the repository, not kept): only (C1), (C2), (C3′), (C4) planted; $k=4$, $n=2500$; the pool is the natural one (70 to 76 points), $\nu$ a natural bulk point with (N1) and the fewest arrows into the pool, $G$ of 41 to 47 points. $\tau$ at $r$ on 63 of 63 runs over the 9 types; $S$ is exactly the set of points of type $d_1$, $\varepsilon$ the only point of type $e_0$, $\nu$ the only point that misses $G$. Seeds where $S$ lacks a point of each kind seen by $r$ were skipped, a small-$k$ artefact of (S1): without the skip 27 of 54, every failure the missing $(1,\{g_0\})$. The sizes are not the theorem's, so it tests the closure and the structure, not the probabilities.

Running time: about 16 s (12 s of it loading the state), with or without `--reuse` (2 January 2027).

Not checked by the computer: Lemma 1′ (the transfer of Theorem 253's Lemma 1ᵗʳ to (C3′)), Lemma 2, Lemma 3, Lemma B, the second half of the p-morphism and the rows of the bulk, and everything taken from Theorems 252 and 253 as written.

## Referee

2 January 2027, an independent AI session: **correct, with wording fixes** (no error, no gap; Lemma 1′ checked line by line against Theorems 252 and 253); F1–F6 applied (F1 (B1) two-sided; F2 the closure is a transcription, tested by sections 4 and 5; F3 $c_0'<c_0$ in part (b); F4 the upper bound in Lemma 1′; F5 what the planted test does not test, and the referee's natural-pool test; F6 the candidate estimate of the script aligned with the proof). Not reviewed by a person.
