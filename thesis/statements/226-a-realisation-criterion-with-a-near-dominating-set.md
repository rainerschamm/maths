# Theorem 226: A realisation criterion with a near-dominating set: 32,816 types realised by random frames at all sizes and by frames that are not absent

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. The configuration of [Theorem 223](223-a-realisation-criterion.md) with the roles of its two blocks exchanged: a large set $G$ of colour 1 that almost every point sees, and a bounded independent set $D$. Since there are superpolynomially many choices of $G$, every cost that is a power of $n$ is paid, and Theorem 223's hypothesis (H3) disappears. The frames are those of [Theorem 224](224-frames-for-the-realisation-criterion.md), adapted. [Index and notation](README.md).*

Notation as in Theorem 223: $p=\frac12$; types $g_0,g_1,d_1,e_0$; a 2-type is $(c,X)$ and a 3-type $\tau=(c,T)$. Logarithms are to base 2.

## Schemes

A *scheme* for $\tau=(c,T)$ is $\Sigma=(s,r_D,r_G,W)$:

- $s\ge0$ is an integer;
- $r_D,r_G\in\{0,1\}$, with $r_D=0$ if $s=0$;
- $W\subseteq T$ is a set of 2-types each containing $g_0$, with $s\ge1$ if some member of $W$ contains $d_1$.

It describes the following configuration:

- a set $G$ of $h$ points of colour 1 and type $g_1$, with $n\approx\theta h2^h$;
- a set $D$ of $s$ points of type $d_1$;
- the point $r$;
- one *witness* $w_\sigma$ for each $\sigma\in W$.

The *special points* are $P=\{r\}\cup\{w_\sigma\}$, and $P_1$ is the set of those of colour 1.

*Flags.* For $\sigma=(c_\sigma,X)\in W$:

- $w_\sigma$ has the colour $c_\sigma$;
- it has arrows into $G$ iff $g_1\in X$;
- it has arrows to the points of $D$ iff $d_1\in X$;
- it *must miss $e_0$* iff $e_0\notin X$.

The point $r$ has the colour $c$, arrows into $G$ iff $r_G=1$, and arrows to the points of $D$ iff $r_D=1$. The 1-type $t(p)$ of a special point $p$ is $(c_p,\{0,1\})$ if $p$ has arrows into $G$ or to $D$, or if $p=r$ and some witness has the colour 1; otherwise it is $(c_p,\{0\})$.

*Profiles.* A profile is $\pi=(b,A)$ with $b\in\{0,1\}$ and $A\subseteq P$: whether a point has an arrow into $D$, and the set of the special points it sees.

- $\operatorname{seen}(\pi)=\{t(p):p\in A\}\cup(\{d_1\}$ if $b=1)$.
- The *small 2-type* is $s(\pi)=(0,\{g_0,e_0\}\cup\operatorname{seen}(\pi))$.
- The *bulk 2-types* are $(0,\{g_0,g_1\}\cup\operatorname{seen}(\pi))$ and $(0,\{g_0,g_1,e_0\}\cup\operatorname{seen}(\pi))$.
- $\pi$ is *e0-like* if $b=0$ and $A\cap P_1=\emptyset$.
- Its weight is $\omega(\pi)=\Pr(b)2^{-|P|}$, with $\Pr(b=1)=1-2^{-s}$.

As in Theorem 223, let $a$ be the number of witnesses that must miss $e_0$, $\beta(\pi)=1-\frac12[s(\pi)\notin T]$, $\omega'(\pi)=\omega(\pi)\beta(\pi)2^{-a[\pi\text{ e0-like}]}$, $\lambda=1-\sum\omega'$ and $m_e=\sum_{\text{e0-like}}\omega'$.

For $\theta>0$, the set $T'(\Sigma,\theta)$ is the union of:

- the small 2-types $s(\pi)$ that lie in $T$, over the profiles of positive weight;
- the bulk 2-types with $e_0$, over all profiles of positive weight, and those without $e_0$ if $\theta m_e<1$;
- $(1,\{g_0,e_0\})$ if $r_D=1$;
- $(1,\{g_0,g_1,e_0\}\cup\{d_1:s\ge1\})$ if $r_G=1$;
- $W$.

**Theorem 226.** Let $\tau=(c,T)$ and let $\Sigma$ be a scheme for it with:

- (H1') $T'(\Sigma,\theta)=T$ for some $\theta$ with $\theta m_e\ne1$;
- (H2) $m_e>0$. (This always holds: the profile $(0,\emptyset)$ is e0-like with $\omega'>0$. The same is true in Theorem 223.)

Then:

(a) The probability that $\mathcal G_n$ realises $\tau$ tends to $1$ along all $n$. So $\neg\hat\tau$ is in none of the logics $ML^{as}$, $ML^d$, $ML^{as}_A$ ($A$ infinite).

(b) For every $\theta$ as in (H1') that is generic (as in Theorem 224: $\theta\omega'(M)\ne1$ for all sets $M$ of profiles), the frame $\mathcal F'_{\Sigma,\theta}$ defined below has a partition with probability tending to $1$ along $n_h=\lceil\theta h2^h\rceil$. Under the valuation true at $G$, $D$ and $P_1$, its point $r$ has the type $\tau$. So $\neg\hat\tau\notin\Lambda$, and $\tau$ is not a counterexample to the finite frame property.

(c) The same holds for the type with the colours exchanged.

There is no hypothesis like (H3) of Theorem 223. (H1') depends on $\theta$ only through the side of $1/m_e$, and either side contains an interval of ratio more than 2.

## The configuration

A configuration is $Z=(G,D,P)$: $|G|=h$, $|D|=s$, and distinct points for the roles of $P$, all different. Take the valuation true exactly on $G\cup D\cup P_1$. $D_Z$ is the event that:

- (Y1) no point of $D$ has an arrow to a point of $D\cup G\cup P$;
- (Y2) every point of $G$ has an arrow to every point of $D$ and to no point of $P$;
- (Y3) a special point without arrows into $G$ (by its flag) has no arrow into $G$; a special point with arrows to $D$ has an arrow to every point of $D$, and the others have none; $r$ has an arrow to every witness, and there is no other arrow among the points of $P$;
- (Y4) no point $v\notin Z$ without an arrow into $G$ is *forbidden*: that is, $r\to v$ with $s(\pi(v))\notin T$, or $\pi(v)$ e0-like and $v$ seen by a witness that must miss $e_0$.

The prescribed arrows are as follows:

- blocks of $h$ arrows: $D\not\to G$ ($s$ blocks), $G\not\to p$ (one for each special point), and $p\not\to G$ (one for each special point without arrows into $G$);
- the $sh$ arrows $G\to D$;
- a bounded number of others.

Write $a(h)=h\,c_Z+a_0$, with $c_Z\le2s+2|P|$ blocks: $D\not\to G$ ($s$), $G\to D$ ($s$), $G\not\to p$ ($|P|$), $p\not\to G$ (at most $|P|$). The event in (Y4) for $v\notin Z$ has probability $q_0=2^{-h}\lambda$, exactly as in Theorem 223 with $S$ replaced by $G$ and the old $G$ by $D$. So
$$P(D_Z)=2^{-a(h)}(1-q_0)^{n-h-s-|P|},$$
and with $u=n2^{-h}=\theta h+O(1)$, $E[Y]=(n)_{s+|P|}\binom{n-s-|P|}h2^{-a(h)}(1-q_0)^{n-O(h)}=\binom nh\,n^{O(1)}e^{-u\lambda}$. Since $\log\binom nh\ge h(\log n-\log h)=(1-o(1))\log^2n$ and all the other factors are powers of $n$, $E[Y]\to\infty$ superpolynomially.

## Lemma 1: the second moment

**Lemma 1.** $E[Y^2]\le(1+o(1))E[Y]^2$, uniformly for $\theta$ in a compact subset of $(0,\infty)$.

*Proof.* As in Theorem 223, fix $Z$ and average $R(Z,Z')=P(D_Z\cap D_{Z'})/P(D_Z)^2$ over $Z'$. Let $i=|G'\cap Z|$, let $Q$ be the set of the roles of $Z'$ in $D'\cup P'$ whose points lie in $Z$, and $q=|Q|$.

The proof of Theorem 223 applies word for word, with $S\to G$, $k\to h$ and the old $G\to D$:

- A point $v\notin Z\cup Z'$ that is forbidden for $Z'$ has no arrow into the $h-i$ points of $G'\setminus Z$.
- The arrows prescribed by both $Z$ and $Z'$ join points of $Z\cap Z'$, and there are $b\le i\,c_Q+a_0$ of them, with $c_Q$ the number of blocks of $Z'$ at the roles in $Q$.

There is no term $i^2$, because nothing is prescribed inside $G$. So
$$R\le(1+o(1))\,2^{i c_Q+a_0}\exp\big((1+o(1))u\lambda2^{-(h-i)}\big).$$
The configurations $Z'$ with given $i$ and $Q$ are a fraction at most $C\binom{h+O(1)}i\binom n{h-i}\binom nh^{-1}((h+O(1))/n)^q$ of all.

*Small overlaps, $i\le h-\lceil2\log h\rceil$.* Then $u2^{-(h-i)}\le u/h^2\to0$. Also $\binom{h+O(1)}i\binom n{h-i}/\binom nh\le(2h^2/n)^i$ and $2^{ic_Q}\le2^{O(i)}$. So the sum over $i\ge1$ or $q\ge1$ is $O(h^2/n)\to0$, and $i=q=0$ gives $1+o(1)$.

*Large overlaps, $l=h-i<2\log h$.* The count is at most $h^{O(l)}n^l/\binom nh$. The ratio is at most $2^{hc_Q+a_0}e^{u\lambda}=n^{O(1)}$, since $c_Q$ is bounded and $u=O(\log n)$. So these terms sum to at most $n^{O(\log\log n)}/\binom nh=2^{-(1-o(1))\log^2n}\to0$. **Q.E.D.**

## Lemma 2: the structure given $D_Z$

Given $D_Z$, as in Theorem 223:

- the prescribed arrows are fixed;
- the pattern of each point $v\notin Z$ (its arrows into $G\cup D\cup P$ and the arrows from $P$ to $v$) is uniform on the patterns that are not forbidden, independently;
- every other arrow is a fair coin.

Call $v\notin Z$ *bulk* if it has an arrow into $G$. Let $E$ be the set of the points $v\notin Z$ without an arrow into $G$ whose profile is e0-like. Fix $\varepsilon$ as in Theorem 223.

**Lemma 2.** Given $D_Z$, with probability $1-o(1)$ uniformly in $Z$:

- (S1) every point has an arrow to a bulk point; for every profile of positive weight there are bulk points with that profile and an arrow from $r$;
- (S2) $(\theta m_e-\varepsilon)h\le|E|\le(\theta m_e+\varepsilon)h$, and at most $2u$ points outside $Z$ have no arrow into $G$;
- (S3) every point of $D\cup G$, every witness that does not have to miss $e_0$, and every point outside $Z$ without an arrow into $G$ has an arrow to a point of $E$;
- (S4) if $\theta m_e>1$, every bulk point has an arrow into $E$; if $\theta m_e<1$, for every profile some bulk points with that profile and an arrow from $r$ have an arrow into $E$, and some have none;
- (S5) for every profile $\pi$ of positive weight with $s(\pi)\in T$, there is a point without an arrow into $G$, with profile $\pi$ and with $r\to v$;
- (S6) every point of $G$ has an arrow to a point of $G$, and every special point with arrows into $G$ (by its flag) has one. (For $s\ge1$ the points of $G$ already see colour 1 through $D$; (S6) matters for the type $g_1$ in their 2-type and in the 2-types of the bulk.)

*Proof.* (S1) to (S5) are proved exactly as in Theorem 223, with $k$ replaced by $h$ and $u=\theta h$. In (S3) the points of $D\cup G$ number $h+s=O(\log n)$, and they miss $E$ with probability $2^{-|E|}=n^{-\Omega(1)}$ each. (S6): these arrows are not prescribed, so each such point misses $G$ with probability $2^{-h}=O(\log n/n)$, and there are $h+|P|$ of them. **Q.E.D.**

## Proof of the theorem

Let $Y^*$ count the configurations with $D_Z$ and (S1) to (S6). As in Theorem 223, $P(Y^*>0)\to1$. Take such a $Z$ and the valuation true exactly on $G\cup D\cup P_1$.

*1-types.*

- A point of $D$ has the colour 1 and successors only of colour 0 ((Y1): none in $D$, $G$ or $P$; it sees a bulk point by (S1)): $d_1$.
- A point of $G$ has the colour 1 and sees $G$ (S6) and a bulk point: $g_1$.
- A bulk point has the colour 0 and sees $G$: $g_0$.
- A point outside $Z$ without an arrow into $G$ has the colour 0. It is $e_0$ iff it has no arrow into $D\cup P_1$, that is iff it lies in $E$; otherwise $g_0$.
- A special point $p$ sees colour 1 iff it has arrows into $G$ ((Y3), (S6)) or to $D$ ((Y3)), or, for $r$, to a witness of colour 1. So its 1-type is $t(p)$.

*The successors of $r$*, as in Theorem 223:

- *bulk points*: a bulk point with profile $\pi$ sees $g_0$, $g_1$ (in $G$), $\operatorname{seen}(\pi)$, and $e_0$ iff it sees $E$ or a special point of type $e_0$. By (S1) and (S4), the bulk successors give exactly the bulk 2-types with $e_0$, and those without $e_0$ too iff $\theta m_e<1$;
- *points without an arrow into $G$*: such a successor $v$ is not forbidden, so $s(\pi(v))\in T$; by (S3) it has the 2-type $s(\pi(v))$; and every such 2-type occurs, by (S5);
- *points of $D$*, if $r_D=1$: such a point sees bulk points ($g_0$) and $E$ ($e_0$, by (S3)), and nothing else ((Y1)). Its 2-type is $(1,\{g_0,e_0\})$;
- *points of $G$*, if $r_G=1$ (they exist by (S6)): such a point sees $G$ ($g_1$), $D$ ($d_1$, if $s\ge1$; (Y2)), bulk points, $E$ (S3), and no special point ((Y2)). Its 2-type is $(1,\{g_0,g_1,e_0\}\cup\{d_1:s\ge1\})$;
- *the witnesses*: $w_\sigma$ sees $g_0$; it sees $g_1$ iff it has arrows into $G$ (no special point, by (Y3)), and $d_1$ iff it has arrows to $D$ (then $s\ge1$). It sees $e_0$ iff $e_0\in X$: if $e_0\notin X$, it has no arrow into $E$ by (Y4) and none to a special point. Its 2-type is $\sigma$.

$r$ has no other successors ((Y3), and no loop). So the set of the 2-types of its successors is $T'(\Sigma,\theta)=T$, and $r$ has the type $\tau$. This holds along $n=\lceil\theta h2^h\rceil$ for every $\theta$ on the side of $1/m_e$ given by (H1'), uniformly on compact intervals. For any $n$ there is $h$ with $n2^{-h}/h$ in a fixed interval of ratio more than 2 on that side, for instance $[2/m_e,5/m_e]$ or $[0.1/m_e,0.4/m_e]$. Hence (a).

*(b) The frame $\mathcal F'_{\Sigma,\theta}$.* Its points are:

- the special points, $g$ (for $G$), and $\delta$ (for $D$, if $s\ge1$);
- $e_\pi$ for each profile $\pi$ of positive weight;
- $v_{b,A,M}$ for $b\in\{0,1\}$ ($b=0$ if $s=0$), $A\subseteq P$, and $M$ a set of profiles with $\theta\omega'(M)<1$.

Its arrows:

| from | to |
|---|---|
| $g$ | $g$, $\delta$, every $e_\pi$, every $v$ |
| $\delta$ | every $e_\pi$, every $v$ |
| a special point $p$ | $g$ iff $p$ has arrows into $G$; $\delta$ iff $p$ has arrows to $D$; if $p=r$, every witness; every $v$; $e_\pi$ unless $p=r$ and $s(\pi)\notin T$, or $p$ is a witness that must miss $e_0$ and $\pi$ is e0-like |
| $e_\pi$, $\pi=(b,A)$ | $\delta$ iff $b=1$; the special points in $A$; every $e_{\pi'}$ and every $v$ |
| $v_{b,A,M}$ | $g$; $\delta$ iff $b=1$; the special points in $A$; $e_\pi$ for $\pi\notin M$; every $v$ |

The point $v_{[s\ge1],P,\emptyset}$ is central. The clusters are:

- $G$, $D$, the special points;
- $N_\pi$, the points without an arrow into $G$ with profile $\pi$;
- $V_{b,A,M}$, the bulk points with arrow into $D$ iff $b=1$, arrows to the special points in $A$, and no arrow into $N_\pi$ exactly for $\pi\in M$.

The proof of Theorem 224 applies with these changes:

- The bulk is defined by its arrows into $G$, so it needs no random arrows into $G$. $G$ needs random arrows only into $G$ (S6) and into the clusters $N_\pi$ and $V$. The latter have $\Theta(h)$ points or more, and there are $h=O(\log n)$ points of $G$, so the failure probability is at most $h\cdot2^{-\Theta(h)}\to0$.
- $D$ has a bounded number of points, which need random arrows into the $N_\pi$ and $V$ only. The at most $2u$ points without an arrow into $G$ and the special points also need arrows into the $N_\pi$, with failure probability $O(u)2^{-\Theta(h)}$, as in (P3) of Theorem 224.
- There are no parts of $S$. So the bulk clusters exist iff $\theta\omega'(M)<1$, which genericity separates from $>1$; their sizes are $n^{1-\theta\omega'(M)+o(1)}$, by the argument of (P5).

So the clusters are an $\mathcal F'_{\Sigma,\theta}$-partition with probability $1-o(1)$ given $D_Z$. With Lemma 1 and the p-morphism argument of Theorem 224(b), $\mathcal F'_{\Sigma,\theta}$ is not absent and realises $\tau$ at $r$. **Q.E.D.**

## Remarks

- **What the criterion covers.** [`scripts/thm226_check.py`](../scripts/thm226_check.py) searches, for each normal form, for a scheme with $s\in\{0,1,2,3,4,6,8\}$ and at most ten witnesses, adding a witness for every 2-type of $T$ that is not yet produced.
  - It finds schemes for **32,816** of the 65,761 normal forms.
  - 20,919 of them are neither covered by Theorem 223 nor realised by a frame in [depth-three-known-types.txt](../depth-three-known-types.txt). Apart from $T_4$, which was already settled, these 20,918 move from unclassified to realised by a frame that is not absent. The table of [logic.md](../logic.md), section 7, then read 5,827 never realised, 33,762 realised by frames that are not absent, and 26,172 unclassified (the current counts are there).
  - All 32,816 are open for Theorem 220 (48 of them outside its scope). None is never realised by Theorems 220, 221 or 215, none is a kernel type, and $\tau^*$ and $T_2$ are not among them, which is a consistency check. ($T_2$ would contradict [Theorem 209](209-a-critical-type.md): realisation at all sizes against non-realisation at almost all sizes.)
  - $T_4$ is among them, in agreement with [Theorem 211](211-the-types-of-the-central-point.md).
  - Almost all schemes use $|D|=1$.
- **Why a near-dominating set.** In Theorem 223 the large block $S$ is an independent set of type $d_1$, whose count $\binom nk2^{-k^2}$ is only exponential in $k$. So every special point that is cut off from $S$ in both directions costs a factor $n^{-1}$ that the count must cover, which is (H3). Here the large block is a set of colour 1 that almost every point sees, with no condition inside it, and its count $\binom nh$ is superpolynomial. The points that miss $G$, about $\theta\log n$ of them, play the role of the points that miss $S$.
  - For many open types this regime is forced: all successors of $r$ must see a point of type $g_1$, which a bounded set of colour 1 cannot achieve.
  - The heuristic of [depth-three-types.md](../depth-three-types.md) (step 163, item 2) had pointed to sets of colour 1 of about $\log n-\log\log n$ points.
  - The domination number of $G(n,\frac12)$ lives at the neighbouring scale $\log n-2\log\log n$ ([research/domination-number.md](../../research/domination-number.md)), with the same plain second moment.
- **The asymptotics.** The second moment needs only $\binom nh$ to beat $n^{O(\log\log n)}$, which happens early. But the classes of points without an arrow into $G$ have about $\theta\omega'h$ points, which needs $h$ large against $1/\omega'$, as in Theorem 223.
- **Other $p$.** Not worked out; nothing in the argument seems to depend on $p=\frac12$ except the constants.
- **The count 32,816 is a count of the script's search, not of the types the theorem covers** (*added 31 December 2026; by an AI session, refereed by one AI session, not reviewed by a person*). The number in the title is that of the greedy closure above, which starts from $W=\emptyset$. The exhaustive search of the pattern-(B) scoping ([depth3-pattern-b-scoping.md](../depth3-pattern-b-scoping.md), script [`scripts/depth3_pattern_b.py`](../scripts/depth3_pattern_b.py)), over every witness set, finds **2** more normal forms that satisfy the hypotheses: the two types that do not force $d_1$, $\nu_1=(1,\{(0,\{g_0\}),(0,\{g_0,g_1,e_0\}),(0,\{g_0,e_0\}),(1,\{g_0,g_1\})\})$ and $\nu_2=(1,\{(0,\{g_0\}),(0,\{g_0,g_1,e_0\}),(1,\{g_0,g_1\})\})$, with $s=0$, $r_D=r_G=0$ and $W=\{(0,\{g_0\}),(1,\{g_0,g_1\})\}$ ($m_e=\frac1{16}$, $\lambda=\frac3{16}$ and $m_e=\frac1{32}$, $\lambda=\frac7{32}$). With $W=\emptyset$ the point $r$ has the 1-type $d_1$ and the bulk 2-type $(0,\{g_0,g_1,d_1,e_0\})\notin T$ stops the closure; the witness $(1,\{g_0,g_1\})$ makes $r$ of type $g_1$. By (a) both are realised at all sizes, and the frames of (b) were built, with $\tau$ at $r$. In the table of [logic.md](../logic.md), section 7, they are counted in a row of their own (with the 15 of Theorem 223 found the same way). The theorem, its title and its proof are unchanged.

## Check

- [`scripts/thm226_check.py`](../scripts/thm226_check.py) (standard library; about 2 minutes):
  - the criterion over all normal forms, with the consistency checks above;
  - with the schemes of Theorem 223 as a pickle, the counts of new types;
  - for 300 random schemes with at most three witnesses, the frame $\mathcal F'_{\Sigma,\theta}$ built from the arrow table. The 3-type at $r$ computed on it is $\tau$ in all 298 frames small enough to build, and each has a central point. This checks the bookkeeping of (H1') through a second route, and the frame of part (b) directly.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with minor corrections (made: (H2) always holds; the blocks of the first moment named; a constant in the count; the points that need arrows into the classes $N_\pi$ in part (b); a note on (S6)). The referee checked the configuration for consistency, Lemma 1 (no term $i^2$, also when points of $G'$ coincide with $D$ or special points of $Z$), Lemma 2 and the 2-types of every kind of successor of $r$, the window for all $n$, and part (b). With its own code in exact arithmetic it recomputed $T'$, $\lambda$ and $m_e$ for 1,500 random schemes and 1,248 found schemes, with no mismatch. It confirmed the consistency checks ($\tau^\dagger$, $\tau^*$, $T_2$, $T_3$, $t$, $t_0$ not covered; no covered type critical; $T_4$ covered, by hand). It also ran a planted simulation, sampling exactly from the law given $D_Z$, with $h=9$ to $14$ and $n$ up to $6\cdot10^5$. On the side $\theta m_e>1$ (at $\theta m_e=5$) the 3-type of $r$, computed from the raw arrows, was exactly $\tau$ in all 29 schemes. Closer to the threshold, and on the side $\theta m_e<1$, the deviations were finite-size effects ($|E|$ of 3 to 14 points), and no 2-type outside $T$ appeared.
- *Lean: verified (a)–(c) (16 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S226.S226a`, `S226a_scheme`, `S226b_scheme`, `s226b_notMem_Lam` (`Maths/Statements/S226.lean`, `Maths/Random/S226*.lean`), at p = 1/2, the limit only, as a general criterion; (c) for part (a). **Not verified:** the count of normal forms, (c) for (b), the map onto the frame here for s ≥ 2. A witness has the 2-type σ only if σ ⊆ {g₀, g₁, d₁, e₀}, as in Theorem 223. No error found. Only the standard axioms; the Lean statement was read by the author.
