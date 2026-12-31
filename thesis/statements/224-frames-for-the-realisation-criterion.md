# Theorem 224: The types of Theorem 223 are realised by frames that are not absent

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. The finite-frame half of [Theorem 223](223-a-realisation-criterion.md), as [Theorem 222](222-the-smallest-open-type-is-realised.md)(b) is for Theorem 222(a); the points without an arrow into $S$ form classes of about $k$ points, and the bulk is sorted by which of these classes it sees. [Index and notation](README.md).*

Notation as in Theorem 223: $\tau=(c,T)$ a 3-type, $\Sigma=(h,r_S,r_G,W)$ a scheme for it, $P=\{r\}\cup\{w_\sigma:\sigma\in W\}$ the special points, $P_1$ those of colour 1, $P_0=P\setminus P_1$, $m_0=|P_0|$, $q=2^{m_0}$; $a$ the number of witnesses that must miss $e_0$. Let $\Pi$ be the set of the profiles $\pi=(b,A)$ of positive weight, and for $\pi\in\Pi$
$$\omega'(\pi)=\omega(\pi)\,\beta(\pi)\,2^{-a[\pi\text{ e0-like}]},$$
the probability that a point without an arrow into $S$ has the profile $\pi$ and is not forbidden; so $\lambda=1-\sum_\Pi\omega'$ and $m_e=\sum_{\pi\text{ e0-like}}\omega'(\pi)$. For $M\subseteq\Pi$ put $\omega'(M)=\sum_{\pi\in M}\omega'(\pi)$.

*Genericity.* $\theta$ is *generic* for $\Sigma$ if $\theta\,\omega'(M)+j/q\ne1$ for all $M\subseteq\Pi$ and $0\le j<q$. Only finitely many $\theta$ are not generic.

**The frame $\mathcal F_{\Sigma,\theta}$.** Its points are

- the special points $r$ and $w_\sigma$ ($\sigma\in W$), and a point $g$ if $h\ge1$;
- $j_I$ for each $I\subseteq P_0$ (the points of $S$ whose arrows to $P_0$ go exactly to $I$);
- $e_\pi$ for each $\pi\in\Pi$ (the points without an arrow into $S$ with profile $\pi$);
- $v_{K,b,A,M}$ for each non-empty set $K$ of subsets of $P_0$, $b\in\{0,1\}$ ($b=0$ if $h=0$), $A\subseteq P$ and $M\subseteq\Pi$ with $\delta(K,M)=(q-|K|)/q+\theta\,\omega'(M)<1$ (the bulk points that have arrows into the parts $j_I$, $I\in K$, and no others, into $G$ iff $b=1$, to the special points in $A$, and into no class $e_\pi$ with $\pi\in M$ but into every other).

Its arrows ($x\to y$; everything not listed is absent):

| from | to |
|---|---|
| $j_I$ | the special points in $I$; every $e_\pi$ and every $v$ |
| $g$ | every point |
| a special point $p$ | every $j_I$ if $p$ has arrows into $S$; $g$ if $p$ has arrows into $G$; if $p=r$, every witness; every $v$; $e_\pi$ unless $p=r$ and $s(\pi)\notin T$, or $p$ is a witness that must miss $e_0$ and $\pi$ is e0-like |
| $e_\pi$, $\pi=(b,A)$ | $g$ if $b=1$; the special points in $A$; every $e_{\pi'}$ and every $v$ |
| $v_{K,b,A,M}$ | $j_I$ for $I\in K$; $g$ if $b=1$; the special points in $A$; $e_\pi$ for $\pi\notin M$; every $v$ |

The point $v_{K,b,A,\emptyset}$ with $K$ all $q$ parts, $b=[h\ge1]$ and $A=P$ is central (a loop, and arrows to and from every point). Under the valuation $V$ true at the points $j_I$, $g$ and the special points of colour 1, the points of colour 1 are those that stand for $S$, $G$ and $P_1$.

**Theorem 224.** Let $\Sigma$ and $\theta$ satisfy (H1) to (H3) of Theorem 223, with $\theta$ generic.

(a) Along $n_k=\lceil\theta k2^k\rceil$ the probability that $\mathcal G_{n_k}$ has an $\mathcal F_{\Sigma,\theta}$-partition tends to $1$. So $\mathcal F_{\Sigma,\theta}$ is not absent, and neither are its p-morphic images.

(b) Under $V$ the point $r$ of $\mathcal F_{\Sigma,\theta}$ has the type $\tau$. So $\neg\hat\tau\notin\Lambda$.

(c) For every type $\tau$ to which Theorem 223 applies there are such $\Sigma$ and $\theta$. In particular the 12,227 normal forms found by the search of Theorem 223, and the types obtained from them by exchanging the colours, are realised by finite frames that are not absent; none of them is a counterexample to the finite frame property ([Proposition 218](218-the-finite-frame-property-type-by-type.md)).

Whether $\mathcal F_{\Sigma,\theta}$ is present is open.

*The instance of Theorem 222.* For $t_0$ ($h=0$, $r_S=0$, $W=\emptyset$): $P_0=\{r\}$, $q=2$, two parts $j_{\{r\}}$, $j_\emptyset$; two profiles $(0,\{r\})$, $(0,\emptyset)$ with $\omega'=\frac14$ each. For $4<\theta<5.36$ only $M=\emptyset$ is allowed, and $\mathcal F_{\Sigma,\theta}$ has 11 points: $r$, two parts, two classes $e_\pi$, and six points $v_{K,0,A,\emptyset}$. It is the image of the frame $\mathcal F_0$ of Theorem 222 under the map that forgets the arrow from $r$ (merging $v_{0ab_1b_0}$ with $v_{1ab_1b_0}$ and $x$ with $v_{0111}$). For $2<\theta<4$ the four points $v_{K,0,A,\{\pi\}}$ with $K$ both parts are added (15 points). So the remark of Theorem 222 that its argument gives partitions only for $\theta\in(4,5.36)$ concerns the frame $\mathcal F_0$, not the type: here every $\theta\in(2,5.36)$ except $4$ gives a frame, each along its own sizes $\lceil\theta k2^k\rceil$ (the 15-point frame on $(2,4)$, an open interval of ratio exactly 2, still does not cover all $n$).

## The partition

Fix a configuration $Z=(S,G,P)$ and condition on $D_Z$ (Theorem 223). Define the clusters:

- $\{p\}$ for each special point $p$, and $G$ for $g$;
- $S_I$ for $j_I$: the points of $S$ with arrows to exactly the points $I$ among $P_0$;
- $N_\pi$ for $e_\pi$: the points $v\notin Z$ with no arrow into $S$ and profile $\pi$;
- $V_{K,b,A,M}$ for $v_{K,b,A,M}$: the points $v\notin Z$ with an arrow into $S$ whose set of parts $S_I$ it has arrows into is $K$, with $b=1$ iff it has an arrow into $G$, with arrows to exactly the special points in $A$, and with no arrow into $N_\pi$ exactly for $\pi\in M$.

Let $u=n2^{-k}$, let $\eta=\min_{K,M}|\delta(K,M)-1|/4>0$ (genericity), fix $\varepsilon>0$ with $\varepsilon\,(1+\theta)<\eta$, and let $H_Z$ be the event:

- (P1) every $S_I$ has between $(1-\varepsilon)k/q$ and $(1+\varepsilon)k/q$ points;
- (P2) $(1-\varepsilon)\theta\omega'(\pi)k\le|N_\pi|\le(1+\varepsilon)\theta\omega'(\pi)k$ for every $\pi\in\Pi$, and at most $2u$ points outside $Z$ have no arrow into $S$;
- (P3) every point of $S\cup G$ and every point outside $Z$ without an arrow into $S$ has an arrow into every $N_\pi$; $r$ has an arrow into $N_\pi$ if $s(\pi)\in T$; a witness that must miss $e_0$ has an arrow into $N_\pi$ if $\pi$ is not e0-like; every other witness has an arrow into every $N_\pi$;
- (P4) every point of $G$, and every special point with arrows into $S$, has an arrow into every $S_I$;
- (P5) for $(K,b,A,M)$ with $\delta(K,M)<1$, the set $V_{K,b,A,M}$ has at least $n^{\eta}$ points; for $\delta(K,M)>1$ it is empty;
- (P6) every point has an arrow into every non-empty set $V_{K,b,A,M}$.

**Lemma A.** *On $D_Z\cap H_Z$ the clusters above are an $\mathcal F_{\Sigma,\theta}$-partition.*

*Proof.* They cover the points: a point outside $Z$ without an arrow into $S$ is not forbidden ((Z5)), and its profile has positive weight ($b=0$ if $h=0$), so it lies in $N_\pi$ for some $\pi\in\Pi$; a point with an arrow into $S$ lies in the set $V_{K,b,A,M}$ given by its arrows, with $K\ne\emptyset$, and this set is non-empty only if $\delta(K,M)<1$ (P5), so it stands for a point of the frame. Every cluster of the frame is non-empty: by (P1), (P2), (P5). It remains to check, for every two clusters $X,Y$, that every point of $X$ has an arrow into $Y$ if the frame has the arrow, and none does otherwise.

- *From $S_I$*: into $S_{I'}$ and $G$ none ((Z1), (Z2)); to $p\in P_1$ none ((Z2)); to $p\in P_0$ by the definition of $S_I$; into $N_\pi$ (P3); into $V$ (P6).
- *From $G$*: into $G$ and to $P$ all ((Z4)); into $S_I$ (P4); into $N_\pi$ (P3); into $V$ (P6).
- *From a special point $p$*: into $S_I$ none ((Z3)) or all (P4); into $G$ and to $P$ as in (Z4); into $N_\pi$: if $p=r$ and $s(\pi)\notin T$, or $p$ is a witness that must miss $e_0$ and $\pi$ is e0-like, an arrow from $p$ to a point of $N_\pi$ would make it forbidden, so there is none ((Z5)); otherwise (P3); into $V$ (P6).
- *From $N_\pi$*: into $S_I$ none (definition); into $G$ and to $P$ by the profile; into $N_{\pi'}$ (P3); into $V$ (P6).
- *From $V_{K,b,A,M}$*: into $S_I$, $G$, $P$ and $N_\pi$ by the definition; into $V$ (P6). **Q.E.D.**

**Lemma B.** $P(H_Z\mid D_Z)\to1$, uniformly in $Z$.

*Proof.* Recall from Lemma 2 of Theorem 223 the law given $D_Z$: the prescribed arrows are fixed; the pattern of a point $v\notin Z$ (its arrows into $S\cup G\cup P$ and the arrows from $P$ to $v$) is uniform on the patterns that are not forbidden, independently for different $v$; every other arrow is a fair coin, independent of the patterns. Let $\omega_0=\min_\Pi\omega'>0$.

(P1) The arrows from $S$ to $P_0$ are in no pattern and not prescribed, so each point of $S$ lies in $S_I$ with probability $1/q$, independently; Chernoff.

(P2) A point $v\notin Z$ lies in $N_\pi$ with probability $2^{-k}\omega'(\pi)/(1-q_0)$ (Theorem 223), independently, so $|N_\pi|$ is binomial with mean $(1+o(1))\theta\omega'(\pi)k$; Chernoff, as in (S2).

(P3) The arrow from a point $x\in S\cup G$, or $x\notin Z$, to a point $y\notin Z$ is in no pattern, so given the classes these arrows are fair coins; given (P2), the failure probability is at most $(k+h+2u)|\Pi|2^{-(1-\varepsilon)\theta\omega_0k}\to0$. For a special point $p$ the arrow $p\to y$ is in the pattern of $y$. Given that $y$ has no arrow into $S$, has the profile $\pi$ and is not forbidden, the arrow $r\to y$ is a fair coin when $s(\pi)\in T$ (only $r\to y$ with $s(\pi)\notin T$ is excluded, and the exclusion by the witnesses does not involve $r\to y$); the arrow from a witness that must miss $e_0$ is a fair coin when $\pi$ is not e0-like; the arrow from any other witness is always a fair coin. So each of these fails with probability $2^{-|N_\pi|}$.

(P4) These arrows are not prescribed ((Z3) concerns only the special points without arrows into $S$) and are fair coins; given (P1) the failure probability is at most $(h+|P|)q2^{-(1-\varepsilon)k/q}$.

(P5) Condition on the sets $S_I$ and $N_\pi$ satisfying (P1), (P2). A point $v\notin Z$ that has an arrow into $S$ has a uniform pattern (nothing is excluded for it), and its arrows to the points of the sets $N_\pi$ are fair coins independent of its pattern and of the sets $N_\pi$ (an arrow from $v$ to $y$ is in neither pattern). So, independently for different $v$, it lies in $V_{K,b,A,M}$ with probability
$$\prod_{I\notin K}2^{-|S_I|}\prod_{I\in K}(1-2^{-|S_I|})\cdot\Pr(b)\,2^{-|P|}\cdot\prod_{\pi\in M}2^{-|N_\pi|}\prod_{\pi\notin M}(1-2^{-|N_\pi|})=2^{-k\delta(K,M)\pm\eta k}\cdot\Theta(1),$$
since $\sum_{I\notin K}|S_I|=(q-|K|)k/q\,(1\pm\varepsilon)$, $\sum_{\pi\in M}|N_\pi|=\theta\omega'(M)k(1\pm\varepsilon)$ and $\varepsilon(1+\theta)<\eta$. With $\log n=k+O(\log k)$ and $|\delta(K,M)-1|\ge4\eta$, the expected size is at least $n^{2\eta}$ if $\delta(K,M)<1$ and at most $n^{-2\eta}$ if $\delta(K,M)>1$. Chernoff and Markov, over the finitely many $(K,b,A,M)$.

(P6) Condition on all the clusters. For a point $x$ and a bulk point $y$, the arrow $x\to y$ is a fair coin: if $x\notin P$ it is in no pattern; if $x\in P$ it is in the pattern of $y$, which is uniform, and the cluster of $y$ does not depend on the arrows from $P$ to $y$. The cluster memberships depend only on the patterns without these arrows, on the arrows from $S$ to $P_0$ and on the arrows from points to the points without an arrow into $S$. So given (P5) the failure probability is at most $n\cdot\#\{(K,b,A,M)\}\cdot2^{-n^{\eta}}\to0$.

All bounds are uniform in $Z$. **Q.E.D.**

## Proof of the theorem

Let $Y^{**}$ count the configurations $Z$ for which $D_Z$, (S1) to (S6) of Theorem 223 and $H_Z$ hold. By Lemma 2 of Theorem 223 and Lemma B, $E[Y^{**}]=(1-o(1))E[Y]$, and $E[Y^{**2}]\le E[Y^2]\le(1+o(1))E[Y]^2$ by Lemma 1 of Theorem 223; so $P(Y^{**}>0)\to1$ along $n_k$.

(a) By Lemma A a frame with $Y^{**}>0$ has an $\mathcal F_{\Sigma,\theta}$-partition. Partitions onto p-morphic images follow ([Lemma 9](009-transfer-down.md)).

(b) Take $k$ so large that $P(Y^{**}>0)>0$, a frame $\mathcal G$ with $Y^{**}>0$, a configuration $Z$ counted by $Y^{**}$, and the onto p-morphism $f:\mathcal G\to\mathcal F_{\Sigma,\theta}$ of Lemma A. The valuation of Theorem 223, true exactly on $S\cup G\cup P_1$, is $f^{-1}(V)$. An onto p-morphism preserves the truth of every modal formula under a valuation and its preimage, so $f(r)=r$ has in $\mathcal F_{\Sigma,\theta}$ the type that $r$ has in $\mathcal G$, which is $\tau$ by the proof of Theorem 223. As $\mathcal F_{\Sigma,\theta}$ is not absent and refutes $\neg\hat\tau$ at $r$, $\neg\hat\tau\notin\Lambda$.

*A direct check of (b) on the frame.* The type at $r$ can also be read off the arrow table, without the random argument. Under $V$: $j_I$ sees only points of colour 0, among them $e_\pi$ (type $e_0$ for e0-like $\pi$, which exist as $m_e>0$) and $v$ (type $g_0$), so its 2-type is $(1,\{g_0,e_0\})$; $g$ has $(1,\{g_0,g_1,d_1,e_0\})$; $e_\pi$ has $s(\pi)$; $v_{K,b,A,M}$ has the bulk 2-type of the profile $(b,A)$, with $e_0$ unless $M$ contains every e0-like class, which some allowed $M$ does iff $\theta m_e<1$; the witness $w_\sigma$ has $\sigma$. These are the successors of $r$ in the proof of Theorem 223, with the same 2-types, so $r$ has the type $\tau$ by (H1).

(c) The conditions (H1) to (H3) are open in $\theta$ ((H1) depends on $\theta$ only through the side of $1/m_e$, which (H2) fixes), and the set of $\theta$ that are not generic is finite. So every $\theta$ for which Theorem 223 applies has generic values arbitrarily close to it. For the colour exchange, exchange $V$ with its complement. **Q.E.D.**

## Remarks

- **Why classes below $\log n$ are no obstacle.** In Theorem 222(b) every bulk cluster had to see the small clusters $V_{0a00}$, so each of its points needed an arrow into a set of about $u/4$ points, which forces $u/4>\log n$. Here the bulk is sorted by the classes $N_\pi$ it sees, so no bulk point needs a random arrow into a small class. The only points that need one are the $O(k)$ points of $S$, $G$, $P$ and the classes $N_\pi$ themselves, and for them classes of $\Theta(k)$ points are enough. The price is a bulk cluster for every set $M$ of classes with $\theta\omega'(M)<1-(q-|K|)/q$; such a cluster has about $n^{1-\delta}$ points. The remark of Theorem 223 that the finite frames "would need every small class to have more than $\log n$ points" was about the frames read off as in Theorem 222(b), and is superseded.
- **The size of the frames.** $\mathcal F_{\Sigma,\theta}$ is finite but can be very large: with $h=30$ the e0-like profiles have $\omega'$ about $2^{-30-|P|}$, every set of them may be missed, and the number of points is a double exponential in $|P_0|$ (through the sets $K$ of parts and the sets $M$ of e0-like classes). [`scripts/thm224_check.py`](../scripts/thm224_check.py) counts the points of the frames of the schemes with at most 64 profiles: from 6 points to about $1.6\cdot10^{23}$ (see Check). As in Theorem 223 the asymptotics set in very late: the classes $N_\pi$ have about $\theta\omega_0k$ points, so the bounds of Lemma B are small only for $k\gg1/(\theta\omega_0)$.
- **What it says for the finite frame property.** At depth three with one variable, $ML^{as}=\Lambda$ iff every 3-type realised by frames with a central point but by no frame that is not absent has $p_n\to0$ ([Proposition 218](218-the-finite-frame-property-type-by-type.md)). Theorem 224 removes the 12,083 types of Theorem 223 that no frame known before realises from the 59,169 open or critical types not realised by a known frame that is not absent (counts with the list of known types regenerated in December 2026; first 12,100 of 59,368); 47,086 remained. (Removing also the kernel types and $\tau^*$, $T_2$, $T_3$, which are settled by their own theorems, and adding the 9 types to which Theorem 220 does not apply, 47,090 normal forms were then unclassified; [logic.md](../logic.md), section 7, has the current counts.) Every type for which random frames are now known to realise it is also realised by a frame that is not absent, so no counterexample to the finite frame property has been found this way, and no type covered by Theorem 223 can be one: such a configuration always yields a frame that is not absent.
- **Other $p$.** Not worked out.
- **More than the 12,227** (*added 31 December 2026; by an AI session, refereed by one AI session, not reviewed by a person*). Part (c) applies to every type that satisfies Theorem 223, not only to those its script found: the 15 types of pattern (B) that satisfy Theorem 223 with $h=0$ (see the remark there and [depth3-pattern-b-scoping.md](../depth3-pattern-b-scoping.md)) have frames of this theorem with 20 to 2,407 points, built and checked ($\tau$ at $r$).

## Check

- [`scripts/thm224_check.py`](../scripts/thm224_check.py) (standard library). (1) For $t_0$: the frames for $\theta=5$ (11 points) and $\theta=3$ (15 points), the type at $r$ computed on them ($=t_0$), the central point, and the map from $\mathcal F_0$ of Theorem 222 (onto, forth and back). (2) For all schemes found by the search of Theorem 223, at the $\theta$ chosen there, moved by a relative $10^{-7}$ where it is not generic (the search often takes $\theta=1/\lambda$, a dyadic value at which $\theta\omega'(M)+j/q=1$ exactly; 1,320 values moved), with (H2), (H3) and the side of $1/m_e$ asserted after the move: the number of points of the frame and the genericity gap (smallest $1.2\cdot10^{-8}$), for the 5,942 schemes with at most 64 profiles (the others rest on (c)); for the 2,625 frames with at most 2,000 points (the default limit), the frame itself, the 3-type at $r$ computed directly on it (independent of Lemma 2: it uses only the arrow table above), the central point, and that every point has a successor: correct in all 2,625. The smallest frames have 6 points (two types with $h=0$, no witnesses and $r$ of colour 1); among the 5,942 counted, 457 have at most 100 points, 2,398 at most 1,000, and the largest about $1.6\cdot10^{23}$. About 6 minutes.
- Planted configurations were tried for $t_0$ at $k=9,10$ ($n$ up to 46,080) and dropped: the classes $N_\pi$ have 4 to 13 points there, far below $\log n$, and bulk clusters of one or two points occur, so the partition fails by finite-size effects of exactly the kind the asymptotics remove.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with minor corrections, made (the covering step of Lemma A; the check text on the choice of $\theta$, which the search often takes non-generic, and on the limit; the remarks on the sizes of $n$ for $t_0$, on the finite frame property and on the size of the frames; the direct check of (b)). The referee checked Lemma A row by row (including $h=0$, colour-1 special points and the central point), the independence claims and the exponent bookkeeping of Lemma B, and (c). It built $\mathcal F_{\Sigma,\theta}$ with its own code in exact arithmetic for 90 random schemes (frames up to 3,000 points): the points and the whole arrow relation agree with the script, and the type at $r$ is $\tau$. It found that at non-generic $\theta$ the script's floating-point comparisons disagreed with exact arithmetic (which led to the move of $\theta$), and that at $\theta(1\pm10^{-6})$ the type at $r$ is $\tau$ for 42 tied schemes.
- *Lean: verified (a), (b) (16 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S224.s224a`, `s224b`, `s224_notMem_Lam`, `S224_scheme`, `S224_t0` (`Maths/Statements/S224.lean`, `Maths/Random/S224*.lean`), at p = 1/2, the limit only, for a slightly finer frame (the points of G not merged; the frame here is an image of it, argued but not formalised) with the matching genericity condition; the existence half of Lemma A comes from the good event of Theorem 223. **Not verified:** (c), the colour exchange. No error found. Only the standard axioms; the Lean statement was read by the author.
