# Theorem 227: Colouring the points that the independent set does not hit: 12,849 types realised, among them the smallest type then open

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. [Theorem 223](223-a-realisation-criterion.md)'s configuration without its set $G$. Colour 1 also goes on the set $W$ of the points that the independent set does not hit, minus the successors of chosen special points, and the points of type $e_0$ are designated special points that $W$ avoids. It grew out of a hand analysis of the smallest type left by Theorems 220 to 226. [Index and notation](README.md).*

Notation as in Theorem 223: $p=\frac12$; types $g_0,g_1,d_1,e_0$; 2-types $(c,X)$; 3-types $\tau=(c,T)$.

## Schemes

A *scheme* for $\tau=(c,T)$ is $\Sigma=(r_S,x_r,z,W_\Sigma,\delta)$:

- $r_S,x_r,z\in\{0,1\}$;
- $W_\Sigma\subseteq T$ is a set of 2-types each containing $g_0$ (the witnesses);
- $\delta\in\{\mathrm{rand},\mathrm{all},\mathrm{none}\}$, and only $\mathrm{rand}$ if $r_S=0$.

It describes the following configuration:

- a set $S$ of $k$ points of type $d_1$;
- the point $r$, of colour $c$, with arrows into $S$ iff $r_S=1$;
- if $z=1$, an auxiliary point $z$ of colour 0, without arrows into $S$ and not seen by $r$;
- one *witness* $w_\sigma$ for each $\sigma=(c_\sigma,X)\in W_\Sigma$. It has the colour $c_\sigma$ and arrows into $S$ iff $d_1\in X$. It is *excluded* iff $g_1\notin X$. It has arrows to the designated points other than itself iff $e_0\in X$, and to no other special point.

The *special points* $P$ are $r$, the witnesses and $z$; $P_1$ is the set of those of colour 1. $r$ is excluded iff $x_r=1$, and $z$ is always excluded.

- A special point is *designated* if it has the colour 0, is excluded, has no arrows into $S$, and has no arrows to special points of colour 1. For $r$, this means that no witness has the colour 1.
- The scheme is *admissible* if every witness with $e_0\in X$ has a designated point other than itself to see. (That no designated point sees a special point of colour 1 is part of the definition.)
- The parameter $\delta$ says whether the arrows from $S$ to the designated points are random, all present or all absent.
- The 1-type $t(p)$ of a special point is $(c_p,\{0,1\})$ if $p$ has arrows into $S$, is not excluded, or sees a special point of colour 1; otherwise it is $(c_p,\{0\})$. The designated points have the type $e_0$.

*The numbers of the scheme.*

- $e$ is the number of excluded special points.
- $N_2$ is the number of special points of colour 1 without arrows into $S$, plus the number of designated points if $\delta\ne\mathrm{rand}$.
- For $A\subseteq P$ put $\operatorname{seen}(A)=\{t(p):p\in A\}$ and $s(A)=(0,\{g_0,g_1\}\cup\operatorname{seen}(A))$.
- $\lambda=\sum_{A\subseteq P}2^{-|P|-1}[s(A)\notin T]$.

$T''(\Sigma)$ is the union of:

- the *bulk 2-types* $(0,\{g_0,g_1,d_1\}\cup\operatorname{seen}(A))$, for all $A\subseteq P$;
- the *small 2-types* $s(A)$ that lie in $T$;
- if $x_r=0$, the 2-types $(1,\{g_0,g_1,d_1\}\cup\operatorname{seen}(A))$, for all $A$ (points of $W$);
- if $r_S=1$, the 2-types $(1,\{g_0\}\cup\operatorname{seen}(A\cap P_0))$ (points of $S$), for the sets $A$ allowed by $\delta$: those that contain all designated points if $\delta=\mathrm{all}$, and those that contain none if $\delta=\mathrm{none}$;
- $W_\Sigma$.

**Theorem 227.** Let $\Sigma$ be an admissible scheme for $\tau$ and $\theta>2^e$ with:

- (K1) $T''(\Sigma)=T$;
- (K2) $\dfrac{1+\ln\theta-\theta\lambda}{\ln2}>N_2$.

(a) Along $n_k=\lceil\theta k2^k\rceil$ the probability that $\mathcal G_{n_k}$ realises $\tau$ tends to $1$. So $\neg\hat\tau\notin ML^{as}$.

(b) If (K2) holds on an interval of $\theta>2^e$ of ratio more than 2, this holds along all $n$, and $\neg\hat\tau$ is in none of the logics $ML^d$, $ML^{as}_A$.

(c) For generic $\theta>2^e$ with (K2), the frame $\mathcal F''_{\Sigma,\theta}$ (below) has a partition with probability tending to $1$ along $n_k$ and realises $\tau$ at $r$. So $\neg\hat\tau\notin\Lambda$.

The same holds for the type with the colours exchanged.

*The smallest type then open* (after Theorems 220 to 226; the smallest open type of [Theorem 222](222-the-smallest-open-type-is-realised.md), $t_0$, was settled there). For $\tau_1=(0,\{(0,\{g_0,g_1,d_1,e_0\}),(0,\{g_0,g_1,d_1\})\})$ take $r_S=0$, $x_r=1$, $z=0$ and no witnesses. Then $r$ is designated, $e=1$, $N_2=0$ and $\lambda=\frac12$; the bulk 2-types are exactly $T$, and the small 2-types $(0,\{g_0,g_1\})$ and $(0,\{g_0,g_1,e_0\})$ are not in $T$. (K2) is $1+\ln\theta-\theta/2>0$ with $\theta>2$, that is $2<\theta<5.36$. This is the configuration of Theorem 222 with the valuation true on $S$ and on the points that $S$ does not hit and $r$ does not see.

## The configuration

A configuration is $Z=(S,P)$, $|S|=k$, with distinct points for the roles in $P$. Let
$$W=\{v\notin Z:\ \text{no point of }S\text{ and no excluded special point has an arrow to }v\},$$
and take the valuation true exactly on $S\cup W\cup P_1$. $D_Z$ is the event that:

- (X1) no point of $S$ has an arrow to a point of $S\cup P_1$;
- (X2) the arrows from $S$ to the designated points are as $\delta$ says;
- (X3) a special point without arrows into $S$ has none;
- (X4) among the points of $P$ there are exactly these arrows: from $r$ to every witness; and from a witness with $e_0\in X$ to every designated point other than itself;
- (X5) no point $v\notin Z$ without an arrow into $S$ (a *small* point) is *forbidden*, that is, has $r\to v$ and $s(\pi(v))\notin T$, where $\pi(v)$ is the set of the special points it sees.

This is the configuration of Theorem 223 with $h=0$, and with the forbidden event concerning only $r$. Each special point $p$ has $c_p$ blocks of $k$ prescribed arrows: one for $S\not\to p$ if $p$ has the colour 1, one for $p\not\to S$ if $p$ has no arrows into $S$, and one for $S\to p$ or $S\not\to p$ if $p$ is designated and $\delta\ne\mathrm{rand}$. So $c_p=2$ for exactly $N_2$ points.

The event in (X5) for $v\notin Z$ has probability $q_0=2^{-k}\lambda$. As in Theorem 223, $E[Y]=Me^{-u\lambda}\prod_pn^{1-c_p}2^{O(\log k)}$, so $\log E[Y]\ge k\big(\frac{1+\ln\theta-\theta\lambda}{\ln2}-N_2\big)+O(\log k)\to\infty$ by (K2).

**Lemma 1.** Under (K2), $E[Y^2]\le(1+o(1))E[Y]^2$ along $n_k$.

*Proof.* Lemma 1 of Theorem 223 with $h=0$. Its proof uses only the following, all of which hold here: the forbidden event of a point outside $Z\cup Z'$ concerns the arrows between it and $Z\cup Z'$; being forbidden for $Z'$ needs no arrow into $S'\setminus Z$; the commonly prescribed arrows are at most $i^2+ic_Q+a_0$; and $c_\rho\le2$, with $c_\rho=2$ only for the $N_2$ special points with two blocks. **Q.E.D.**

## Lemma 2: the structure given $D_Z$

Given $D_Z$, as in Theorem 223:

- the prescribed arrows are fixed;
- the pattern of each point $v\notin Z$ (its arrows into $S\cup P$ and the arrows from $P$ to $v$) is uniform on the patterns that are not forbidden, independently;
- the arrows from $S$ to points outside $Z$ are fair coins, independent of the patterns, as are all other arrows.

A point $v\notin Z$ is *bulk* if it has an arrow into $S$ and is not in $W$. Fix $\varepsilon>0$ with $(1-\varepsilon)\theta2^{-e}>1+\varepsilon$.

**Lemma 2.** Given $D_Z$, with probability $1-o(1)$ uniformly in $Z$:

- (S1) every point has an arrow to a bulk point; for every $A\subseteq P$ there are bulk points that see exactly the special points in $A$ and receive an arrow from $r$;
- (S2) at most $2u$ points outside $Z$ are small;
- (W1) $|W|\ge(1-\varepsilon)\theta2^{-e}k>(1+\varepsilon)k$; every point outside $S$ other than the excluded special points has an arrow into $W$;
- (W2) every point of $W$ has an arrow into $S$ and an arrow into $W$; if $x_r=0$, then for every $A$ some point of $W$ sees exactly the special points in $A$ and receives an arrow from $r$;
- (S5) for every $A$ with $s(A)\in T$, some small point sees exactly the special points in $A$ and receives an arrow from $r$;
- (S6) every special point with arrows into $S$ has one; if $r_S=1$, then for every $A$ allowed by $\delta$, some point of $S$ has arrows to exactly the colour-0 special points in $A$ and receives an arrow from $r$.

*Proof.* (S1), (S2), (S5) and (S6) are proved as in Theorem 223.

(W1): a point $v\notin Z$ lies in $W$ iff the $k$ arrows from $S$ to $v$ and the $e$ arrows from the excluded special points to $v$ are absent.
- These are fair coins, except the arrows from special points to small points, which (X5) touches only through $r\to v$, and only when $v$ is small. A point of $W$ is small with probability $2^{-k}$, so with high probability no point of $W$ is small, and $|W|$ is binomial with mean $(1+o(1))\theta2^{-e}k$. Chernoff gives the bound.
- For a point $y$ outside $S$ that is not an excluded special point, the arrows from $y$ to the points outside $Z$ do not enter the definition of $W$. For $y\in P$ they are in the patterns, which are uniform given that the points are not small. So $y$ misses $W$ with probability $2^{-|W|}$, and $(n+|P|)2^{-(1+\varepsilon)k}\to0$.

With high probability no small point lies in $W$, so the small points that the proof uses have the colour 0. (W2): the arrows from the points of $W$ into $S$ and into $W$ are fair coins, except that a point's arrows into $S$ are part of its pattern; when $x_r=0$ the conditioning on not being forbidden only makes an arrow into $S$ more likely, so the bound below still holds. With $|W|=O(k)$ the failure probability is $O(k)2^{-k}+O(k)2^{-(1+\varepsilon)k}\to0$. The classes for each $A$ have expected size $\Theta(k)$. **Q.E.D.**

## Proof of the theorem

Take $Z$ with $D_Z$ and (S1) to (S6) (they exist with probability $1-o(1)$ by Lemmas 1 and 2, as in Theorem 223).

*1-types.*

- A point of $S$ has the colour 1 and sees only colour 0: it sees no point of $S$ or $P_1$ (X1) and none of $W$ (the definition of $W$). So it is $d_1$ (it sees a bulk point by (S1)).
- A point of $W$ has the colour 1 and sees $S$ (W2): $g_1$.
- A bulk or small point has the colour 0 and sees $W$ (W1): $g_0$.
- A special point has the type $t(p)$. A designated point sees no point of $S$ (X3), none of $W$ (it is excluded) and no special point of colour 1, so it is $e_0$.

So the points of type $e_0$ are exactly the designated points.

*The successors of $r$.*

- *Bulk points*: a bulk point that sees exactly the special points in $A$ sees $g_0$, $g_1$ (in $W$) and $d_1$ (in $S$). It sees $e_0$ iff $A$ contains a designated point, and it sees the 1-types $\operatorname{seen}(A)$. By (S1), every bulk 2-type occurs among the successors of $r$.
- *Small points*: a small successor is not forbidden, so its 2-type $s(\pi(v))$ is in $T$; by (S5) every $s(A)\in T$ occurs.
- *Points of $W$*, if $x_r=0$: such a point sees $S$, $W$ (W2) and bulk points, and the special points in its set $A$. By (W2) every 2-type $(1,\{g_0,g_1,d_1\}\cup\operatorname{seen}(A))$ occurs. If $x_r=1$, $r$ sees no point of $W$, by the definition of $W$.
- *Points of $S$*, if $r_S=1$: such a point sees bulk and small points ($g_0$) and the colour-0 special points it has arrows to. By (S6) every allowed 2-type occurs.
- *The witnesses*: $w_\sigma$ sees $g_0$; it sees $d_1$ iff $d_1\in X$; $g_1$ iff it is not excluded, by (W1) or by the definition of $W$, as it sees no special point of colour 1; and $e_0$ iff it sees a designated point, iff $e_0\in X$. So its 2-type is $\sigma$.

$r$ has no loop, does not see $z$, and has no other successors (X4). So the set of the 2-types of its successors is $T''(\Sigma)=T$ by (K1), and $r$ has the type $\tau$. Hence (a).

(b) follows exactly as in Theorem 223(b).

(c) *The frame $\mathcal F''_{\Sigma,\theta}$* is that of Theorem 224 for the configuration $Z$, with these changes:

- the clusters of the small points $N_A$ (by the set $A$ of special points seen) are as before;
- there are additional clusters $W_A$: the points of $W$ that see exactly the special points in $A$;
- the parts $S_I$ of $S$ are defined by the arrows to the colour-0 special points, restricted by $\delta$;
- the bulk clusters $V_{K,A,M}$ are sorted by the parts of $S$ they see, the special points they see, and the set $M$ of the classes $N_A$ and $W_A$ they miss.

Its arrows are those of the table of Theorem 224, with these additions:

- no part $S_I$ sends an arrow to a class $W_A$;
- a special point sends arrows into $W_A$ iff it is not excluded;
- a class $W_A$ sends arrows into every part $S_I$, to the special points in $A$, and to every class and every bulk cluster.

The classes $W_A$ have $\Theta(k)$ points, like the classes $N_A$, and the bulk is sorted by which of them it misses. So the proof of Theorem 224 applies. Every class $N_A$ sends arrows into every $W_{A'}$, and $V_{K,A,M}$ sends arrows into $W_A$ iff $W_A\notin M$. Genericity now ranges over the sets $M$ of classes $N_A$ and $W_A$, with $\omega'(W_A)=2^{-e-|P|}$. Being bulk (not in $W$) conditions the arrows from $S$ to a point only by a factor $1-2^{-k-e}$, so (P6) of Theorem 224 still holds. The only new random requirements are that the $O(k)$ points of $W$ see each part $S_I$ (failure $O(k)2^{-k/2^{|P_0|}}$) and each class $N_A$, and that the points of $W$, of the classes $N_A$ and $W_A$, and the special points that are not excluded see each class $W_A$. ($S$ and the excluded special points see no point of $W$, by definition.) With Lemma 1 this gives a partition with probability $1-o(1)$ along $n_k$; $r$ has the type $\tau$ on the frame by the p-morphism argument of Theorem 224(b). **Q.E.D.**

## Remarks

- **What it covers.** [`scripts/thm227_check.py`](../scripts/thm227_check.py) searches, for each normal form, for an admissible scheme with at most ten witnesses.
  - It finds schemes for **12,849** of the 65,761 normal forms, 9,964 of them with a window of ratio more than 2.
  - All 12,849 are open for Theorem 220. None is never realised by Theorems 220, 221 or 215, none is critical or a kernel type, and $\tau^*$ and $T_2$ are not among them.
  - **1,156** of them are covered neither by the frames in [depth-three-known-types.txt](../depth-three-known-types.txt) nor by Theorems 223 and 226. $\tau_1$ is one of them.
  - The table of [logic.md](../logic.md), section 7, then read 5,827 never realised, 34,918 realised by frames that are not absent, and 25,016 unclassified (the current counts are there).
- **Why it works.** In Theorem 223 a point of type $e_0$ is a point that misses $S$, $G$ and the special points of colour 1. There are about $\theta m_ek$ of them, and the bulk sees them unless that number is below $\log n$. Here the points that $S$ does not hit are coloured 1, and they are more than $\log n$, so everyone sees them, and no point outside $Z$ has the type $e_0$. The type $e_0$ comes only from designated special points, and the set $W$ is defined so that it avoids their successors. So a designated point costs only its one block of prescribed absent arrows $x\not\to S$, and its predecessors see $e_0$ through it (*corrected 12 December 2026, from the referee of chapter 14 of the monograph: it said "its one block of arrows into $S$" and "its successors"*).
- **A heuristic first counted 4,157 new types**, with a looser model of the witnesses; the exact criterion gives 1,156.
- **Other $p$.** Not worked out.

## Check

- [`scripts/thm227_check.py`](../scripts/thm227_check.py) (standard library; about 6 minutes with the schemes of Theorem 223 as a pickle):
  - the criterion over all normal forms, with the consistency checks above, and the count of new types;
  - for random schemes with at most three special points besides $r$, the frame $\mathcal F''_{\Sigma,\theta}$ built from its arrow table. The 3-type at $r$ computed on it is $\tau$ in all 102 frames small enough to build, and each has a central point.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with minor corrections (made): $g_0\in X$ for the witnesses; in part (c) the points that need arrows into the classes $W_A$, the arrows into $W_A$, and genericity over the classes $W_A$; admissibility simplified; a sentence on the small points in (W1). The referee checked the definitions, the configuration, Lemma 1 ($h=0$; $W$ adds no correlation), Lemma 2, the types of every kind of successor of $r$, the window, and part (c). With its own implementation of the definitions, all 6,203 scheme variants for 504 schemes agreed with the script. It reran the script and the table. It also ran a planted simulation, sampling exactly from the law given $D_Z$ with $k=12$ and $13$ and $n$ up to about $8.5\cdot10^5$, computing the type of $r$ from the raw arrows. In 40 random admissible schemes (all values of $r_S$, $x_r$, $z$, $\delta$) the type was exactly as predicted, and for $\tau_1$ it was exact whenever $|W|>\log n$. A control with $x_r=0$ gave the predicted, different set of 2-types.
- Checked by a third AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with minor corrections (made): in part (c) the points of $W$ must also see each class $N_A$, and $\theta>2^e$ is needed there; a clause on the arrows of $W$ into $S$ in (W2). With its own implementation of the definitions it agreed with the script on 6,573 admissible and 2,427 inadmissible scheme variants. It reran the script and the table and reproduced every count; it recomputed the windows by bisection (still 9,964 with ratio above 2). Its planted simulations, with $k=15$ and $n$ up to $4.5\cdot10^6$, gave exactly the predicted type of $r$ in 30 of 30 random schemes; at $k=13$ the misses all had $|W|<\log_2n$, a finite-size effect.
- *Lean: verified (a), (b) for δ ∈ {rand, none} (16 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S227.S227a`, `S227b`, `S227a_scheme`, `S227b_scheme`, `S227_tau1` (`Maths/Statements/S227.lean`, `Maths/Random/S227*.lean`), at p = 1/2, the limit only; τ₁ realised along all n. The conditioning on W in (W1) is essential. **Not verified:** (c) (the frames, so ¬τ̂ ∉ Λ), δ = all, the count. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified (c) for δ ∈ {rand, none} (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S227C.S227c`, `S227c_scheme`, `S227c_tau1` (`Maths/Statements/S227C.lean`, `Maths/Random/S227C*.lean`), at p = 1/2, limit only: for a scheme with (K1), $\theta>2^{e}$, (K2) and generic $\theta$, one finite frame has a partition with probability tending to $1$ along $\lceil\theta k2^{k}\rceil$, has a central point and realises $\tau$ at $r$, so $\neg\hat\tau\notin\Lambda$; instances $\tau_1$ and four more schemes. **Not verified:** $\delta=\mathrm{all}$ in (a), (b), (c), the colour-exchanged type in (c), the count of 12,849. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: verified for δ = all (22 December 2026, update)*, `Modal.S227D.S227Da_scheme`, `S227Db_scheme`, `S227Dc_scheme`, `S227D_exAll` (`Maths/Statements/S227D.lean`, `Maths/Random/S227D*.lean`): (a), (b) and (c) for schemes with $\delta=\mathrm{all}$, so with the earlier files for all three values of $\delta$, at p = 1/2, limit only; an example scheme with $\delta=\mathrm{all}$ (built in Lean; the text names none). The restriction "only rand if $r_S=0$" is not needed. Not verified: the colour-exchanged type in (c), the count of 12,849. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
