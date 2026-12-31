# Theorem 245: The two-block realisation criterion with a small pool: the bulk points that miss $G$ form a forced class

*New (29 December 2026): family (i) of [depth3-small-pool-scoping.md](../depth3-small-pool-scoping.md), with the changes its referee listed. It had no earlier name. Range of $p$: p = 1/2. [Theorem 240](240-a-two-block-realisation-criterion.md) on the other side of $\theta q=1$. Its schemes may be the extended schemes of [Theorem 242](242-the-two-block-criterion-with-self-designation.md). The pool $G$ is not made large: it has about $\theta q\log n<\log n$ points. So about $n^{1-\theta q}$ bulk points miss it, and their 2-types become one more forced class in (K1). In exchange there is no pool tail. Proof by an AI session, refereed by an independent AI session (section at the end; three wording points applied), not reviewed by a person. [Index and notation](README.md).*

Notation as in Theorems 223, 227 and 240: $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows (loops included) independently with probability $\frac12$; logarithms are to base 2 unless written $\ln$; 1-types $g_0=(0,\{0,1\})$, $g_1=(1,\{0,1\})$, $d_1=(1,\{0\})$, $e_0=(0,\{0\})$; 2-types $(c,X)$; 3-types $\tau=(c,T)$; $n=\theta k2^k$, $u=\theta k$. The following are those of [Theorem 240](240-a-two-block-realisation-criterion.md), with the extended schemes and the loop of Theorem 242 allowed:

- schemes $\Sigma=(\rho_S,\rho_G,z,\ell,W)$ and admissibility;
- the special points $P$ ($|P|=s$), $P_0$, $P_1$, the designated points and the 1-types $t(p)$;
- $\operatorname{seen}(A)$, the small 2-types $s(A)$, the $G$-types $\gamma(A)$ and the $S$-types $\sigma_S(I)$;
- the numbers $\lambda,q_D,L_D,w_G$ and $q$ (the *pool fraction*), the blocks $b_p$ and the costs $c_p$;
- the 2-types $T_2(\Sigma)$;
- the overlap patterns $\mu$ with $C(\mu)$, $\lambda_2(\mu)$ and $\Psi(\mu,\theta)=\log(e\theta)-\theta\lambda_2(\mu)/\ln2-C(\mu)$.

## The forced classes

For $A\subseteq P$ let the *forced class* of $A$ be
$$\varphi(A)=(0,\{g_0,d_1\}\cup\operatorname{seen}(A)),$$
the 2-type of a bulk point with profile $A$ that has no arrow into $G$. If $\operatorname{seen}(A)\ni g_1$ it is the bulk 2-type $(0,\{g_0,g_1,d_1\}\cup\operatorname{seen}(A))$ of $A$. Otherwise it is a new 2-type: $(0,\{g_0,d_1\})$, or $(0,\{g_0,d_1,e_0\})$ when $A$ contains a designated point, together with $g_0$ or $d_1$ alone if they are in $\operatorname{seen}(A)$. Put
$$T_2^\flat(\Sigma)=T_2(\Sigma)\cup\{\varphi(A):A\subseteq P\}.$$

**Theorem 245.** Let $\tau=(c,T)$ and let $\Sigma$ be an admissible scheme for $\tau$ (an extended scheme of Theorem 242 allowed) with

- (K1♭) $T_2^\flat(\Sigma)=T$;
- (K2♭) at $\theta$: $\theta q<1$, and $\Psi(\mu,\theta)>0$ for every pattern $\mu$.

(a) *Random frames.* Along $n_k=\lceil\theta k2^k\rceil$, the probability that $\mathcal G_{n_k}$ realises $\tau$ tends to $1$. So $\neg\hat\tau\notin ML^{as}$. The set of $\theta$ with (K2♭) is an open interval. Suppose it contains $[\theta_1,\theta_2]$ with $\theta_2>2\theta_1$. Then the probability that $\mathcal G_n$ realises $\tau$ tends to 1 along all $n$, and $\neg\hat\tau$ is in none of the logics $ML^d$, $ML^{as}_A$ ($A$ infinite).

(b) *Counts.* (K1♭) and (K2♭) hold, with an exact certificate at a rational $\theta$, for **6,415** of the 65,761 normal forms:

- 5,908 of them were already realised (4,748 by Theorem 223, 36 by 227, 56 by 240, 263 by 241, 779 by 242 to 244, 26 by known frames);
- **507** were unclassified: all of pattern (A), all among the 1,819 targets of the scoping. Since these 507 are new, the table of [logic.md](../logic.md), section 7, moves from 22,162 / 40,269 / 3,330 to 22,162 / **40,776** / **2,823**;
- for **433** of the 507 the certified window has ratio more than 2, so they are realised at all sizes.

(c) *Frames that are not absent.* For generic $\theta$ with (K2♭) (genericity as in Theorem 240; all but finitely many $\theta$), the frame $\mathcal F_{\Sigma,\theta}$ of Theorem 240(c) has a partition with probability tending to 1 along $n_k$. That frame is read off at this $\theta$, with the loop of Theorem 242 in its arrow table if the scheme has one, and now with points $v_{K,A,M}$ for sets $M$ that contain every class $G_A$. So the frame is not absent, and under the valuation $V$ of Theorem 240 it realises $\tau$ at $r$. So $\neg\hat\tau\notin\Lambda$, and none of the 507 is a counterexample to the finite frame property.

The same holds for the type with the colours exchanged.

*Example.* Let $X=(0,\{g_0,g_1,d_1\})$, $X^e=(0,\{g_0,g_1,d_1,e_0\})$, $\varphi_0=(0,\{g_0,d_1\})$, $\varphi_0^e=(0,\{g_0,d_1,e_0\})$ and
$$\tau_\flat=\big(1,\{X,X^e,\varphi_0,\varphi_0^e,(1,\{g_0,d_1,e_0\}),(1,\{g_0\})\}\big),$$
the smallest of the 507 (one of the two with three special points). Take $\rho_S=\mathrm{part}$, $\rho_G=\mathrm{excl}$, $z=1$, $\ell=0$, $W=\{(1,\{g_0,d_1,e_0\})\}$. The special points are:

- $r$: colour 1, arrows into $S$, so $t(r)=g_1$, $b_r=1$, $c_r=1+L_D$;
- the witness $w$: colour 1, arrows into $S$, excluded; it sees $z$, so $t(w)=g_1$ and $c_w=1$;
- $z$: designated, $t(z)=e_0$, $c_z=1$.

So $P_0=\{z\}$ and $\operatorname{seen}(A)\subseteq\{g_1,e_0\}$. The numbers:

- The bulk 2-types are $X,X^e$. The forced classes are $X,X^e$ (if $A\ni r$ or $A\ni w$), $\varphi_0$ ($A=\emptyset$) and $\varphi_0^e$ ($A=\{z\}$).
- No small 2-type ($(0,\{g_0,g_1\})$, $(0,\{g_0,g_1,e_0\})$) is in $T$, so $\lambda=\frac12$.
- The $S$-types are $(1,\{g_0\})\in T$ and $(1,\{g_0,e_0\})\notin T$, so $q_D=\frac34$, $L_D=\log\frac43$.
- $q=2^{-2}\cdot\frac12=\frac18$.
- (K1♭) holds: $T_2^\flat=\{X,X^e,\varphi_0,\varphi_0^e,(1,\{g_0\}),(1,\{g_0,d_1,e_0\})\}=T$.

Every $A$ is bad, so $\lambda_2(\mu)=\frac12$ if $\mu(r)=r$ and $\frac14$ otherwise; $C(\mu)=L_D$ or 0. The binding pattern is the identity:
$$\log(e\theta)-\frac{\theta}{2\ln2}-\log\tfrac43>0 .$$
Its maximum is at $\theta=2$, with value $1-\log\frac43=\log\frac32\approx0.585$, and there $\theta q=\frac14$. The condition holds exactly for $0.694<\theta<4.378$, all inside $\theta<8=1/q$. The window has ratio $6.3>2$, so $\tau_\flat$ is realised at all sizes. Theorem 240 needs $\theta>8$, where the left side is negative. Theorem 241 at $\theta=2$ pays the tail $\tau(\frac14)=(\ln4-\frac34)/\ln2\approx0.918>0.585$. The three-block upper bound is also $\log\frac32$ (regime $|G|=\eta\log n$, one $E$-point), so the small pool attains the heuristic upper bound here.

## The configuration and the first moment

The configuration $Z=(S,P)$ is that of Theorem 240 (with Theorem 242's loop prescribed by (Y4) for an extended scheme). So are the profile $A(v)$, the set
$$G=\{v\in U(S):\ \text{no excluded special point has an arrow to }v,\ \text{and if }r\to v\text{ then }\gamma(A(v))\in T\},$$
the valuation (true exactly on $S\cup G\cup P_1$), the event $D_Z$ ((Y1) to (Y5)), $P(D_Z)$, $Y$ (the number of configurations with $D_Z$), and
$$\log E[Y]=k\,\Psi(\mathrm{id},\theta)+O(\log k)\to\infty .$$
None of these involves $q$ or the size of $G$ (Theorem 240, "The configuration"; Theorem 242, "The configuration" for the loop, which changes neither $a_0$ nor $P(D_Z)$).

## Lemma 1: the second moment (unchanged)

**Lemma 1.** Under (K2♭), $E[Y^2]\le(1+o(1))E[Y]^2$ along $n_k$.

*Proof.* This is Lemma 1 of Theorem 240, word for word. Its hypothesis (K2) is used only through "$\Psi(\mu,\theta)>0$ for every pattern $\mu$", which is part of (K2♭). The inequality $\theta q>1$ is never used. Step by step:

- *Reduction to $R(Z,Z')$ and the shared-coins inequality.* These concern $D_Z\cap D_{Z'}$, that is (Y1) to (Y5) of both configurations. Neither event involves $G$.
- *The outside points.* These use only (Y5), with $q_0=2^{-k}\lambda$ and $q_v=2^{-|S\cup S'|}\lambda_2$. Being forbidden depends on $v\not\to S$, $r\to v$ and $A(v)$, not on $G$.
- *The overlap, bound (1).* This uses (Y1) to (Y4) and $q_D\ge\frac12$.
- *Small overlaps.* These need $u=\theta k\to\infty$ and constants that depend on $s$ only. That holds for every fixed $\theta>0$.
- *Large overlaps.* These use $\log n=k+O(\log k)$ and the count of the shapes $(K,J,F,X,\mu)$, and give the exponent $\Psi(\pi)$.
- *Reduction to patterns.* The three inequalities ($\lambda_2(\pi)\le2^l\lambda_2(\tilde\mu)$; $C(X\cup\operatorname{dom}\mu)\le C(\tilde\mu)+u_X$; each unpaired role of $X$ forces a point of $F$) are combinatorial facts about the scheme.
- *Conclusion.* It needs $\Psi(\tilde\mu,\theta)>0$ for every pattern.

The loop of an extended scheme lies inside $P$ and is fixed by (Y4), like every other arrow among $P$ (Theorem 242, proof). **Q.E.D.**

The certificate does not use $\theta q>1$ either: it checks $\Psi>0$ on the reduced pattern table of `thm240_check.pattern_table` and replaces the test $\theta q>1$ by $\theta q<1$ (Check).

## Lemma 2♭: the structure given $D_Z$

Given $D_Z$, the law is the one described before Lemma 2 of Theorem 240:

- the prescribed arrows are fixed;
- for $x\in S$, the pair ($r\to x$, the arrows from $x$ to $P_0$) is uniform on the allowed pairs, independently over $x$;
- the *pattern* of a point $v\notin Z$ (its arrows into $S\cup P$ and from $P$ to $v$) is uniform on the patterns that are not forbidden, independently over $v$;
- every other arrow is a fair coin, independent of these. In particular the arrows from $S$ to points outside $Z$, the arrows between two points outside $Z$, and the loops at points outside $Z$ are fair coins.

A point $v\notin Z$ is *bulk* if it has an arrow into $S$ and $v\notin G$. Fix $\varepsilon>0$ with $(1+\varepsilon)\theta q<1$.

**Lemma 2♭.** Given $D_Z$, with probability $1-o(1)$ uniformly in $Z$:

- (S1) every point has an arrow to a bulk point;
- (S1♭) for every $A\subseteq P$, some bulk point outside $U(S)$ with profile $A$ receives an arrow from $r$ and has an arrow into $G$, and some bulk point outside $U(S)$ with profile $A$ receives an arrow from $r$ and has **no** arrow into $G$;
- (S2) at most $2u$ points outside $Z$ are small, and none of them lies in $U(S)$;
- (W1♭) $(1-\varepsilon)\theta qk\le|G|\le(1+\varepsilon)\theta qk$, and every small point, every point of $G$ and every witness that is not excluded has an arrow into $G$ (and $r$, when it is not excluded, by (W2));
- (W2), (S5), (S6) as in Lemma 2 of Theorem 240.

Compared with Theorem 240:

- (W1) there said $|G|>(1+\varepsilon)k$ and that *every* point other than the points of $S$ and the excluded special points sees $G$. Here the bulk points are exempt: about $n^{1-\theta q}$ of them miss $G$.
- (S1) there gave, for every $A$, a bulk successor of $r$ with profile $A$, which saw $G$ by (W1). Here (S1♭) asks for one that sees $G$ and one that does not.

*Proof.* (S1), (S2), (S5), (S6) as in Theorem 240: their proofs do not involve $G$.

*The size of $G$.* As in the proof of (W1) of Theorem 240, $v\notin Z$ lies in $G$ with probability $(1+o(1))2^{-k}q$, independently over $v$. (A point that is not small has a uniform pattern. The $k$ arrows from $S$ to $v$ are fair coins independent of the pattern. $v\in G$ iff they are all absent and the pool condition on the pattern holds, which has probability $q$. Small points contribute $O(2^{-2k})$.) So $|G|$ is binomial with mean $(1+o(1))\theta qk$. By Chernoff, both bounds of (W1♭) fail with probability at most $2e^{-\varepsilon^2\theta qk/4}$ for large $k$.

*Arrows into $G$ (W1♭).* Let $y$ be a small point, a point of $G$, or a witness that is not excluded. The arrows from $y$ to the points of $G$ are fair coins given $G$ and given whether $y$ is small:

- for $y\notin P$ they are arrows between two points outside $Z$ (for $y\in G$, the loop at $y$ among them). They are in no pattern and are not arrows from $S$;
- for a special $y$ that is not excluded, they lie in the patterns of the points $v\in G$. The coordinate $y\to v$ ($y\ne r$) of a pattern never enters (Y5) or the definition of $G$, which uses only the arrows from $S$, from the excluded special points and from $r$; so it is a fair coin for every $v$, small or not.

So $y$ misses $G$ with probability $2^{-|G|}\le2^{-(1-\varepsilon)\theta qk}$. On (S2) and the bound on $|G|$ there are at most $2u+(1+\varepsilon)\theta qk+s=O(k)$ such $y$. The union bound gives $O(k\,2^{-(1-\varepsilon)\theta qk})=O(k\,n^{-(1-\varepsilon)\theta q+o(1)})\to0$, since $\theta q>0$ is fixed. If $r$ is not excluded ($\rho_G=\mathrm{part}$), it has arrows into $G$ by (W2).

*(W2).* The proof of Theorem 240 applies. The arrows from a point of $G$ into $S$ are part of its uniform pattern. Its arrows into $G$ are covered by (W1♭). For good $A$, the class $\{v\in G:A(v)=A,\ r\to v\}$ has expected size $(1+o(1))\theta k2^{-s-e'-1}=\Theta(k)$, and Chernoff applies. This uses only $\theta>0$.

*(S1♭).* Condition on the patterns of all points outside $Z$ and on all arrows from $S$. These determine which points are small, $U(S)$, the profiles, the arrows from $r$ and $G$. Given $D_Z$, the patterns are independent over the points, and the arrows from $S$ to points outside $Z$ are fair coins independent of them.

Let $B_A$ be the set of points $v\notin Z\cup U(S)$ that have an arrow into $S$, have profile $A$ and receive an arrow from $r$. Before this conditioning, each $v\notin Z$ lies in $B_A$ independently, with probability at least $(1-2^{-k})^22^{-s-1}$, so $|B_A|\ge n2^{-s-3}$ with probability $1-e^{-\Omega(n)}$; given the conditioning, on this event, the following holds. The points of $B_A$ are bulk (outside $U(S)$, hence outside $G$).

For $v\in B_A$ the arrows from $v$ to the points of $G$ are arrows between two points outside $Z$ ($v\notin G$). They are fair coins independent of the conditioning, and independent over $v$. So the number of points of $B_A$ without an arrow into $G$ is binomial, with mean
$$|B_A|\,2^{-|G|}\ge n2^{-s-3}\,2^{-(1+\varepsilon)\theta qk}=n^{1-(1+\varepsilon)\theta q-o(1)}\to\infty .$$
It is 0 with probability at most $\exp(-n^{c})$ for any $c<1-(1+\varepsilon)\theta q$. The number with an arrow into $G$ is binomial with mean at least $n2^{-s-4}$. A union over the $2^s$ sets $A$ finishes the proof. All bounds depend on $Z$ only through its scheme. **Q.E.D.**

So the events about $G$ enter only as conditional probabilities given $D_Z$, uniform in $Z$, as the scoping's referee noted (W1 there). No joint event for two pools is needed, because $Y^*\le Y$ below.

## Proof of (a)

Let $Y^*$ count the configurations with $D_Z$ and the events of Lemma 2♭. By Lemma 2♭, $E[Y^*]=(1-o(1))E[Y]$, and $E[Y^{*2}]\le E[Y^2]$ since $Y^*\le Y$. So by Lemma 1, $P(Y^*>0)\ge E[Y^*]^2/E[Y^{*2}]\to1$. Take such a $Z$ and the valuation true exactly on $S\cup G\cup P_1$.

*1-types.* These are the same as in Theorem 240; only the reasons for the bulk and small points change.

- A point of $S$ has colour 1. It sees no point of $S\cup P_1$ (Y1) and none of $G\subseteq U(S)$, and it sees a bulk point (S1). So its 1-type is $d_1$.
- A point of $G$ has colour 1. It sees $S$ and $G$ ((W2), (W1♭)) and a bulk point (S1). So its 1-type is $g_1$.
- A bulk point has colour 0, sees $S$ (colour 1) and a bulk point (S1). So its 1-type is $g_0$, **whether or not it sees $G$**.
- A small point has colour 0, sees $G$ (W1♭) and a bulk point (S1). So its 1-type is $g_0$.
- A special point $p$ has the 1-type $t(p)$, as in Theorem 240. It sees colour 1 iff one of the following holds:
  - it sees $S$ ((Y2), (Y3) with (S6));
  - it is not excluded, so it sees $G$ ((W1♭), and (W2) for $r$); an excluded point sees no point of $G$, by the definition of $G$;
  - it sees a special point of colour 1 (Y4).

  A designated point, also one with the loop of Theorem 242, sees only points of colour 0, so its 1-type is $e_0$.

So the 1-types are $d_1$ on $S$, $g_1$ on $G$, $g_0$ on every other point outside $Z$, and $t(p)$ on $P$. The points of type $e_0$ are exactly the designated points. No new point of type $e_0$ appears: a point of colour 0 without arrows into $S$ is small, and every small point sees $G$.

*The successors of $r$.*

- *Bulk points.* A bulk point with profile $A$ sees:
  - $S$, giving $d_1$;
  - a bulk point, giving $g_0$;
  - the special points of $A$, giving $\operatorname{seen}(A)$;
  - possibly small points ($g_0$) and points of $G$ ($g_1$);
  - no other point, since all 1-types are listed above.

  So its 2-type is the bulk 2-type of $A$ if it has an arrow into $G$, and the forced class $\varphi(A)$ otherwise. By (S1♭) both occur for every $A$. Bulk successors of $r$ inside $U(S)$ are bulk points too, with one of these two 2-types.
- *Small points, points of $G$, points of $S$, the witnesses, and $r$ itself if $\ell=1$.* As in Theorem 240: the 2-types $s(A)\in T$, $\gamma(A)\in T$ (if $\rho_G=\mathrm{part}$), $\sigma_S(I)\in T$ (if $\rho_S=\mathrm{part}$), $\sigma$ for $w_\sigma$, and the loop type. All of them occur, by (S5), (W2) and (S6). Those arguments use only the 1-types above, (Y1) to (Y5), and the fact that small points, points of $G$ and non-excluded special points see $G$, which (W1♭) gives. For an extended scheme, the witness clause counts the loop (Theorem 242, proof).

$r$ does not see $z$. So the set of the 2-types of the successors of $r$ is $T_2^\flat(\Sigma)$, which is $T$ by (K1♭). So $r$ has the type $\tau$, which proves the first claim of (a).

*The interval and all sizes.* $\theta\mapsto\Psi(\mu,\theta)$ is concave in $\ln\theta$, so $\min_\mu\Psi$ is too. So $\{\theta:\min_\mu\Psi(\mu,\theta)>0\}$ is an open interval, and so is its intersection with $(0,1/q)$. Let $[\theta_1,\theta_2]\subset(0,1/q)$ with $\theta_2>2\theta_1$ satisfy (K2♭). Choose $\varepsilon$ with $(1+\varepsilon)\theta_2q<1$. Every $o(1)$ above (Lemma 1, Lemma 2♭, Chernoff) is then uniform for $\theta\in[\theta_1,\theta_2]$, and the rest is Theorem 223(b). **Q.E.D.**

## Part (c): the frames

The weights $w_I$, $\omega(N_A)$, $\omega(G_A)$ (with $\sum_A\omega(G_A)=q$), the numbers $\delta(K,M)$, genericity, the frame $\mathcal F_{\Sigma,\theta}$ (its points and arrow table), the valuation $V$ and the clusters are exactly those of Theorem 240(c). The loop of Theorem 242 goes into the row of the special points for an extended scheme. Two things change.

1. **Theorem 240's parenthetical remark is dropped.** That remark said that every $v_{K,A,M}$ sees some class $\gamma$, because no allowed $M$ contains all of them. Now $\theta q<1$. For $K$ the set of all parts and $M_G$ the set of all classes $G_A$, $\delta(K,M_G)=\theta\sum_A\omega(G_A)=\theta q<1$, so the points $v_{K,A,M}$ with $M\supseteq M_G$ exist; for every $A$, at least $v_{K,A,M_G}$ does.
2. **What these points see.** Such a point sees:
   - the parts $j_I$ for $I\in K$ (1-type $d_1$);
   - the special points of $A$;
   - the classes $\nu$ not in $M$ ($g_0$);
   - every $v$ ($g_0$);
   - no $\gamma$.

   It has the 1-type $g_0$ (it sees $j_I$, of colour 1, since $K\ne\emptyset$, and the points $v$, of colour 0), and the 2-type $\varphi(A)$. In the random frame these are the clusters $V_{K,A,M}$ of bulk points that miss $G$.

*Lemma A* (on $D_Z\cap H_Z$ the clusters form an $\mathcal F_{\Sigma,\theta}$-partition) holds with the same proof. Its row for $V_{K,A,M}$ ("into $S_I$, $P$, $N$, $G$ by definition; into $V$ (P6)") never used that $M$ misses a class $\gamma$, and the covering uses (P5) for every $M$.

Here $H_Z$ is the event (P1)–(P6) of the proof of Theorem 240(c), with the properties of Lemma 2♭ in place of those of Lemma 2 (so not (W1), which fails at $\theta q<1$).

*Lemma B* ($P(H_Z\mid D_Z)\to1$ uniformly in $Z$, for generic $\theta$) holds with the same proof, with Lemma 2♭ in place of Lemma 2. It uses only facts that hold for every fixed $\theta>0$:

- each cluster $S_I$, $N_A$, $G_A$ has $\Theta(k)$ points: (P1), (P2), with $|G_A|=(1\pm\varepsilon)\theta\omega(G_A)k$ and $\theta\omega(G_A)\ge\theta q2^{-s-1}>0$ (for $\rho_G=\mathrm{part}$ a class with $\gamma(A)\notin T$ has $\omega(G_A)=2^{-s}q/(1+w_G)$; corrected 30 December 2026, the bound $\theta q2^{-s}$ held only for $\rho_G=\mathrm{excl}$);
- the requirements of (P3) fail with probability $2^{-\Theta(k)}$ each, for $O(k)$ points;
- for $v\notin Z$ with an arrow into $S$, $P(v\in V_{K,A,M}\setminus U(S))=2^{-k\delta(K,M)\pm\eta k}$, for every $M$, also those that contain every $G_A$: (P5);
- the genericity gap $|\delta-1|\ge4\eta$ gives at least $n^\eta$ points in every cluster with $\delta<1$ (in particular the forced clusters $V_{K,A,M}$, $M\supseteq M_G$, $\delta=\theta q+\sum_{I\notin K}w_I+\theta\sum_{N\in M}\omega(N)$) and none in a cluster with $\delta>1$, also among the $O(k)$ bulk points inside $U(S)$;
- (P6), every point having an arrow into every non-empty $V_{K,A,M}$, has failure probability $n\cdot\#\{(K,A,M)\}\cdot(\frac12+o(1))^{n^\eta}$.

Genericity excludes finitely many $\theta$, as in Theorem 240: $\delta(K,M)=1$ fixes $\theta$ when $M\ne\emptyset$, and for $M=\emptyset$, $\delta=\sum_{I\notin K}w_I<1$ since every $w_I>0$.

*The small-$\theta q$ end.* The certified $\theta q$ go down to $0.031$. Nothing in the argument depends on the size of $\theta q$ beyond $\theta q>0$. But the constants do:

- the classes $G_A$ have $\theta\omega(G_A)k$ points, which for $\theta q=0.031$ and 11 special points is of order $10^{-5}k$;
- the rate $k\,n^{-\theta q}$ of (W1♭) is about $k2^{-0.03k}$.

So the asymptotic statements are proved, but they say nothing about sizes of practical interest. This is not a gap in the proof.

*Proof of (c).* Let $Y^{**}$ count the configurations with $D_Z$, the events of Lemma 2♭ and $H_Z$. By Lemmas 2♭ and B, $E[Y^{**}]=(1-o(1))E[Y]$, and by Lemma 1, $P(Y^{**}>0)\to1$ along $n_k$. By Lemma A such a frame has an $\mathcal F_{\Sigma,\theta}$-partition, so $\mathcal F_{\Sigma,\theta}$ is not absent. The valuation of the proof of (a) is the preimage of $V$ under the onto p-morphism of Lemma A, so $r$ has the type $\tau$ in $\mathcal F_{\Sigma,\theta}$ ([Theorem 224](224-frames-for-the-realisation-criterion.md)(b)).

The same can be read directly from the table. The successors of $r$ have these 2-types:

- the $j_I$ with $\sigma_S(I)\in T$: $\sigma_S(I)$;
- the $\nu_A$ with $s(A)\in T$: $s(A)$;
- the $\gamma_A$ with $\gamma(A)\in T$ (if $\rho_G=\mathrm{part}$): $\gamma(A)$;
- the witnesses: their $\sigma$;
- $r$, if $\ell=1$: the loop type;
- the $v_{K,A,M}$: the bulk 2-type of $A$ if $M$ misses some $\gamma$ ($M=\emptyset$ is allowed), and $\varphi(A)$ if $M\supseteq M_G$ (allowed since $\theta q<1$).

That is $T_2^\flat(\Sigma)=T$. The frame has the central point $v_{K,P,\emptyset}$ with $K$ all parts. $\neg\hat\tau$ is refuted at $r$, so $\neg\hat\tau\notin\Lambda$. **Q.E.D.**

## Remarks

- **What it covers** (from [`scripts/thm245_check.py`](../scripts/thm245_check.py), 29 December 2026). (The closure is a search heuristic, not a hypothesis of the theorem; it misses schemes that the theorem allows, see the remark on the exhaustive witness search below.)
  - **6,415** normal forms pass. **507** of them are new: all of pattern (A), all among the 1,340 targets of the scoping with a closing scheme of Theorem 240, 494 with the maximum of the three-block bound in its class "small" and 13 in "$\mu<1$". **433** of them are realised at all sizes.
  - Margins ($\max_\theta\min_\mu\Psi$): 0.0135 to 1.329 bits per $k$, median 0.415. The smallest certified value is 0.01346.
  - $\theta q$ at the certified $\theta$: 0.031 to 0.462, median 0.099. No optimum is at the edge $\theta q\to1$, and every window lies in $\theta q<0.654$, so the constraint $\theta q<1$ never binds for these types.
  - The schemes have 3 to 11 special points. Self-designation (Theorem 242) is used in 30, $\rho_S=\mathrm{part}$ in 466, $\rho_G=\mathrm{excl}$ in 478, $z$ in 259, a loop at $r$ in none.
  - Against the three-block upper bound $E_{\rm up}$: no value above it, and equal for 128.

  These are exactly the scoping's numbers.
- **The trade with Theorems 240 and 241.** Theorem 240 needs the pool to be typical and large ($\theta q>1$). Theorem 241 makes it large by a large deviation, at the price $\tau(\theta q)$ per $k$. One of them is needed (a pool of at least $\log n$ points, at its typical size or by a large deviation) when some forced class $\varphi(A)$ without $g_1$ is not in $T$: then no bulk point may miss $G$. When all the forced classes are in $T$, the pool may stay at its typical size $\theta q\log n<\log n$ at no cost. Then the excluded witnesses, each of which halves $q$, cost nothing either: they only move the upper end $1/q$ of the range of $\theta$, which never binds here. In Theorems 240 to 244, the 2-types $(0,\{g_0,d_1\}\cup\ldots)$ without $g_1$ needed excluded witnesses, which shrank the pool. Here they are forced classes and need no witness at all.
- **Why this configuration attains the heuristic upper bound for many types.** For 128 of the 507, the value equals the heuristic three-block upper bound (in floating point). For 493 of the 1,173 critical types, the same configuration (with the floating-point value 0) attains the bound (scoping, section 7). So a parametrised critical theorem could be built on this configuration, with no pool tail. Not attempted here.
- **What is left.** Of the 1,819 targets of the scoping, 1,312 remain unclassified:
  - the 738 of the class "large", whose bound is attained with $|G|\ge\log n$;
  - all 477 of pattern (B) and the 2 of pattern (A) without a closing scheme;
  - 48 of the class "small", 7 of "$\mu<1$" and 40 of "$\mu\ge1$" whose scheme here closes at a value $\le0$ or does not close (scoping, sections 3 and 5).

  The 55 types of its family (ii) with v223 > 0 are the next candidate (scoping, section 8). (*Added 30 December 2026:* of the other unclassified types, the 336 heuristic nevers are proved never by [Theorem 246](246-the-three-block-first-moment-without-a-forced-block.md), with a bound that holds for every size of $G$, including the small pool here; the table of [logic.md](../logic.md), section 7, reads 22,498 / 40,776 / 2,487. *Added 30 December 2026, later:* this configuration at margin 0 is [Theorem 247](247-the-two-block-criterion-at-margin-zero.md): 602 of the critical types and 50 open ones realised in windows around $\theta^*k2^k$, by frames that are not absent; the table reads 22,498 / 41,428 / 1,835.)
- **Other $p$.** Not worked out.
- **The exhaustive witness search** (*added 31 December 2026; by an AI session, refereed by one AI session, not reviewed by a person*). The hypotheses allow any witness set $W\subseteq T$ of 2-types containing $g_0$; the closure search above is only how the script looks for one, and it misses schemes. The exhaustive search over all $W$ ([depth3-witness-search.md](../depth3-witness-search.md), script [`scripts/depth3_witness_search.py`](../scripts/depth3_witness_search.py)), with this theorem's own criterion and exact certificates, finds **17** more normal forms that satisfy (K1♭) and (K2♭), among the 1,835 types left unclassified after Theorem 247: all open types of pattern (A), all 17 with a certified window of all sizes; smallest certified margin 0.415 bits per $k$. 13 of them are attributed to this theorem (and pass no other). In the table of [logic.md](../logic.md), section 7, these types are counted in a row of their own, "by the witness search" (765 in all), each under the first of Theorems 240, 241, 242, 243, 244, 245, 247 that it passes. The theorem and its proof are unchanged.

## Check

- [`scripts/thm245_check.py`](../scripts/thm245_check.py) (standard library, 2 processes). On 29 December 2026 it took 183 s from scratch, 156 s of them the criterion over all normal forms, and 36 s with `--reuse`. It needs the caches of `depth3_small_pool.py` (those of `depth3_g1_upper.py` and `thm241_check.py` to `thm244_check.py`). It imports the closure search and the builder with the added forced class from `depth3_small_pool.py`, and the pattern table, the certificate and the frames from `thm240_check.py`.
  - **The criterion.** It runs over all 65,761 normal forms, deciding (K2♭) exactly at a rational $\theta$: $\theta q<1$, and $1+\ln\theta-\theta\lambda_2-C\ln2>0$ for every point of the reduced pattern table, with rational bounds for the logarithms. It finds 6,415 passing, none positive in floating point without a certificate, and the counts of (b) (asserted: 507 new, 433 at all sizes, all among the targets).
  - **Controls.** None of the following passes:
    - the types proved never: Theorem 220 (3,840), 221 (2,048), 236 (8,192), 239 (11,086), the kernel types, $\tau^*$, $\upsilon_1$;
    - the 1,173 critical types;
    - the 11,422 heuristic never types of the three-block scoping (which contain the 11,086 of Theorem 239 and the 336 heuristic never types outside it).

    No new type has a value above $E_{\rm up}$. Theorem 239's exact criterion was run on the 507 new types. None of them lies in its scope, so this control is empty here. It would only matter if one did.
  - **The text.** Every one of the 6,415 passing schemes is recomputed from the text of this statement, independently of the builder: the special points, designation with Theorem 242's self-designation, the 1-types, the witnesses' 2-types, $T_2^\flat(\Sigma)$, $\lambda$, $q$ and $q_D$. All agree, with $T_2^\flat=T$ and $\theta q<1$ at the certified $\theta$. For all 507 new types:
    - the forced classes lie in $T$;
    - the certificate and the all-sizes pair are recomputed from scratch.
  - **The pattern reduction against brute force.** The check runs over all partial injections $\mu$, with $\lambda_2$ computed by enumerating the arrows from an outside point. It covers all 67 new types with at most 5 special points and 150 earlier types, 18 s in all. The reduced table dominates every brute-force pattern, and every Pareto point of it is attained. All 67 new types are also certified with the brute-force table.
  - **Frames.** For all 507 new types, the 3-type at $r$ on $\mathcal F_{\Sigma,\theta}$ at the certified $\theta$ is $\tau$. It is computed from the arrow table (`thm240_check.type_at_r_compressed`; its bulk points that miss every class $G_A$ exist exactly when $\theta q<1$). As a control, at $\theta=2/q$, where no bulk point misses every $G_A$, the type at $r$ is different for all 507.
  - **Frames built in full.** The two new types with 3 special points ($\tau_\flat$ and its sibling with the witness $(1,\{g_0,d_1\})$) were built in full at the certified generic $\theta=15031/3437$, near the top of the window ($\theta q=0.547$). Each has 109,805 points, 109,784 of them bulk, 80 of which miss every class $G_A$. In both, $\tau$ is at $r$ and there is a central point. The frames with 4 special points have more than $4\cdot10^9$ points even near the top of their windows (where they are smallest), and the frames at the certified $\theta=2$ of $\tau_\flat$ about $8.5\cdot10^5$, so no other frame was built.
  - **The example** $\tau_\flat$ is reproduced: $\lambda=\frac12$, $q=\frac18$, $q_D=\frac34$, value $\log\frac32$ at $\theta=2$, window $(0.694,4.378)$.
- **Differences from the scoping.** None. At least 12 of the 507 types share the smallest margin, 0.013464 bits at $\theta=2221265/701008$, with 6 to 9 special points and $q$ from $\frac1{64}$ to $\frac{15}{256}$; the scoping's referee described one of them (6 special points, $q=\frac1{16}$, $\theta q=0.198$), and an earlier version of this paragraph another (8 special points, $q=\frac1{32}$, $\theta q=0.099$). (Corrected after the referee, m2.)
- Proof by an AI session, not reviewed by a person; refereed by an independent AI session (below), which found the proof correct and three wording points (m1–m3, applied). The points the referee was asked to check:
  - Lemma 2♭ (S1♭) and (W1♭): the conditioning, and that the arrows from a non-excluded special point into $G$ are fair given $G$;
  - the claim that Lemma 1 of Theorem 240 nowhere uses $\theta q>1$;
  - Lemma B at $\theta q<1$, in particular the clusters $V_{K,A,M}$ with $M\supseteq M_G$.
- **Chapter referee (30 December 2026).** The book step (monograph chapter 14, subsection `sec:small-pool`) was refereed by an independent AI session: correct, no number errors. The book-step session's correction to Lemma B (the bound $\theta\omega(G_A)\ge\theta q2^{-s-1}$ for $\rho_G=\mathrm{part}$) was confirmed. Wording fixes applied here as in the book: $H_Z$ in part (c) stated explicitly (it contains the properties of Lemma 2♭, not (W1) of Lemma 2, which fails at $\theta q<1$); in the remark on the trade, one of Theorems 240 and 241 is needed, not both; in (S1♭), the independence of the events $v\in B_A$ is before the conditioning; "extremal configuration" replaced by "attains the heuristic upper bound" (in floating point). Not reviewed by a person.

## Referee check (29 December 2026)

*An independent AI referee, not a person. Read: this statement, statements 240 (in full), 242, the scoping [depth3-small-pool-scoping.md](../depth3-small-pool-scoping.md) with its referee section, `thm245_check.py`, the family (i) part of `depth3_small_pool.py` (`_make_build`, `schemes_small`, `certify_small`, `evaluate_small`, `crit_small`) and `thm240_check.build` and `certify`. Scratch programs in the session scratchpad (`ref245/`), not kept.*

**Verdict: correct. No error, and nothing that changes a count. Three minor points of wording (below), none a gap in the argument.**

**1. Lemma 2♭.**
- *The law given $D_Z$.* The forbidden event (Y5) constrains only the arrows from a small point into $S\cup P$ and $r\to v$. $G$ is a function of the arrows from $S$, from the excluded special points and from $r$ to $v$, and of $A(v)$. So for a witness $y$ that is not excluded, the arrow $y\to v$ is a fair coin given everything that decides $G$ and smallness, for every $v$, small or not. The arrows from a small point, a point of $G$ (the loop included) or a bulk point to a point of $G$ are arrows between two points outside $Z$: in no pattern, not arrows from $S$, fair and independent of the conditioning. Hence (W1♭) and (S1♭) as stated, with conditional bounds that depend on $Z$ only through its scheme.
- *The rates.* (W1♭) fails with probability $O(k\,2^{-(1-\varepsilon)\theta qk})+2e^{-\Omega(k)}$ (Chernoff for $|G|$); (S1♭) with $e^{-\Omega(n)}+2^s\exp(-n^{c})$. Both are $o(1)$ for every fixed $\theta q\in(0,1)$.
- *Which points can miss $G$.* Only the bulk points may, in numbers. I went through all the others. Points of $S$ never see $G$ ($G\subseteq U(S)$). Excluded special points never see $G$ (definition of $G$); this gives their 1-types and is what the scheme intends. $r$ when it is not excluded sees $G$ by (W2). Small points, points of $G$ and non-excluded witnesses see $G$ by (W1♭). Points of $U(S)$ are small (none, by (S2)), in $G$, or bulk. So a bulk point inside $U(S)$ may miss $G$. The statement handles this correctly: such a point is bulk and has one of the two 2-types. The scoping's referee had asked for "every point of $U(S)$ sees $G$", which is true whp but not needed.
- *The events the proof of (a) needs* are exactly (S1), (S1♭), (S2), (W1♭), (W2), (S5), (S6). Then $Y^*\le Y$, $E[Y^*]=(1-o(1))E[Y]$, Paley–Zygmund. No joint event over two pools is needed.

**2. Lemma 1 does not use $\theta q>1$.** I checked Lemma 1 of Theorem 240 line by line: the shared-coins inequality, the outside points ((Y5) only), the bound (1) ($q_D\ge\frac12$), the small overlaps ($u=\theta k\to\infty$; the exponential factor $n2^{-2k+i}\le\theta/k$ for $i\le i_0$), the large overlaps and the reduction to patterns. None involves $G$ or $q$. In Theorem 240, $\theta q>1$ enters only in Lemma 2 (the choice of $\varepsilon$ and (W1)), in the open-interval sentence of (b) and in the parenthetical remark of (c). The statement replaces all three.

**3. The proof of (a).**
- *1-types.* A bulk point that misses $G$ and sees only part of $S$ has colour 0 and sees a point of $S$ (colour 1) and a bulk point (colour 0), so it has $g_0$. No colour issue arises: the valuation is true exactly on $S\cup G\cup P_1$, and a bulk point is in none of them. The $e_0$ points are exactly the designated points. A colour-0 point without arrows into $S$ is small or special, and small points see $G$.
- *The successors of $r$.* I recomputed every class from the arrows: bulk (two 2-types), small, $G$, $S$, witnesses, $r$ itself. Each class's 2-type is the one listed. $T_2^\flat(\Sigma)$ is exactly the set produced.
- *The forced classes.* They are necessary: by (S1♭) every $\varphi(A)$ occurs at $r$, so it must lie in $T$. Forbidding them would cost $2^{-n^{1-\theta q}}$. They are also sufficient: nothing else new occurs.
- *All sizes.* With $\theta_2q<1$ and $\varepsilon$ chosen for $\theta_2$, the $o(1)$ terms are uniform on $[\theta_1,\theta_2]$. Concavity in $\ln\theta$ gives the interval.

**4. Part (c).**
- *The clusters with $M\supseteq M_G$.* $\delta(K_{\rm all},M_G)=\theta q<1$, so the clusters $V_{K,A,M_G}$ exist for every $A$. Their row in the table gives the 2-type $\varphi(A)$. I checked it by hand for $\tau_\flat$: $j_\emptyset\mapsto(1,\{g_0\})$, $w\mapsto(1,\{g_0,d_1,e_0\})$ ($z$ sees only $\nu$ and $v$, so it is $e_0$), and $v$ gives $X$, $X^e$, $\varphi_0$, $\varphi_0^e$.
- *Lemma A.* Its row for $V_{K,A,M}$ is by definition and does not use that $M$ misses a class.
- *Lemma B.* (P2), (P3), (P5) and (P6) need only that the classes have $\Theta(k)$ points and that genericity holds. (P5) for $M\supseteq M_G$ rests on the arrows from a bulk point outside $U(S)$ to the points of $G$ being fair and independent of the clusters. They are: such a point is not in $G$, whatever those arrows are.
- *Genericity.* For $M=\emptyset$, $\delta<1$ since every $w_I>0$. Otherwise $\delta=1$ fixes $\theta$, so finitely many $\theta$ are excluded.
- *The small end.* $\theta q$ goes down to 0.031. That only slows the rates, as the statement says.

**5. The script and the counts.**
- *Rerun from scratch* (184 s, 2 processes; the stored per-type results backed up first): 6,415 pass, 0 floating-point positives without a certificate, **507 new, 433 at all sizes**, all of pattern (A), all among the targets (494 "small", 13 "$\mu<1$"). Already realised: 4,748 / 36 / 56 / 263 / 779 / 26. The table moves to 22,162 / 40,776 / 2,823. The new per-type results are identical to the stored ones for all 65,761 normal forms.
- *Controls:* 0 passing among the proved-never, kernel, critical and heuristic-never sets. No value is above $E_{\rm up}$, and 128 equal it. Theorem 239 has none of the new types in its scope.
- *The text check, the brute-force patterns (67 new + 150 old), the frames (507/507 compressed, control 507/507 at $\theta=2/q$; the two 3-point frames built, 109,805 points, 80 bulk points missing every $G_A$, $\tau$ at $r$, a central point) and the example:* all as stated.
- *The code does what the statement says.* `_make_build` adds exactly $\varphi(A)$ for every $A$, as a forced class (it returns `None` if one is outside $T$). `certify_small` is `certify` with $\theta q<1$. The all-sizes pairs also satisfy $\theta_2q<1$.

**6. My own computation**, written from the statement text without importing the author's code.
- *The schemes.* I rebuilt the special points, designation (with self-designation), the 1-types, the witnesses' 2-types, $T_2^\flat$, $\lambda$, $q$, $q_D$ and the costs. For all 6,415 passing schemes, $T_2^\flat=T$ and $\theta q<1$ at the certified $\theta$.
- *A literal brute force over all partial injections*, with $\lambda_2$ by enumerating $A$ and $A'$, for all 67 new types with at most 5 special points and 12 with 6. $\min_\mu\Psi$ at the certified $\theta$ is positive: the smallest is 0.0995 and 0.2224 respectively, the latter equal to the certificates. The maximum over $\theta$ agrees with the stored value to $10^{-3}$. Every all-sizes pair passes.
- *The 12 new types with the smallest margin* (6 to 9 special points). I enumerated the patterns up to interchangeable roles, with $\lambda_2$ exact by inclusion–exclusion. All 12 give $\min_\mu\Psi=0.0134643$ at $\theta=2221265/701008$.
- *The example $\tau_\flat$:* value $\log\frac32$ at $\theta=2$, window $(0.69396,4.37767)$ of ratio 6.31, $-1.74$ at $\theta=8$, tail $\tau(\frac14)=0.918$.
- *The windows:* the largest $\theta q$ at the top end of a window is 0.6538, and no optimum is at the edge.

**Minor points (wording; none affects the proof or a count):**
- (m1) *(W1♭), proof.* The fairness of $y\to v$ for a non-excluded special $y$ is argued via "$v$ is not small (by (S2)), so its pattern is uniform". That reads as conditioning on the event (S2). It is cleaner to say that the coordinate $y\to v$ ($y\ne r$) of a pattern never enters (Y5) or the definition of $G$, so it is a fair coin for every $v$, small or not.
- (m2) *"Differences from the scoping".* This is not a discrepancy. At least 12 of the 507 types have the same margin 0.013464 at the same $\theta=2221265/701008$, with 6 to 9 special points and $q$ from $\frac1{64}$ to $\frac{15}{256}$. One of them has exactly the scoping referee's scheme: 6 special points, $q=\frac1{16}$, $\theta q=0.198$. The referee and this statement simply described different types with the minimal margin. Suggest rewording the paragraph accordingly.
- (m3) *Lemma 2♭, (W1♭).* The list "every special point that is not excluded" includes $r$ when $\rho_G=\mathrm{part}$, but the proof of (W1♭) covers only the witnesses and defers $r$ to (W2). Say "every witness that is not excluded", with $r$ by (W2).
