# Theorem 221: Three blocks that must each be large; 992 more 3-types that random frames do not realise

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. A first moment at the scale $(\log n)^2$, for 3-types with one variable; complements [Theorem 220](220-a-general-first-moment-criterion.md). [Index and notation](README.md).*

Let $p=\frac12$; $\mathcal G_n$ has $n$ points and each of the $n^2$ arrows independently with probability $\frac12$. $L=\log_2n$. Types are as in [Proposition 219](219-the-three-types-with-one-variable.md): 1-types $(c,K)$, 2-types $(c,S)$, 3-types $(c,T)$; $g_0=(0,\{0,1\})$, $g_1=(1,\{0,1\})$, $d_1=(1,\{0\})$, $e_0=(0,\{0\})$; $t(\sigma)$ is the 1-type of a 2-type $\sigma$. For a 1-type $u\in\{g_1,d_1,e_0\}$ put $S^-_u=\{g_0,g_1,d_1,e_0\}\setminus\{u\}$.

**Theorem 221.** Let $\tau=(c,T)$ be a 3-type such that

- (i) each of $g_1$, $d_1$, $e_0$ occurs in $\tau$: as an element of some $S_\sigma$ ($\sigma\in T$), as the 1-type $t(\sigma)$ of some $\sigma\in T$, or as the 1-type $(c,\mathrm{col}(T))$ of the point itself;
- (ii) for each $u\in\{g_1,d_1,e_0\}$, neither $(0,S^-_u)$ nor $(1,S^-_u)$ is in $T$;
- (iii) $g_0\in S_\sigma$ for every $\sigma\in T$.

Then $p_n(\tau)\le2^{-(7/16+o(1))L^2}$.

Of the 65,761 normal forms of the 3-types realised by frames with a central point (Proposition 219; (iii) holds for all of them in which both colours occur), 1,024 satisfy (i) to (iii); 992 of these were not settled by Theorem 220 (938 open, 54 critical there). None of them is realised by a frame known not to be absent. In particular the type $(1,\{(0,\{g_0,g_1,d_1,e_0\})\})$, the smallest type with the colour of the point $1$ that is open or critical by Theorem 220 and not realised by a frame known not to be absent, is never realised.

## Proof

Let $r$ have the type $\tau$ under some valuation of $\mathcal G_n$. Let $G_1$, $D$, $E$ be the sets of the points of type $g_1$, $d_1$, $e_0$.

**Facts.** (1) By (i) the three sets are not empty: a 1-type in some $S_\sigma$ is the 1-type of a successor of a successor of $r$, $t(\sigma)$ that of a successor, and $(c,\mathrm{col}(T))$ that of $r$. (2) Points of type $d_1$ and $e_0$ have only successors of colour 0, so there is no arrow from $D\cup E$ to a point of colour 1, in particular none into $G_1\cup D$. (3) With probability at least $1-n^2(3/4)^n-n2^{-n}$, every two points have a common successor and every point has a successor. Then, as $D\ne\emptyset$, no point lacks a successor of colour 0 (Proposition 219(a)), so every point has one of the 1-types $g_0,g_1,d_1,e_0$. (4) By (iii) the 2-type of every successor of $r$ contains $g_0$, so there are points of type $g_0$.

**Lemma.** Put $k_0=\lfloor\frac78L\rfloor$. With probability $1-o(1)$: for every point $r$, every set $X$ of at most $k_0$ points and every set $Y$ of at most 3 points, disjoint from $X$, there is a successor $v\notin X\cup Y\cup\{r\}$ of $r$ that has no arrow into $X$ and an arrow to every point of $Y$.

*Proof.* For fixed $r,X,Y$ the events for the different $v$ concern different arrows ($r\to v$, $v\to X$, $v\to Y$) and each has probability at least $\frac12\cdot2^{-k_0}\cdot\frac18\ge\frac1{16}n^{-7/8}$. So none occurs with probability at most $(1-\frac1{16}n^{-7/8})^{n-k_0-4}\le\exp(-n^{1/8}/17)$ for large $n$. There are at most $n\cdot n^{k_0+1}\cdot n^3\le2^{L^2+5L}$ choices, and $2^{L^2+5L}\exp(-n^{1/8}/17)\to0$. **Q.E.D.**

**All three sets are large.** Suppose $|B|\le k_0$ for one of the sets $B\in\{G_1,D,E\}$, of 1-type $u$. Let $Y$ consist of one point of each of the other two sets and one point of type $g_0$ (they exist by (1) and (4)). The lemma gives a successor $v$ of $r$ with no arrow into $B$ and arrows to the points of $Y$. Its 2-type $\sigma_v\in T$ then contains the 1-types of the other two sets and $g_0$, and not $u$ ($B$ is the set of all points of type $u$); by (3) it contains no other 1-type. So $\sigma_v=(c_v,S^-_u)$ for the colour $c_v$ of $v$, against (ii). Hence $|G_1|,|D|,|E|\ge k_0+1=:k$.

**The first moment.** Choose subsets $G'\subseteq G_1$, $D'\subseteq D$, $E'\subseteq E$ of $k$ points each; they are disjoint. By (2) the following arrows are absent: inside $D'$ (loops included), from $D'$ to $G'$, from $E'$ to $G'$, from $E'$ to $D'$; these are $4k^2$ different arrows. The expected number of triples of disjoint $k$-sets with these $4k^2$ arrows absent is at most $n^{3k}2^{-4k^2}=2^{k(3L-4k)}$, and since $k\ge\frac78L$, $k(3L-4k)\le-\frac78L\cdot\frac12L=-\frac7{16}L^2$. Together with the lemma and (3):

$$p_n(\tau)\le2^{-\frac7{16}L^2}+2^{L^2+5L}\exp(-n^{1/8}/17)+n^2(3/4)^n+n2^{-n},$$

which is $2^{-(7/16+o(1))L^2}$. (With $k_0=\lfloor(1-\varepsilon)L\rfloor$ the same proof gives $2^{-(1-\varepsilon)(1-4\varepsilon)L^2}$, that is $2^{-(1-o(1))L^2}$; the constant $\frac7{16}$ is only convenient.) **Q.E.D.**

The counts are by computation (Check section).

## Remarks

- **A different scale.** Theorem 220 works at the scale $\log n$: an independent set of about $\log n$ points has a counting discount that exactly balances its number of choices, and the decay comes from factors $2^{-s}$ and $e^{-\lambda\theta s}$. Here the decay is at the scale $(\log n)^2$: three blocks of nearly $\log n$ points each, with a pattern of $4k^2$ absent arrows forced by the colours, have an expected number $2^{k(3L-4k)}$, which is negative in the exponent once $k>\frac34L$. Two large blocks are not enough: for $D,E$ or $G_1,D$ the exponent $2kL-2k^2$ is not negative at $k\approx L$, and for $G_1,E$ it is $2kL-k^2>0$.
- **Where the blocks come from.** A block must be large when no 2-type of $T$ allows a successor of $r$ to miss it while seeing the other two. The hypotheses use only the single-block version of this. Combining blocks (a successor that misses two small blocks) gives more: a scoping computation (scratch program, not kept) suggests that about 1,000 normal forms beyond the 1,024 are never realised for reasons of the same kind, with case distinctions on the sizes.
- **A correction.** An earlier scoping run (HISTORY step 164) had found that arguments of this kind settle no further type; that run had an error in its feasibility test (it allowed polynomially many points to miss a set of more than $\log_2n$ points, and then skipped the check on the absent arrows from $M$ to $W$). The corrected run and this theorem replace it.

## Check

- [`scripts/thm221_check.py`](../scripts/thm221_check.py) (standard library; about fifteen seconds): the hypotheses for all normal forms (1,024 covered: 938 open, 54 critical and 32 never by Theorem 220); with the lists of the types realised by frames known not to be absent (scratch files from the classes with at most seven points, the frames of Theorems 208 and 210 and random anchor frames) as arguments, that none of those 558 normal forms is covered; the arithmetic of the exponent for $L=64,256,1024$ and of the union bound in the lemma (which is effective only for large $n$).
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct; wording corrected (the failure term of the lemma in the final bound, the description of the example as the smallest such type, the scoping remark). The referee checked every step (the lemma with $r$ possibly in $X$ or $Y$, the exactness of the 2-type of the successor $v$, the $4k^2$ distinct arrows, that one union bound covers all valuations), recomputed the counts with its own enumeration (1,024 covered; 938 open, 54 critical, 32 never by Theorem 220), ran the consistency check, and found 13,278 realisations of covered types in 400 random frames with 4 to 11 points (expected at such sizes), in each of which facts (1) and (2) held, and (3), (4) where every two points have a common successor.
