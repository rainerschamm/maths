# Scoping of the truncation route for the 137 critical types left after Theorem 252 (depth 3, one variable, p = 1/2)

*Status: by an AI session (1 January 2027). Heuristic unless marked "exact"; computational; no statement is proved here. Refereed by an independent AI session (1 January 2027; sound with fixes, W1–W5 applied, see the last section); not reviewed by a person. Script: `thesis/scripts/depth3_truncation.py` (standard library; imports `thm252_check.py`, `thm251_check.py` (the state), `thm240_check.py`, and does not copy them; cache `SCR/trunc/results.pkl` and `SCR/trunc/summary.pkl`; 87 s from scratch with 2 processes, 66 s with `--reuse` (the same after W1's table was added), most of it the control of the fast search against every $W\subseteq T$ and the frames of part 5; needs the caches of Theorems 250 to 252 and `c457/results.pkl`).*

The aim is to decide whether key lemma (b) of recommendation 3 of [depth3-critical-457-scoping.md](depth3-critical-457-scoping.md), "the truncated second moment over all patterns", can realise the 137 types in the row "critical, no zero" of the table of [logic.md](logic.md), section 7 (22,498 never / 42,782 realised / 481 unclassified): the 128 of the group R2 that [Theorem 252](statements/252-a-critical-independent-set-with-a-steered-colour-one-block.md) left, and the 9 of R1 without a split at 0. Notation as in Theorem 252: $\theta^*=2$, $\lambda=\frac12$, $n=\theta k2^k=\theta^*xk2^k$, cuts, patterns $\mu$, $f=\lambda_2$, $C(\mu)$.

**Summary.**
- **The 128 split exactly in two halves of 64** (exact). In Theorem 252's own closure 64 have a scheme with $\sum_p(\operatorname{cut}(p)-1)=1$: $r$ of colour 0 with free arrows into $S$ (cut 0) and exactly two witnesses of cut 2. The other 64 need a third cut-2 witness $(1,\{g_0\})$ there ($\sum=2$, a first moment $2^{-k+O(\log k)}$ at every $\theta$); they have the same cut profile in a variant with a *bounded* set $E$, where a share of $S$ misses $E$ and so gives $(1,\{g_0\})$. These are exactly the two $E$ regimes of the 457 scoping's model ($E$ large, resp. one point).
- **In both halves the only failing pattern of the untruncated second moment is the one named in the 457 scoping** (exact): $S$ and the two cut-2 witnesses shared, $r$ not, with $\Psi=-1+\frac1{2\ln2}=-0.2787$ bits (with any number of cut-1 witnesses shared as well, same value).
- **The truncation is legitimate and closes them on a two-sided window around $\theta^*$** (exact at $\theta^*$, heuristic as a proof). The truncated quantity is $N_S$, the number of points outside $S$ without an arrow into $S$: it depends on $S$ alone, and the truncation is from *below*. Every shape with a partial overlap of $S$ is positive *without* the truncation (at least 0.0820 bits; proved by hand, W4), so the truncation matters only where $S'=S$ and $N_S$ is common. At $\theta^*$ the truncated first moment keeps its order (it loses a factor $\frac12$), every pattern has $\Psi_{tr}\ge0$, and the formerly failing pattern is a zero. *Corrected after the referee (W1):* the level must be the **fixed critical level** $m=\lceil(1-\lambda)\theta^*k\rceil=k$, not the tilt $(1-\lambda)\theta k$ at the current size. At the current tilt the sloped zero, $\Psi_{tr}(\mu,2x)=\Psi(\mathrm{id},2x)+(x-1)$, breaks the second moment below $\theta^*$; at the fixed level it is of order $k^{c^2-2}$ at $x=1-c\sqrt{\ln k/k}$. So the window is two-sided, $c_0<\sqrt2$ below and $c_0<\sqrt5$ above, subject to one caveat below $\theta^*$ (the truncation event then has probability only about $k^{-c^2/2}$).
- **The 9 of R1 do not fit Theorem 252's configuration** in any closure (exact): the bulk that $r$ sees always produces $(0,\{g_0,d_1\})$ or $(0,\{g_0,d_1,e_0\})$, which they lack. They need a colour-1 block $G$ of about $\log n$ points with a boundary pool ($x=\theta q=1$), as in Theorems 249(A) and 250(II). The core is the same and has the same failing pattern. The pool's upward shift of the sizes (Theorem 249(A)) uses the upper side of the window, where the truncation is cleanest.
- **Recommendation:** a Theorem 253 for the 64 of closure L first (Theorem 252 with cut profile (P) and the truncation at the fixed level $k$, a two-sided window, frames $\mathcal F^\pm$, the lower side subject to the caveat on Lemmas 2, 3 and B), then the 64 of closure B, then the 9. *(Later, 2 January 2027: the first is [Theorem 253](statements/253-a-truncated-second-moment-for-the-critical-independent-set.md), adopted; 417 unclassified remained, 73 of them critical: the 64 of closure B and the 9. The second is [Theorem 254](statements/254-a-single-point-of-type-e0-for-the-critical-independent-set.md), adopted the same day; 353 unclassified remained, 9 of them critical: the 9 of R1. The third is [Theorem 255](statements/255-the-critical-independent-set-with-the-whole-pool-of-colour-one.md), adopted the same day; 344 unclassified remain, none of them critical.)*

## 0. The data

From the caches of Theorems 250 to 252 (asserted): 481 unclassified, of which 316 open (B), 28 open (A) and 137 critical without a zero scheme, the 128 of R2 and 9 of R1 (all of the subgroup R1-other).

| group | types | regime of the 457 scoping's model | this scoping |
|---|---:|---|---|
| R2, $E$ large | 64 | $G$ small, $E$ with every point of $S$ seeing it (`('a','inf',('m','inf'))`) | closure **L** (Theorem 252's own), profile (P) |
| R2, $E$ one point | 64 | $G$ small, $E$ of one point (`('a','inf',('m',1))`) | closure **B** (bounded $E$), profile (P) |
| R1-other | 9 | $G$ of $\log n$ points, boundary pool $x=1$, $E$ of one point (`('b',(1,64),1)`) | no scheme in L or B |

## 1. Schemes and the failing patterns (question 1)

**The profile.** Theorem 252's first moment at $\theta=2$ is $E[Y]=k^{s-1/2+O(1)}2^{-k(\Sigma-1)}$ with $\Sigma=\sum_p(\operatorname{cut}(p)-1)$, so a polynomial first moment needs $\Sigma=1$. Witnesses have cut 1 or 2, so the only cut 0 is $r$ (colour 0, free arrows into $S$). So $\Sigma=1$ means one of two profiles:
- (K2): no cut 0, one cut 2. This is Theorem 252.
- **(P):** $r$ of cut 0, exactly two witnesses of cut 2, the others of cut 1.

**The closures** (`schemes_fast`, checked against the search over every $W\subseteq T$ on all 481 types in both closures; the computation of each closure is exact, but closure B is a *model*, see below).
- **L** is Theorem 252's closure unchanged: the bulk for every $A\subseteq P$; $S$ gives $(1,\{g_0,e_0\})$ if $r_S=1$; $G$ gives $(1,\{g_0,g_1,d_1,e_0\})$ if $r_G=1$; and $W$.
- **B** is the same with $E$ steered to a bounded size. Then a positive share of $S$ misses $E$, so $S$ gives both $(1,\{g_0\})$ and $(1,\{g_0,e_0\})$. $G$ can be steered to see $E$, to miss it, or both, giving $(1,\{g_0,g_1,d_1,e_0\})$ and/or $(1,\{g_0,g_1,d_1\})$. *(W5)* Closure B is a **model**: it assumes that a bounded $E$ changes only what $S$ and $G$ give (with $r_S=1$ it forces $(1,\{g_0\})$) and leaves the bulk as in Theorem 252. It is not the closure of a configuration proved to exist. Its schemes are exact consequences of that model, not of a theorem.

**Results (exact).**
- Over all 65,761 normal forms, profile (P) has a scheme for 1,536 in closure L and 1,024 in closure B. Of the 481 unclassified, it has one for 64 in L and 64 in B, the two halves of the 128.
- Profile (K2) in closure B (Theorem 252 with a bounded $E$) adds none of the 481.
- In Theorem 252's closure with any cuts, the smallest $\Sigma$ is 1 for 64 of the 128 and 2 for the other 64. For those 64 the third cut-2 witness is $(1,\{g_0\})$: a point of colour 1 with no arrow to or from $S$, seeing neither $G$ nor $E$. The 9 have no scheme at all.
- *Correction to Theorem 252, Remark 2:* it says that the schemes of the 128 other than those with $\Sigma=1$ have $\Sigma=3$. In fact they have $\Sigma\ge2$, with $\Sigma=2$ for the 64 with $(1,\{g_0\})\in T$: 64 of the 128 have no scheme with $\Sigma=1$ in that closure, since for them $(1,\{g_0\})$ must be a cut-2 witness, which gives $\Sigma=2$ with $r_S=1$ and $3$ with $r_S=0$. The remark's conclusion, an exponentially small first moment, stands. (Applied to statement 252, 1 January 2027, from the referee of this scoping, W3.)

**The best schemes.** The best schemes are those of profile (P) with the fewest special points: one per type, 3 to 8 special points (3: 6 types, 4: 26, 5: 44, 6: 36, 7: 14, 8: 2). In all of them $r$ has colour 0 and $r_S=1$, and the two cut-2 witnesses are $(1,\{g_0,g_1,e_0\})$ and $(1,\{g_0,g_1\})$. In closure B, $r_G=0$ for 16 types; for the other 48, $G$ is steered to see $E$ (16), to miss it (16), or both (16).

**The patterns** (exact; `certificate`, by count matrices over the four direction classes of the special points, checked against brute force over all partial injections for every direction profile with at most 6 special points, 9 of 9 agree).
- The direction classes are: $r$, no prescribed direction; cut 1 "in" (colour 1, no arrows from $S$); cut 1 "out" (no arrows into $S$); cut 2, both.
- $C(\mu)=\sum_{\rho\in\operatorname{dom}\mu}(\text{overlap}-1)$, where the overlap is the exact number of directions prescribed by both cores, so cross-role placements are included at their true value.
- At $\theta=2$, $\Psi(\mu)=1-C+(1-2f)/\ln2$ with $f=\frac12$ iff $\mu(r')=r$, else $\frac14$.

**Answer to question 1.** For every one of the 128, every pattern of the best scheme has $\Psi\ge0$ except one class, with the single value
$$\Psi=-1+\frac1{2\ln2}=-0.2787\ \text{bits}\qquad(\text{exact form }\alpha+\beta/\ln2,\ \alpha=-1,\ \beta=\tfrac12).$$
That class is: $S$ shared, both cut-2 roles of $Z'$ placed on the two cut-2 points of $Z$ (either order), $r'\ne r$, and any number of cut-1 roles placed with overlap 1 (0 to 5 of them; this leaves the value unchanged and lowers the order). No other value fails. In particular no failing pattern involves $r'$ placed on a witness, or a cut-2 role on a cut-1 point: their overlaps are smaller, so $C$ is smaller and $\Psi$ larger. The smallest positive untruncated value is $\frac1{2\ln2}=0.7213$ bits.

## 2. Is the truncation rigorous here? (question 2)

**What is truncated.**
- The quantity is $N_S=|\{v\notin S:\ v\text{ has no arrow into }S\}|$. It depends on the arrows into $S$ only: not on $r$, the witnesses, $G$ or $E$.
- Given the core event $D_Z$, the points outside $Z$ count in $N_S$ independently with probability $2^{-k}(1-\lambda)/(1-q_0)$. So $N_S$ is binomial with mean $\mu_t=(1-\lambda)\theta k+O(1)$; the special points without arrows into $S$ add $O(1)$. This is the first moment's tilt.
- $Y_{tr}$ counts the cores with $N_S\ge m=\lceil\mu_t\rceil$. **The truncation is from below.** The failing pattern gets its excess from sets $S$ with atypically *small* $N_S$: each of $r,r'$ must miss all of $M$, so given $S$ and the two witnesses the number of possible $r$ is about $n2^{-N_S}$, a lottery in $N_S$. A truncation from above changes nothing (the pair's mass sits at $(1-\lambda_u)\theta k=\theta k/4$, below $\mu_t$). The formula of the 457 scoping, $\Psi_{tr}=\log(e\theta)-C-\theta[(1-\lambda)\ln\frac{1-\lambda_u}{1-\lambda}+\lambda]/\ln2$, is the value for the lower truncation.
- *At $\theta^*$:* moving $m$ down by $\delta$ multiplies the failing pattern's term by $2^\delta$ (the pair's terms fall by the ratio $(1-\lambda_u)/(1-\lambda)=\frac12$ per unit of $N$ there), so $\delta=O(1)$, or at most $(2-\epsilon)\log k$.
- *Away from $\theta^*$ (W1, corrected):* the level should **not** follow the tilt $(1-\lambda)\theta k$ at the current size. Below $\theta^*$, raising $m$ by $\varepsilon k$ above the current tilt costs the first moment only $e^{-k\varepsilon^2/2(1+o(1))}$ (quadratic), but gains linearly on the sloped pattern. The right choice is the **fixed critical level** $m=\lceil(1-\lambda)\theta^*k\rceil=k$ for every size in the window (or the maximum of it and the current tilt, which is the same below $\theta^*$).
  - The referee's computation (nats per $k$, $\theta=2x$, $m=k$): the sloped pattern's exponent is $1+\ln x-\ln2-2x[\frac14-h(\frac2x)/4+h(\frac1x)]=2(1+\ln x-x)$ exactly, and so is that of $E[Y_{tr}]$. For $x\ge1$ the sloped exponent is exactly 0, of order $k^{-2}$.
  - Below $\theta^*$, at $x=1-c\sqrt{\ln k/k}$: the sloped term is about $k^{c^2-2}$, the tangent terms about $k^{c^2-5/2}$, and $E[Y_{tr}]$ about $k^{s-1/2-c^2}$. So $c<\sqrt2$ below; above $\theta^*$, $c<\sqrt5$ as before.

**Is the truncated variable shared in the failing patterns?**
- Yes, exactly. Every failing pattern and every zero has $S'=S$, so $N_{S'}=N_S$, and the truncated pair probability is $E[\,\mathbf 1\{N_S\ge m\}\,P(D_Z\cap D_{Z'}\mid N_S)\,]$. Given $N_S=N$, the $N$-dependent factor is $2^{-N}$ per configuration and $4^{-N}$ for the pair ($r\ne r'$, independent arrows).
- This is the "legitimacy" argument of the 457 scoping §3, confirmed: nothing else in the failing pattern depends on $N_S$. The cut-2 witnesses must avoid $S$ in both directions, which concerns the arrows between them and $S$, not the outside points.

**Does the truncated first moment keep its order?** At $\theta^*$ yes; below it, it loses a polynomial factor.
- At $\theta^*$, $P(N_S\ge m\mid D_Z)\to\frac12$ by the central limit theorem for the binomial, since $m$ is its mean. So $E[Y_{tr}]=(\frac12+o(1))E[Y]$. Finite $k$ (part 4, log space): the loss is $-0.92$, $-0.94$, $-0.96$, $-0.97$, $-0.98$ bits at $k=20,40,80,160,320$.
- At the fixed level $m=k$ the loss tends to 0 above $\theta^*$ ($-0.006$ bits at $k=1280$, $x=1+\sqrt{\ln k/k}$). Below $\theta^*$ it is about $k^{-c^2/2}$: $-5.3$, $-6.3$, $-7.3$, $-8.3$ bits at $k=20,80,320,1280$ for $c=1$, about $-\frac12$ bit per doubling of $k$.
- *Caveat (W1).* Below $\theta^*$ the truncation event has probability only about $k^{-c^2/2}$. So Lemmas 2, 3 and B of Theorem 252 need failure bounds that hold *given* $N_S\ge k$, not only through "the truncation event has probability at least $\frac13$". Chernoff bounds with means $\Theta(k)$ are superpolynomially small and survive the conditioning; the borderline bound of Lemma B must be checked.
- Unlike Theorem 229, nothing is dropped and restored. The truncation *adds* a condition, $Y_{tr}\le Y$, and $Y_{tr}>0$ gives a realisation directly. Theorem 229's $(W)$, $m_0\le|E|$, is the same kind of device, also a lower truncation of a block size. There the first moment was bounded, hence the constant 0.0725; here it grows like $k^{s-1/2}$, so the second moment gives probability tending to 1.

**Partial overlaps of $S$ and cross roles after the truncation.**
- *Partial overlaps.*
  - **The proof (W4), for every profile (P) whatever the number of special points:** by Step 3 of Theorem 252, $E(\pi)=\Psi(\tilde\mu)+\sigma_1+\sigma_2+\sigma_3+\theta\sigma_4/\ln2\ge\Psi(\tilde\mu)+\theta\sigma_4/\ln2$, with $\sigma_4\ge f_{\tilde\mu}(1-2^{-l})$. If $f_{\tilde\mu}=\frac12$ then $\Psi(\tilde\mu)\ge0$ and $\theta\sigma_4/\ln2\ge\frac1{2\ln2}$. If $f_{\tilde\mu}=\frac14$ then $\Psi(\tilde\mu)\ge-0.2787$ (§1) and $\theta\sigma_4/\ln2\ge\frac1{4\ln2}=0.3607$. So every shape with $l\ge1$ has $E\ge0.3607-0.2787=0.0820$ bits, **without the truncation**.
  - *The check* (exact; part 3): all shapes $(J,X,\mu,|F|)$ of Lemma 1⁰ for one scheme per cut and direction profile of (P) with at most 5 special points (the best schemes have up to 8): 858 to 64,688 shapes each, with Theorem 252's Step 2 formula and $C$ from the cut of the role (the safe direction). Negative and zero shapes occur only at $l=0$, where they are patterns, and the smallest value at $l\ge1$ is exactly the 0.0820 bits of the proof.
  - The truncated pair probability is at most the untruncated one, and $E[Y_{tr}]^2\ge(\frac14-o(1))E[Y]^2$. So these shapes change by a constant factor against an exponential margin. **The truncation is needed only where $S'=S$.**
- *Cross roles:* they are inside the patterns, with exact overlaps (above); none reaches the failing value except cut-2 on cut-2.
- *Small overlaps* ($i\le i_0$, Step 1 of Theorem 252; restated after the referee, W2). Every pair with $i\ge1$ or $q\ge1$ keeps its $O(1/k)$: the truncated pair probability is at most the untruncated one, and $E[Y_{tr}]^2\ge(\frac14-o(1))E[Y]^2$ at $\theta^*$. Only the fully disjoint pairs need the ratio $1+o(1)$. Given both cores, the indicator pairs ($v\in M(S)$, $v\in M(S')$) are independent across the outside points. They are correlated only through the points that miss $S\cup S'$ (total mean $\theta k2^{-k}$) and the $2k+O(1)$ points of $Z\cup Z'$. A comparison in total variation with independent binomials suffices; no local limit theorem is needed. Under W1's fixed level the same argument is needed for a ratio of moderate-deviation tails. This is **not written**: the only gap in Lemma 1 (risk 1 below).

**The truncated values** (exact at $\theta^*=2$: $\Psi_{tr}=1-C-\log_2(2f)$, rational).

| pattern class | $f$ | $C$ | $\Psi$ (bits) | $\Psi_{tr}$ | $\theta$-slope of $\Psi_{tr}$ at $x=1$ | order $k^{-a}$ at the zero |
|---|---|---|---|---|---|---|
| $r$, both cut-2 roles on cut-2 points (+ cut-1 roles with overlap 1) | $\frac12$ | 1 | 0 | 0 | 0 (tangent, as the identity) | $a=\frac52$ ($|\operatorname{dom}|\ge3$) |
| both cut-2 roles on cut-2 points, not $r$ (+ cut-1 roles) | $\frac14$ | 2 | $-0.2787$ | **0** | $+1$ bit per unit of $x$ at the current tilt; 0 for $x\ge1$ at the fixed level $k$ | $a=2$ ($|\operatorname{dom}|\ge2$, and $\frac12$ from the boundary term) |
| all others | | | $\ge0.7213$ | $\ge1$ | | |

- Every pattern of every best scheme of the 128 satisfies $\Psi_{tr}\ge\Psi$ (exact), and $\Psi_{tr}\ge0$. **The minimum is 0, and no pattern stays negative.** The zeros are exactly the two classes of the table.
- **The sloped zero.**
  - With the level at the current tilt, $\Psi_{tr}(\mu,2x)=\Psi(\mathrm{id},2x)+(2-C)+(x-1)$ for $f=\frac14$, where $\Psi(\mathrm{id},2x)=(1+\ln x-x)/\ln2\le0$ is the identity's value. So the sloped pattern contributes at most $Ck^{-2}e^{k(x-1-\ln x)}2^{-k(x-1)}$ to $E[Y_{tr}^2]/E[Y_{tr}]^2$: at most $Ck^{-2}$ for $x\ge1$, but growing like $2^{k(1-x)}$ for $x<1$.
  - *The first version of this scoping concluded that the window is one-sided. That was an error (W1):* the level must be fixed at $m=k$. Then, with $x=1-c\sqrt{\ln k/k}$, the sloped term is about $k^{c^2-2}$, the tangent terms about $k^{c^2-5/2}$ and the diagonal about $k^{-(s-1/2-c^2)}$, so $c<\sqrt2$ suffices below. Above $\theta^*$ the fixed level gives a sloped exponent of exactly 0 (order $k^{-2}$), and the tangent zeros and the diagonal need $c_0<\sqrt5$ ($a=\frac52$; $E[Y]\approx k^{s-1/2}$ with $s\ge3$).
  - So the admissible window is $-c_0'\sqrt{\ln k/k}\le x-1\le c_0\sqrt{\ln k/k}$ with $c_0'<\sqrt2$ and $c_0<\sqrt5$: **two-sided**. Below $\theta^*$ this is subject to the caveat on Lemmas 2, 3 and B.
- **Finite $k$** (part 4; floating point in log space; $s=3$; $\log_2$ of the failing pattern's term against $E[Y_{tr}]^2$, up to $2^{O(s^2)}$; first table: the level at the current tilt $\lceil(1-\lambda)\theta k\rceil$):

  | $k$ | untruncated, $x=1$ | truncated, $x=1$ | $-2\log_2k$ | truncated, $x=1+\sqrt{\ln k/k}$ | truncated, $x=1-\sqrt{\ln k/k}$ |
  |---:|---:|---:|---:|---:|---:|
  | 20 | −1.6 | −7.9 | −8.6 | −15.2 | +4.1 |
  | 80 | 12.1 | −11.8 | −12.6 | −28.7 | +11.1 |
  | 320 | 76.0 | −15.7 | −16.6 | −55.3 | +31.5 |

  The slope in $\log_2k$ at $x=1$ is $-1.94$ (from $k=20$ to $320$), which confirms $a=2$. Untruncated, the term grows like $0.2787k$. With the level at the current tilt, the truncated term grows below $\theta^*$.

  **The same at the fixed level $m=k$ (W1; part 4, second table):**

  | $k$ | $x=1$ | $x=1+\sqrt{\ln k/k}$ | $x=1-\sqrt{\ln k/k}$ | $x=1-\sqrt{2\ln k/k}$ | $-2\log_2k$ |
  |---:|---:|---:|---:|---:|---:|
  | 20 | −7.9 | −10.0 | +1.8 | +11.6 | −8.6 |
  | 80 | −11.8 | −13.9 | −0.5 | +9.4 | −12.6 |
  | 320 | −15.7 | −17.8 | −2.8 | +8.2 | −16.6 |
  | 1280 | −19.7 | −21.7 | −4.9 | +7.4 | −20.6 |

  - At $c=1$ the term falls by about 1.1 bits per doubling of $k$, as $k^{c^2-2}=k^{-1}$ predicts. At $c=\sqrt2$, the edge, it falls only through lower-order terms.
  - The referee's own evaluation at $c=1$ gave $+2.4$, $+0.7$, $-1.2$, $-3.1$ at $k=20,80,320,1280$. The same trend; the offset of 0.6 to 1.8 bits is a difference in the constant factors left out, such as the $2^{O(s^2)}$.
  - For comparison, at the current tilt the referee's values were $+4.6$, $+12.4$, $+33.1$, $+82.9$.

**Answer to question 2.** Yes, heuristically, on a two-sided window (corrected after the referee, W1).
- The truncated quantity is $N_S$. It depends on $S$ only and is common to both configurations in every failing and every zero pattern.
- At $\theta^*$ the first moment loses only a factor $\frac12$.
- Partial overlaps are positive untruncated (0.082 bits, by hand), and cross roles are inside the exact pattern table.
- $\Psi_{tr}\ge0$ for all patterns, with zeros at the tangent patterns and at the formerly failing one.
- With the truncation at the fixed critical level $m=\lceil(1-\lambda)\theta^*k\rceil=k$, the second moment closes for $-c_0'\sqrt{\ln k/k}\le x-1\le c_0\sqrt{\ln k/k}$, with $c_0'<\sqrt2$ and $c_0<\sqrt5$.
- Not written: the $1+o(1)$ for the disjoint pairs (a total-variation comparison, W2), and, below $\theta^*$, the failure bounds of Lemmas 2, 3 and B given the truncation event, which there has probability about $k^{-c^2/2}$.

## 3. The 9 of R1 (question 3)

**They do not fit Theorem 252's configuration, with or without a bounded $E$** (exact). In Theorem 252 the bulk points that $r$ sees include, by its (G4), points with $A=\emptyset$ that miss $G$, and these give $(0,\{g_0,d_1\})$ and $(0,\{g_0,d_1,e_0\})$. T lacks:
- $(0,\{g_0,d_1\})$ for 3 of the 9;
- $(0,\{g_0,d_1,e_0\})$ for 3;
- both for 3.

A block $G$ of $o(\log n)$ points cannot be seen by all of the $\approx n$ bulk points. The bulk points that $r$ sees must almost all see $G$, so $|G|\ge\log n-O(1)$, and the few that miss it form a pool: the 457 scoping's regime `('b',(1,64),1)`, with a boundary pool $x=\theta q=1$ and $E$ of one point.

**The core is the same.** In the 457 model the special points of the 9 are $r$ (cut 0) and the cut-2 witnesses $(1,\{g_0,g_1\})$, $(1,\{g_0,g_1,e_0\})$. The untruncated minimum is $-0.2787$ bits for all 9; the truncated minimum is 0; the binding patterns are the same two classes (with $E$ shared or not); $\theta=2$, $\lambda=\frac12$.

**What they would need:** Theorem 249(A)'s boundary pool (sizes shifted *upwards*, $\varepsilon_k\sqrt k\to\infty$, a Lemma 2ᴮ for the pool, a family $F_B$ or one frame on the upper side) combined with the truncated core, and the constant-count requirements as inert witnesses of a second stage (as in Theorem 250(II)).
- The upward shift of 249(A) puts the sizes on the upper side of the window of §2, where the fixed-level truncation has no caveat.
- But the joint treatment of the pool event (points defined by their arrows *out* to $G$) and the truncation of $N_S$ is not modelled here. No exact scheme search was done for the 9 in such a configuration; the 457 model is the only evidence.

**Answer to question 3:** the 9 need something else, a large-$G$ boundary-pool configuration plus the truncation, not Theorem 252's steered $G$.

## 4. The expected statement and the risks (question 4)

**Expected Theorem (for the 64 of closure L; heuristic).** Let $\tau=(0,T)$ have a scheme $\Sigma=(1,r_G,W)$ of Theorem 252 with (K1) and **(P)**. Then:
- **(a) Realisation in windows.** Let $0\le c_0<\sqrt5$, $0\le c_0'<\sqrt2$ and $W_k=\{n:-c_0'\sqrt{\ln k/k}\le n/(2k2^k)-1\le c_0\sqrt{\ln k/k}\}$. The probability that $\mathcal G_n$ realises $\tau$ tends to 1 uniformly on $W_k$. The proof is Theorem 252's, with:
  - the core of profile (P);
  - $Y_{tr}$ with $N_S\ge k$, the fixed critical level (W1);
  - Lemma 1 with the truncated pattern values, of order $a=2$ from the sloped zero;
  - Lemmas 2, 3 and B given the truncation. On the upper side of the window the truncation event has probability at least about $\frac13$, and it concerns the patterns, which Lemma 3 conditions on anyway. On the lower side its probability is only about $k^{-c^2/2}$, so these lemmas need failure bounds given $N_S\ge k$ (Chernoff bounds with means $\Theta(k)$ are enough; Lemma B's borderline bound must be checked). If that fails, the lower side is lost and (a) holds on the upper side only.

  So $\neg\hat\tau\notin ML^{as}$.
- **(b) Frames.** The frames are Theorem 252's $\mathcal F^\pm$, along $n_k=\lceil2(1\pm\varepsilon_k)k2^k\rceil$ with $\varepsilon_k\sqrt k\to\infty$ and $\varepsilon_k\le c_0\sqrt{\ln k/k}$ ($c_0'$ for the sign $-$).
  - $\mathcal F^+$ is not absent, so $\tau$ is not a counterexample to the finite frame property. This side has no caveat.
  - $\mathcal F^-$ is plausible again with the fixed level (W1; subject to the caveat of (a)).
  - One frame suffices. No family and no pigeonhole are needed.
  - Check: Theorem 252's own `frame` and `planted` functions, unchanged, give $\tau$ at $r$ for all 64 (part 5).
- **(c) Counts.** The table would move to 22,498 / 42,846 / 417. Adding the 64 of closure B (a second theorem or a part (d), with a bounded $E$) would give 22,498 / 42,910 / 353, leaving the 9 and the 344 open.
- **$ML^d$:** open, as for Theorems 247 and 249 to 252.

**Example** (closure L, 3 special points):
$$\tau_{tr}=(0,\{(0,\{g_0,d_1\}),(0,\{g_0,d_1,e_0\}),(0,\{g_0,g_1,d_1\}),(0,\{g_0,g_1,d_1,e_0\}),(1,\{g_0,e_0\}),(1,\{g_0,g_1,e_0\}),(1,\{g_0,g_1\})\})$$
- *Scheme:* $r_S=1$, $r_G=0$, $W=\{(1,\{g_0,g_1,e_0\}),(1,\{g_0,g_1\})\}$, cuts $0,2,2$.
- *Configuration:* $r$ has colour 0 and sees half of $S$, giving $(1,\{g_0,e_0\})$. Two witnesses of colour 1 are cut off from $S$ in both directions and see $G$; one sees $E$, the other misses it.
- *First moment at $2k2^k$:* $E[Y]=(1+o(1))\,k^{5/2}/(64\sqrt{2\pi})$ ($\log_2E[Y]=3.473$, $8.478$, $13.479$ against $3.479$, $8.479$, $13.479$ at $k=20,80,320$).
- *The failing pattern:* another $r'$ for the same $S$ and the same two witnesses.

The closure-B example is the same type with $(1,\{g_0\})$ added to $T$, with the same scheme and a bounded $E$.

**Risks.**
1. **The disjoint pairs under the truncation** (Step 1 of Lemma 1⁰; restated after the referee, W2). Every pair with $i\ge1$ or $q\ge1$ keeps its $O(1/k)$, since the truncated pair probability is at most the untruncated one and $E[Y_{tr}]^2\ge(\frac14-o(1))E[Y]^2$. Only the fully disjoint pairs need $1+o(1)$. Given both cores, the indicator pairs ($v\in M(S)$, $v\in M(S')$) are independent across the outside points. They are correlated only through the points that miss $S\cup S'$ (total mean $\theta k2^{-k}$) and the $2k+O(1)$ points of $Z\cup Z'$. A total-variation comparison with independent binomials suffices; no local limit theorem is needed. Under the fixed level the same argument is needed for a ratio of moderate-deviation tails. This is the only gap in Lemma 1.
2. **The lower side of the window** (W1). With the fixed level the second moment closes below $\theta^*$ too. But there the truncation event has probability only about $k^{-c^2/2}$, so Lemmas 2, 3 and B need their failure bounds given $N_S\ge k$. Chernoff bounds with means $\Theta(k)$ are fine; Lemma B's bound on the borderline clusters needs checking. If the lower side fails, the upper side alone still gives $\neg\hat\tau\notin ML^{as}$ and $\mathcal F^+$.
3. **Closure B** (the other 64). The core and its certificate are identical. But the steering must now produce an $E$ of a *fixed bounded* size inside the common successors of the witnesses that need $e_0$, and the frames must split the parts of $S$ (and possibly $G$) by their arrows to the points of $E$. This is a real change to Lemma 3 and to part (b), not checked here: the closure is exact, its realisation heuristic. Heuristically the steering count $\binom{|C_2|}{h}=k^{(1-o(1))\log k}$ still pays the polynomial costs, at $h=\log k+O(1)$.
4. **The 9:** a different family (§3); the risk is the largest there.
5. **Asymptotics:** as in Theorem 252, the steering needs $\log k\gg2^{s+|P_{\neg e}|}$ with $s\le8$, so there are no useful constants at realistic $k$.

**Nothing suggests "never" or a bounded first moment.** The first moment grows like $k^{s-1/2}$ at $\theta^*$. The three-block upper bound puts all 137 at $\theta_{up}=2$, critical, so the heuristic expectation stays: realised only near $2k2^k$, formulae in $ML^d$ if the upper bound is made a theorem. The first version of this scoping found a one-sided window; that came from truncating at the current tilt and is corrected (W1).

## 5. Controls (question 5)

- **The 124 of Theorem 252.** With their own schemes, all pass untruncated and truncated, with $a=\frac32$ for all. $\Psi_{tr}\ge\Psi$ for every pattern, with equality at the tangent patterns ($f=\frac12$). The truncation changes nothing there.
- **$T_2$.** It has no scheme in closure L or B with any cuts: the bulk with $A=\emptyset$ gives $(0,\{g_0,d_1\}\cup Y)$, which $T_2$ lacks. Its regime is the large block of Theorems 209 and 213, outside this family, so it does not test the route. The 457 model passed it with order $k^{1/2}$.
- **No proved-never type has a scheme.** In closure L or B, with either profile, none of the 22,498 proved-never types (by source) and none of the 11,422 heuristic nevers has a scheme (exact).
- **The 481.** The types with a scheme of (P) are exactly the 64 + 64 of the 128, in L and B respectively, all among the 137. Profile (K2) in closure B adds none.
- **Frames.** Theorem 252's `frame` ($\mathcal F^+$) and `planted` (k = 10, h = 6), unchanged, give $\tau$ at $r$ for all 64 of closure L. For closure B there is no frame code, so this is not checked.
- **Finite $k$.** At $\theta^*$ the first moment's loss tends to $\frac12$, and the sloped zero has order $k^{-2}$ at $x=1$. At the current tilt it decays above $\theta^*$ and grows below it. At the fixed level $k$ it is about $k^{c^2-2}$ below (part 4, second table).

## 6. Recommendation

1. **Theorem 253 for the 64 of closure L.** *(Done, 2 January 2027: [Theorem 253](statements/253-a-truncated-second-moment-for-the-critical-independent-set.md), with a two-sided window and the frame $\mathcal F^+$ only ($\mathcal F^-$ not claimed); refereed by an independent AI session, not reviewed by a person; adopted in the table, 22,498 / 42,846 / 417. The 64 of closure B and the 9 remain, recommendations 2 and 3.)* This is Theorem 252 with (K2) replaced by (P), the count truncated at the fixed critical level $N_S\ge\lceil(1-\lambda)\theta^*k\rceil=k$ (W1), and Lemma 1⁰ with the truncated pattern values (a sloped zero, $a=2$). It would have a two-sided window ($c_0'<\sqrt2$ below, $c_0<\sqrt5$ above) and frames $\mathcal F^\pm$. The lower side and $\mathcal F^-$ are conditional on Lemmas 2, 3 and B holding given $N_S\ge k$; if that is not settled, state the upper side and $\mathcal F^+$ alone.
   - New lemma: the $1+o(1)$ for the fully disjoint pairs under the two truncations (a total-variation comparison, W2).
   - Check script: the certificate of this scoping, the shapes, the frames of Theorem 252 (part 5 already passes).
   - Risk: small to moderate.
2. **Then the 64 of closure B.** *(Done, 2 January 2027: [Theorem 254](statements/254-a-single-point-of-type-e0-for-the-critical-independent-set.md); refereed by an independent AI session, not reviewed by a person; adopted in the table, 22,498 / 42,910 / 353. What it changed from the model: $E$ is a single point $\varepsilon$, not a set steered to a bounded size: $G$ has $3\lceil\log k\rceil$ points and is chosen so that exactly one point without an arrow into $S$ misses it; and $r$ sees **no** point of $G$ ($r_G=0$): the 2-types $(1,\{g_0,g_1,d_1,e_0\})$ and $(1,\{g_0,g_1,d_1\})$, which the model took from points of $G$ seen by $r$ and steered to see $E$ or to miss it, come from witnesses of cut 1. The passing normal forms are the same 1,024, and the model's schemes with $r_G=0$ are exactly the theorem's. The assumption W5, that a bounded $E$ leaves the bulk unchanged, holds for $E=\{\varepsilon\}$. A two-sided window and a frame only just above $2k2^k$, as for Theorem 253. The 9 remain, recommendation 3.)* The same core and certificate, with a bounded $E$: the steering to a fixed size inside the witnesses' common successors, and frames with parts split by $E$. Risk: moderate.
3. **Then the 9.** *(Done, 2 January 2027: [Theorem 255](statements/255-the-critical-independent-set-with-the-whole-pool-of-colour-one.md); refereed by an independent AI session, not reviewed by a person; adopted in the table, 22,498 / 42,919 / 344. What it changed from what was proposed: the pool is not put into the second moment, so the joint treatment of the pool event and $N_S$, named here as the largest risk, is not needed. The single point $\varepsilon$ of type $e_0$ is a fourth special point of Theorem 253's truncated core (cut 1), whose second moment is transferred; given the core, the pool (the points that see $S$ and are seen neither by $S$ nor by $\varepsilon$) is binomial with mean $xk$, and it is treated afterwards, in the conditional space, as Theorem 252 treats its block. $G$ is the whole pool, with no steering and no two-stage count of Theorem 249(A) or 250(II); for the six types with a successor of $r$ that must miss $G$, it is the pool without the successors of one bulk point $\nu$. The price is a one-sided window: only $\varepsilon_k\le n/(2k2^k)-1\le c_0\sqrt{\ln k/k}$ with $\varepsilon_k\sqrt k\to\infty$; the sizes at and below $2k2^k$, where the pool event would have to enter the second moment, are not claimed. No scheme search in a new configuration was needed: the nine types are described in closed form, as the types of Theorem 254 with one or both of $(0,\{g_0,d_1\})$ and $(0,\{g_0,d_1,e_0\})$ removed. One frame per type, with no family. Section 4's answer, that the 9 need a large $G$ at the boundary of the pool together with the truncation, stands; the obstruction and the core are as described there.)* A boundary-pool configuration (Theorem 249(A), Theorem 250(II)) with the truncated core. First an exact scheme search in that configuration (none exists yet), then the joint treatment of the pool and $N_S$. Risk: the largest.
4. **Theorem 252's Remark 2** (64 of the 128 have best $\Sigma=2$ in its closure, not $\Sigma=3$; the conclusion is unchanged): corrected in statement 252 (1 January 2027, W3).

## 7. What is exact and what is heuristic

**Exact (rational arithmetic, finite enumeration):**
- the 481 and the 137 from the caches;
- the closures L and B, the schemes of profiles (P) and (K2) over all 65,761 normal forms, and the fast search against every $W\subseteq T$ on the 481;
- the smallest $\Sigma$ in Theorem 252's closure with any cuts;
- the obstruction for the 9;
- every pattern value $\Psi$ and $\Psi_{tr}$ at $\theta^*=2$ with exact overlaps, against brute force for every direction profile with at most 6 special points;
- the failing class and its value $-1+\frac1{2\ln2}$; the zeros of $\Psi_{tr}$ and their $f$; $\Psi_{tr}\ge\Psi$;
- the shapes with $l\ge1$ positive untruncated (at least 0.0820 bits): a proof by hand for every profile (W4), checked by enumeration for the profiles with at most 5 special points;
- the controls on the proved-never and heuristic-never types;
- the closed forms of $\Psi_{tr}(\mu,2x)$ and the slope at the current tilt (algebra); the referee's closed form $2(1+\ln x-x)$ at the fixed level.

**Floating point:**
- the $N_S$-factors at finite $k$ (part 4), with the level at the current tilt and at the fixed level $k$;
- the first moment of the example.

**Heuristic:**
- that the truncated second moment is $1+o(1)$ for the disjoint pairs;
- that Lemmas 2, 3 and B hold given $N_S\ge k$ below $\theta^*$;
- the polynomial orders ($a=2$, $\frac52$; numerically supported);
- the window;
- that Lemmas 2, 3 and B survive the truncation;
- closure B itself, a model (W5), and the whole of its realisation (steering to a bounded $E$, frames);
- the 9's configuration (only the 457 model);
- the predicted counts.

**Not done:**
- no second moment is proved;
- no frame for closure B is built;
- no scheme search for the 9 in a pool configuration;
- profiles with 6 to 8 special points were not checked for shapes (their patterns were).

## Referee

1 January 2027, an independent AI session: **sound with fixes**; W1–W5 applied.
- **W1 (error):** the one-sided window came from truncating at the tilt at the current size. The truncation is now at the fixed critical level $m=\lceil(1-\lambda)\theta^*k\rceil=k$, which gives a two-sided window ($c_0'<\sqrt2$ below, $c_0<\sqrt5$ above) and makes $\mathcal F^-$ plausible again. The caveat on Lemmas 2, 3 and B below $\theta^*$ is recorded as a risk. The script now prints the fixed-level table (part 4, second table).
- **W2:** risk 1 restated. Only the fully disjoint pairs need $1+o(1)$, and a total-variation comparison suffices.
- **W3:** the correction to Theorem 252's Remark 2 ($\Sigma\ge2$; $=2$ for the 64 with $(1,\{g_0\})\in T$), also applied to statement 252.
- **W4:** the hand argument for partial overlaps is now the proof; the enumeration is a check.
- **W5:** closure B is stated to be a model.

**What it verified:**
- the direction and logic of the truncation: the pair factor $4^{-N}$ against $2^{-N}$; under the pair's tilt $N\sim\mathrm{Poi}(\theta k/4)$, below $\mu_t=\theta k/2$; the 457 formula reproduced;
- by hand at $\theta=2$, $\lambda=\frac12$:
  - the untruncated excess 0.7213 bits and the truncated one $1/\ln2-1=0.4427$;
  - the failing $\Psi=-0.2787$ becoming $\Psi_{tr}=0$, with the tangent pattern unchanged;
  - the closed form $\Psi_{tr}(\mu,2x)=\Psi(\mathrm{id},2x)+(2-C)+(x-1)$ and the order $k^{-2}$;
- the first moment's loss tending to exactly $\frac12$;
- the sizes of $\mathcal F^+$ lying inside the upper window;
- the smallest scheme, by hand;
- the script with `--reuse` (66 s) and from scratch (87 s), with identical outputs;
- all counts:
  - 1,536 / 1,024 normal forms with a scheme of (P); 64 + 64 of the 128; 962 of 962 against the slow search; 9 of 9 against brute force;
  - the failing value $(-1,\frac12)$; the zeros with $a=\frac52$ and $2$; the shapes at least 0.0820 bits;
  - the 124 of Theorem 252 passing with $\Psi_{tr}=\Psi$ at the tangent patterns;
  - 0 of 22,498 proved nevers and 0 of 11,422 heuristic nevers; $\tau$ at $r$ for 64 of 64;
- the arithmetic of the table.

Not reviewed by a person.
