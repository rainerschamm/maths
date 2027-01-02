# Scoping of the 457 critical types without a zero scheme (depth 3, one variable, p = 1/2)

*Status: by an AI session (1 January 2027). Heuristic unless marked "exact"; computational; not reviewed by a person. Script: `thesis/scripts/depth3_critical_457.py` (standard library; imports `depth3_g1_upper.py`, `depth3_g1_critical.py`, `depth3_g1_exact.py`, `depth3_critical_scoping.py`, `thm240_check.py` to `thm244_check.py` and does not copy them; cache `SCR/c457/results.pkl`; about 100 s from scratch with 2 processes, of which part 2b takes about 95 s, and 3.4 s with `--reuse`; needs the caches of `depth3_g1_upper.py`, `depth3_g1_critical.py`, `depth3_critical_scoping.py` and `thm244_check.py`). No statement is proved here.*

*Refereed by an independent AI session (1 January 2027); its findings W1 to W8 are applied below.*

*Later (1 January 2027): recommendation 1 (section 5) is done as [Theorem 250](statements/250-the-two-stage-count-at-margin-zero.md), Theorem 244's two-stage count with its first stage at margin 0 and no pool event (Lemma 1⁰ of Theorem 247 for $\Sigma_X$; so not the "level below the typical pool" of W1, but no level at all), one inert witness in the second stage: the 48 interior types (findings W1, W6) and the 108 boundary types (W2, with Theorem 249's upward shift; the several tangent patterns of W3 handled by the minimum order over all of them) are realised, in windows or along shifted sizes of density 0, by frames that are not absent; each best split recomputed and certified in exact rational arithmetic; whether their formulae are in $ML^d$ is open. Left of the 457: the 40 pool-LD edge zeros (recommendation 2), the 9 of R1 without a split at 0 and the 252 of R2 (recommendation 3); adopted in the table of [logic.md](logic.md), section 7: 22,498 / 42,618 / 645. Proof by an AI session, refereed by an independent AI session, not reviewed by a person.*

*Later (1 January 2027): recommendation 2 is done as [Theorem 251](statements/251-the-two-stage-count-at-margin-zero-with-the-pools-large-deviation.md): the first stage is Theorem 249(B) for $\Sigma_X$ with the pool made large to $\lceil\log n+\log\log k\rceil+1$ points, one point more than the final pool, at the price of the constant $1/x^*=2$, not the $2^{-(j_2+m)}$ expected in section 5; the second stage keeps all but at most one point; a new spread condition gives the anti-concentration of the borderline weights. The positivity of the other patterns is now certified in rational arithmetic (smallest margin 0.0569 nats). All 40 are realised in windows of density 0 and by frames that are not absent; whether their formulae are in $ML^d$ is open. Left of the 457: the 9 of R1 without a split at 0 and the 252 of R2 (recommendation 3); adopted in the table: 22,498 / 42,658 / 605. Proof by an AI session, refereed by an independent AI session, not reviewed by a person.*

*Later (1 January 2027): the plain part of recommendation 3 is done as [Theorem 252](statements/252-a-critical-independent-set-with-a-steered-colour-one-block.md), for exactly the 124 types of R2 that the model of part 3 closes without the truncation. The circularity of §3 is broken by the order of the argument: the *core* (an independent set $S$ at $\theta^*=2$, $r$ forbidden every point without an arrow into $S$, witnesses, exactly one special point of cut 2 and none of cut 0) has an event that does not mention $G$, and its second moment is Theorem 247's Lemma 1⁰ at margin 0 (order $a=\frac32$); then $G$, of about $\log k-\log\log k$ points, is steered in the conditional space given the core by a plain second moment over its $k^{(1-o(1))\log k}$ choices (key lemma (a) of recommendation 3). Unlike the model, $r$ does not see the points of $E$; the 2-types of colour 0 without $d_1$ come from witnesses of cut 1. All 124 are realised in windows of density 0 around $2k2^k$ and by two frames $\mathcal F^\pm$ (no family); $ML^d$ open. Left of the 457: the 128 of R2 that need the truncation (in the configuration of Theorem 252, $r$ has colour 0 and every scheme has two witnesses of cut 2; the pattern sharing them but not $r$ is the failing $-0.2787$-bit pattern) and the 9 of R1 without a split at 0, key lemma (b); adopted in the table: 22,498 / 42,782 / 481. Proof by an AI session, refereed by an independent AI session, not reviewed by a person. Later (2 January 2027): 64 of the 128 by [Theorem 253](statements/253-a-truncated-second-moment-for-the-critical-independent-set.md), Theorem 252's core with the cut profile (P) and a second moment truncated at $N_S\ge k$ (key lemma (b) for them, after the [truncation scoping](depth3-truncation-scoping.md)); left the 64 of R2 that need a bounded $E$ and the 9; table 22,498 / 42,846 / 417. Then (2 January 2027) those 64 by [Theorem 254](statements/254-a-single-point-of-type-e0-for-the-critical-independent-set.md), the same truncated core with a single point of type $e_0$ and a block $G$ of $3\lceil\log k\rceil$ points that exactly one point without an arrow into $S$ misses; left the 9 of R1; table 22,498 / 42,910 / 353. Then (2 January 2027) the 9 by [Theorem 255](statements/255-the-critical-independent-set-with-the-whole-pool-of-colour-one.md), that core with the single point of type $e_0$ as a special point and the whole pool of colour 1, just above $2k2^k$; no critical type is left; table 22,498 / 42,919 / 344.*
- The referee reproduced every count.
- It rechecked the 48 interior types exactly: $\theta^*q_X=3/2$; $\theta^*=4$ for 44 of them ($q_X=3/8$, $\lambda=1/4$) and $\theta^*=8$ for 4 ($q_X=3/16$, $\lambda=1/8$); $q_D=1$ and $e=1$ throughout. Exactly one overlap pattern is at 0, the identity. Every other pattern is at least 0.721 bits (certified). The stage-2 margin at $a=x=3/2$ is 0.877 bits.
- It tested the edge zeros on samples.
- It found that none of the 457 overlaps with the types settled by Theorems 247 and 249 or by the witness search.

**What the referee corrected:**
- **W1 (error):** for the 48 interior types, Theorem 244's level cannot be raised above 1. A *modified* Theorem 244 is needed (§2, §5).
- **W2 (overclaim):** for the 148 edge zeros, "stage 2 exactly 0" holds only at a corner that Theorem 244 excludes.
- **W3–W5:** several wordings were stronger than the evidence.
- **W6:** the recommendation is reordered.
- **W7:** the relation to the earlier "no zero scheme" claim is now stated.
- **W8:** fixes to the script and to §6.

The aim is to choose the next theorem for the 457 types in the row "critical, no zero" of the table in [logic.md](logic.md), section 7. These types are critical for the three-block upper bound: its exponent is exactly 0, and the sizes where it is not negative are $\theta^*k2^k$ with $\theta^*=1/A$, $A=2^C$ ([depth3-g1-critical-structure.md](depth3-g1-critical-structure.md)). They have no lower configuration at exponent 0 in the scoping of the critical types ([depth3-critical-scoping.md](depth3-critical-scoping.md)), nor, for any witness set $W$, in the exhaustive witness search ([depth3-witness-search.md](depth3-witness-search.md)).

**How this fits with those notes (W7).** Those searches did not include Theorem 244; the witness-search cache records its best value as None. Their statement that no scheme reaches 0 (best values −0.501 to −0.024) is therefore about Theorems 240 to 245 and 247 without Theorem 244. Theorem 244 reaches 0 for 196 of the 457: the 166 already known at 0 in floating point and 30 more found here (§2). Even for these, 0 is reached only at the corner $a=b=1$, $\beta=0$, or, for the interior kind, with the level below its range. So Theorem 244 as stated settles none of them, and there is no contradiction.

## 0. The data: three groups

The regime of the upper bound that reaches 0 together with the type's positive requirements (`depth3_critical_scoping.requirement_class`) splits the 457 into three groups:

| group | types | regime of the upper bound | $\theta^*$ | what the type needs beyond a polynomially abundant class |
|---|---:|---|---|---|
| R1-244 | 166 | a block $G$ of at least $\log n$ points; a 2-type produced only by $O(1)$ bulk points that miss $G$ | 2 (32), 4 (134) | the inert bulk types $(0,\{g_0,d_1\})$ or $(0,\{g_0,d_1,e_0\})$, sometimes also $(0,\{g_0\})$ or $(0,\{g_0,e_0\})$, a constant number of times |
| R1-other | 39 | the same | 2 (13), 4 (26) | the same (one type needs nothing) |
| R2 | 252 | a block $G$ (and often $E$) of size $o(\log n)$ | 2 (all) | 56 nothing; the others $(1,\{g_0,d_1\})$, $(1,\{g_0,g_1,d_1\})$, $(0,\{g_0\})$, $(0,\{g_0,e_0\})$ (constant, or constant where the model cannot tell) |

- **R1-244:** in Theorem 244's stored search, its two-stage count reached 0 in floating point for these types (within $10^{-9}$). They were not counted, because its criterion asks for a value $>0$.
- **R1-other:** the stored Theorem 244 value is $-1.0$ for 30 types, $-0.0861$ for 6 and $-\infty$ for 3.

## 1. The upper side: no candidates for "never" or "bounded" in these models

**The polylog model** (`depth3_g1_critical.a_model`, the model of [depth3-g1-critical-structure.md](depth3-g1-critical-structure.md) in the regime used; heuristic). It gives the order $k^{a^*}$ of the first moment at $\theta^*$:
- R1: $a^*$ from $0.5$ to $4$.
- R2: $0.5$ for 104 types, $1.5$ for 68, $2.5$ for 64, and $-0.5$ for 16.
- No type has $a^*=0$.

The 16 types with $-0.5$ take a block of size $o(\log n)$ at its limit. They are counted as an artefact only because of the steering argument that the referee of the critical-structure note gave for one type; that argument has not been checked for the others (W4).

**The exact finite-$n$ union bound** (`depth3_g1_critical.exact_along` with `depth3_g1_exact.py`). It applies where $E$ is bounded, which covers all 205 types of R1.
- It evaluates the heuristic union bound, cut off at $|E|\le3$, exactly along $n=\theta^*s2^s$ for $s=30,\dots,1000$.
- Its log is 2.4 to 35.7 bits and grows in every case.
- The fitted power of $s$ equals the union-bound form plus $0.000$ to $0.115$.
- A growing union bound excludes nothing. It only fails to give a "never" candidate.
- For R2 the tool does not apply, because their blocks are $o(\log n)$.

**`core_sum`: a model first moment of the core** ($S$, $r$, the witnesses, $\lambda=p_M$, the Poisson tail of the pool when $|G|\ge\log n$). It is evaluated without asymptotics in $s$ and is not a bound. By construction it leaves out the $o(\log n)$ block.
- At $\theta^*$ its fitted powers are 0.7 to 4.1.
- At $\theta^*(1\pm\frac14)$ it is below $-8$ bits at $s=1000$ for every type, though still positive at $s=60$.

**Answer to question 1.** These models give no candidate for "never" (a decaying first moment) or for the bounded kind of Theorem 229. For R2 this assumes the steering lemma. All 457 are **candidates for ML^d** (not realised outside a set of sizes of density 0). That becomes a theorem only once the upper bound is made rigorous for them. The three-block bound is a heuristic ([depth3-g1-upper-scoping.md](depth3-g1-upper-scoping.md)); Theorems 239 and 246 prove only its "never" part. For R1 the natural route is the exact finite-$n$ union bound, as in Theorems 209, 228 and 232.

## 2. Lower side, R1: Theorem 244 at margin 0, modified

**Exact facts.** These are computed in rational arithmetic unless stated otherwise. The value of a scheme is still Theorem 244's criterion, not a proof that the type is realised.

- **Stage 1.** For each of the 166 stored splits $X+E$, the stage-1 patterns of (K3i) at level $a=1$ that are at 0 form one class with the same $(C,m_m,\lambda_2,q_{11})$. This class is identified in floating point with tolerance $10^{-7}$ (W3). Its tangency is exact in each case, of three kinds:
  - boundary, $x=\theta^*q_X=1$: 120 types ($\theta^*=2,4,8$; $q_X=1/2,1/4,1/8$);
  - pool large deviation (pool-LD), $x=1/2$: 34 types ($\theta^*=4,8$);
  - interior, $x=3/2$: 12 types ($\theta^*=4,8$).
- **Several patterns per class.** For the boundary types, `ext_table` often holds 2 or 3 tangent overlap patterns in that class, with different $J$. The order below uses $J_{\min}$, and a shape bound would have to handle all of them. For the 48 interior types (see below), the identity is the only tangent pattern; the referee checked this.
- **The other patterns.** Where the level term vanishes ($x\ge1$), every other stage-1 pattern is rigorously positive, with rational bounds for the logarithms; the smallest certified bound is $0.5$ nats. For the pool-LD types the tangency is exact (from the exact $q_{11}$ table), but the positivity of the other patterns is checked in floating point only (smallest $0.082$ bits).
- **$|E|=1$** in every split.
- **Stage 2 at the corner.** At $a=b=1$, $\beta=0$ stage 2 is exactly 0: $\rho_1(1,\frac12,1)=\ln2$, so $e-\rho_1/\ln2=0$. **This corner is outside Theorem 244's range** (W2). At every admissible $(a,\beta)$ one stage is strictly negative: for boundary types $-\Theta((a-1)^2)$, for pool-LD types about $-(a-1)$. So both stages vanish only in the limit $a\to1$, $\beta\to0$.

**The seeded search (part 2b; tangencies exact as above).** The stored results of Theorem 244 came from the greedy closure in its script. I reran Theorem 244's own `value_X` on every split of the seeded schemes of `depth3_critical_scoping.all_schemes`: from the empty witness set and from every single 2-type, with the builder of Theorem 242.
- Every one of the 166 types of R1-244 has a split at 0.
- **30 of the 39 types of R1-other** also have one; their stored value $-1.0$ came from the greedy scheme.
- In all there are 1,574 splits at 0, a median of 6 per type.

Keeping the best split for each type (interior before boundary before pool-LD, then the largest order):

| first stage | stage 2 | R1-244 | R1-other | heuristic order $k^a$ |
|---|---|---:|---:|---|
| interior, $x=3/2$, $\theta^*=4$ (44) or $8$ (4) | positive at a level $a\in(1+\beta,x)$, **outside Theorem 244's range** | 40 | 8 | 2.5, 3.5 |
| boundary, $x=1$, $\theta^*=2,4,8$ | 0 only in the limit $a\to1$, $\beta\to0$ | 92 | 16 | 0.5 to 3.5 |
| pool-LD, $x=1/2$, $\theta^*=4,8$ | 0 only in the limit | 34 | 6 | 1.0 to 3.0 |
| none | | 0 | 9 | |

The order is $a=J_{\min}-\frac12$ for the binding class; for pool-LD, subtract a further $\frac12+\log_2(1/x)$ (corrected 1 January 2027, referee of Theorem 251). It is heuristic, as in Theorem 247.

**The interior kind needs a modified Theorem 244 (W1).** Theorem 244 requires the level $a>\theta q_X=3/2$. At any such $a$, stage 1 pays $2\tau^{(a)}-J^{(a)}>0$ on top of a pattern already at 0, so (K3) fails. The zero is reached only for $a\le\theta q_X$. The modification takes the level below the typical pool, $a\in(1+\beta,\theta q_X)$, which changes three things:
- Lemma 3 (A1) loses its upper pinning; binomial concentration at $x\log n$ takes its place.
- Lemma 1 becomes Lemma 1⁰ of Theorem 247 for $\Sigma_X$, without (K1).
- Part (c) still holds, since $x2^{-e}=3/4<1$.

The referee's exact check found a stage-2 margin of 0.877 bits at $a=x=3/2$.

**What the edge zeros need (W2, W6; heuristic).**
- All 148 edge zeros have $e=1$. Given stage 1, the stage-2 count is then a sum of conditionally independent indicators, so its variance is at most its mean.
- The real task is stage 1 delivering a pool of $L+j_2+m$ points, $j_2=\lceil\log\log L\rceil$. This is what must replace $\beta$: a pool of $\log n+\omega(1)$ points.
- Given such a pool, the expected number of ways to keep $L+j_2$ of its points is polylogarithmic. The exact table of part 4 gives:

  | extra points $m$ | $L=64$ | $L=1024$ |
  |---:|---:|---:|
  | 1 | 4.3 | 32 |
  | 2 | 76 | 8,296 |

- **Boundary kind (108 types):** under Theorem 249's upward shift of the sizes, the pool fluctuates by $\sqrt L$, so the $j_2+m$ extra points come for free.
- **Pool-LD kind (40 types):** the pool costs an extra factor of about $2^{-(j_2+m)}$, about $1/\text{polylog}$, against a first moment of order $k^a$ with $a\ge1$.

**Answer to question 2.** Yes, with Theorem 244's configuration, modified. Its inert witnesses, split off as stage 2, are exactly the $O(1)$ exceptional bulk points of the upper regime. Its stage 1 is a zero of the kinds that Theorems 247 and 249 handle: interior for 48 types, boundary for 108, pool-LD for 40. All the zeros are exact dyadic tangencies. Theorem 244 as stated reaches none of them: the interior ones need the level below the typical pool, and the edge ones need $\beta$ replaced by a pool of $\log n+\omega(1)$ points. 9 types of R1-other have no split at 0.

## 3. Lower side, R2 (and the 9): the upper bound's own configuration with a truncated count

Part 3 sets up a model second moment on the configuration of the upper bound's critical regime. The configuration has:
- the independent set $D=S$ at $\theta^*=1/A$;
- the point $r$ and the witnesses of the smallest critical $Q$;
- the blocks $G$ and $E$ of the regime. In R2 the $o(\log n)$ block $G$ can be steered: it has superpolynomially many choices, as in Theorem 226.

The overlap patterns allowed are:
- $S$ shared;
- $r$ shared or not;
- a subset of the witnesses shared, each role only with the same role;
- a bounded $E$ shared or not.

The probability $\lambda_2$ that a small point is forbidden in both configurations is computed exactly. Where the pool deviates, Theorem 243's pool term enters, with an approximate $q_{11}$.

Besides Theorem 240's untruncated $\Psi$, the model computes a truncated value, with the count of small points truncated at the first moment's tilt $(1-\lambda)\theta k$ (the device of Theorem 229, "the condition restored"):
$$\Psi_{tr}(\mu)=\log(e\theta)-C(\mu)-\theta\,[(1-\lambda)\ln\tfrac{1-\lambda_u}{1-\lambda}+\lambda]/\ln2,\qquad \lambda_u=2\lambda-\lambda_2 .$$
$\Psi_{tr}\ge\Psi$, with equality at the identity. For patterns that share $S$ the truncation is legitimate, since the number $N_S$ of small points depends on $S$ only, and the pair cost $\theta[(1-\lambda)\ln\frac{1-\lambda_u}{1-\lambda}+\lambda]\le\theta\lambda_2$.

**Results.** The zeros are exact where the logarithms are of powers of 2, which covers all of R2.

| group | passes the model (all patterns $\ge0$ at $\theta^*$) | of these, only with the truncation | binding | order $k^a$ |
|---|---:|---:|---|---|
| R2 | 252 of 252 | 128 | interior, $\theta^*=2$, $\lambda=\frac12$ | $k^{1.5}$ for all |
| R1-other, the 9 without a split | 9 of 9 | 9 | boundary pool, $\theta^*=2$ | $k^{1.5}$ |

**Controls.**
- The model passes all 716 critical types that do have a zero scheme. $\theta^*$ agrees with the critical scoping's $\theta^*/2^d$ for all 716; the order $a$ agrees for 702 and is 1 higher for 14. All 716 pass without the truncation too, so **this control does not test the truncation** (W5).
- $T_2$ passes with order $k^{0.5}$, the order of Theorem 213.
- On the 166 types of R1-244 the model and Theorem 244 agree that they pass, and their kinds match: boundary/boundary 52, pool-LD/tight 34, boundary or interior/large pool 80.

**What the truncation does, and the risk (W5).** The 128 types of R2 that need the truncation, and the 9, have one failing untruncated pattern, with value $-0.2787$ bits. It shares $S$ and two witnesses of cut 2, but not $r$. At $\theta=2$, $\lambda=\frac12$, a pattern whose two forbidden events are independent has $\Psi_{tr}=2-C$, exactly 0 for $C=2$. For these 137 types the binding pattern sits at margin 0 *because of* the truncation, so the outcome depends on three things that are not checked:
- **Partial overlaps of $S$**, which the model does not include.
- **Cross-role patterns** (a role onto a different role), which the model also leaves out. These two gaps could flip the sign.
- **A circularity.** The core event assumes that every point of $M(D)\setminus E$ sees $G$, but $G$ is steered afterwards.

$q_D=1$ is plausible, since $E$ has about $2\log k$ points.

**Why the existing families fail on R2** (heuristic; a sample of 92, from prototypes that were not kept). In R2 every point of $S$ gets its $e_0$ from the small block $E$, which a small $G$ determines, so $q_D=1$. Theorems 240 to 245, 247 and 249 give $e_0$ through a designated point $z$ or a pool, at a cost $q_D<1$ per point of $S$, or they need a block of $\log n$ points. With the truncation applied to those families, only 15 of the 92 reach 0.

**Answer to question 3.** Yes, in the model. The configuration:
- $S$ critical at $\theta^*=2$;
- $r$ and the witnesses;
- a 226-style $G$ of about $\log k-\log\log k$ points, chosen among superpolynomially many, that determines a small $E$ of order $\log k$ supplying $e_0$ to every point of $S$.

It matches the upper bound at 0 for all 252 types, with an interior tangency at $\theta^*=2$ and order $k^{3/2}$. The plain second moment suffices for 124 of them; the other 128 need the truncated count, with the risks above.

## 4. Cross-check: what each route would settle

This is what each route would settle if it were made a theorem. None is a theorem yet.

| route | types | kind of result |
|---|---:|---|
| modified Theorem 244 (level in $(1+\beta,\theta q_X)$), stage 1 interior | 48 | realised by random frames in windows of density 0 around $\theta^*k2^k$; frames that are not absent, as in Theorems 224 and 247 |
| Theorem 244 with a pool of $\log n+\omega(1)$ points, stage 1 boundary, under Theorem 249's shift | 108 | the same |
| the same, stage 1 pool-LD | 40 | the same, paying $1/\text{polylog}$ for the pool |
| the upper configuration with small steerable $G$ and $E$ (plain second moment) | 124 of R2 | the same |
| the same with the truncated second moment | 128 of R2 + 9 of R1 | the same |
| never, bounded (Theorem 229's kind), or at all sizes | 0 | none in these models |

Each of the 457 would move from "critical, no zero" to "realised in windows". Whether its formula lies in ML^d would stay open, as for Theorem 247, until the upper bound is a theorem for it. Nothing would be left unclassified at this level, since the model covers all 457. The 801 unclassified types would drop to the 344 open ones (316 of pattern (B), 28 of pattern (A)).

## 5. Recommendation (revised after the referee, W1 and W6)

1. **First: a modified Theorem 244 at margin 0 for the 48 interior and the 108 boundary types (156).** *(Done, 1 January 2027: [Theorem 250](statements/250-the-two-stage-count-at-margin-zero.md), all 156.)*
   - *Interior (48):* the level lies below the typical pool, $a\in(1+\beta,\theta q_X)$, with the changes listed in §2 (binomial concentration at $x\log n$ in (A1), Lemma 1⁰ for $\Sigma_X$, part (c) since $x2^{-e}=3/4$). These are the cleanest cases: the identity is the only tangent pattern, the other patterns are at least 0.721 bits, and the stage-2 margin is 0.877 bits.
   - *Boundary (108):* $\beta$ is replaced by a pool of $L+j_2+m$ points, which is free under Theorem 249's upward shift. Stage 2 is a sum of conditionally independent indicators with a polylog mean, since $e=1$. The shape bound must handle the 2 or 3 tangent patterns per class.
   - Risk: small for the interior types, moderate for the boundary ones.
2. **Then: the 40 pool-LD types.** *(Done, 1 January 2027: [Theorem 251](statements/251-the-two-stage-count-at-margin-zero-with-the-pools-large-deviation.md), all 40.)* Stage 1 must deliver the larger pool, at a cost of about $2^{-(j_2+m)}$ against $k^a$ with $a\ge1$. Here the positivity of the other patterns is so far checked only in floating point.
3. **Then: R2 (252) and the 9, a new family.** *(The plain part done, 1 January 2027: [Theorem 252](statements/252-a-critical-independent-set-with-a-steered-colour-one-block.md), the 124 that need no truncation; the 128 of R2 and the 9 with the truncation remain; 64 of the 128 done as [Theorem 253](statements/253-a-truncated-second-moment-for-the-critical-independent-set.md), 2 January 2027; the 64 with a bounded $E$ done as [Theorem 254](statements/254-a-single-point-of-type-e0-for-the-critical-independent-set.md), 2 January 2027; the 9 done as [Theorem 255](statements/255-the-critical-independent-set-with-the-whole-pool-of-colour-one.md), 2 January 2027, refereed by an independent AI session, not reviewed by a person, adopted in the table, 22,498 / 42,919 / 344: with this the recommendations of this scoping are all done and none of the 457 is left. What it changed from what was proposed: the pool is not put into the second moment, so the joint treatment of the pool event and $N_S$, which the truncation scoping named as the largest risk, is not needed. The single point $\varepsilon$ of type $e_0$ is a fourth special point of Theorem 253's truncated core (cut 1), whose second moment is transferred; given the core, the pool (the points that see $S$ and are seen neither by $S$ nor by $\varepsilon$) is binomial with mean $xk$, and it is treated afterwards, in the conditional space, as Theorem 252 treats its block. $G$ is the whole pool, with no steering and no two-stage count of Theorem 249(A) or 250(II); for the six types with a successor of $r$ that must miss $G$, it is the pool without the successors of one bulk point $\nu$. The price is a one-sided window: only $\varepsilon_k\le n/(2k2^k)-1\le c_0\sqrt{\ln k/k}$ with $\varepsilon_k\sqrt k\to\infty$; the sizes at and below $2k2^k$, where the pool event would have to enter the second moment, are not claimed. No scheme search in a new configuration was needed: the nine types are described in closed form, as the types of Theorem 254 with one or both of $(0,\{g_0,d_1\})$ and $(0,\{g_0,d_1,e_0\})$ removed. One frame per type, with no family.)* It takes the upper bound's configuration with a steerable 226-style $G$ that determines a small $E$, and a second moment truncated at the tilt as in Theorem 229.
   - *Key lemmas:* (a) steering: given the core, some $G$ of about $\log k-\log\log k$ points has the required $E$, and breaking the circularity of §3 is part of this; (b) the truncated second moment over all patterns, including partial overlaps of $S$ and cross-role patterns.
   - Start with the 124 types that need no truncation.
   - Risk: the largest, for the reasons in §3. The requirements of R2 that the model could not pin down are treated as steerable points.

**Expected outcome, if all three steps hold.** All 457 would be realised in windows of density 0, as in Theorem 213, by frames that are not absent. Their formulae would be outside ML^as, and in ML^d only if the upper bound is also made a theorem for them. None would be never and none realised at all sizes.

## 6. What is exact and what is heuristic

**Exact (rational arithmetic):**
- the tangencies of the binding classes in parts 2 and 2b, where the logarithms are of powers of 2. This includes the pool-LD tangencies, which use the exact $q_{11}$ table;
- the tangencies in part 3 for R2, and the 132 R1-244 and 33 R1-other types decided there;
- the rigorous positivity of the other patterns where $x\ge1$: 132 types in part 2, 156 in part 2b, all 252 of R2 and 33 of R1-other in part 3;
- the exact finite-$n$ values of the heuristic union bound in part 1;
- the thinning table;
- the value of stage 2 at the corner $a=b=1$, $\beta=0$. This is exact but outside Theorem 244's range, so it is not a fact about the theorem.

**Floating point only:**
- identifying the class at 0 (tolerance $10^{-7}$);
- the positivity of the other patterns for the pool-LD types in parts 2 and 2b;
- in part 3, the pool zeros of R1 (34 of R1-244 and 6 of R1-other), which use an approximate $q_{11}$.

**Heuristic:**
- the upper bound as a whole, except its "never" part, which Theorems 239 and 246 prove;
- the grouping into regimes;
- the orders $k^a$;
- `core_sum` and `a_model`;
- the artefact reading of the 16 types with $a^*=-0.5$;
- the truncation device;
- the model of part 3 (each role only with the same role, no partial overlaps of $S$, the circularity of the steering);
- the handling of the edge by a pool of $L+j_2+m$ points;
- the treatment of requirement points as steerable or stage-2 points;
- the explanation of why the existing families fail on R2, which rests on a sample.

**Not done:**
- no second moment is proved;
- no frame is built;
- no per-type certificate is written.
