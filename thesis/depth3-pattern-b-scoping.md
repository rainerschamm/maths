# The 477 types of pattern (B) and the 2 that do not force $d_1$: a scoping (31 December 2026)

**AI scoping, heuristic, not reviewed by a person.** *Adopted 31 December 2026 (HISTORY, step 376): the 17 types of sections 2 and 3 (15 by Theorem 223 with $h=0$, the 2 by Theorem 226 with $s=0$) are counted as realised in the table of [logic.md](logic.md), section 7, by [`scripts/depth3_table.py`](scripts/depth3_table.py) (a row of their own; it reads this script's cache and re-certifies the 15), which then read 22,498 / 42,210 / 1,053; remarks in [Theorems 223](statements/223-a-realisation-criterion.md), [224](statements/224-frames-for-the-realisation-criterion.md) and [226](statements/226-a-realisation-criterion-with-a-near-dominating-set.md). The heuristic levels of section 4 are not adopted.* *Recommendation done (31 December 2026; HISTORY, steps 378 and 379): the theorem of section 6 is [Theorem 248](statements/248-theorem-223-with-overlap-patterns-and-a-pool-large-deviation.md), at level L2, without witnesses inside $S$ and with the cross placements reduced to patterns (Lemma R there: the scoping's cross estimate missed a factor $2^{-l}$). It realises exactly 146 of pattern (B), as estimated here, and 2 open types of pattern (A), 106 of the 148 at all sizes, as a lower bound (its search for (K2) is not exhaustive); adopted in the table, which now reads 22,498 / 42,358 / 905 (316 of (B) left).* *By an AI session; refereed by one AI session (31 December 2026), not reviewed by a person; see "Referee check" at the end. Script: [`scripts/depth3_pattern_b.py`](scripts/depth3_pattern_b.py) (standard library, 2 processes). A full run took 689 s wall-clock (1,226 s CPU) on 31 December 2026, after the referee's fixes; `--reuse` repeats the report, the frames, the control and the estimate from `SCR/patb/results.pkl` in 147 s. It needs the caches of [`depth3_witness_search.py`](scripts/depth3_witness_search.py) and its predecessors. Each result below is marked as **exact** (decided by an existing theorem's hypotheses, with that theorem's own code, and certified in rational arithmetic where stated), **heuristic** (the exponent that an unproved extension of a theorem would give) or **conjecture**.*

Background:
- the witness search [depth3-witness-search.md](depth3-witness-search.md): 1,070 types left, among them 477 open types of pattern (B) and 2 that do not force $d_1$;
- the three-block upper bound [depth3-g1-upper-scoping.md](depth3-g1-upper-scoping.md), which is positive ("open") for all 477;
- [Theorems 223](statements/223-a-realisation-criterion.md), [224](statements/224-frames-for-the-realisation-criterion.md), [226](statements/226-a-realisation-criterion-with-a-near-dominating-set.md), [227](statements/227-colouring-the-points-that-the-independent-set-misses.md), [240](statements/240-a-two-block-realisation-criterion.md), [241](statements/241-the-two-block-criterion-with-a-pool-large-deviation.md) and [243](statements/243-the-two-block-criterion-with-the-joint-pool-rate.md).

Notation: $X=(0,\{g_0,g_1,d_1\})$, $X^e=(0,\{g_0,g_1,d_1,e_0\})$, $Y^e=(0,\{g_0,g_1,e_0\})$, $Z^e=(0,\{g_0,d_1,e_0\})$. Pattern (B) means $X\notin T$, $X^e,Z^e\in T$, $Y^e\notin T$. So a successor of $r$ of colour 0 that sees $D$ and $G$ must also see $E$, and one that sees $G$ and $E$ must also see $D$: the points of type $d_1$ **and** those of type $e_0$ must both be nearly dominating.

## Summary

- **The obstruction is the same for all 477 and is exact.** The two-block schemes (Theorems 240 to 245, 247) and Theorem 227 produce the bulk 2-type $X$ at the profile $A=\emptyset$, whatever $W$ is, and $X\notin T$. Theorem 226 produces $Y^e$ at the profile $(0,\emptyset)$, which has positive weight, and $Y^e\notin T$. So no witness set can help. The cause is the configuration: pattern (B) needs nearly dominating sets of type $e_0$ **and** of type $d_1$. In the two-block criteria and Theorem 227 the $e_0$ points are boundedly many special points; in Theorem 226 they form a nearly dominating pool when $\theta m_e>1$, but the dominating colour-1 block is $G$, of type $g_1$, not a $d_1$ set, which gives $Y^e$. *(Corrected 31 December 2026, after the book referee: Theorem 226 does have a nearly dominating $e_0$ pool.)* Section 1 gives the details.
- **Theorem 223 is the right configuration**, as stated: an independent set $S$ of $k\approx\log n$ points, a bounded set $G$, and the pool $E$ of the $e_0$-like points without an arrow into $S$. Its 2-types close (H1) for **all 477** types for some $W$. With every witness set, $h\in\{0,\dots,4\}$, $r_S$, $r_G$ and both sides of $1/m_e$, its (H3) holds for **15** types. All 15 have $h=0$, and are certified exactly. Theorem 223(a) applies to them as stated, and Theorem 224 then gives frames that are not absent; one of the 15 has a window of ratio more than 2, so it is realised at all sizes (223(b)). The script `thm223_check.py` missed these 15 because it never tries $h=0$ when $T$ contains $g_1$. The statement only requires $h\ge1$ if some member of **$W$** contains $g_1$ (section 2).
- **The 2 types that do not force $d_1$ satisfy Theorem 226 as stated (exact)**, with $s=0$ and $W=\{(0,\{g_0\}),(1,\{g_0,g_1\})\}$. The greedy closure of `thm226_check.py` fails at $W=\emptyset$, because $r$ then has the 1-type $d_1$. The frame $\mathcal F'_{\Sigma,\theta}$ of 226(b) was built, and the type at $r$ is $\tau$ (section 3).
- **Heuristic: the rest needs Theorem 223 sharpened in the way Theorems 240, 241 and 243 sharpened the two-block criterion.** Three sharpenings:
  - the overlap patterns $\lambda_2(\mu)$, $C(\mu)$, in place of Lemma 1's crude $\lambda$ and $N_2$;
  - the large deviation of the pool $E$, $\tau(\theta m_e)$;
  - the joint rate $2\tau-J$.

  At the last of these levels (L2), **161 of the 477** pass: the 15 of Theorem 223 and **146 new**. 121 of the 161 (the 15 included, so 106 of the 146 new) have a window of ratio more than 2, so they are realised at all sizes if the extension holds. **316** stay left, all with a best value between $-3.4$ and $-0.106$ bits per $k$; none is critical (section 4). (Counts after the referee's fix W3; the first run, which evaluated patterns only for the 4 schemes with the best identity value, had 152, 137, 110 and 325.)
- **What separates passing from failing** is mainly the number $a$ of 2-types in $T$ without $e_0$ (apart from $X$). Each needs a witness that must miss the whole of $E$, which halves the pool. This shows up in the count of 2-types of $T$ without $e_0$:

  | 2-types without $e_0$ | 0 | 1 | 2 | 3 | 4 |
  |---|---|---|---|---|---|
  | pass at some level | 13 | 80 | 68 | 0 | 0 |
  | left | 6 | 56 | 133 | 104 | 17 |

  The second factor is the colour-1 witnesses with two blocks to $S$ ($N_2$).
- **No contradiction with the upper bound.** No lower value exceeds the three-block upper bound. 10 of the 316 have even the identity pattern (the first moment of this configuration) $\le0$ at the schemes searched ($h\le2$, the patterns of at most 8 schemes per type, no cross placements); for them this configuration does not seem to work, although the upper bound is positive (between 0.36 and 1.83). Either another placement of the witnesses exists, or the upper bound's choice of witness sets is too weak. This is flagged, not resolved (section 5).
- **Recommended next theorem** (section 6; *done: [Theorem 248](statements/248-theorem-223-with-overlap-patterns-and-a-pool-large-deviation.md), 146 of (B) and 2 of (A), 106 at all sizes*): "Theorem 223 with overlap patterns, a pool tail and the joint pool rate". That is, Theorems 240, 241 and 243 carried over to the $e_0$-pool. Expected coverage: about 146 more types of pattern (B), 106 of them at all sizes (121 of the 161 passes, the 15 included; corrected 31 December 2026, the earlier text said 121 of the 146).

## 1. The obstruction (exact)

For every one of the 477 types and the 2 others, the script checks the following with the imported code of the theorems:

| theorem(s) | bulk 2-type produced for every $W$ | not in $T$ because | checked |
|---|---|---|---|
| 240–245, 247 (two-block; builders `thm240_check.build`, `thm242_check.BUILD242`, `depth3_small_pool.BUILD_SMALL`) | $(0,\{g_0,g_1,d_1\}\cup\operatorname{seen}(A))$, so $X$ at $A=\emptyset$ | $X\notin T$ (pattern (B); the 2 others contain no $d_1$) | all 16 options, $W=\emptyset$ and $W=T_{g_0}$, 479/479; the witness search found 0 closing schemes for all $W$ |
| 227 | the same ($X$ at $A=\emptyset$) | $X\notin T$ | 479/479 |
| 226 | $(0,\{g_0,g_1,e_0\}\cup\operatorname{seen}(\pi))$ over all profiles of positive weight, so $Y^e$ at $\pi=(0,\emptyset)$. *Proof:* by the definition in Theorem 226, the profile $(0,\emptyset)$ has weight $\omega=2^{-s}2^{-|P|}>0$ for every scheme, and its bulk 2-type is $Y^e$ | $Y^e\notin T$ | check only: 477/477, sampled $W$, $s\in\{0,1,3\}$ |

So the answer to "which forced 2-types obstruct closure" is a single 2-type for each family: **$X$ for the two-block criteria and Theorem 227, $Y^e$ for Theorem 226**. No witness set and no option can avoid them, because $A=\emptyset$ (no special point seen) is always a profile of positive weight. The structural reason is this. In these configurations almost every successor of $r$ sees the colour-1 block (the pool $G$, or the near-dominating $G$ of 226). Pattern (B) then requires it to see a point of type $e_0$ as well. That needs a set of $e_0$ points of size about $\log n$. In the two-block configurations and Theorem 227 the $e_0$ points are only the boundedly many designated special points. In Theorem 226 the $e_0$-like points that miss $G$ do form a nearly dominating pool when $\theta m_e>1$, but there the dominating colour-1 block is $G$, of type $g_1$, so a successor that sees $G$ and the pool has the 2-type $Y^e\notin T$; pattern (B) needs the dominating colour-1 set to be of type $d_1$. Only Theorem 223 has both: its pool $E$ of $e_0$-like small points, nearly dominating when $\theta m_e>1$, together with the nearly dominating independent set $S$ of type $d_1$. *(Corrected 31 December 2026, after the book referee: Theorem 226 does have a nearly dominating $e_0$ pool.)*

Grouping the 477 by obstruction against the existing families therefore gives one group, with two obstructing 2-types. The useful grouping is by what limits Theorem 223 (sections 2 and 4).

## 2. Theorem 223 with every witness set (exact)

Search space:
- every $W\subseteq T$;
- $h\in\{0,1,2,3,4\}$ (with $h\ge1$ if some member of $W$ contains $g_1$);
- $r_S,r_G$ (with $r_G=0$ if $h=0$);
- both sides of $1/m_e$.

The 2-types are computed as sets. The numbers $\lambda$, $m_e$, $N_2$ and the margin come from `thm223_check.scheme` and `thm223_check.margin`.

- (H1) holds for some scheme for **all 477** types. Only $\theta m_e>1$ is possible: on the other side the bulk type without $e_0$ is $X$.
- **(H1) to (H3) hold for 15 types**, all with $h=0$. 13 have margin 0.557: 10 with $(\lambda,m_e,N_2)=(\frac12,\frac14,0)$, 1 with $(\frac14,\frac18,1)$, 2 with $(\frac18,\frac1{16},2)$; the other two have $(\frac38,\frac14,0)$, margin 1.279, and $(\frac38,\frac14,1)$, margin 0.279 (corrected after the referee, W1). Each pass was checked three ways:
  - (H2) $\theta m_e>1$ and (H3) $1+\ln\theta-\theta\lambda-N_2\ln2>0$ hold at a rational $\theta$ (for example $\theta=\frac{1025}{256}$), certified with the rigorous logarithm bounds of `thm240_check`;
  - $\lambda$, $m_e$, $N_2$ were recomputed by this script's own dynamic programme and agree;
  - the 3-type at $r$ on the cluster frame (`thm223_check.cluster_type`) is $\tau$ for all 15.
- The window of (H2) and (H3) has ratio more than 2 for **1** of them, so that type is realised at all sizes by 223(b). The other 14 are realised along $\lceil\theta k2^k\rceil$, $\theta$ in windows such as $(4.0,5.357)$, by 223(a).
- Example: $\tau=(0,\{Z^e,(0,\{g_0,e_0\}),X^e,(0,\{g_0\}),(1,\{g_0,d_1,e_0\})\})$, $h=0$, $r_S=r_G=0$, $W=\{(0,\{g_0\}),(1,\{g_0,d_1,e_0\})\}$, margin 0.557 at $\theta\approx4$.
  - The witness $(1,\{g_0,d_1,e_0\})$ has colour 1 and arrows into $S$, so its 1-type is $g_1$. The bulk points that see it have the 2-type $X^e$, so no set $G$ is needed.
  - The other witness, $(0,\{g_0\})$, must miss $e_0$.
- **Statement wording.** Theorem 223, "Schemes": "$h\ge0$ an integer, $r_S,r_G\in\{0,1\}$ ($r_G=0$ if $h=0$), and $W\subseteq T$ a set of 2-types each containing $g_0$, with $h\ge1$ if some member of $W$ contains $g_1$". The condition is on $W$, not on $T$; none of the 15 schemes has a member of $W$ with $g_1$. The statement itself uses $h=0$ (the instance of Theorem 222). Theorem 224 takes any $\Sigma,\theta$ with (H1) to (H3), $\theta$ generic, and its frame description allows $h=0$ ("$b=0$ if $h=0$"). So **the 15 are classified by Theorems 223 and 224 as stated**.
  - Only `thm223_check.criterion` excludes them: `needG = any(G1 in s[1] for s in T)` skips $h=0$ whenever $T$ has $g_1$, and the closure is greedy.
  - The frames of Theorem 224 were built (added after the referee, W2; `check224` in the script, with `thm224_check.frame_size`, `build`, `type_at_r`): 20 to 2,407 points at the certified rational $\theta$, all generic (smallest genericity gap $5\cdot10^{-5}$ at those $\theta$, close to $1/m_e$; the referee, at its own $\theta$, had gaps $\ge0.039$). The 3-type at $r$ is $\tau$ for all 15, both by `thm224_check.type_at_r` and by brute force over the frame, and each frame has a central point and no point without a successor.
- **Why the other 462 fail (H3).** The best (H3) margins are mostly far below 0 (median about $-7.5$). Two things make them so:
  - **Lemma 1 of Theorem 223 charges every overlap the full $\lambda$ and $N_2$.** Each witness that must miss $e_0$ halves $m_e$, so $\theta>1/m_e$ doubles. The forbidden mass $\theta\lambda$ then grows, without the gains of the cheap witnesses.
  - **Theorem 223 does not allow the pool $E$ a large deviation.**

  Both are exactly what Theorems 240, 241 and 243 removed for the two-block configuration.

## 3. The 2 types that do not force $d_1$ (exact)

$\nu_1=(1,\{(0,\{g_0\}),Y^e,(0,\{g_0,e_0\}),(1,\{g_0,g_1\})\})$ and $\nu_2=(1,\{(0,\{g_0\}),Y^e,(1,\{g_0,g_1\})\})$: no 2-type contains $d_1$, and $Y^e\in T$, $X^e\notin T$.

What they need is the configuration of **Theorem 226**: a near-dominating set $G$ of colour 1, no $D$ ($s=0$), and the $e_0$ pool of the points that miss $G$, nearly dominating.
- Scheme: $s=0$, $r_D=r_G=0$, $W=\{(0,\{g_0\}),(1,\{g_0,g_1\})\}$, $\theta m_e>1$.
- $m_e=\frac1{16}$, $\lambda=\frac3{16}$ ($\nu_1$); $m_e=\frac1{32}$, $\lambda=\frac7{32}$ ($\nu_2$).
- (H1′) holds: 4 and 2 closing schemes.
- (H2) holds. Theorem 226 has no exponent condition.
- The frame $\mathcal F'_{\Sigma,\theta}$ of 226(b) was built with `thm226_check.build` at a generic $\theta$ with $\theta m_e=2.000006$. Its 3-type at $r$ (`thm226_check.type_at_r`) is $\tau$ for both; at $\theta m_e=1.5$ and $3$ as well.

**Statement wording.** The scheme requires:
- $s\ge0$;
- $r_D=0$ if $s=0$;
- $W\subseteq T$ of 2-types containing $g_0$;
- $s\ge1$ if some member of $W$ contains $d_1$.

All hold. So by 226(a) both are realised by random frames at all sizes, and by 226(b) by frames that are not absent. `thm226_check.criterion` misses them because its closure starts from $W=\emptyset$: $r$ (colour 1, no arrows into $G$) then has the 1-type $d_1$, and the bulk type $(0,\{g_0,g_1,d_1,e_0\})\notin T$ stops it. With the witness $(1,\{g_0,g_1\})$, $r$ sees a point of colour 1 and is $g_1$.

## 4. The proposed configuration and its exponent (heuristic)

**Configuration.** Theorem 223's: $S$ independent, $|S|=k$, $n=\theta k2^k$, so $S$ is critical (about $\log n-\log\log n$ points) and its small points (no arrow into $S$) number about $\theta k$.
- $G$: $h\le2$ points of colour 1, bounded, and often $h=0$ with a witness of 1-type $g_1$ instead.
- $E$: the small points that are $e_0$-like (no arrow into $G$ or into the colour-1 special points, not hit by a witness that must miss $e_0$). It is a Poisson pool of mean $\theta m_ek$, and it must reach $\log n$ to dominate.
- Bounded special points: $r$ and the witnesses.
- New option: a witness of 2-type $(1,\{g_0\})$ or $(1,\{g_0,e_0\})$ (1-type $d_1$) placed **inside $S$**. It costs one block, not two, and the pool cannot see it.

The roles are $r$, the witnesses, the points of $G$ and the witnesses in $S$. Their costs are $c=[\text{colour }1]+[\text{no arrows into }S]$, with $c=1$ for points of $G$ and of $S$. An outside small point $v$ is *forbidden* if $r\to v$ and its small 2-type $(0,\{g_0,e_0\}\cup\operatorname{seen})$ is not in $T$, or if it is $e_0$-like and a witness that must miss $e_0$ sees it. The script computes three numbers exactly (dyadic rationals), by a dynamic programme over the points of $Z\cup Z'$ and their two coins $v\to x$, $x\to v$:
- $\lambda=P(\text{forbidden})$;
- $m_e=P(\text{in }E)$;
- for an overlap pattern $\mu$, $\lambda_2(\mu)=P(\text{forbidden for }Z\text{ and }Z')$ and $q_{11}(\mu)=P(\text{in }E_Z\text{ and }E_{Z'})$.

**Exponent.** In bits per $k$:
$$\Psi(\mu,\theta)=\log_2(e\theta)-\frac{\theta\lambda_2(\mu)}{\ln2}-C(\mu),\qquad C(\mu)=\sum_{\rho\in\operatorname{dom}\mu}(c_\rho-1),$$
and the levels are:

| level | condition (for all patterns $\mu$) | analogue of |
|---|---|---|
| P | $\theta m_e>1$, $\Psi(\mu,\theta)>0$ | Theorem 240 |
| L1 | $\Psi(\mu,\theta)>\tau(\theta m_e)$, $\tau(x)=(\ln\frac1x-1+x)/\ln2$ for $x<1$ | Theorem 241 |
| L2 | $\Psi(\mu,\theta)>2\tau(\theta m_e)-J_0(\theta m_e,\theta q_{11}(\mu))$ | Theorem 243 |

When the identity binds ($\lambda_2=\lambda$, $C=\sum(c-1)$) and $m_e<\lambda$, L1 has the closed form $\log_2\frac{4m_e}{(\lambda+m_e)^2}+\sum_\rho(1-c_\rho)$ at $\theta=2/(\lambda+m_e)$. This is the scoping formula of Theorem 241 with $q$ replaced by $m_e$.

**Search.** Each type is searched over all $W$, all placements in $S$, $h\le2$, $r_S$, $r_G$ and the side $\theta m_e>1$ or the tail. The 4 schemes with the best identity value have their patterns evaluated. The patterns are the kind-preserving matchings: a role of $Z'$ sits on a point of $Z$ with the same role data, or on its own point. The control in section 6 of the script compared these with all matchings between role classes on 41 scheme/level pairs: no smaller value (all differences 0).

**Results (heuristic).**

| level | types pass | window ratio $>2$ (all sizes) | new beyond 223 as stated | use a witness in $S$ |
|---|---|---|---|---|
| Theorem 223 (exact, section 2) | 15 | 1 | – | – |
| P | 16 | 2 | 1 | 0 |
| L1 | 146 | 103 | 131 | 3 |
| L2 | **161** | **121** | **146** | 6 |

All 15 Theorem 223 types pass P and L2 (all 15 with an L2 window of ratio more than 2, against 1 for Theorem 223 itself). The values of the 146 new types range from 0.1 to 1.8 bits per $k$ (mostly 0.2 to 0.8).

*Which schemes were evaluated (fix W3).* The patterns are evaluated for the 4 schemes with the best identity value (L1), **and always** for the best scheme of Theorem 223 and the 2 best schemes with $h=0$. The first run used only the 4 best by identity value. It left out the $h=0$ schemes, so level P (8) came out below the 15 that pass Theorem 223, which is impossible for a genuine sharpening. With the fix, P contains all 15. The counts remain lower bounds: more schemes per type could only add passes.

Example (L2; also L1 at 1.66 and P at 0.39): $\tau=(0,\{Z^e,(0,\{g_0,d_1\}),(0,\{g_0,e_0\}),X^e,(1,\{g_0,d_1,e_0\}),(1,\{g_0,e_0\}),(1,\{g_0,g_1,d_1,e_0\})\})$, with $h=1$, $r_S=r_G=1$, the witnesses $Z^e$, $X^e$, $(0,\{g_0,d_1\})$, $(1,\{g_0,d_1,e_0\})$, $\lambda=\frac12$, $m_e=\frac18$. The value is 1.76 at $\theta=3.7$, and the window is $(1.12,8.86)$.

**The 316 left.**
- Best values: $(-0.5,-0.1]$ 112, $(-1,-0.5]$ 95, $\le-1$ 109. The largest is $-0.106$.
- None has a zero, so none looks critical in this configuration.
- In the best scheme, the left types have more witnesses that must miss $e_0$ ($a=3$ or $4$ for 121 of them, against none of the passing types) and more colour-1 witnesses with two blocks.

By the features of $T$ (the full table is printed by the script, section 4):
- every type with 3 or 4 two-types without $e_0$ is left (121);
- with $(0,\{g_0,e_0\})\notin T$ ($r$ must avoid $E$, so $\beta=\frac12$ on the $e_0$-like profiles), fewer pass: 43 of 125, against 118 of 352.

**Which groups look realisable, critical, never (heuristic):**
- *Realisable at all sizes:* 121 (L2 with a window of ratio $>2$), including all 15 of Theorem 223 (exactly, by 223(b), only 1 of them).
- *Realisable along $\lceil\theta k2^k\rceil$ only* (L2 window of ratio $\le2$): 40.
- *Critical:* none found. No left type has a value within 0.1 of 0.
- *Not realised by this configuration at the schemes searched:* 316. For 10 of them even the identity pattern, the first moment with all gains of the cheap witnesses, is $\le0$. Since the three-block upper bound is positive for all of them, this is **not** evidence that they are never realised (section 5).

## 5. Against the three-block upper bound

The upper bound ([depth3-g1-upper-scoping.md](depth3-g1-upper-scoping.md), regime P2a, $h\in\{0,1\}$, $|E|=L$) is between 0.36 and 3.0 for the 477. The lower values never exceed it: 0 violations, which is a consistency check. The gap, upper minus best lower value, is
- 0 for 35 types;
- 0.5 to 1.5 for most types;
- up to 3.8.

Where the gap is large, the upper bound is presumably weak. It takes the minimum over limited families of witness sets $Q$ (prefixes by 1-type and Theorem 220's family). A witness left out of $Q$ costs nothing there, while here every 2-type of $T$ needs a witness. In particular, the witnesses that must miss $e_0$ cost about one bit each in the realisation; in the bound they cost one bit only through $q'$, and only if they are in $Q$.

**Conjecture (not tested):** a sharper upper bound, with every witness that must miss $e_0$ forced into $Q$, would declare some of the 104 + 17 types with 3 or 4 two-types without $e_0$ never realised, or critical. *That would not contradict anything proved; it would contradict only the heuristic "open" verdict of the three-block scoping.* Flagged for the next upper-bound scoping.

## 6. Recommendation: the next theorem

*Done (31 December 2026): this is [Theorem 248](statements/248-theorem-223-with-overlap-patterns-and-a-pool-large-deviation.md), without ingredient 3 (witnesses inside $S$ dropped) and with ingredient 5 resolved (cross placements are dominated by patterns without them, Lemma R). It realises 146 types of pattern (B), 2 open types of (A), 106 of the 148 at all sizes; the 1,053 unclassified become 905. The text below is the recommendation as written.*

**"Theorem 223 with overlap patterns, a pool tail and the joint pool rate"** (working name; a new statement number). This is the e0-pool analogue of Theorems 240, 241 and 243. It has:
- the configuration of Theorem 223, with the option of witnesses of 1-type $d_1$ inside $S$;
- (K1) $T(\Sigma)=T$ as in 223(H1);
- (K2) per pattern, at level L2.

**Expected coverage:** 146 types of pattern (B) beyond the 15 that Theorems 223 and 224 already classify, 106 of them at all sizes (121 of the 161 with the 15; corrected 31 December 2026) (an upper estimate: see ingredient 5 below). With the 15 and the 2 others (Theorem 226), the table of logic.md, section 7, would move from 1,070 unclassified to $1{,}070-15-2-146=907$. Only the $15+2$ are classified by existing theorems as stated.

**New ingredients the proof needs** (the rest carries over from Theorems 223, 240, 241 and 243):
1. *Overlap patterns for the forbidden event of Theorem 223.* This event is an "or": $r$ sees a bad small point, **or** an $e_0$-like point is hit by an $e_0$-missing witness. In Theorem 240 it was an "and" with $r$. The dynamic programme computes $\lambda_2(\mu)$ for it. The reduction of large overlaps to patterns (Theorem 240, Lemma 1) has to be redone for points of $G$ and for the "hit" coins $x\to v$.
2. *The pool tail on a pool defined by out-arrows.* $E$ is the set of points without an arrow into $S$ (and into $G$ and $P_1$), not the set of points that $S$ does not hit. Lemma D (the decoupling of two pools) and the Chernoff rate $J$ should carry over, since the pool memberships are still independent across points. But the pool now also decides which bulk points see $E$: a bulk point missing $E$ produces $X$, so $|E|\ge(1+\beta)\log n$ is needed for every bulk point, not just for $r$.
3. *Witnesses inside $S$.* A role with no arrows from the small points. Its cost is $c=1$ (a choice among $k$), and it enters the patterns through $S\cap S'$. It is used by only 6 of the 161, so it can be dropped at a cost of 6 types.
4. *Frames.* Theorem 224's frames with the pool $E$ pinned at weight $1+\beta$, as Theorem 241(c) pinned $G$.
5. *Cross placements (referee, W4): a pattern class the theorem must handle.* The enumerated patterns never put a role of $Z'$ on a point of $S$, or a point of $S'$ on a special point of $Z$. Both are possible as graph events. Such a role is then never seen by the pool points ($v\not\to S$ forces $\rho\notin A$), which changes $\lambda_2$ at the same $C(\mu)$, possibly upwards. In Theorem 240 these overlaps were reduced to patterns (the sets $J$ and $X$ of its Lemma 1, at a factor $2^l$ in $\lambda_2$ against $2^{-l}$). Whether that reduction carries over to the "or" event here is open. *Estimate* (`cross_estimate`, section 7 of the script): one cross placement added to the kind-preserving patterns, with the cost of the placed role taken as $c_\rho-1$ (a guess, not a derivation), on the best L2 scheme of 40 sampled L2 passes. The L2 value is lowered for 20 of them, by at most 0.362 bits per $k$, and turns non-positive for 2. So the coverage of 146 could fall by a few per cent if cross placements are not reduced as in Theorem 240.

**Not covered by it:** the 316 left. Two directions follow. The 121 with three or four 2-types without $e_0$ should first get a sharper upper bound (section 5). The rest need another idea: perhaps several pools, or the witnesses that miss $e_0$ placed in a second independent block.

## 7. Caveats

- Sections 1 to 3 are exact computations with the theorems' own code. The 15 passes of Theorem 223 are certified in rational arithmetic, and their cluster frames give $\tau$. The 2 passes of Theorem 226 have their frames built, with $\tau$ at $r$. The frames of Theorem 224 for the 15 were built (20 to 2,407 points, $\tau$ at $r$). The search over $h$ stops at 4, but more points of $G$ only thin the pool.
- Section 4 is heuristic in two ways.
  - *The levels P, L1, L2 are not theorems.* They are what Theorems 240, 241 and 243 would give for this configuration, with the new ingredients of section 6 unproved.
  - *The optimisation is numerical.* $\theta$ is optimised in floating point, with a pass threshold of $10^{-6}$. Only the 4 best schemes per type by identity value, the best Theorem 223 scheme and the 2 best with $h=0$ had their patterns evaluated, with $h\le2$, only kind-preserving patterns and no cross placements (W4). The control on 41 pairs (at most 6 roles) found no difference from the full set of matchings, but larger schemes were not compared.
- "Left" means no pass at the schemes and $\theta$ tried, not a proof of anything. The best values in section 4 are floating-point optima.
- Refereed by one AI session, not reviewed by a person. Runtime: 689 s (2 processes) from scratch.

## Referee check (31 December 2026)

*One independent AI session, not a person. Its scripts are in the session scratchpad (`ref_patb/`), not kept in the repository.*

**Confirmed:**
- Claim 1 (section 1): the obstructions $X$ (two-block, 227) and $Y^e$ (226) hold structurally.
- Claim 2 (section 2): Theorem 223's condition is on $W$, not $T$; the $g_1$ in $T$ comes from a colour-1 witness with arrows into $S$, and nothing in the proof assumes $h\ge1$. An independent search found exactly the same 15, with exact (H3) margins between 0.112 and 0.59 nats, and 1 with a window for all sizes. It built the Theorem 224 frames for all 15 (20 to 2,407 points, $\tau$ at $r$ by the compressed computation and by brute force).
- Claim 3 (section 3): the 2 types without $d_1$ pass Theorem 226(a) and (b); it built the frames, with $\tau$ at $r$.
- Verdict: the 17 types can be adopted as classified by Theorems 223/224 and 226; the recommended theorem is a sound next step once W3 and W4 are addressed.

**Applied:**
- W1: the numbers of the 15 schemes (section 2) corrected (10, not 13, have $(\frac12,\frac14,0)$; 13 have margin 0.557).
- W2: the Theorem 224 frames recorded (section 2) and built by the script (`check224`); the 226(b) frame check was already there.
- W3: the best Theorem 223 scheme and the $h=0$ schemes are always evaluated; rerun, new counts in sections 4 and 6 (P 16, L1 146, L2 161; 146 new, 121 of the 161 at all sizes, 106 of the 146 new; 316 left).
- W4: cross placements listed as ingredient 5 of section 6, with an estimate on a sample.
- W5: section 1, the 226 row: the positive weight of the profile $(0,\emptyset)$ is the proof, the sampled $W$ only a check.
- W6: the two types without $d_1$ renamed $\nu_1,\nu_2$ (the symbol $\tau_2$ is taken by Theorems 228 and 229).
- W7: "cannot work at all" softened (summary and section 4).

**Pending at adoption (W8):** remarks in Theorems 223 and 226 that their counts (12,227 and 32,816) are counts of the scripts' searches, not of the types the statements cover (the 15 and the 2 here satisfy the statements but were not found by those searches). (*Done at adoption, 31 December 2026:* remarks added to Theorems 223, 224 and 226.)
