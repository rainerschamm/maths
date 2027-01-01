# The 1,173 critical 3-types with one variable: a scoping for a parametrised critical theorem (30 December 2026)

**AI scoping, heuristic, not reviewed by a person.** *By an AI session; refereed by an independent AI session (30 December 2026; section at the end, its points W1 to W7 applied). Script: [`scripts/depth3_critical_scoping.py`](scripts/depth3_critical_scoping.py) (standard library, 2 processes, about 14 minutes given the caches of the earlier scripts (835 s on 30 December 2026); the report alone with `--reuse` in about 10 seconds). All numbers are from that run. Each statement below is marked **exact** (decided in rational arithmetic or by exhaustive computation on the schemes), **heuristic** (a model that is not a proof), or **conjecture**.*

Background: [depth3-g1-critical-structure.md](depth3-g1-critical-structure.md) (the critical types are variants of $T_2$'s configuration, $A=2^C$; with its referee check), [depth3-small-pool-scoping.md](depth3-small-pool-scoping.md) (family (i), now [Theorem 245](statements/245-the-two-block-criterion-with-a-small-pool.md), sits at exactly 0 on 493 critical types), Theorems [209](statements/209-a-critical-type.md), [213](statements/213-the-critical-type-at-the-critical-sizes.md), [214](statements/214-an-oscillating-frame-for-the-critical-type.md), [228](statements/228-three-types-with-a-bounded-first-moment.md) to [231](statements/231-the-siblings-of-the-bounded-type.md), [235](statements/235-the-last-three-types-without-g1-are-realised.md), [238](statements/238-frames-for-the-last-three-types-without-g1.md), [240](statements/240-a-two-block-realisation-criterion.md) to [246](statements/246-the-three-block-first-moment-without-a-forced-block.md). Notation as there: $p=\frac12$, $n=\theta k2^k$ with $k=|S|$, $L=\log_2n$, the 1-types $g_0,g_1,d_1,e_0$, $B=(1,\{g_0,g_1\})$, $B^e=(1,\{g_0,g_1,e_0\})$, a scheme $\Sigma$ of Theorem 240 (point $r$ with the options $\rho_S\in\{$none, part$\}$, $\rho_G\in\{$excl, part$\}$, a loop, witnesses $W$, an auxiliary point $z$), its pool fraction $q$, forbidden mass $\lambda$, and the overlap patterns $\mu$ of Lemma 1 of Theorem 240 with

*Later (31 December 2026): see the witness search, [depth3-witness-search.md](depth3-witness-search.md), which replaces the greedy closure of the scheme search here by every witness set $W$ (with the theorems' own criteria): 10 of the 94 boundary zeros have an interior zero with another $W$ and pass Theorem 247; none of the 457 critical types without a zero has a zero scheme for any $W$ (best values $-0.501$ to $-0.024$); 84 boundary and 20 pool large deviation zeros are left. By an AI session, refereed by one AI session, not reviewed by a person.*

*Later (1 January 2027): the 84 boundary zeros and the 20 pool large deviation zeros left are realised by [Theorem 249](statements/249-the-two-block-criterion-at-margin-zero-at-the-edge-of-the-pool.md) (the recommendations "Boundary" (upwards shift, for the families of Theorems 241 and 242) and "Pool-LD" of section 4.3, done; all 104 with the order equal to the heuristic $a_s$ here), in windows or along shifted sizes of density 0, by frames that are not absent; whether their formulae are in $ML^d$ is open. Left are the 457 critical types without a zero scheme, (R1) and (R2) below. The downward shift for the small-pool boundary zeros is not needed by any type left and is not proved. By an AI session, refereed by one AI session, not reviewed by a person.*

*Later (1 January 2027): the 457 are scoped in [depth3-critical-457-scoping.md](depth3-critical-457-scoping.md) (heuristic, refereed): R1 205 types, R2 252; Theorem 244's two-stage count reaches 0 for 196 of them, outside its range. [Theorem 250](statements/250-the-two-stage-count-at-margin-zero.md) (that count with its first stage at margin 0) realises 156 of them (48 interior, 108 boundary), in windows or along shifted sizes, by frames that are not absent; left are 301 (40 pool-LD edge zeros of R1, 9 of R1 without a split at 0, 252 of R2). By AI sessions, refereed, not reviewed by a person.*
$$\Psi(\mu,\theta)=\log_2(e\theta)-\theta\lambda_2(\mu)/\ln2-C(\mu).$$

## Summary

- **The critical types split into 716 with a lower-bound configuration at exactly the critical exponent and 457 without.** Among the configurations of Theorems 241, 242 and 245 (Theorem 240's schemes with a small pool, with the pool tail, with self-designation), 716 of the 1,173 types have a scheme whose exponent $\max_\theta\min_\mu(\Psi-\text{tail})$ is exactly 0 (exact form, see below). The search of the theorems finds 616; 100 more are found by starting the same closure search from one witness (the theorems' greedy closure never tries smaller witness sets; section 1).
- **Every one of the 716 zeros is a single tangency.** The tangency of the binding pattern is decided exactly (all inputs are dyadic), and the strict positivity of every other pattern at $\theta^*$ is certified with rigorous rational bounds for the logarithms (all 716; smallest margin 0.5 nats, 0.057 for pool-LD): 534 *interior* ($\theta^*=1/\lambda_2$, no pool tail), 162 *boundary* ($\theta^*=1/q=1/\lambda_2$, the pool's mean is exactly $\log n$, $T_2$'s case), 20 *pool-LD* (the pool must deviate upwards). **At the same size the three-block upper bound is 0 too** (all 716, to within $2\cdot10^{-16}$ in floating point), once the special points of 1-type $d_1$ that are independent of $S$ are counted as points of the upper bound's block $D$ ($\theta_{\rm up}=\theta^*/2^d$; $d=1$ for 61 types).
- **No type here is bounded like $\tau_2$ (heuristic, from exact pattern data).** In every binding pattern $r$ is shared, together with $J_s-1\ge0$ further special points outside $D$. The heuristic order of the binding sub-configuration at $\theta^*$ is $k^{a_s}$ with $a_s=J_s-\frac12$ (pool-LD: less $\frac12+\log_2\frac1{\theta^*q}$): $a_s=\frac12$ for 134 types, 1 for 5, $\frac32$ for 274, 2 for 12, $\frac52$ for 144, 3 for 3, $\frac72$ for 144. None has $a_s\le0$. So all 716 look like **Theorem 213's kind** (realised with probability tending to 1 in a window of width $O(\sqrt{\ln k/k})$ around $\theta^*$, which has density 0), **not 229's** (probability bounded below by a constant).
- **The frames exist in the scoping's sense (exact):** for all 716, the frame of Theorem 240(c)/245(c) read off just below or just above $\theta^*$ realises $\tau$ at $r$ (compressed computation; no frame built in full).
- **Recommended first theorem:** Theorem 245 *at margin 0*, a parametrised Theorem 213 for the **506 interior zeros of the small-pool family**: no pool tail, no shift of the sizes, no sign patterns. Then the boundary zeros (162, with 213's shift) and the pool-LD zeros (20, with 241's tail). (*Added 30 December 2026:* done, for all 534 interior zeros and 68 boundary zeros that also have an interior scheme, as [Theorem 247](statements/247-the-two-block-criterion-at-margin-zero.md), with 50 open types besides; part (c) of the sketch in section 4.2, $\neg\hat\tau\in ML^d$, is left open there. 94 boundary zeros, 20 pool-LD zeros and the 457 below remain.)
- **The 457 without a configuration at 0** fall into two regimes of the upper bound: 205 with $|G|\ge\log n$ whose 2-types need $O(1)$ exceptional points that miss $G$ (166 of them are at 0, in floating point, in Theorem 244's two-stage count), the natural place for **229's kind** (conjecture); and 252 with a block of size $o(\log n)$ (the "limit" regime, the 16 types once thought to decay among them), the natural place for **Theorem 226's near-dominating set** (conjecture).
- **No anomaly found:** no lower family is positive on a critical type (that would contradict the upper bound), no zero is a crossing of two patterns, no binding sub-configuration has $a_s\le0$, none has only $S$ shared. No critical type looks never realised or realised at all sizes in this computation.

## 1. Targets and data (exact)

The 1,173 critical types are read from `g1up/depth3_g1_upper_results.pkl` (verdict `critical`, count asserted). The stored results of the earlier scripts are reproduced from scratch: the small-pool family is at 0 on exactly the 493 types of the small-pool scoping, Theorem 241's family on the 97 and Theorem 242's on the 126 recorded in `t241/thm241_all.pkl` and `t242/thm242_all.pkl` (equal sets). Theorem 243 is at 0 on the same 126 as 242; Theorem 244's two-stage count is at 0 on 272 (stored floating-point values, tolerance $10^{-9}$, one of them $-1.03\cdot10^{-12}$; not recomputed here, so not "exactly" 0).

For each critical type and each of three families the script runs the closure search of the theorems over all options and both builds (with and without Theorem 242's self-designation for the small pool), computes Theorem 240's overlap-pattern table with two extra keys (the number $J$ of shared special points, and how many of them are $d_1$-points independent of $S$), and maximises the family's exponent over $\theta$:

| family | exponent | at 0 (theorems' search) | at 0 (seeded) | closes |
|---|---|---|---|---|
| small (Theorem 245's schemes, $\theta q<1$, the forced class of the bulk points that miss $G$) | $\max_{\theta<1/q}\min_\mu\Psi$ | 493 | 571 | 824 |
| t241 (Theorem 240's schemes with the pool tail $\tau_0(\theta q)$) | $\max_\theta\min_\mu(\Psi-\tau_0)$ | 97 | 110 | 1,173 |
| t242 (the same with self-designation) | as t241 | 126 | 148 | 1,173 |
| some family | | **616** | **716** | |

*Seeding.* The theorems' search adds witnesses by closure starting from the empty witness set, adding **every** missing 2-type at once; it is greedy and never tries smaller witness sets. Of the 100 types that only the seeded search reaches (referee's breakdown): 21 fail because the scheme with no witness is inconsistent; 39 because the greedy closure, adding all missing 2-types at once, forces a 2-type outside $T$; 40 close from the empty start, but with a larger $W$ at a negative value, while a smaller $W$ (for example $(0,\{g_0,e_0\})$ with $B$) reaches 0. All 100 are legitimate schemes in the sense of Theorem 240 ($W$ any subset of $T$). An example of the first kind is $\tau=(0,\{(0,\{g_0,g_1,d_1\}),B\})$: $r$ has colour 0 and must see a point of colour 1, so the scheme with no witness is inconsistent, while the scheme with the witness $B$ closes and sits exactly at the boundary zero $\theta^*=2$, $q=\lambda=\frac12$ ($T_2$ with $r$ of colour 0). For the types with no zero in the theorems' search, the script restarts the closure from every single 2-type of $T$ (stage 1) and, if still nothing, from every pair (stage 2). The schemes found are schemes of the theorems; only the search differs. Stage 1 adds 100 types, stage 2 none. The referee ran an exhaustive search over all $W$ with at most 6 witnesses (all 16 options, all builders) on 24 random types of the 457 without a zero: none reaches 0, and every best value equals the script's.

**Controls (exact or floating point as stated).** No family is positive on any critical type (floating point, tolerance $10^{-9}$), which is consistent with the upper bound. With the stored zeros of Theorems 243 and 244 added, 882 types have some configuration at 0, and 291 have none.

## 2. The zeros

### 2.1 Form of the zero (exact)

For a scheme at 0 the script finds the binding patterns, those with $\Psi(\mu,\theta^*)-\text{tail}<10^{-6}$ at the floating-point optimum. It then checks in rational arithmetic that one of them is a tangency of one of three forms, with $C(\mu)=C_{\rm int}+m\log_2\frac1{q_D}$:

| kind | $\theta^*$ | exact condition | types (small / t241 / t242) |
|---|---|---|---|
| interior | $1/\lambda_2(\mu)$ | $\lambda_2=2^{-C_{\rm int}}q_D^{\,m}$, $\theta^*q\ne1$ | **534** (506 / 21 / 7) |
| boundary | $1/q=1/\lambda_2$ | $\lambda_2=q=2^{-C_{\rm int}}q_D^{\,m}$ | **162** (65 / 66 / 31) |
| pool-LD | $2/(\lambda_2+q)<1/q$ | $4q/(\lambda_2+q)^2=2^{C_{\rm int}}q_D^{-m}$ | **20** (0 / 20 / 0) |

No zero is a crossing of two patterns. The 65 "small, boundary" zeros are the edge $\theta q\to1^-$ of the small pool: $T_2$'s situation approached from below. Example: $(1,\{(0,\{g_0,d_1\}),(0,\{g_0,g_1,d_1\}),B\})$, which is $T_2$ plus the class of the bulk points that miss $G$.

### 2.2 Consistency with the upper bound (exact identity, floating-point evaluation)

The upper bound's critical size is $\theta_{\rm up}=1/A\in\{2,4\}$. For 655 of the 716 types, $\theta^*=\theta_{\rm up}$. For the other 61, $\theta^*=2\theta_{\rm up}$. These 61 are exactly the types with $d=1$: their scheme has a witness of 1-type $d_1$ with no arrows to or from $S$ (for example $(1,\{g_0,e_0\})$). That witness extends the independent set, and in the upper bound it is a point of $D$, which there has $k+1$ points, so $\theta_{\rm up}=n2^{-k-1}/(k+1)\approx\theta^*/2$. With this identification:

- $\theta^*/2^d=\theta_{\rm up}$ for all 716;
- the upper bound evaluated at that fixed $\theta$ (min over $Q$ of the max over the regimes, a function written for this script) is 0 for all 716 to within $2\cdot10^{-16}$ in floating point (smallest value $-1.7\cdot10^{-16}$).

So, as far as these computations go, upper and lower bounds meet at the same size: the exponent of the critical types is settled at their critical sizes, and what remains is polylogarithmic.

### 2.3 Binding patterns and the polylogarithmic order

*Exact (pattern data).* At $\theta^*$ the binding patterns number 1 to 6. Every binding pattern of smallest $J_s$ matches $r$ to $r$. $J_s$ is the number of shared special points ($r$ included) that are not $d_1$-points of $D$:

| $J_{s,\min}$ | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| types | 134 | 274 | 149 | 156 | 3 |

For 574 types the identity pattern is among the binding ones, so the whole configuration's first moment is at exponent 0. For the other 142 some witness has net cost $-1$ (colour 0 with arrows into $S$, $n$ candidates), and the whole first moment is exponentially large, but the binding sub-configuration is not.

*Heuristic (the bookkeeping of Theorems 209 and 213).* At $n=\theta k2^k$:
- $S$ contributes $\binom nk2^{-k^2}\approx(e\theta)^k/\sqrt{2\pi k}$;
- a special point of block cost $b$ contributes $n2^{-bk}=\theta k\,2^{(1-b)k}$;
- the forbidden small points contribute $e^{-\theta k\lambda}$.

So the pairs of configurations with overlap pattern $\mu$ contribute to $E[Y^2]/E[Y]^2$ about $\sqrt{2\pi k}\,(\theta k)^{-J_s(\mu)}\,2^{-k\Psi(\mu,\theta)}$. A $d_1$-point of $D$ is not a separate choice: in the upper bound it is part of the block, which is the source of the correction $J\to J_s$. At $\theta^*$ a binding pattern contributes $k^{1/2-J_s}$, and the realisation probability is governed by the sub-configuration of $S$ and the binding special points. Its expected number is of order
$$k^{a_s},\qquad a_s=J_{s,\min}-\tfrac12\quad(\text{pool-LD: }a_s=J_{s,\min}-1-\log_2\tfrac1{\theta^*q}),$$
where the pool-LD correction is the Stirling factor of the Poisson tail and the $\log_2k$ extra pool points at a cost $\theta^*q$ each, as in the critical-structure note. Near $\theta^*$ the binding pattern has $\Psi=\log_2(ex)-x/\ln2$ with $x=\theta/\theta^*$ (interior case), so $2^{k\Psi}=e^{-k(x-1)^2/2}(1+o(1))$: a Gaussian window of width $k^{-1/2}$, inside which the order is $k^{a_s}$ (Theorem 209's $g$).

| kind, $\theta_{\rm up}$, $J_{s,\min}$ | $a_s$ | types |
|---|---|---|
| interior, 2, 2 | 3/2 | **248** |
| interior, 2, 1 | 1/2 | **117** |
| interior, 4, 3 | 5/2 | 86 |
| interior, 4, 4 | 7/2 | 83 |
| boundary, 4, 4 | 7/2 | 61 |
| boundary, 4, 3 | 5/2 | 58 |
| boundary, 2, 2 | 3/2 | 26 |
| boundary, 2, 1 | 1/2 | 17 |
| pool-LD, 4, 4 | 2 | 12 |
| pool-LD, 4, 3 | 1 | 5 |
| pool-LD, 4, 5 | 3 | 3 |

So **every one of the 716 has a polylogarithmically growing binding first moment** ($a_s\ge\frac12$). The order is $k^{1/2}$ only where $r$ alone binds (134 types: 117 interior, 17 boundary; $T_2$ is of this kind). That is the analogue of $T_2$ at its critical sizes, where Theorem 213 needed a shift and got $s^{1/4}$. In the boundary case the shift is needed again (section 4). **No type is bounded** like $\tau_2$ ($a=0$: Theorems 228 and 229, where special points had to miss a block of $\log n$ points), and none decays.

*What is not computed.* The constant in front of $k^{a_s}$: it is $(\theta^*)^{J_s}/\sqrt{2\pi}$ times $2^{-O(1)}$ for the arrows prescribed among the special points and the factors of $q_D$, and the script does not evaluate it. The bound for the partial overlaps of $S$ ($0<|S\cap S'|<k$) at margin 0 is also not computed (section 4).

### 2.4 The groups

By (kind, $\theta_{\rm up}$, $J_{s,\min}$, family, the options of $r$) there are 84 groups. The largest (all small-pool, interior):

| types | $\theta_{\rm up}$ | $J_s$ | $r$ (colour, $\rho_S/\rho_G$, loop) | special points | $\lambda$ | representative |
|---|---|---|---|---|---|---|
| 84 | 2 | 2 | 1, part/part | 3–7 | 1/2 | $1{:}\,(0,\{g_0,d_1\})\,(0,\{g_0,g_1,d_1\})\,(0,\{g_0,d_1,e_0\})\,(0,\{g_0,g_1,d_1,e_0\})\,(1,\{g_0\})\,(1,\{g_0,e_0\})\,B^e\,(1,\{g_0,g_1,d_1,e_0\})$ |
| 63 | 2 | 2 | 0, none/excl | 3–7 | 1/2 | $0{:}\,(0,\{g_0,d_1\})\,(0,\{g_0,g_1,d_1\})\,(0,\{g_0,d_1,e_0\})\,(0,\{g_0,g_1,d_1,e_0\})\,B^e$ |
| 60 | 2 | 2 | 0, none/part | 3–7 | 1/2 | $0{:}\,\ldots\,(1,\{g_0,g_1,d_1\})\,B^e$ |
| 45 | 2 | 1 | 1, none/part | 2–6 | 1/2 | $1{:}\,(0,\{g_0,d_1\})\,(0,\{g_0,g_1,d_1\})\,(0,\{g_0,d_1,e_0\})\,(0,\{g_0,g_1,d_1,e_0\})\,(1,\{g_0,g_1,d_1\})$ |
| 43 | 2 | 1 | 1, none/part, loop | 2–5 | 1/2 | |
| 31 | 2 | 2 | 1, part/excl | 3–7 | 1/2 | $1{:}\,(0,\{g_0,d_1\})\,(0,\{g_0,g_1,d_1\})\,(1,\{g_0\})\,B\,(1,\{g_0,d_1\})$ |
| 27 | 4 | 4 | 0, none/excl | 5–8 | 1/4 | |
| 21 + 21 | 4 | 3 | 1, none/part (± loop) | 4–8 | 1/4 | |
| 19 + 19 + 18 | 4 | 3–4 | 1, none/excl; part/excl; part/part | 4–10 | 1/4 | |

The full list is printed by the script. The pool fraction $q$ ranges from $\frac1{512}$ upwards, and $\theta^*q$ is between 0.031 and 2 ($\theta^*q=1$ exactly for the 162 boundary types). Read as configurations, these are **$T_2$'s configuration with the extra structure of a Theorem 240 scheme**: an independent $S$ at the critical size, $r$ cut off from the small points with a bad profile ($\lambda=\frac12$ at $\theta_{\rm up}=2$, $\frac14$ at 4), and one to three expensive witnesses (colour 1 without arrows into $S$, mostly $B$ or $B^e$, cost $n2^{-2k}$ each). The pool $G$ is small, so the bulk points that miss it supply the 2-types without $g_1$. This is the reading of the critical-structure note, but now with a concrete lower-bound configuration, its binding patterns and its frames.

### 2.5 Frames (exact on the arrow table)

For each of the 716 best schemes, the frame of Theorem 240(c) (Theorem 245(c) for the small pool, Theorem 241's frame data for the others) is read off at $\theta^*(1\pm10^{-6})$:
- both sides for the interior small-pool zeros;
- below $\theta^*$ for the small-pool boundary zeros (the small pool needs $\theta q<1$);
- above it for the others.

`thm240_check.type_at_r_compressed` computes the 3-type at $r$ on that frame's arrow table. It is $\tau$ in **all 716 cases** (1,222 frame/side pairs).

Why read off just beside $\theta^*$: the cluster weights are dyadic and $\theta^*$ is a power of 2. So $\theta^*$ itself is presumably **not generic** (some $\delta(K,M)=1$ exactly: for $K$ = all parts, the subset sums of the $N$-class weights times $\theta^*$ form a lattice that contains 1 whenever $2^m\ge\theta^*$; heuristic, not checked per scheme). But $\delta(K,M)$ is increasing in $\theta$, so just above $\theta^*$ all borderline clusters are absent, and just below they are all present. Along $n_k=\lceil\theta^*(1\pm c/\sqrt k)k2^k\rceil$ the borderline clusters have $2^{\mp\Theta(\sqrt k)}$ expected points, so the side of $\theta^*$ decides them all at once. **No sign patterns** as in Theorems 230 and 238 should be needed (heuristic: the partition lemma must be checked for clusters of size $2^{\Theta(\sqrt k)}$ instead of $n^\eta$).

## 3. The 457 types without a configuration at 0

**Exact data.** The best value of the three families is in $[-0.5,0)$ for 401 of them and below $-0.5$ for 56. All close in t241 and t242. The positive requirements were computed in the upper bound's best critical regime (a port of the referee's check of the critical-structure note): which class of $r$'s successors produces each 2-type of $T$, and how abundant it is. Two regimes appear:

| regime of the upper bound | requirement class | types | of them at 0 in Theorem 244 |
|---|---|---|---|
| (R1) $\lvert G\rvert\ge\log n$ (mostly one bounded $E$-point) | some 2-type only from $O(1)$ bulk points that miss $G$ ("const") | 204 (+1 "many") | 166 |
| (R2) a block of size $o(\log n)$ ($G=o(L)$, often $E=o(L)$) | "const?" 148, "many" 56, "const" 48 | 252 | 0 |

By the upper bound's tier these are: plain 284, boundary 69, pool-LD 40, limit 64; referee's feasible re-tiering: plain 216, boundary 81, limit 160. The largest groups by the upper bound's smallest critical $Q$:
- plain $\theta^*=2$, $Q=\{B^e,B\}$: 96;
- plain 4, $\{B^e,B\}$: 48;
- limit 2, $\{B^e,B\}$: 32;
- plain 2, $\{B^e\}$: 32;
- plain 4, $\{B\}$: 32;
- plain 2, $\{B\}$: 32;
- limit 2, $\{B\}$: 32;
- then groups of 16 or fewer.

The 16 types that the critical-structure note once called decaying are all here, in (R2).

**(R1), heuristic reading.** Example: $\tau=(0,\{(0,\{g_0,g_1\}),X,(0,\{g_0,d_1,e_0\}),X^e,B,B^e,(1,\{g_0,g_1,d_1,e_0\})\})$, with $X=(0,\{g_0,g_1,d_1\})$, $X^e=(0,\{g_0,g_1,d_1,e_0\})$:
- *the upper bound:* $\theta_{\rm up}=4$, regime $|G|\ge L$ with one $E$-point; the 2-type $(0,\{g_0,d_1,e_0\})$ (no $g_1$) comes from a bulk point that misses $G$ and sees the $E$-point, of which there are $O(1)$ when $|G|=L+O(1)$;
- *the best lower scheme* (t241: $r$ none/part, $z$, witnesses $(0,\{g_0,d_1,e_0\}),B,B^e$; $q=\frac3{16}$, $\lambda=\frac14$) must witness that 2-type explicitly. The witness halves the pool, so the scheme pays a tail at $\theta^*q=\frac34$: value $-0.0297$.

The configuration that would match the bound is $G$ pinned at $\log n+j$ with a Poisson number (mean of order $2^{-j}$) of exceptional bulk points that miss $G$. Then the realisation probability carries a factor like Theorem 229's $S_1(a)=\frac1{4\pi}\sum_ja2^{-j}e^{-a2^{-j}/2}$, now with exceptional points that are **required** rather than forbidden. Theorem 244's two-stage count reaches 0 on 166 of the 205 (stored floating-point values, tolerance $10^{-9}$), which supports the reading that a boundary-type configuration exists for them.

**Conjecture (R1).** These are where **229's kind** (order 1, a log-periodic constant, oscillation with $\limsup p_n<1$) can occur. That happens when the binding part has $a_s=0$ after the $k^{-1/2}$ for pinning $|G|$ to a window of $O(1)$ sizes. Otherwise it is 213's kind again. Two caveats:
- the valuation may choose $G$ inside a larger pool, superpolynomially many ways, which could make the exceptional points abundant;
- this scoping did not model either option.

**(R2), heuristic reading.** The critical regime has a block of $\log n-\Theta(\log\log n)$ points, which is Theorem 226's near-dominating set. The referee of the critical-structure note found such configurations by a greedy search for one of the 16 "decaying" types (first moment about $s^{1.5}$). No family here builds an $o(\log n)$ block.

**Conjecture (R2).** A critical version of Theorem 226 (realisation at the critical sizes, the superpolynomial count of $G$ paying polynomial costs).

## 4. What transfers, and the recommended first theorem

### 4.1 Which earlier argument

| ingredient | 213 ($T_2$) | 229–231 ($\tau_2$) | 235/238 | 240/245 | here (716) |
|---|---|---|---|---|---|
| first moment at the critical size | $s^{1/2}$ ($s^{1/4}$ after the shift) | bounded ($\approx0.23$) | $\to\infty$ or bounded | exponentially large | $k^{a_s}$, $a_s\in[\frac12,\frac72]$ |
| block that special points must miss | none | $E$, $\log n$ points | $E$ | none | **none** |
| restoration of the condition that makes $E$ small | – | yes | yes | – | **not needed** |
| second moment | one pattern, $|D\cap D'|=i$ | order 1 | cores | all patterns, margin $>0$ | all patterns, **margin 0** |
| frames | $\mathcal F_2$, 16 points | sign patterns $\sigma$ | borderline keys | Theorem 240(c) | 240(c) just beside $\theta^*$ |

So the right model is **Theorem 213 for the schemes of Theorem 240**, not 229. The "make $E$ small" restoration step of 229 has no counterpart. No configuration here asks special points to miss a block of order $\log n$; that block is the source of the $-1$ in $\tau_2$'s bookkeeping.

### 4.2 Sketch: Theorem 245 at margin 0 (interior tangency)

*Hypotheses, checkable by the script over all normal forms:*
- (K1♭) $T_2^\flat(\Sigma)=T$, as in Theorem 245;
- (K2⁰) there is a dyadic $\theta^*$ with $\theta^*q<1$ such that $\min_\mu\Psi(\mu,\theta^*)=0$. Every pattern attaining it is a tangency at $\theta^*$, $\lambda_2(\mu)=1/\theta^*=2^{-C_{\rm int}(\mu)}q_D^{\,m(\mu)}$ (exact). Every other pattern has $\Psi(\mu,\theta^*)>0$ (certified for all 716 by the script's `exact_margins`, with the rigorous rational logarithms of `thm240_check`);
- (J) every attaining pattern has $J_s(\mu)\ge1$ (true for all 716: $r$ is always shared).

*Claims (what the theorem would assert; conjecture until proved):*
- (a) Let $n_k=\lceil\theta_kk2^k\rceil$ with $\theta_k=\theta^*(1+\varepsilon_k)$, $|\varepsilon_k|\le c\sqrt{\ln k/k}$ for a suitable $c=c(a_s)$. Then $P(\mathcal G_{n_k}\text{ realises }\tau)\to1$, with error $O(k^{-a_s+o(1)})$. So $\neg\hat\tau\notin ML^{as}$.
- (b) The frame $\mathcal F_{\Sigma,\theta^*+}$ (read off at a $\theta$ just above $\theta^*$) has a partition with probability tending to 1 along $n_k$ with $c'/\sqrt k\le\varepsilon_k\le c\sqrt{\ln k/k}$: bounded below so that the borderline clusters are absent, and above by the realisation window, since a partition transfers $\tau$ and needs the configuration. It realises $\tau$ at $r$ (checked for all 716). So it is not absent, and $\tau$ is not a counterexample to the finite frame property (Proposition 218).
- (c) *Needs the upper bound as a theorem.* The three-block bound with its regime lemma, at polylogarithmic precision: so far Theorems 239 and 246 prove only its negative part. Given it, $p_n\to0$ outside a set of sizes of density 0, so $\neg\hat\tau\in ML^d\setminus ML^{as}$, has no limiting probability, and the frame of (b) oscillates (its partition probability is at most $p_n$).

*Constant and window.*
- $\theta^*\in\{2,4\}$, or $2\theta_{\rm up}$ when $d=1$ (61 types, all with $\rho_S=$ part: $\theta^*=8$ for 57, $\theta^*=4$ with $\theta_{\rm up}=2$ for 4);
- the window is Gaussian, $|\theta/\theta^*-1|\lesssim\sqrt{2a_s\ln k/k}$;
- the order at $\theta^*$ is $k^{a_s}$ with $a_s\in\{\frac12,\frac32,\frac52,\frac72\}$;
- the leading constant, $(\theta^*)^{J_s}/\sqrt{2\pi}$ times $2^{-O(1)}$, would be computed per scheme.

*Expected coverage.* The 506 interior zeros of the small-pool family. The 28 interior zeros of t241 and t242 follow by the same proof with Theorem 240's large pool ($\theta^*q>1$), so **534** in all.

*The margin $a_s=\frac12$ (W7).* For the 117 interior types with $a_s=\frac12$ the binding term is $k^{-1/2}$ and there is no room for polynomial losses: Lemma 1 of Theorem 240 loses $k^{O(1)}$ in its union over $(K,J,F,X,\mu)$ and works with the worst-case reduction of the pattern table. There "probability $\to1$" is a conjecture until that lemma is redone without losses. **Suggested order:** prove the theorem first for the interior zeros with $a_s\ge\frac32$ (417 types), then the 117 with $a_s=\frac12$.

*What is new compared with 229–231 and 240–245:*
1. Lemma 1 of Theorem 240 at margin 0. The patterns with $\Psi=0$ must be bounded with their polynomial factors, $k^{1/2-J_s}$, instead of being absorbed by a positive margin.
2. The partial overlaps of $S$. In Theorem 240's proof, the "large overlaps" bound spends a margin on the $k^{O(1)}$ choices of $(K,J,F,X,\mu)$. Here it must be done exactly. The swaps of a $d_1$-witness into $S$, which cost nothing, give the $J\to J_s$ correction and are the delicate case (61 types).
3. The read-off just beside a dyadic $\theta^*$, with clusters of $2^{\Theta(\sqrt k)}$ points in the partition lemma.

There is no "make $E$ small" step, no sign patterns, and no bounded first moment. In size: Theorem 213 plus a careful Lemma 1 of Theorem 240, with the per-scheme script of Theorem 245 extended by the binding patterns (this script's `ext_table`).

### 4.3 The next ones

- **Boundary (162):** as (a) with Theorem 213's shift, in the direction the family allows: the 65 small-pool boundary zeros need $\theta<1/q$ (shift **downwards**, $\theta_k=\theta^*(1-\ldots)$), the 97 t241/t242 boundary zeros need the pool above $\log n$ (shift **upwards**), $\theta_k=\theta^*(1+\sqrt{2\ln k/k}\cdot c)$, which costs $k^{-c^2}$ against $k^{a_s}$ (Theorem 213: $c=\frac12$, $k^{-1/4}$ against $k^{1/2}$). For the 17 with $a_s=\frac12$ the margin is exactly 213's.
- **Pool-LD (20):** Theorem 241's tail and its decoupling lemma at margin 0, with $a_s\in\{1,2,3\}$. *(Done, 1 January 2027: this item and the upward shift of the previous item are [Theorem 249](statements/249-the-two-block-criterion-at-margin-zero-at-the-edge-of-the-pool.md), for the 84 boundary and the 20 pool-LD zeros left after Theorem 248.)*
- **(R1), 205 types:** a new configuration with $G$ pinned at $\log n+O(1)$ and Poisson exceptional points (229's technique on $G$ instead of $E$). This is the only place where order-1 behaviour is expected. Theorem 244's 166 zeros are the starting point.
- **(R2), 252 types:** a critical Theorem 226.

## 5. Flags

- **Never?** None. No binding sub-configuration has $a_s\le0$, and the 16 types once called decaying have no configuration at 0 here (they are in (R2), where the referee's search already suggested growth).
- **Realised at all sizes?** None. No family is positive on a critical type, and every zero is a tangency with a window of density 0. A type realised at all sizes would need an exponentially positive configuration, which would contradict the upper bound.
- **$\theta^*=8$ for 57 types** (and $\theta^*=4$ with $\theta_{\rm up}=2$ for 4 more; all 61 with $d=1$ have $\rho_S=$ part) is not an anomaly. It is the $d_1$-point of $D$ that the lower families count as a witness (section 2.2).
- **The search of Theorems 240 to 245** is a greedy closure that never tries smaller witness sets: it misses 100 critical types here (21 with an inconsistent empty start, 39 where the closure forces a 2-type outside $T$, 40 where it closes with a larger $W$ at a negative value). The same may happen among the 1,312 open types. A rerun of `thm245_check.py` and `thm241_check.py` with the seeded search on the open types is cheap and might move some of them.

## 6. Caveats

- The upper bound is the heuristic three-block bound (its regime lemma is not proved). "Critical" and $\theta_{\rm up}$ are its notions.
- The polylogarithmic orders $a_s$ are a model: Theorem 209's and 213's bookkeeping applied to the binding patterns of Theorem 240's table. That table is a reduction (the most expensive roles per 1-type), exact as a worst case, and the binding test uses floating point with tolerance $10^{-6}$ before the exact check of the tangency.
- The partial overlaps of $S$ were not computed at margin 0. No second moment was computed, and no frame was built in full. The frame check is the compressed type computation only.
- (R1) and (R2) are described from the upper bound's regimes. No lower configuration for them was built here.
- Not reviewed by a person; refereed by an AI session (below).

## Referee check (30 December 2026)

*An independent AI session, not a person. Its scripts were not kept.*

- **Confirmed:** the headline counts. It rebuilt all 716 schemes with the theorems' builders and checked, with logarithms to 70 digits, that every non-binding pattern is strictly positive at $\theta^*$; smallest margins 0.5 nats (interior and boundary), 0.693 (interior, t241/t242), 0.057 (pool-LD). (The script's own exact check, added afterwards, finds 0.5 also for interior t241/t242: it takes the minimum over the extended table, which has more keys; both are lower bounds above 0.) All 506 small-family interior zeros have $\theta^*q<1$ strictly; $\theta^*/2^d=\theta_{\rm up}$ for all 716. It built 6 frames in full (28 to 1,088 points) and found $\tau$ at $r$ on both sides of $\theta^*$.
- **Applied:**
  - W1: the seeding paragraph (section 1) and the flag (section 5), with the 21/39/40 breakdown and the exhaustive search on 24 types;
  - W2: the upper bound at $\theta_{\rm up}$ is 0 to within $2\cdot10^{-16}$, not exactly;
  - W3: $\theta^*=8$ for 57 types, 4 for the other 4 with $d=1$, all with $\rho_S=$ part;
  - W4: Theorem 244's zeros are floating point; "exact" covers the tangency, and the positivity of the other patterns is now certified by the script too;
  - W5: $\varepsilon_k$ bounded above by the window in 4.2(b);
  - W6: the direction of the shift for the boundary zeros (4.3);
  - W7: no room for losses at $a_s=\frac12$; suggested order of proof (4.2).
- **Optional suggestion applied:** the script checks every other pattern at $\theta^*$ exactly (rational lower bounds for the logarithms, `exact_margins`): positive for all 716.

Still not reviewed by a person.
