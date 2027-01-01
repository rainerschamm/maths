# An exhaustive search over the witness sets of the two-block schemes (31 December 2026)

**AI scoping, computational, refereed by one AI session (31 December 2026), not reviewed by a person.** *By an AI session; see the section "Referee check" at the end. Script: [`scripts/depth3_witness_search.py`](scripts/depth3_witness_search.py) (standard library, 2 processes). The search over the 1,835 types took 3,287 s wall-clock (6,572 s CPU) and the controls about 35 minutes, 90 minutes in all on 31 December 2026; `--reuse` repeats the report and controls C1, C2, C4 and C6 from the cached results, in 256 s. All numbers are from that run. A type marked "passes" below satisfies the hypotheses of the named theorem as decided by that theorem's own code, with an exact rational certificate. This note proves nothing new; whether a pass may be counted is the question of section 4.*

Background: [Theorems 240](statements/240-a-two-block-realisation-criterion.md) to [245](statements/245-the-two-block-criterion-with-a-small-pool.md) and [247](statements/247-the-two-block-criterion-at-margin-zero.md); the critical scoping [depth3-critical-scoping.md](depth3-critical-scoping.md), whose section 1, section 5 and referee check found that the theorems' scheme search is a greedy closure; the table of [logic.md](logic.md), section 7, after Theorem 247: 22,498 never, 41,428 realised, 1,835 unclassified. Notation as in Theorem 240.

## Summary

- **The search is complete in $W$, the options and the builders, not in $(\theta,a,\beta)$.** It covers every scheme $\Sigma=(\rho_S,\rho_G,z,\ell,W)$ that Theorems 240 to 245 and 247 allow, for every one of the 1,835 unclassified types. That means all 16 options, all four scheme builders, and every $W\subseteq T_{g_0}$ (the 2-types of $T$ that contain $g_0$). The search runs no closure, sets no bound on $|W|$ and prunes nothing heuristically (section 1). For each scheme, though, $\theta$ (and for Theorem 244 the level $a$, and $\beta$) is optimised in floating point on the theorems' own grids, with a few certification tries.
- **765 of the 1,835 types pass some theorem as stated, with exact certificates:** 755 of the 785 open types of pattern (A), and 10 of the 94 critical types with a boundary zero. Per theorem, counted independently:

  | theorem | 240 | 241 | 242 | 243 | 244 | 245 | 247 | some theorem |
  |---|---|---|---|---|---|---|---|---|
  | types | 100 | 280 | 427 | 501 | 241 | 17 | 12 | **765** |
  | first theorem (order 240, …, 245, 247) | 100 | 180 | 147 | 74 | 241 | 13 | 10 | 765 |
  | only this theorem | – | – | – | 74 | 238 | 13 | 10 | |

  Theorem 244 was run only on the types where Theorem 243 fails, as `thm244_check.py` did. 755 types pass with a positive margin (all open types of pattern (A)); 10 pass only at margin 0 (Theorem 247), and these 10 are the critical boundary zeros. 12 pass Theorem 247; the other 2 are open (A) types that also pass a theorem with a positive margin. (*Corrected 31 December 2026, at the integration:* this line read "753 with a positive margin; 12 only at margin 0, 10 of them critical boundary zeros"; the script's report counted the types that pass Theorem 247 as the types that pass only it. The script is corrected; checked by `depth3_table.py`.)
- **Why the theorems' search missed them.** For each of the 765, the greedy closure for the same builder and option did one of three things:
  - 668: it stops at once, because the scheme with $W=\emptyset$ is inconsistent;
  - 91: it adds every missing 2-type at once and so forces a 2-type outside $T$;
  - 6: it closes, but with a different $W$.

  So the gain is almost entirely the critical scoping's first kind, now on the open types.
- **Every theorem's statement allows arbitrary $W$.** No wording needs to change for the 765 (section 4). Only the counts in the Remarks and Check sections, and the table of logic.md, would change: they describe the closure search.
- **What is left: 1,070 types**, "left" meaning no pass for any $W$ at the $\theta$, $a$, $\beta$ tried.
  - 477 of pattern (B) and the 2 that do not force $d_1$: no closing scheme with any builder for any $W$. (*Later, 31 December 2026:* see the pattern-(B) scoping, [depth3-pattern-b-scoping.md](depth3-pattern-b-scoping.md): the obstruction is structural (exact), 15 of the 477 satisfy Theorem 223 as stated with $h=0$ and the 2 satisfy Theorem 226 with $s=0$; adopted in the table (HISTORY, step 376), which then read 22,498 / 42,210 / 1,053; after [Theorem 248](statements/248-theorem-223-with-overlap-patterns-and-a-pool-large-deviation.md), which realises 146 more of the 477 (HISTORY, step 379), 22,498 / 42,358 / 905.)
  - 457 critical types without a zero: best values between $-0.501$ and $-0.024$.
  - 84 boundary zeros and 20 pool-LD zeros: value exactly 0, but not of Theorem 247's interior form. (*Later, 1 January 2027:* all 104 are realised by [Theorem 249](statements/249-the-two-block-criterion-at-margin-zero-at-the-edge-of-the-pool.md), Theorem 247 at the edge of the pool with Theorem 213's shift and with the pool's large deviation, in windows or along shifted sizes of density 0 (HISTORY, step 382); the table then reads 22,498 / 42,462 / 801.)
  - 30 open types of pattern (A): best values between $-1.055$ and $-0.261$.
- **Controls:** all pass (section 3):
  - the prefilter agrees with the builder on every subset (C1);
  - every greedy scheme is found again (C2);
  - none of 1,782 proved-never types passes (C3);
  - Theorems 239 and 246 declare none of the 765 never (C4);
  - all 301 sampled types that passed before still pass (C5);
  - the 765 schemes are checked against the text of the statements and their frames (C6).

## 1. The search space and its completeness

**The schemes.** A scheme is $(\rho_S,\rho_G,z,\ell,W)$ with $\rho_S\in\{$none, part$\}$, $\rho_G\in\{$excl, part$\}$ and $z,\ell\in\{0,1\}$ (16 options), and $W\subseteq T$ a set of 2-types containing $g_0$. This is the definition of Theorem 240, "Schemes". Four builders are imported, not copied:

| builder | code | used for |
|---|---|---|
| std | `thm240_check.build` | Theorems 240, 241 |
| x242 | `thm242_check.BUILD242` | the extended schemes of Theorems 242, 243, 244 |
| small | `depth3_small_pool.BUILD_SMALL[False]` | Theorem 245 (Theorem 240's builder plus the forced classes $\varphi(A)$) |
| small242 | `depth3_small_pool.BUILD_SMALL[True]` | Theorem 245 with self-designation |

Theorem 247 uses the small builders when $\theta^*q<1$ and std or x242 when $\theta^*q>1$. Admissibility and (K1) (for Theorem 245, (K1♭)) are the builders' own tests: a scheme is kept iff the builder returns it and $T_2=T$.

**The enumeration.**
- For each type, each builder and each option, every subset $W$ of $T_{g_0}$ is considered: 1,179,152 subsets over the 1,835 types, each with 16 options and 4 builders.
- The builder is called only if a necessary condition for (K1) holds (`struct`). Every forced bulk 2-type $(0,\{g_0,g_1,d_1\}\cup Y)$ must lie in $T$, for $Y$ a set of 1-types of the special points. For the small builders, so must every forced class $(0,\{g_0,d_1\}\cup Y)$. The loop type must lie in $T$. And $T$ must be contained in $W$ together with a superset of the other 2-types the scheme can produce: the small 2-types, the $G$-types, the $S$-types and the loop type.
- These sets depend on $W$ only through two things: the set of the witnesses' own 1-types (a witness for $(c,X)$ has the 1-type $g_c$ if $d_1\in X$ or $g_1\in X$, else $d_1$ or $e_0$ by colour), and whether some witness has colour 1. So the condition is decided once per such group.
- Each clause is a test the builder itself makes, or an over-approximation of what it adds. So no closing scheme is lost. Control C1 checks this against the builder on all subsets.
- Completeness is in $W$, the 16 options and the four builders only. The parameters $\theta$, $a$, $\beta$ are not searched exhaustively: each family's floating-point optimum over its grid (golden section, Theorem 243's grid of 321 points, Theorem 244's grid in $a$) picks the candidates. At most 8 schemes per family are then certified exactly, at a rational point near the optimum and with $\beta$ from the theorems' lists.
- Result: 1,018,484 builder calls and 801,752 closing schemes:

  | builder | std | x242 | small | small242 |
  |---|---|---|---|---|
  | closing schemes | 234,800 | 273,152 | 136,340 | 157,460 |

  They give 146,494 distinct schemes up to the numbers that the criteria read.
- A closing scheme exists for all 785 open (A) types and all 571 critical types. It exists for none of the 477 of pattern (B) and neither of the 2 others. For pattern (B) this was known for the greedy search; it is now shown for every $W$.

**The criteria (imported).** Each family is evaluated on every closing scheme of its builders:

| theorem | builders | code | condition |
|---|---|---|---|
| 240 | std | `thm240_check.evaluate` | (K2), $\theta q>1$ |
| 241 | std | `thm241_check.evaluate` | (K2′), rational $\theta,\beta$ |
| 242 | x242 | the same evaluation | (K2′) on the extended schemes; `criterion242` evaluates exactly this |
| 243 | x242 | `thm243_check.evaluate` | (K2″), exact table with $q_{11}$ |
| 244 | x242 with an inert witness, only where 243 fails | `thm244_check.search`, then `certify_point` | (K3i), (K3ii) at rational $\theta$, $a$, $\beta$ |
| 245 | small, small242 | `depth3_small_pool.evaluate_small` / `certify_small` | (K1♭), (K2♭) |
| 247 | all four | `depth3_critical_scoping.analyse_scheme` finds the interior zeros; `thm247_check.certify0` decides them | (K1⁰) via the builder; (K0⁰) $q_D>\frac12$ and the side of $\theta^*q$ checked here; (K2⁰), (K3⁰) exactly |

The best schemes of each family by floating-point value are certified with the theorem's own exact code (up to 8 tried). For Theorem 247 the candidates are taken in order of heuristic order $a_s$.

**Pruning.** All of it is rigorous; none of it is heuristic:
1. *Duplicate schemes.* Schemes with the same signature are evaluated once. The signature is $\rho_S$, $\rho_G$, $q$, $q_D$, $\lambda$, $w_G$, and the multiset of (1-type, excluded, block, colour, is $r$, is $z$, arrows into $S$) of the special points. This is all that the pattern tables, the certificates and Theorem 244's splits read.
2. *The identity bound.* Every pattern table contains the identity, with $C=\sum_p(c_p-1)$ and $\lambda_2=\lambda$; in Theorem 243 it has $q_{11}=q$, so its penalty is $\tau$. So $\max_\theta[\log(e\theta)-\theta\lambda/\ln2-C_{\rm id}-\text{tail}]$ bounds every family's value from above. A scheme whose bound is below $-10^{-9}$ can pass no family and be no zero of Theorem 247, so it is not evaluated further.
3. *Theorem 244's own pruning by its per-split identity bound* (`search` with floor 0).
4. *A memo around `thm243_check.pattern_table3`.* The table depends only on $T$, $\rho_S$, $\rho_G$ and the (1-type, excluded, block, colour, $r$) of the points. Theorem 244 calls it for every split of every scheme.

## 2. The passing types

### 2.1 Counts

All 765 are certified exactly by the theorems' own code: rational $\theta$ (and $\beta$, $a$), with rigorous rational bounds for the logarithms. By kind: 755 open (A) and 10 critical with a boundary zero. None of the 457 critical types without a zero, the 20 pool-LD zeros, pattern (B) or the 2 others passes.

| theorem | types | special points | $\rho_S/\rho_G$ (largest groups) | smallest certified margin (bits per $k$) | certified all-sizes window |
|---|---|---|---|---|---|
| 240 | 100 | 2–6 | part/part 45, none/part 33 | 0.0105 | 23 |
| 241 | 280 | 2–7 | part/part 186 | 0.0381 | 186 |
| 242 | 427 (148 on x242-only schemes) | 2–7 | part/part 273 | 0.0381 | 306 |
| 243 | 501 (166 on x242-only schemes) | 2–8 | part/part 307 | 0.0088 | 364 |
| 244 | 241 | 6–11 | part/part 200 | 0.0372 | not computed |
| 245 | 17 | 2–9 | none/excl 17 | 0.4150 | 17 |
| 247 | 12 | 3–5 | none/part 8 | margin 0; $a=\frac52$ (10), $\frac32$ (2) | – |

Further details:
- For the Theorem 241 to 243 certificates, $\theta q$ lies between 0.074 and 1.386, below 1 for 259 (Theorem 241), 385 (Theorem 242) and 459 (Theorem 243) of the schemes.
- For Theorem 247, $\theta^*$ is 4 for 10 types and 2 for 2; 10 schemes are small-pool, 1 is t241 and 1 is t242.
- A certified all-sizes window (part (b) of Theorems 240, 241, 243, 245(a)) exists for 380 of the 765 on the certifying scheme of some family. Theorem 244's all-sizes intervals were not computed.
- If the 765 are accepted, the table of logic.md, section 7, would move from 22,498 / 41,428 / 1,835 to **22,498 / 42,193 / 1,070**. (*Adopted 31 December 2026* (HISTORY, step 372): `depth3_table.py` reads this search's cache and asserts these counts; the 765 form a row of their own in the table of logic.md, section 7.)

The full list (type, the first theorem in the order 240, …, 245, 247, its scheme and certificate) is printed by `depth3_witness_search.py --reuse --list`.

### 2.2 Examples

- **Theorem 240 / 241, and why the greedy search fails.** $\tau=(0,\{(0,\{g_0,g_1,d_1\}),(1,\{g_0,d_1\})\})$. Take $\rho_S$ none, $\rho_G$ excl, $z=0$, $\ell=0$, $W=\{(1,\{g_0,d_1\})\}$. Then $q=\frac14$, $\lambda=\frac12$, $q_D=1$, $m=2$.
  - Without the witness, $r$ (colour 0, excluded, no arrows into $S$) is designated. That is inconsistent once it must see a point of colour 1, so the closure from $W=\emptyset$ stops at once.
  - With it, (K2′) is certified at $\theta=\frac83$, $\beta=2^{-8}$, with margin 0.828. (K2) of Theorem 240 is certified at another $\theta$, and the window has ratio more than 2: realised at all sizes.
- **Theorem 242 (x242 only).** $\tau=(1,\{(0,\{g_0,g_1\}),X,\sigma_e,X^e,B,(1,\{g_0,d_1\}),(1,\{g_0,e_0\})\})$, with $X=(0,\{g_0,g_1,d_1\})$, $X^e=(0,\{g_0,g_1,d_1,e_0\})$, $B=(1,\{g_0,g_1\})$. Take $\rho_S$ part, $\rho_G$ excl, $z=0$, $W=\{\sigma_e,B,(1,\{g_0,d_1\}),(1,\{g_0,e_0\})\}$. Then $q=\frac1{16}$, $\lambda=\frac18$, $q_D=\frac34$.
  - The greedy closure from $W=\emptyset$ fails: $r$ has colour 1 and $\rho_S$ part, and with no point of colour 0 the $S$-type $(1,\{g_0\})\notin T$, so $r$ would see no point of $S$.
  - (K2′) is certified at $\theta=\frac{32}3$ ($\theta q=\frac23$), margin 0.413. (K2) of Theorem 240 is also certified on this extended scheme.
- **Theorem 245.** $\tau=(1,\{(0,\{g_0\}),(0,\{g_0,g_1\}),(0,\{g_0,d_1\}),X,\sigma_e,(0,\{g_0,d_1,e_0\}),X^e,(1,\{g_0,g_1,e_0\})\})$. Take $\rho_S$ none, $\rho_G$ excl, $z=0$, $\ell=1$, $W=\{(0,\{g_0\}),\sigma_e\}$ (small builder). Then $q=\frac18$, $\lambda=\frac38$; (K2♭) is certified at $\theta=\frac83$, margin 0.415, all sizes. The greedy closure forces a 2-type outside $T$.
- **Theorem 244.** A type with $T\supseteq\{(0,\{g_0\}),(0,\{g_0,g_1\}),X,\sigma_e,(0,\{g_0,d_1,e_0\}),X^e,(1,\{g_0,g_1,d_1\}),(1,\{g_0,g_1,e_0\})\}$ and $r$ of colour 1. Take $\rho_S$ none, $\rho_G$ part, $\ell=1$, $W=\{(0,\{g_0\}),X,\sigma_e,(0,\{g_0,d_1,e_0\}),X^e\}$, split off $E=\{w_{X^e}\}$. The certificate is $\theta=2969911/780389$, $a=228362/223497$, $\beta=2^{-20}$, margin 0.130.
- **Theorem 247.** $\tau=(0,\{(0,\{g_0,d_1\}),X,B\})$, critical with a boundary zero in the scoping. Take the small builder, $\rho_S$ none, $\rho_G$ excl, $W=\{(0,\{g_0,d_1\}),B\}$, $q=\frac14$, $\lambda=\frac12$. This is an *interior* tangency at $\theta^*=2$ ($\theta^*q=\frac12<1$), with 2 tangent kind tables, $a=\frac32$ and every other pattern positive. It is $T_2$'s configuration with the forced class as a witness.

## 3. Controls

- **C1 (completeness of the prefilter).** For 170 types (150 random with $|T|\le9$, 20 with $|T|\in\{10,11\}$), all 16 options and all 4 builders, the builder was run on **every** subset $W\subseteq T_{g_0}$. The closing schemes agree exactly with the prefiltered enumeration: 170 of 170 types, 52,604 schemes. A second run (`--reuse`) drew another sample of 170 types, because the order of the types follows `str` of frozensets and so the Python hash seed. It also agreed: 52,572 schemes, and 1,491 greedy schemes found again. During development 55 more types were checked the same way.
- **C2.** Every scheme of the greedy closure of the theorems (`thm240_check.schemes` with each of the four builders) is among the closing schemes: 170 of 170 types, 1,594 greedy schemes.
- **C3 (never types).** The full search (all families, all $W$) was run on 1,782 proved-never types, in 751 s:
  - a random sample of 1,500 of the 22,498 proved-never types;
  - 300 of the 11,422 heuristic nevers of the three-block scoping, which are all proved never now (Theorem 239 or 246);
  - the kernel types, $\tau^*$ and $\upsilon_1$.

  By source: 220: 286; 221: 117; 236: 365; 239: 977; 246: 33; kernel: 2; $\tau^*$: 1; $\upsilon_1$: 1. 593 of them have closing schemes; **none passes any family** (must be 0). This is a sample, not all 22,498: `--never all` runs all of them, about 3 hours estimated from the sample's rate.
- **C4.** Theorem 239's exact criterion, recomputed, declares none of the 765 never. Theorem 246 (stored, $M=16$) declares none never.
- **C5 (what passed before still passes).** A random sample of 43 types per theorem among the types passed before (Theorems 240 to 245 from their stored results, 247 from its passed list; 301 types) was searched again. Every one still passes its theorem, except 12 of the 43 sampled Theorem 244 types: Theorem 244 was not run on them because Theorem 243 now passes. No best value of Theorems 241 to 243 is below its stored value.
- **C6.** Each of the 765 certifying schemes (all seven families: 1,578 scheme/theorem pairs) was recomputed from the text of the statements with `thm245_check.text_scheme`, an independent reading. $\lambda$, $q$ and $q_D$ agree; $T_2^\flat=T$ for the small pool, and $T_2^\flat\supseteq T$ otherwise. Further checks:
  - the 3-type at $r$ on the frame of part (c) (`depth3_critical_scoping.frame_type`, compressed, at the certified $\theta$; for Theorem 247 just beside $\theta^*$, both sides for the small pool) is $\tau$ in every case. Two limits of this check, found by the referee:
    - for the families 241 to 244 it uses Theorem 241's frame data with $\beta=2^{-8}$, not the certified $\beta$ (for example $2^{-20}$ for some Theorem 244 passes);
    - for schemes stored with the std builder it omits the loop at $w_{\sigma_e}$ that Theorem 242's extended scheme has (section 4).

    The referee recomputed the type at $r$ with the loop for all 300 schemes concerned: $\tau$ in every case;
  - for Theorem 244, Lemma I holds ($\Sigma_X$ rebuilt from scratch), and the frame condition $a2^{-e}<1+\beta$ of 244(c) holds for all 241.

## 4. Do the statements allow these schemes?

Each statement was read for its hypothesis on $W$.

- **Theorem 240**, "Schemes": "$W\subseteq T$ a set of 2-types each containing $g_0$", with admissibility as the only other condition. **Arbitrary $W$ allowed.**
- **Theorems 241, 243, 245, 247**: "an admissible scheme" (243: "an admissible extended scheme"; 245 and 247: "an extended scheme of Theorem 242 allowed"), with the scheme notion of Theorem 240. **Allowed.**
- **Theorem 242**: an admissible extended scheme with (K1); the only change from Theorem 240 is self-designation. **Allowed.**
- **Theorem 244**: an admissible extended scheme with (K1) and a split $P=X\cup E$, $E$ a non-empty set of inert witnesses. **Allowed.** Part (c) needs $a2^{-e}<1+\beta$, which holds for all 241.
- **The builder recorded for Theorems 243, 244 and 247 (referee, W1).** 335 of the 501 Theorem 243 passes, 187 of the 241 Theorem 244 passes and 1 Theorem 247 pass are stored with the std builder (`thm240_check.build`), because schemes with equal numbers are evaluated once and a std representative is kept. Theorems 243 and 244 require an extended scheme (Theorem 242). Rebuilt with `thm242_check.build242`, all 523 have identical numbers, 1-types, blocks and $T_2$. 300 of them gain the loop at $w_{\sigma_e}$, which by Theorem 242's remark enters only the frame's arrow table. The referee recomputed the 3-type at $r$ on the frames with that loop for all 300: it is $\tau$ in every case. So these passes are passes of the extended schemes, as the theorems require.
- **Theorem 247**: (K0⁰) $q_D>\frac12$ is a hypothesis that the script's `certify0` does not test. It is tested here, and all 12 have $q_D=1$.

Only the Remarks and Check sections describe the scheme search as a closure ("the 16 options with the witnesses added by closure, at most ten"; for Theorem 247, "stage 0 … stage 1"). Those sections, the counts in each statement's part (b)/(c) or Remarks, and the table of logic.md would need updating if these passes are adopted. No hypothesis needs new wording.

Two caveats on "covered without new mathematics":
- The theorems' proofs were refereed with the schemes found by the closure in mind, but they are written for a general scheme. Nothing in them uses the closure.
- The 244 passes reach larger schemes (6 to 11 special points, $|W|$ up to 10) than were ever certified before (Theorem 244: up to 10 special points). The `MAXW = 10` of the closure search is not a hypothesis of any theorem.

## 5. What is left (1,070 types) and the structure of the failures

| kind | left | of | best value (bits per $k$) |
|---|---|---|---|
| open (B) | 477 | 477 | no closing scheme for any $W$ |
| other (do not force $d_1$) | 2 | 2 | no closing scheme |
| critical, no zero | 457 | 457 | max $-0.0236$ (48 types), median $-0.1332$, min $-0.5011$ |
| critical, boundary zero | 84 | 94 | exactly 0 (boundary form, $\theta^*q=1$) |
| critical, pool-LD zero | 20 | 20 | exactly 0 (pool-LD form) |
| open (A) | 30 | 785 | max $-0.261$, median $-0.503$, min $-1.055$ |

"Left" means: no certified pass for any $W$, option or builder, at the $\theta$, $a$, $\beta$ that the families' floating-point optimisation and certification tried (section 1). The best values are floating-point optima over the grids, not certified upper bounds.

The best value is the maximum over the families with a margin (240 to 245) among the evaluated schemes; Theorem 244 is included only where it was run. The distribution over all 1,070:

| best value | types |
|---|---|
| no scheme | 479 |
| exactly 0 | 104 |
| $(-0.05,0)$ | 48 |
| $(-0.2,-0.05]$ | 289 |
| $(-0.5,-0.2]$ | 118 |
| $\le-0.5$ | 32 |

- **Pattern (B) and the 2 others** have no closing scheme for any witness set, not just the greedy one. This is exact, since (K1) does not depend on $\theta$. Their 2-types force a bulk class or loop type outside $T$, or cannot all be produced.
- **The 457 critical types without a zero** stay without one (none found at the $\theta$, $a$, $\beta$ tried). The most common best values are $-0.1332$ (108 types), $-0.0861$ (67), $-0.1926$ (60), $-0.0236$ (48), $-0.3917$ (40) and $-0.415$ (32). This confirms, for all 457 and every $W$, the referee's exhaustive search on 24 of them with $|W|\le6$. The values include Theorem 243's table, which the scoping did not evaluate. They are the (R1)/(R2) regimes of the critical scoping, which need a configuration other than these schemes.
- **The 104 boundary and pool-LD zeros:** the zero stays at the edge $\theta q=1$, or needs the pool's large deviation. For 10 of the 94 boundary types the full search finds an interior zero elsewhere; these are the 10 that pass Theorem 247. No interior zero failed Theorem 247's exact check.
- **The 30 open (A) types left** have best values $\le-0.261$ (floating-point optima on the grids, not certified bounds), far from 0: the two-block schemes do not seem to fit them. A typical example is $(0,\{(0,\{g_0\}),X,\sigma_e,(0,\{g_0,d_1,e_0\}),X^e,(1,\{g_0\}),(1,\{g_0,d_1\}),(1,\{g_0,e_0\}),(1,\{g_0,d_1,e_0\})\})$: Theorem 243 best $-0.520$, Theorem 241 best $-1.089$, Theorem 244 has no split.

## 6. Caveats

- **Not reviewed by a person; refereed by one AI session.** The passes are decided by the theorems' own code, which was refereed for the schemes it was run on. The new schemes use the same code paths, the same builders and the same certificates.
- **The 244 search follows `thm244_check.py`.** It maximises the level $a$ on its grid and tries 8 schemes per type for certification. A type left by Theorem 244 might pass with a finer search: this search is exhaustive in $W$ and the split, not in $(\theta,a)$.
- **Floating point.** The best values in section 5 are floating point, as are the choice of the scheme to certify and the filter "identity bound below $-10^{-9}$" (which, with tolerance $10^{-9}$, cannot exclude a scheme of positive value).
- **Frames.** For the frames of part (c), this script computed only the compressed 3-type at $r$, with the limits of C6; the referee built four frames in full.
- **Samples.** Controls C1, C3 and C5 are samples (170, 1,782 and 301 types), not complete runs. In particular C3 checks only a sample of the 22,498 proved-never types; `--never all` would take about 3 hours.

## Referee check (31 December 2026)

*One independent AI session, not a person. Its scripts were not kept.*

**Verdict:** all 765 can be adopted as classified by the existing theorems; nothing fatal.

**Confirmed:**
- The statements of Theorems 240 to 245 and 247 allow an arbitrary $W\subseteq T$ of 2-types containing $g_0$. No proof depends on the greedy closure.
- The certificates are the theorems' own code. The memo around Theorem 243's pattern table is sound, and the pruning only rejects.
- A fresh re-verification of 45 (type, theorem) certificates on 33 types, with its own scheme code and brute-force pattern tables.
- Four frames built in full (152, 192, 1,052 and 9,413 points), each with $\tau$ at $r$.
- The three-block upper bound, normalised at $\theta/2^d$, is never below a certified margin.

**Applied:**
- W1: the std-built representatives of the Theorem 243, 244 and 247 passes and the loop at $w_{\sigma_e}$ (section 4), with the referee's recomputation of the frame type with the loop for all 300.
- W2: the limits of the frame check in C6 (Theorem 241's frame data with $\beta=2^{-8}$; the loop omitted for std-built schemes), and the referee's rerun with the loop agrees.
- W4: completeness is in $W$, the options and the builders, not in $(\theta,a,\beta)$ (summary, sections 1 and 5).
- W5: this section, the status line, and the note that C3 is a sample.

**Not applied here:** W3, integration into the statements, the table of logic.md and the other documents, is a separate step. (*Done 31 December 2026*, HISTORY step 372: a dated remark in each of Theorems 240 to 245 and 247, the table of logic.md, depth-three-types.md, README, REVIEW.)

Still not reviewed by a person.
