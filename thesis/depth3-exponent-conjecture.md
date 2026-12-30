# The exponent conjecture at depth 3 with one variable: a computational test (28 December 2026)

*Correction after the referee (28 December 2026; see the section "Referee check" at the end): the 1,555 types with E_mid > 0 are not "likely realised". E_mid charges each sub-configuration only the tail of its own pool, an optimistic ceiling; the correct joint rate of two pools lies strictly between that and the full tail of Theorem 241, and a sample suggests about 40% of the 1,555 stay positive with it. The row "Theorem 220 (superpolynomial)" of section 2 is really the 960 types of Theorem 220 also covered by Theorem 236. Where both values are negative, a meeting or a non-negative gap is an observation about first moments, not a consistency check between theorems.*

*A computational test by an AI session, **not a proof**; not reviewed by a person; not yet checked by an independent referee. Script: [`scripts/depth3_exponent.py`](scripts/depth3_exponent.py) (standard library, 2 processes, about 32 minutes from scratch given the pickles of `depth3_g1_upper.py` and `thm241_check.py`; the report alone with `--reuse` in 20 seconds). All numbers below are from its run of 28 December 2026. Floating point throughout, except where a theorem's script already certifies in rational arithmetic (the passes of Theorems 240, 241 and of the variant of section 4).*

Background: [depth-three-types.md](depth-three-types.md), the scoping [depth3-g1-upper-scoping.md](depth3-g1-upper-scoping.md) (three-block upper bound) and [depth3-g1-realise-scoping.md](depth3-g1-realise-scoping.md) (two-block realisation), Theorems [220](statements/220-a-general-first-moment-criterion.md), [221](statements/221-three-large-blocks.md), [223](statements/223-a-realisation-criterion.md), [226](statements/226-a-realisation-criterion-with-a-near-dominating-set.md), [227](statements/227-colouring-the-points-that-the-independent-set-misses.md), [236](statements/236-three-large-blocks-for-colour-0.md), [239](statements/239-a-three-block-first-moment-criterion.md), [240](statements/240-a-two-block-realisation-criterion.md), [241](statements/241-the-two-block-criterion-with-a-pool-large-deviation.md). The table of [logic.md](logic.md), section 7, is reproduced first (22,162 never realised, 37,868 realised by frames that are not absent, 5,731 unclassified; asserted by the script).

## 1. The conjecture, made precise

Units: exponents are in bits per $\log_2 n$ (equivalently per $k$ with $n=\theta k2^k$), so an exponent $x$ means a count of order $n^{x+o(1)}$.

A *realisation regime* of $\tau$ fixes the sizes of the three blocks: $|D|=\log n-\log\log n-\log\theta$ (critical $D$; $\theta>0$ a parameter) or $|D|=\sigma\log n$ with $\sigma<1$ (the forced-only shapes), $|G|$ bounded, $o(\log n)$ or $\eta\log n$, $|E|$ bounded or $\mu\log n$. A *sub-configuration* is $D$ together with a set $X$ of special points (the point $r$ and witnesses) with their prescribed arrows; its first-moment exponent $F(X,\text{regime},\theta)$ is $\log_2(e\theta)$ (the choice of $D$) plus $\sum_{x\in X}(1-\mathrm{cut}_D(x))$, minus the forbidden-successor cost $\theta\lambda_X/\ln2$ (only if $r\in X$), minus the large-deviation costs of the blocks the regime requires (e.g. $\tau_0(\theta q_X)$ for a pool of $G$ that must reach $\log n$).

**Exponent conjecture.** Let
$$E(\tau)=\max_{\text{regime},\,\theta}\ \min_{X}\ F(X,\text{regime},\theta)$$
(the max over regimes includes the forced-only shapes, with value $+\infty$ when one survives). Then

- $E(\tau)<0$ implies $p_n(\tau)\le n^{E(\tau)+o(1)}\to0$ (never realised; $\neg\hat\tau\in ML^{as}$);
- $E(\tau)>0$ implies $p_n(\tau)\to1$ along $n=\lceil\theta k2^k\rceil$ for every $\theta$ in an open window, and a frame that is not absent realises $\tau$ (so $\neg\hat\tau\notin\Lambda$);
- $E(\tau)=0$ implies that $\tau$ is critical: realised with probability bounded away from 0 only along a set of sizes of density 0 (like $T_2$, $\tau_2$), so $\neg\hat\tau\in ML^d\setminus ML^{as}$.

The upper half ($E<0\Rightarrow$ never) is a first-moment statement and is what Theorems 220, 221, 236, 239 prove for their $X$ and regimes. The lower half is the claim that the second moment over the extremal configuration is as good as the first moments of all its sub-configurations (a "balanced" condition, as for subgraph counts in $G(n,p)$). Note that the max over the block sizes stands *outside* the min over $X$: in a realisation the sizes are fixed and every sub-configuration must be present at those sizes.

**The bounds that are computable** (for every normal form):

- $E_{\rm up}^{\rm proved}$: the smallest of Theorem 220's exponent $\delta-\log_2\lambda$ (its best $Q$; $-\infty$ for its superpolynomial case; no bound when $\lambda=0$ or $D$ is not forced), $-\infty$ for Theorems 221, 236 and the kernel types, and Theorem 239's exact $F(\tau,Q)$ where (H1) to (H3) hold (28,678 types; also when $F\ge0$).
- $E_{\rm up}^{\rm heur}$: in addition, the three-block heuristic of `depth3_g1_upper.py` ($\min_Q$ of $\max$ over regimes and $\theta$).
- Three sharper heuristics, new here (section 5): *swap* ($\max$ over regime classes and $\theta$ of $\min_Q$), *sub* (also the sub-configurations without $r$), *pos* (the positive requirements of the special points).
- $E_{\rm low}$: the largest of Theorem 241's value ($\max$ over the closing schemes and $\theta$ of $\min_\mu\Psi(\mu,\theta)-\tau_0(\theta q)$; this contains Theorem 240) — read for every type, also when it is negative —, Theorem 223's and 227's margins, and $+\infty$ for Theorem 226 (a superpolynomial count). Types with no closing scheme and no other criterion have no $E_{\rm low}$ ("none").
- $E_{\rm low}^{\rm self}$: the same with a loop allowed at a designated witness (section 4; **not a theorem**).
- $E_{\rm mid}$: a diagnostic, $\max_\theta\min_X$ of the first moments of the sub-configurations of the realisation schemes themselves (section 6).

By the definitions $E_{\rm low}\le E\le E_{\rm up}$ should hold wherever both sides are rigorous; a negative gap $E_{\rm up}^{\rm proved}-E_{\rm low}$ would be an inconsistency between two theorems.

The universe "types with $g_1$" (the 1-type $g_1$ occurs in some 2-type of $T$ or as $t(\sigma)$) turns out to be 65,718 of the 65,761 normal forms; the 43 others are listed in section 8.

## 2. Sign agreement on the classified types

Over the 59,987 classified normal forms with $g_1$, by the theorem that classifies them:

| status | source | $E^{\rm proved}_{\rm up}$ | $E^{\rm heur}_{\rm up}$ | $E_{\rm low}$ | types |
|---|---|---|---|---|---|
| never | Theorem 220 | $<0$ | $<0$ | none or $\le0$ | 2,880 |
| never | Theorem 220 (superpolynomial) | $-\infty$ | $-\infty$ | none or $\le0$ | 960 |
| never | Theorems 221, 236 | $-\infty$ | $-\infty$ | none or $\le0$ | 1,984 + 5,248 |
| never | Theorem 239 | $<0$ | $<0$ | none or $\le0$ | 11,086 |
| never | $\tau^*$ (Theorem 215) | $-0.170$ | $-0.170$ | $-0.170$ | 1 |
| realised | Theorem 223 | $>0$ or $+\infty$ | $>0$ or $+\infty$ | $>0$ ($+\infty$ for the 11,235 also in 226) | 12,063 |
| realised | Theorem 227 | $>0$ or $+\infty$ | $>0$ or $+\infty$ | $>0$ | 1,156 |
| realised | Theorem 240 | $>0$ or $+\infty$ | $>0$ | $>0$ | 984 |
| realised | Theorem 241 | $>0$ or $+\infty$ | $>0$ | $>0$ | 1,958 |
| realised | Theorem 226 (not earlier) | $+\infty$ | $+\infty$ | $+\infty$ | 20,918 |
| realised | known frames | $>0$ or $+\infty$ | $>0$ or $+\infty$ | $>0$ for 729, none for 17 | 746 |
| realised | $T_2$ | $0$ | $0$ | $0$ | 1 |
| realised | $T_3$, $T_4$ | $1$, $+\infty$ | | $0.914$, $+\infty$ | 2 |

(The two kernel types, which are never realised, have no $g_1$.)

- **No inconsistency.** No proved-never type has $E_{\rm low}>0$, and none passes the self-designation variant; no proved-realised type has a proved or heuristic $E_{\rm up}<0$, and none of the sharper heuristics of section 5 goes below 0 on the 3,000 realised controls. The 17 known-frame types without $E_{\rm low}$ are realised by small frames outside every scheme family (for example $(0,\{(0,\{e_0\})\})$); they are not a test.
- The sign agreement on the never side holds by construction ($E_{\rm up}^{\rm proved}<0$ *is* the theorem); the content is on the realisation side: for every never type the best realisation exponent is $\le0$ too, and for **985** never types (242 of Theorem 220, 742 of Theorem 239, and $\tau^*$) the negative realisation value of Theorem 241 **equals** the proved upper exponent (|gap| below $10^{-9}$). For those the scheme of Theorem 240 is the extremal configuration, and its first moment is the proved rate.
- $T_2$, the model critical type, has $E_{\rm up}=E_{\rm low}=0$ exactly.

## 3. Gaps $E_{\rm up}-E_{\rm low}$

Over the types with $g_1$ where both sides are finite:

| | pairs | negative | meeting ($<10^{-9}$) | $[10^{-9},0.01)$ | $[0.01,0.1)$ | $[0.1,0.25)$ | $[0.25,0.5)$ | $[0.5,1)$ | $[1,2)$ | $[2,4)$ | $\ge4$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| proved / proved | 15,934 | **0** | 1,902 | 141 | 508 | 700 | 1,733 | 3,976 | 4,036 | 2,618 | 320 |
| heuristic / proved | 16,480 | **0** | 2,042 | 141 | 477 | 714 | 1,820 | 4,351 | 4,272 | 2,455 | 208 |
| heuristic / self-designation | 16,480 | **0** | 2,419 | 165 | 536 | 903 | 2,209 | 4,810 | 3,787 | 1,513 | 138 |

- **No negative gap anywhere** (smallest gap $-0$ up to rounding; the threshold $-10^{-7}$ is never crossed).
- **Meeting (heuristic / proved, 2,042):** 985 never types (the realisation value is negative and equal to the upper rate), 960 realised types (189 of 223, 308 of 227, 236 of 240, 221 of 241, $T_2$, 5 known), and **97 unclassified critical types** at exactly 0 (section 7). With self-designation 2,419 (377 more: 198 never types whose realisation value rises to the proved rate, and 179 unclassified types, 150 of them now passing).
- Large gaps on realised types are expected and harmless: $E_{\rm up}$ counts every cheap witness as a factor $n$ unless the min over $Q$ drops it, while the realisation exponent is the min over patterns; both are positive, and only the sign matters for the verdict.
- Values within $10^{-9}$ of 0: the 98 values $E_{\rm low}=0$ (97 critical types and $T_2$) and the 88 of section 4, and all 1,173 critical $E_{\rm up}=0$, come from closed forms (for example $\log_2(e\theta)-\theta\lambda/\ln2$ at $\theta=1/\lambda$ with integer costs); they were **not** rechecked in rational arithmetic here.

## 4. The 3,741 types of pattern (A) whose scheme fails (K2′)

All have $E^{\rm heur}_{\rm up}>0$ (0.044 to 2.83, median 0.585) and $E_{\rm low}\le0$ ($-4.23$ to 0, median $-0.755$; exactly 0 for 88). The gap $E_{\rm up}-E_{\rm low}$ is 0.31 to 5.23, median 1.56, and it grows with the number $s$ of special points of the best scheme (median 0.59 at $s=3$, 1.16 at 5, 1.88 at 7, 2.70 at 10). Structure of the best scheme: 3 to 11 special points (median 6–7); expensive witnesses ($c_p=2$: colour 1 without arrows into $S$) 0: 751, 1: 2,042, 2: 843, 3: 105; excluded special points other than $r$ 3 to 5 for 3,227 of them; the auxiliary point $z$ in 2,277.

**Which side is loose?** Four findings.

1. **The first moment of the scheme is not the problem**: for 2,598 of the 3,741 the configuration of the best scheme alone (identity pattern minus the tail) has a positive exponent, often larger than $E_{\rm up}$ (the realisation counts cheap witnesses, which the upper bound drops). What fails is a pattern: at the best $\theta$ the binding pattern has $\lambda_2=\lambda$ (it shares $r$, and the unshared roles are of type $g_0$, which do not affect badness) and $C(\mu)\ge0.4$ in about three quarters of the cases ($C=1$: 817, $C=2$: 463, $C=3$: 218). So it is the sub-configuration "$S$, $r$ and the expensive witnesses", charged with the tail $\tau_0(\theta q)$ of the *whole* pool.

2. **A first gap is on the realisation side and is cheap to close: self-designation.** (*Now [Theorem 242](statements/242-the-two-block-criterion-with-self-designation.md), 28 December 2026, refereed by an independent AI session: the 846 types below are realised, 771 at all sizes, and the table of [logic.md](logic.md), section 7, reads 22,162 / 38,714 / 4,885.*) In Theorem 240 a designated witness with $e_0$ in its 2-type must see a designated point *other than itself*, so it needs the auxiliary point $z$ (excluded, which halves the pool and costs up to a bit). A loop at that witness does the same for one prescribed arrow. Rerunning Theorem 241's certified criterion with this single change (`criterion_selfloop`; one line of `thm240_check.build`), **846 of the 3,741 pass** (exact certificates, margins 0.089 to 1.94, median 0.67; 771 with a window of ratio more than 2, so at all sizes; none of the new schemes uses $z$). Controls: no never type (220, 221, 236, 239, kernel, $\tau^*$, $\upsilon_1$), no critical and no heuristic-never type passes; besides the 846 only 71 types already realised by Theorem 223 do. By the expensive witnesses: 247 of 751 with none, 518 of 2,042 with one, 81 of 843 with two, 0 of 105 with three. For 150 of the 846 the new value equals $E^{\rm heur}_{\rm up}$ exactly. *This variant is not a theorem*: the proofs of Theorems 240, 241 do not use the absence of the loop as far as this session can see (the 1-type of a designated point stays $e_0$; the loop is one more arrow of (Y4)), but it needs a referee and the frames of part (c) must carry the loop.

   The first sample of this test had suggested the opposite diagnosis: with the rule "a special point whose 2-type contains $e_0$ needs an $e_0$-successor *other than itself*", the upper bound dropped below 0 for several of these types and met $E_{\rm low}$. That rule is wrong (a loop has probability $\frac12$), and with the correct rule ("pos" below) the upper bound does not move at all. The asymmetry was in the realisation scheme.

3. **The sharper upper bounds do not help.** On the 3,741, swap, sub and pos lower $E^{\rm heur}_{\rm up}$ on only 10 types and turn none negative (section 5). At its optimum the sub-bound is always bound by a set containing $r$. So the obvious slack of the three-block bound (order of the min and max, the sub-configurations without $r$, positive requirements) is not where the gap is. In particular the "joint forbidden events of witnesses with the same $r$" are already handled correctly by the upper bound: witnesses of type $g_0$ do not change any profile's badness, and the min over $Q$ drops them.

4. **For the 2,895 left, the sub-configuration first moments of the schemes ($E_{\rm mid}$, section 6) split them:** (*Since [Theorem 243](statements/243-the-two-block-criterion-with-the-joint-pool-rate.md), 29 December 2026, refereed by an independent AI session: with the joint pool rate pattern by pattern, 652 of the 2,895 are realised, all among the 1,555 with $E_{\rm mid}>0$, 279 at all sizes; 903 of the 1,555 still fail; the table of [logic.md](logic.md), section 7, reads 22,162 / 39,366 / 4,233. Since [Theorem 244](statements/244-the-two-block-criterion-counted-in-two-stages.md), 29 December 2026, refereed by an independent AI session with a follow-up check: counted in two stages, with the cheap inert witnesses chosen after the rest, all 903 are realised, 610 at all sizes, and none of the 1,340 with $E_{\rm mid}\le0$; so every one of the 1,555 is now realised, and the table reads 22,162 / 40,269 / 3,330. Since [Theorem 245](statements/245-the-two-block-criterion-with-a-small-pool.md), 29 December 2026, refereed by an independent AI session: 507 of the 1,340 are realised with a small pool ($\theta q<1$, the bulk points that miss it a forced class; family (i) of [depth3-small-pool-scoping.md](depth3-small-pool-scoping.md)), 433 at all sizes, so $E_{\rm mid}\le0$ for a scheme of Theorems 240 to 244 does not exclude a realisation in another regime; the table reads 22,162 / 40,776 / 2,823.*)
   - **1,555 with $E_{\rm mid}>0$**: every sub-configuration of the (self-designated) scheme has a positive first moment at a common $\theta$, yet (K2′) fails. Here the loss is in Theorem 241's Lemma 1/Lemma D: each pattern is charged the large deviation $\tau_0(\theta q)$ of the full pool, because the proof drops the second pool's event. A pattern that shares $r$ and the expensive witnesses but not the excluded points has two different pools, and the joint large deviation costs more than one tail; charging it correctly is what $E_{\rm mid}$ measures (with $\lambda_X$ in place of $\lambda_2$). For 605 of them $E_{\rm mid}=E^{\rm heur}_{\rm up}$ exactly, so the upper bound is attained by the scheme's own first moments, and the median of $E^{\rm heur}_{\rm up}-E_{\rm mid}$ over the 1,555 is 0.17. **These are the likely realised types: the true exponent is probably $E^{\rm heur}_{\rm up}$ or close to it.**
   - **1,340 with $E_{\rm mid}\le0$** (218 exactly 0): no second moment over these schemes can work with a positive margin (as far as this heuristic diagnostic sees). 738 of the 2,895 have their upper-bound maximum in a regime with $G$ bounded or $o(\log n)$ (class "a", 220 of them with $E_{\rm mid}<0$) and 551 in the regime $|G|=\eta\log n$ with $\eta<1$ (317 with $E_{\rm mid}<0$): regimes the two-block schemes (pool $|G|\ge\log n$, so every point sees $G$) do not reach, where a Theorem 223-type scheme with a small $G$ and points that miss $G$ is the natural candidate. 585 sit in the regime $|G|\ge\log n$ with $E_{\rm mid}<0$; for these either the upper bound is generous or the scheme family is too narrow (witnesses do not see each other except designated points, one witness per 2-type). The test cannot say which; the median gap $E^{\rm heur}_{\rm up}-E_{\rm mid}$ there is 0.76.

**The 88 at value exactly 0** (all in the regime $|G|\ge\log n$): 29 pass with self-designation; of the other 59, 35 have $E_{\rm mid}=0$ and 24 $E_{\rm mid}>0$. The 35 look like critical types (both the realisation family and its first moments sit at 0), although the upper bound is positive.

**What the true exponent likely is.** For the 846 + 1,555 = 2,401 types where the realisation family's first moments are positive, the evidence (equality with $E^{\rm heur}_{\rm up}$ for 755 of them, a small median gap for the rest) is that $E=E^{\rm heur}_{\rm up}>0$ and the types are realised; the gap is a weakness of the second-moment lemma, not of the upper bound. For the 1,340 the evidence is inconclusive; 1,289 of the 2,895 have their upper bound attained in regimes that no realisation scheme of the project covers yet. (*Added 29 December 2026:* with Theorems 242, 243 and 244 all 2,401 are now realised (846 + 652 + 903), so the prediction of this section has been borne out in sign for every one of them: no type with positive sub-configuration first moments turned out never realised, and the slack $E_{\rm mid}$ saw was real. The proved exponents stay below the predicted ones: for the 903 of Theorem 244 the value is below $E^{\rm heur}_{\rm up}$ by at least $0.0140$ (median $0.293$) and below $E_{\rm mid}$ by at least $0.0027$ (median $0.082$), so the claim $E=E^{\rm heur}_{\rm up}$ is not confirmed in value. None of the 1,340 with $E_{\rm mid}\le0$ passes any of these criteria (*since [Theorem 245](statements/245-the-two-block-criterion-with-a-small-pool.md), 29 December 2026: 507 of them are realised with a small pool, outside the regime of these schemes*); the other 833 are now the open part of pattern (A) apart from the 2 without a scheme.)

## 5. The sharper upper heuristics (all heuristic)

Computed on the 5,731 unclassified types and 3,000 random realised controls (not 226):

- **swap**: the block sizes and $\theta$ are properties of the realisation, not of the witness set, so the bound may be $\max_{\text{regime},\theta}\min_Q$ instead of $\min_Q\max$. Labels that depend on $Q$ (bounded $|G|$, $|E|$ count non-special points) are grouped in classes ("forced", "$G,E$ bounded", "$G=o(\log n)$", "$|E|=\mu\log n$", "$|G|=\eta\log n$, $\eta<1$", "$\ge1$"), with the max over the labels inside a class taken per $Q$.
- **sub**: also the sub-configurations without $r$ ($D$ and a witness set $Q'$: $\log_2(e\theta)+\sum_{Q'}(1-\mathrm{cut}_D)$ minus the pool tail of $Q'$'s excluded points; no forbidden successors, no $q_D$). It is the upper-bound counterpart of the overlap patterns without $r$ in Theorem 240's Lemma 1: an abundant $r$ cannot pay for witnesses that are rare on their own.
- **pos**: a special point whose 2-type contains $e_0$ (or $g_1$) needs a successor of that 1-type; in a regime where the block is empty, a special point of that 1-type (itself allowed, by a loop). In this correct form it coincides with the rule of the three-block bound that every occurring 1-type has a point, and the run confirms it changes nothing.

Results: on the 3,741 they lower the bound on 10 types, never below 0; on the 1,173 critical types they stay at exactly 0; on the 336 heuristic nevers they are unchanged; on the 3,000 controls none goes below $E_{\rm low}$ or below 0. So the three-block bound is already, numerically, the max-min over its own sub-configurations; a sharper upper bound would need a new ingredient (for example the joint law of the forbidden events with the pool, which the realisation side shows to matter, or the exact positive requirements of $d_1$-witnesses that make $\upsilon_1$ come out at 0 instead of its true $-1$; section 8).

## 6. The diagnostic $E_{\rm mid}$

For a closing scheme (of Theorem 240, or with self-designation) and a set $X$ of its special points: $\lambda_X=\frac12\Pr[$the profile on $X$ is bad whatever the points outside $X$ add$]$ if $r\in X$ (else 0), $q_X$ the pool fraction of the excluded points of $X$ ($r$'s factor only if $r\in X$), $C_X=\sum_{x\in X}(c_x-1)$ ($L_D$ only if $r\in X$), and
$$E_{\rm mid}=\max_\theta\min_X\Big(\log_2(e\theta)-\frac{\theta\lambda_X}{\ln2}-C_X-\tau_0(\theta q_X)\Big),$$
maximised over the schemes (at most 11 special points). Every realisation by the scheme contains each sub-configuration, so $E_{\rm mid}$ bounds what any second moment over that family can give. Control: on 600 types realised by Theorems 240, 241, $E_{\rm mid}\ge E_{\rm low}$ always (equal for 123).

## 7. The other unclassified groups

| group | types | $E^{\rm heur}_{\rm up}$ | $E_{\rm low}$ | self-designation | reading |
|---|---|---|---|---|---|
| (A), scheme fails (K2′) | 3,741 | $+$ (0.044 to 2.83) | $-$ (3,653), 0 (88) | 846 pass | section 4 |
| (A), no closing scheme | 2 | 0.83, 1.0 | none | 0 | not tested |
| (B) | 477 | $+$ (0.36 to 3.0, median 0.83) | none | 0 | a gap of unknown size: they need $|E|\ge\log n$, which no realisation scheme has |
| critical | 1,173 | **0** (all) | 0 for **97**, $<0$ for 1,073, none for 3 | 0 | sit at $E=0$ |
| heuristic never outside 239 | 336 | $-0.68$ to $-0.26$ | $-4.91$ to $-0.59$ | 0 | consistent with never; no proof (no block forced large) (*since 30 December 2026: proved never by [Theorem 246](statements/246-the-three-block-first-moment-without-a-forced-block.md), at exactly these upper values*) |
| no $D$ forced | 2 | $+\infty$ | none | 0 | out of scope |

- **The critical types sit at $E=0$, not at a gap**: the upper bound is exactly 0 for all 1,173, the sharper heuristics keep it at 0, and for 97 the best realisation value is exactly 0 too: (K2′) fails only by equality. Together with $T_2$ these 98 are the cleanest instances of "$E=0$". For the other 1,073 the realisation family is below 0 (median $-1.67$), so for them the lower side says nothing.
- **(B)**: $E_{\rm up}>0$ and no realisation exponent at all; the conjecture predicts realised (if $E_{\rm up}$ is the true exponent), but nothing in this test supports or refutes that.

## 8. The types without $g_1$ (43), and the named types

Without $g_1$: 32 are realised by Theorem 223 or known frames (all but one with $E_{\rm low}\ge0.19$), the two kernel types and $\upsilon_1$ are never, and the other eight are the named types settled by special theorems:

| type | status | proved $E_{\rm up}$ (220) | $E^{\rm heur}_{\rm up}$ | what is known |
|---|---|---|---|---|
| $\tau_2$ | critical | 1.415 | **0** | first moment of order 1 in a window, $\to0$ outside (228, 229); oscillating frames (230) |
| $\tau_2''$ | critical | 2 | **0** | as $\tau_2$ (231) |
| $\tau_2'$ | critical | 2 | 1 | as $\tau_2$ (231) |
| $\upsilon_1$ | never | 3 | 0 | first moment $=\tau_2''$'s times $a2^{-k}$, so true exponent $-1$ (232) |
| $\upsilon_2$, $\upsilon_3$ | critical | $+\infty$, 3 | 1, 1 | not realised outside density 0; realised in the window (232, 235, 238) |
| $\psi_3$ | critical | $+\infty$ | 2 | as $\upsilon_2$ (235, 238) |
| $\psi_1$, $\psi_2$ | realised at all sizes | 3, 2 | 1, 2 | 233, 234 |
| $T_2$ (with $g_1$) | critical | 0 | 0 | 209, 213, 214; $E_{\rm low}=0$ |
| $\tau^*$ (with $g_1$) | never | $-0.170$ (239) | $-0.170$ | 215; $E_{\rm low}=-0.170$ too |

The three-block bound was built for types with $g_1$ and is not tight here: it gets $\tau_2$, $\tau_2''$ right (0), but puts $\tau_2'$, $\upsilon_2$, $\upsilon_3$, $\psi_3$ (all critical) at 1 or 2, and $\upsilon_1$ (never, true exponent $-1$) at 0. In each case the reason is the same: these configurations need a point of type $d_1$ with prescribed arrows (a $d_1$-witness, or $r$'s successors in $D$ of a given profile), whose positive requirement costs a factor $2^{-k}$ per required pattern, and the heuristic does not charge it (the scoping noted this for $\upsilon_1$). So these are not counterexamples to the conjecture; they show that $E^{\rm heur}_{\rm up}$ is not $E$ off the $g_1$ universe, and that "$E=0$" must be computed with the $d_1$ requirements included. With the true exponents of Theorems 228 to 235 (0 for the critical ones, $-1$ for $\upsilon_1$, positive for $\psi_1,\psi_2$) every one of these types agrees with the conjecture, including the "$E=0\Rightarrow$ critical" clause.

## 9. Summary and recommendation

- The conjecture survives the test: **no inconsistency** between any upper exponent and any lower exponent (proved or heuristic) on 16,480 pairs; every classified type with $g_1$ has the predicted sign; 985 never types and 960 realised types have $E_{\rm up}=E_{\rm low}$ exactly; all 1,173 critical types are at $E_{\rm up}=0$, 97 of them with $E_{\rm low}=0$; the named types without $g_1$ agree once their exponents are computed exactly.
- For the 3,741, the gap is mostly on the **realisation side**: 846 close with a one-line change (self-designation), and 1,555 more have positive sub-configuration first moments, so a sharper second moment over the same configurations should realise them; the natural sharper upper bounds change nothing.

**Recommendation for the next theorem: a stronger realisation scheme, not a sharper upper bound.**

1. *Theorem 241 with self-designation* (a loop at a designated witness; *done: [Theorem 242](statements/242-the-two-block-criterion-with-self-designation.md)*): a small statement (one changed hypothesis, the proof unchanged up to (Y4) and the frames' loop), worth 846 types (771 at all sizes) if a referee agrees. This is the cheapest next step.
2. *A pattern-wise pool tail in Lemma D* (*done: [Theorem 243](statements/243-the-two-block-criterion-with-the-joint-pool-rate.md)*, 652 types, 279 at all sizes; its referee's estimate below was about 650; the other 903 of the 1,555 by a count in two stages, *done: [Theorem 244](statements/244-the-two-block-criterion-counted-in-two-stages.md)*, 610 at all sizes): charge each overlap pattern the large deviation of the two pools jointly (the rate of $|G_Z|,|G_{Z'}|\ge h$ when the excluded points are partly shared) instead of the full $\tau_0(\theta q)$. Target: the 1,555 with $E_{\rm mid}>0$; for 605 of them the scheme's first moments already reach the upper bound.
3. Only then the regimes no scheme reaches (1,289 types with their upper bound in a small-$G$ regime; the 477 of (B) with $|E|\ge\log n$), where a Theorem 223-type scheme is the candidate, and a critical theorem for the 1,173 (97 + $T_2$ at exactly 0 on both sides are the test cases) (*scoped: [depth3-small-pool-scoping.md](depth3-small-pool-scoping.md); its family (i), a small pool, done: [Theorem 245](statements/245-the-two-block-criterion-with-a-small-pool.md), 507 types, 433 at all sizes*).

**Caveats.** All upper bounds other than 220, 221, 236, 239 are heuristic; the variant and $E_{\rm mid}$ are not theorems; the 1,340 with $E_{\rm mid}\le0$ are not diagnosed; zeros were not rechecked exactly; the scheme search is the closure search of `thm240_check.py` (greedy witnesses, at most 10). Not reviewed by a person; not yet refereed.

## Referee check (28 December 2026)

*By a second AI session with its own code, not reviewed by a person; still a computational test, not a proof.*
- **Normalisation and the no-negative-gap claim: confirmed.** All sources are in bits per k with n = θk2^k; six meeting types checked by hand (e.g. log(8/3) = 1.415 for a type with λ = 1/4, q = 1/8, θ = 16/3). 494 pairs recomputed (Theorem 220 reimplemented from its text, Theorem 241 with the referee code of steps 343 and 346) agree with the stored values to 1e-9; no negative gap. A negative gap would contradict two theorems only when the lower bound is positive and the upper bound negative; elsewhere the comparison is an observation.
- **Self-designation: sound.** A designated witness with e₀ in its 2-type has colour 0, no arrow into S or G or P₁, so with a loop its 1-type stays e₀ and its 2-type is unchanged; (K1) is unchanged. In the second moment the loop is one more prescribed arrow: a looped role on a point of S is impossible ((Y1) includes loops), on a special point it is a shared coin absorbed in the constant; λ₂, the pattern cost and q do not involve loops; Lemma D is unchanged. The frames carry the loop (Lemma A's singleton class needs it). Three of the 846 checked by hand (one is τ_e of Theorem 241 with the 2-type (0,{g₀,e₀}) added, its designated witness in place of z; τ_e itself cannot use self-designation, since its witness has colour 1 — corrected by the author of Theorem 242); 150 random ones recomputed with exact certificates, all pass, all fail without the loop; 0 of 736 controls pass; the type at r on the frame is τ for all 846, and on one full frame of 46,223 points. 41 of the 846 have θq ≥ 1 (Theorem 240's range). The theorem needs only text changes: the witness with e₀ sees every designated point, itself included; (Y4) includes the loop; a sentence in Lemma 1; the loop in the frame and Lemma A.
- **The 1,555: overstated.** E_mid is a ceiling. For a pattern sharing a sub-configuration X the pair costs 2^{kR} with R = 2τ(θq) − J, J the joint rate of two thinnings of the shared pool, and τ(θq_X) ≤ R ≤ τ(θq). With R in place of τ(θq_X) about 42% of a sample of 240 stay positive (41 of 94 of the 605 with E_mid = E^heur_up), so a pattern-wise Lemma D would target roughly 650 types, to be computed over the true pattern table first. An alternative: a chosen pool (count (Z, G) with |G| = h, as in Theorems 226 and 233), avoiding the joint tail.
- Minor: Theorem 223's margins with λ = 0 are evaluated at θ = 2^40/m_e (values 31 to 41, effectively +∞; no pair affected).
