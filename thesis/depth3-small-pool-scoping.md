# The regimes no realisation criterion reaches, at depth 3 with one variable: a scoping (29 December 2026)

*By an AI session. **Not reviewed by a person; refereed by an independent AI session (29 December 2026, section at the end; its five minor points are applied).** A heuristic computation, **not a proof**: it says which of the unclassified types two new families of realisation schemes would plausibly realise, and which regime to attack next. Script: [`scripts/depth3_small_pool.py`](scripts/depth3_small_pool.py) (standard library, 2 processes, about 14 minutes from scratch (805 s on 29 December 2026; a rerun from scratch reproduced every number) given the caches of `depth3_g1_upper.py` and `thm241_check.py` to `thm244_check.py`; the report alone with `--reuse` in 10 seconds). All numbers are from its run of 29 December 2026. Family (i) is certified in exact rational arithmetic at a rational $\theta$; family (ii) and all comparisons with the upper bound are floating point.*

Background: recommendation 3 of [depth3-exponent-conjecture.md](depth3-exponent-conjecture.md) ("the regimes no scheme reaches"), the three-block upper bound [depth3-g1-upper-scoping.md](depth3-g1-upper-scoping.md), the realisation scoping [depth3-g1-realise-scoping.md](depth3-g1-realise-scoping.md), Theorems [223](statements/223-a-realisation-criterion.md), [226](statements/226-a-realisation-criterion-with-a-near-dominating-set.md), [227](statements/227-colouring-the-points-that-the-independent-set-misses.md), [240](statements/240-a-two-block-realisation-criterion.md) to [244](statements/244-the-two-block-criterion-counted-in-two-stages.md). Notation as there: $p=\frac12$, $n=\theta k2^k$, $L=\log_2n$, exponents in bits per $k$, 1-types $g_0,g_1,d_1,e_0$, $S$ the independent set ($D$ in the upper bound), $U(S)$ the points $S$ does not hit, *small points* the points without an arrow into $S$, $E_{\rm up}$ the three-block bound (min over the witness sets $Q$ of the max over the regimes).

*Later (31 December 2026): see the witness search, [depth3-witness-search.md](depth3-witness-search.md), which replaces the greedy closure of the scheme search here by every witness set $W$ (with the theorems' own criteria): 755 of the 785 open types of pattern (A) left after Theorem 247 pass one of Theorems 240 to 245 (17 pass Theorem 245, 13 of them no other), and the 477 types of pattern (B) have no closing scheme for any $W$. By an AI session, refereed by one AI session, not reviewed by a person.*

## 1. The targets

Rebuilt from the caches of the earlier scripts (the verdicts of `depth3_exponent.table_status` with the passes of Theorems 242 to 244), with the counts asserted: the table of [logic.md](logic.md), section 7, is 22,162 / 40,269 / 3,330, and the 3,330 unclassified split as expected:

| group | types |
|---|---|
| (A), a closing scheme of Theorem 240, fails Theorems 241 to 244, $E_{\rm up}>0$ | **1,340** |
| (A), no closing scheme, $E_{\rm up}>0$ | **2** |
| (B), no closing scheme (needs $\lvert E\rvert\ge L$) | **477** |
| critical for the three-block bound ($E_{\rm up}=0$) | 1,173 |
| heuristic never outside Theorem 239 (since proved never by [Theorem 246](statements/246-the-three-block-first-moment-without-a-forced-block.md)) | 336 |
| $D$ not forced | 2 |

Everything matched; nothing had to be stopped.

## 2. Where the upper bound attains its maximum

For the best $Q$ of the three-block bound, the class of the regime of the maximum (classes: **small** = $G$ unbounded but below $L$, the regimes "$G=o(L)$" and "$\lvert G\rvert=\eta L$, $\eta<1$", which give the same value; **bnd** = $G$ and $E$ bounded; **$\mu<1$**, **$\mu\ge1$** = $G$ bounded or empty and $\lvert E\rvert=\mu L$; **large** = $\lvert G\rvert\ge L$):

| group | small | $\mu<1$ | $\mu\ge1$ | large |
|---|---|---|---|---|
| (A), 1,340 | **542** ($E_{\rm up}$ 0.22 to 1.42, median 0.585) | 20 (median 1.0) | 40 (median 0.356) | **738** (0.044 to 1.0, median 0.413) |
| (A), no scheme, 2 | 1 (1.0) | | | 1 (0.83) |
| (B), 477 | | | **477** (0.356 to 3.0, median 0.83) | |

By label: small = 267 with $\eta<1$ and no $E$-point, 79 with one, 13 + 121 + 62 with $G=o(L)$ and 0, 1 or unboundedly many $E$-points; $\mu<1$ and $\mu\ge1$ in (A) mostly with $G$ empty (57 of 60); (B) 418 with $G$ empty and 59 with $G$ bounded. The bound restricted to one class (min over $Q$ of the max over that class) is positive in the class "small" for 555 of the 1,340 (and in "large" for 951), and in "$\mu\ge1$" for all 477 of (B) and for no other class of theirs. Check: the max over the classes of these restricted bounds never exceeds $E_{\rm up}$ (it is strictly smaller for one type, the usual max-min inequality).

So three regimes are missing from the realisation side: **small $G$** (542 + 1), **large $E$** (477 + 60), and the regime $\lvert G\rvert\ge L$ itself for the 738 + 1 whose bound is attained there but whose Theorem 240 schemes have $E_{\rm mid}\le0$.

## 3. Family (i): the small pool

*Since 29 December 2026 this family is [Theorem 245](statements/245-the-two-block-criterion-with-a-small-pool.md) (proof by an AI session, refereed by a second, not reviewed by a person), with the same 507 types (433 at all sizes); the numbers below are those of the scoping.*

**The configuration.** Exactly Theorem 240's (with the extended schemes of Theorem 242 as an option): $S$ of $k$ points, $r$ (none or partial on $S$; excluded or partial on $U(S)$; optional loop), one witness per 2-type of $W$ with the flags of Theorem 227, optional $z$; $G$ = the points of $U(S)$ that no excluded special point sees and that $r$, if it sees them, sees with a good profile; pool fraction $q$. The only change: **$\theta q<1$**, and the pool is *not* made large. Then $\lvert G\rvert\approx\theta q\,k<\log n$ (binomial, concentrated, no large deviation), and:

- every small point, every point of $U(S)$ and every point of $G$ still sees $G$ with high probability (each misses it with probability $n^{-\theta q}$, and there are $O(\log n)$ of them), so the profiles of small points have $b=1$ and $\lambda$, $\lambda_2(\mu)$ and the pattern table are Theorem 240's;
- but about $n^{1-\theta q}$ bulk points miss $G$: a **forced class**, so the bulk 2-types without $g_1$, $(0,\{g_0,d_1\}\cup\mathrm{seen}(A))$ for every set $A$ of special points (with $e_0$ when $A$ contains a designated point), must lie in $T$ (one line added to `thm240_check.build`), and they are then produced for free;
- in exchange no pool tail is paid, and excluded witnesses cost nothing: they only shrink $q$, which only moves the upper end $1/q$ of the range of $\theta$. In particular the 2-types $(0,\{g_0,d_1\}\cup\ldots)$ without $g_1$, which Theorems 240 to 244 must witness by excluded witnesses (each halving the pool and raising the tail), need no witness at all.

**Costs.** As in Theorem 240: $c_r=[c=1]+(1$ or $-\log_2q_D)$, $c_w=[c_w=1]+[d_1\notin X]$, $c_z=1$; $G$ costs nothing (defined, not chosen); the forbidden events are Theorem 240's (Y5): $r$ sees a small point with a bad profile, mass $\lambda$ per small point. **Criterion (K1′)**: Theorem 240's (K1) with the bulk types without $g_1$ added to the forced set; **(K2′)**: for some $\theta<1/q$, $\Psi(\mu,\theta)=\log_2(e\theta)-\theta\lambda_2(\mu)/\ln2-C(\mu)>0$ for every overlap pattern $\mu$ of Theorem 240's Lemma 1. That is Theorem 240's criterion with the inequality $\theta q>1$ reversed. Exact certificate as in `thm240_check.certify` with $\theta q<1$.

**Results on the targets.** **507 certified** (all 507 floating-point positives are certified exactly; margins 0.0135 to 1.329 bits, median 0.415): 494 of the 542 with their maximum in the class "small" and 13 of the 20 in "$\mu<1$". **433 at all sizes** (certified window of ratio more than 2 inside $\theta<1/q$), 74 along windows only. None reaches the 738 of the class "large", the 40 of "$\mu\ge1$", the 2 without a scheme or any of (B): there the bulk types without $g_1$ are not in $T$, so no scheme closes (except for one type of "$\mu\ge1$", where it closes at a negative value).

- *Structure:* $\theta q$ at the optimum 0.031 to 0.462, median 0.099, never at the edge $\theta q\to1$ (the pool is genuinely small); 3 to 11 special points (median 7); 2 to 6 excluded witnesses; expensive witnesses 0: 60, 1: 325, 2: 108, 3: 14; $r$ partial on $S$ in 466, excluded from $U(S)$ in 478; $z$ in 259; self-designation (Theorem 242's loop) needed in 30; no loop at $r$.
- *Binding pattern at the optimum:* a pattern sharing $r$ ($\lambda_2=\lambda$) for 226, one with $0<\lambda_2<\lambda$ for 281; its cost $C$ is mostly $1-\log_2q_D$ (291) or $2-\log_2q_D$ (82): the sub-configuration "$S$, $r$ (partial on $S$) and the expensive witnesses", as in Theorems 240 to 244, but now without the tail.
- *Against the upper bound:* no value above $E_{\rm up}$, none above the class bound "small"; gap $E_{\rm up}-$value 0 to 0.50, median 0.086, and **equal for 128** (the small-pool scheme is then the extremal configuration of the upper bound).
- *Frames:* at the certified $\theta$ the frame of Theorem 240(c) (read off at $\theta q<1$: its bulk points $v_{K,A,M}$ missing every class $G_A$ exist exactly when $\theta w(G)<1$) has the 3-type $\tau$ at $r$ for **all 507** (compressed computation `thm240_check.type_at_r_compressed`; no frame built in full: even with 3 special points they have more than 60,000 points). So the finite-frame part looks like Theorem 240(c) verbatim.
- *Example* (the smallest): $\tau=1:(0,\{d_1,e_0,g_0,g_1\})\,(0,\{d_1,e_0,g_0\})\,(0,\{d_1,g_0,g_1\})\,(0,\{d_1,g_0\})\,(1,\{d_1,e_0,g_0\})\,(1,\{g_0\})$, scheme $r$ partial on $S$ ($q_D=\frac34$), excluded from $U(S)$, $z$, one witness $(1,\{d_1,e_0,g_0\})$ seeing $z$: $q=\frac18$, $\lambda=\frac12$, value $\log_2\frac32=0.585$ at $\theta=2$ ($\theta q=\frac14$), window $(0.69,4.38)$, equal to $E_{\rm up}$ (regime $\lvert G\rvert=\eta L$, one $E$-point). Theorems 240, 241 needed $\theta>8$ here (or a tail at $\theta q=\frac14$), which costs more than the type has.
- *Not positive:* 56 targets close but stay $\le0$ (48 of "small", 7 of "$\mu<1$", 1 of "$\mu\ge1$"), **36 of them at exactly 0** (floating point; the 32 of "small" among them have $E_{\rm up}$ of median 1.0): the scheme sits at 0 while the upper bound is positive.

## 4. Family (ii): a large block $E$

**The configuration.** Theorem 223's: $S$, a *chosen* set $G$ of $h$ points ($h\in\{0,1,2,3,4,6,8,12\}$; every point of $G$ sees $G\cup P$), $r$ (all or none of $S$; all or none of $G$), one witness per 2-type of $W$. The points of type $e_0$ are the small points that miss $G$ and the special points of colour 1 (e0-like) and that no witness which must miss $e_0$ sees; $\lvert E\rvert\sim\mathrm{Poisson}(\theta m_e k)$. Two extensions:

- **hubs**: if $h=0$, a witness whose 2-type contains $g_1$ sees every other special point of 1-type $g_1$ (possibly $r$); with $G$ empty that is the only source of $g_1$ (a constant number of prescribed arrows among the special points; Theorem 223 has none and requires $h\ge1$);
- **an $E$ tail**: $\lvert E\rvert\ge L$, with $L=(1+\beta)\log n$ as in Theorem 241 (at $\log n$ a bounded number of bulk points would miss $E$, and their 2-types without $e_0$ are not in $T$; the margin costs $\tau_\beta-\tau_0\to0$ and changes no value; referee point W5) (so that the bulk sees $e_0$; the regime "$\mu\ge1$") either typically ($\theta m_e>1$) or by a large deviation, cost $\tau_0(\theta m_e)$, $\tau_0(x)=(\ln\frac1x-1+x)/\ln2$. By Poisson splitting of the small points into "e0-like and allowed" ($E$), "forbidden" and the rest, the count of $E$ is independent of the forbidden event, so the first moment is exactly the product. Alternatively $\theta m_e<1$ with the bulk types without $e_0$ forced (Theorem 223's case).

**Costs and forbidden events** (Theorem 223's): $c_p=[c_p=1]+[d_1\notin X_p]$, $c_g=1$ (net 0 per point of $G$); a small point $v$ is forbidden if $r\to v$ and $(0,\{g_0,e_0\}\cup\mathrm{seen}(\pi))\notin T$, or $v$ is e0-like and a witness that must miss $e_0$ sees it; $\lambda$ and $m_e$ as in Theorem 223. **(K1)**: Theorem 223's $T(\Sigma,\theta)=T$ with the hub arrows. Three values, max over the schemes and $\theta$: *v223* $=\log_2(e\theta)-\theta\lambda/\ln2-N_2-\tau_0(\theta m_e)$ (Theorem 223's (H3) with the tail); *mid*, the sub-configuration diagnostic: $\max_\theta\min_X\big(\log_2(e\theta)-\theta\lambda_X/\ln2-\sum_X(c-1)-\tau_0(\theta m_e(X))\big)$ over the sets $X$ of special points, $\lambda_X$ the mass forbidden whatever the arrows to the special points outside $X$ (optimistic: each $X$ pays only its own tail); and the first moment of the whole configuration, which is not a bound for anything (580 targets have it above $E_{\rm up}$: each cheap witness counts $+1$).

**Results on the targets.**

| | v223 $>0$ | mid $>0$ (v223 $\le0$) | closes, both $\le0$ | no scheme closes |
|---|---|---|---|---|
| (B), 477 | **54** | **209** | 214 | 0 |
| (A) "$\mu\ge1$", 40 | 1 | 23 | 16 | 0 |
| (A) "$\mu<1$", 20 | 0 | 13 (all also in family (i)) | 7 | 0 |
| (A) "small", 542 | 0 | 120 (all also in family (i)) | 422 | 0 |
| (A) "large", 738 | 0 | 1 | 239 | 498 |

- **v223 $>0$: 55 types** (54 of (B)), values 0.356 to 1.356 (median 0.356), all with an $E$ tail (the best $\theta$ has $\theta m_e<1$), all with a window of ratio more than 2; $h=0$ for 53 (hubs used in 44), $N_2=0$ for 30. Example: $\tau=1:(0,\{d_1,e_0,g_0,g_1\})\,(0,\{d_1,e_0,g_0\})\,(1,\{d_1,e_0,g_0\})\,(1,\{e_0,g_0\})$, $h=0$, $r$ sees $S$, one witness $(1,\{d_1,e_0,g_0\})$: $\lambda=\frac12$, $m_e=\frac18$, value $\log_2\frac{4m_e}{(\lambda+m_e)^2}=0.356$, **equal to $E_{\rm up}$**: $E$ must reach $\log n$ by a large deviation, and $r$ must avoid the $e_0$ points.
- **mid $>0$: 421 targets** (288 with an $E$ tail), of which 233 are not reached by family (i) or by v223 (209 of (B), 23 of (A) "$\mu\ge1$", one of "large"); values 0.356 to 2.83. 124 of the 421 use $h=12$, which is outside the grid $h\le8$ of the bound's bounded classes; they exceed those classes (88) but none exceeds the class "small" ($h\to\infty$), and none exceeds $E_{\rm up}$.
- **Theorem 223 is contained:** on the 918 types of Theorem 223 in the control sample, v223 $>0$ for all 918.

## 5. What is left

| group | (i) certified | (ii) v223 $>0$ | (ii) mid $>0$ only | left |
|---|---|---|---|---|
| (A), 1,340 | 507 | 1 | 24 | **808**: 737 "large", 48 "small" (32 at exactly 0), 16 "$\mu\ge1$", 7 "$\mu<1$" (4 at 0) |
| (A) no scheme, 2 | 0 | 0 | 0 | 2 |
| (B), 477 | 0 | 54 | 209 | **214** (all "$\mu\ge1$", values negative, median $-0.64$) |
| **total 1,819** | **507** | **55** | **233** | **1,024** |

The 737 of "large" are untouched: no new scheme closes for 498 of them, and family (ii) is negative on the other 239 (median $-4.1$). Their bound is attained with $\lvert G\rvert\ge L$, the regime of Theorems 240 to 244, whose schemes have $E_{\rm mid}\le0$ there; for them either $E_{\rm up}$ is generous (its min over $Q$ drops witnesses that every realisation needs, each of which halves the pool) or the realisations need a shape outside every family here (several witnesses per 2-type, witnesses seeing each other). This scoping cannot say which.

## 6. Controls

- **Proved never** (22,162: Theorems 220, 221, 236, 239, kernel types, $\tau^*$, $\upsilon_1$): **no positive value** in either family (family (i) closes on 480 of them, family (ii) on 10,042), and no value exactly 0.
- **Critical** (1,173): no positive value; family (i) closes on 822 and is **exactly 0 on 493**, family (ii) closes on 922 and is exactly 0 on 58 (mid); 517 in all at exactly 0, equal to their upper bound. **Heuristic never** (336): no positive value; both families close on all 336, family (i) at most $-0.263$, and for **224** of them the best family value equals the (negative) heuristic upper rate.
- **Named types:** $T_2$, $T_3$, $T_4$ close in neither family; $\tau_2$, $\tau_2'$, $\tau_2''$, $\upsilon_2$, $\psi_3$ (critical) are exactly 0 in family (ii) (v223 and mid), $\upsilon_3$ (critical) negative/0; $\psi_1$, $\psi_2$ (realised at all sizes, Theorem 233) have mid $>0$, v223 $=0$.
- **Realised sample** (3,000, seeded): family (i) closes on 466 and is positive on 459 (all 375 + 3 + 2 + 21 + 58 of Theorems 223, 227, 240, 241, 242–244 that close, but 7 of 223); family (ii) closes on 1,500, mid positive on 1,320, v223 on 1,284 (all of 223, 226 and known frames that close; for the 240–244 types, which need $\lvert G\rvert\ge L$, family (ii) closes on 200 and is positive on 35 by mid, 0 by v223, as it should be: it has no large $G$).
- **Upper bound:** no value of either family (v223, mid, family (i)) above $E_{\rm up}$, on targets or controls.

## 7. The critical and heuristic-never types

Nothing here is an attack on them, but the computation bears on both. For **517 of the 1,173 critical types** a realisation family of this note sits at exactly 0, the same value as the upper bound (family (i) for 493): before, only 97 had $E_{\rm low}=0$. So the small-pool configuration is, for 493 of the 1,173 critical types (42%; 517 counting both families), the extremal one, and a parametrised critical theorem (first moment of order $s^{a}$ at the critical sizes, second moment, oscillating frames, as for $T_2$) could be set up on it, with no pool tail to carry. For the **336 heuristic nevers**, family (i) closes on all of them and its value equals the negative heuristic rate for 224: the small-pool configuration is the extremal configuration of the bound there too, which is consistent with "never" (the evidence for never is the negative upper bound itself; the match says only that the bound is attained by a configuration there) and points to where a first-moment proof would have to look (a block $G$ of $\eta\log n$ points, which no block of Theorem 239 forces to be large). (*Added 30 December 2026:* [Theorem 246](statements/246-the-three-block-first-moment-without-a-forced-block.md) proves all 336 never realised, with the heuristic's rates; its small-$E$ bound holds for every size of $G$, so it covers this configuration, and its referee computed by hand that for the example $\tau_0$ the first moment of the small-pool configuration attains $F'=\log\frac34$. Refereed by an AI session, not reviewed by a person.) All "exactly 0" values are floating point (within $10^{-9}$), not rechecked in rational arithmetic.

## 8. Judgment

- **Next theorem: family (i), Theorem 240 with a small pool** (*done: [Theorem 245](statements/245-the-two-block-criterion-with-a-small-pool.md), 29 December 2026, refereed by an independent AI session, not reviewed by a person: exactly these 507 types, 433 at all sizes, and the table now reads 22,162 / 40,776 / 2,823*). Expected yield **507 types** (433 at all sizes), each also with a frame that is not absent by Theorem 240(c) read off at $\theta q<1$; the table would go from 22,162 / 40,269 / 3,330 to 22,162 / 40,776 / 2,823. The statement is small: Theorem 240 with $\theta q>1$ replaced by $\theta q<1$ and one more forced class in (K1), certified exactly by the same code. The proof should be Theorem 240's with three additions: (a) the concentration of $\lvert G\rvert$ around $\theta qk$ and the event that every small point, every point of $U(S)$ and of $G$ sees $G$ (probability $1-O(kn^{-\theta q})$, uniform over the configurations), so the profiles keep $b=1$; (b) the forced class of the bulk points that miss $G$ (failure probability $\exp(-n^{c})$, a conditional bound uniform in the configuration; no union bound over configurations is needed); (c) Lemma A of the frames with the classes $v_{K,A,M}$, $M$ all classes $G_A$, which the construction already contains.
- **Main risk** (*corrected after the referee, W1*): not the joint second moment. As in Theorem 240, $Y^*\le Y$, $E[Y^*]=(1-o(1))E[Y]$ and $E[Y^{*2}]\le E[Y^2]$, so the events about $G$ enter only through $E[Y^*]$, as conditional probabilities given $D_Z$, uniformly in $Z$; the slow rate $kn^{-\theta q}\approx k2^{-0.03k}$ is harmless and Lemma 1 is unchanged. What must be rewritten is (W1) of Lemma 2 (the only place $\theta q>1$ is used, besides one remark in part (c)): $\lvert G\rvert=(1\pm\varepsilon)\theta qk$, the small points, $U(S)$, $G$ and the non-excluded special points all see $G$, and for every profile $A$ some bulk point with profile $A$ misses $G$ and receives an arrow from $r$. The 74 window-only types have narrow windows (the smallest margin, 0.0135 bits, has the window $(3.077,3.243)$), but their certificates are exact.
- **Then family (ii) with v223: 55 types**, mostly of (B), a Theorem 223 with hubs and an $E$ made large by a large deviation. The risk is the $E$ tail in the second moment: two configurations sharing part of $S$ share part of their $E$-candidates, which is the two-pool problem of Theorem 241 again (decoupling by Harris' inequality should transfer: membership in $E$ is decreasing in the arrows from $v$ to $S$, $G$, $P_1$ and from the witnesses that must miss $e_0$).
- **The 233 with only mid $>0$** (209 of (B)) need a pattern-wise second moment for the large-$E$ regime, the analogue of Theorem 240's Lemma 1 for Theorem 223's configuration (plus 243's joint tail); worth it only after the two above.
- **The 737 of "large"** and the 214 of (B) at negative values are the hard core: no family here touches them. A sharper upper bound that charges the witnesses every realisation needs is the next diagnostic before more realisation work.

## 9. Caveats

Family (i)'s certificates are exact for the criterion as stated, but the criterion is not a theorem; family (ii) is floating point, its "mid" is optimistic (each sub-configuration pays only its own $E$ tail and its own forbidden mass), and its v223 relies on an unproved second moment with an $E$ tail. The scheme searches are greedy closures (at most 10 witnesses in (i), 8 in (ii), $h\le12$). "Exactly 0" means within $10^{-9}$ in floating point. The upper bound is the heuristic three-block bound. Not reviewed by a person; refereed by an independent AI session (below).

## Referee check (29 December 2026)

*An independent AI referee, not a person. Read: this note, `depth3_small_pool.py`, statements 223, 227, 240, 241, `thm240_check.py`, the realisation and upper-bound scopings, the exponent-conjecture note. Scratch programs in the session scratchpad (`refsp/`), not kept.*

**Verdict: sound as a scoping; family (i) is a credible next theorem, with less risk than section 8 says. No error that changes a count. Four wording points (below).**

**1. The modelling of family (i).** With $|G|\approx\theta qk$, $0<\theta q<1$: the points that may miss $G$ are the bulk points (about $n^{1-\theta q}$ of them), the small points, the points of $U(S)$, the points of $G$ and the special points that are not excluded. Only the bulk points miss it in numbers. The others are $O(k)$ points, so with probability $1-O(k2^{-|G|})$ none misses $G$, and $|G|\ge(1+\varepsilon)\log k$ is all this needs. Every consequence checked:
- *1-types.* A bulk point that misses $G$ still sees $S$, so it keeps $g_0$. The points of $S$, of $G$ and the special points keep their 1-types. No new point of type $e_0$ appears, because a point without arrows into $S$ and $G$ is a small point, and the small points see $G$. So the $e_0$ points are still exactly the designated points.
- *2-types of the successors of $r$.* The only change is the class $(0,\{g_0,d_1\}\cup\mathrm{seen}(A))$. For every $A\subseteq P$, about $n^{1-\theta q}2^{-s-1}$ bulk points with profile $A$ miss $G$ and receive an arrow from $r$ ($r\to v$ is a fair coin independent of $v\to G$). So the class must lie in $T$, for every $A$, including the $A$ that contain $r$. That is exactly the line the script adds.
- *What stays the same.* The small 2-types $s(A)$, the $G$-types (the points of $G$ see $G$ with high probability), the $S$-types, the witnesses' 2-types (a witness that is not excluded sees $G$) and the loop type are unchanged.
- *Necessity.* The new class cannot be avoided: forbidding $r$ these points would cost $2^{-n^{1-\theta q}}$.
- *Nothing else is forced.* I found nothing missed and nothing forced wrongly. An independent implementation of $T_2(\Sigma)$ from the text of Theorem 240 plus the new class gives, for all 507 certified schemes, $T_2=T$, the same $\lambda$ and $q$, and $\theta q<1$ at the certified $\theta$.
- *Forbidden events and overlap patterns.* (Y5) concerns only small points, and $D_Z$ does not involve $G$. So **Lemma 1 of Theorem 240 is unchanged word for word**: its proof never uses $\theta q>1$. That inequality enters Theorem 240 only in Lemma 2 (W1) and in the remark in (c) that every $v_{K,A,M}$ sees some class $\gamma$.

**2. No tail.** This is correct. The type at $r$ needs only $(1+\varepsilon)\log k\le|G|\le(1-\varepsilon)\log n$. The lower end is automatic for any fixed $\theta q>0$, and the upper end holds with probability $1-2^{-\Omega(k)}$ (Chernoff) when $\theta q<1$. Concentration at $\theta q\log n$ is more than enough. The frames work as the note says: the clusters $V_{K,A,M}$ with $M\supseteq\{$all $G_A\}$ have $\delta=\sum_{I\notin K}w_I+\theta q+\ldots$, which can be below 1, and then Lemma B (P5) gives them $n^{\eta}$ points. Their 2-type is the new forced class, and `type_at_r_compressed` already handles this case (`th * allG < 1`).

**3. Code and counts.**
- *The code.* `_make_build` inserts exactly the forced line into `thm240_check.build` (asserted). `certify_small` is `thm240_check.certify` with $\theta q<1$. The search is the closure search of Theorem 240, over both build variants (with and without self-designation).
- *Reproduced from scratch.* Family (i) on the 1,819 targets gives **507 certified, 433 at all sizes**, identical to the stored values. Family (ii) on the targets gives **55** with v223 $>0$ (none certified by (i)) and **233** with only mid $>0$, identical. The controls for family (i), on 23,671 types (proved never, critical, heuristic never), give **no positive value**; it closes on 480 types of Theorem 220, on 822 critical types (exactly 0 on 493) and on all 336 heuristic nevers (max $-0.263$). It never exceeds $E_{\rm up}$. The `--reuse` report matches every number in sections 1 to 7.
- *Not rerun.* The full 14-minute run was not rerun. The two stored runs agree on all family (ii) values.
- *Brute-force spot checks.* For all 67 certified schemes with at most 5 special points, the brute-force pattern table over all partial injections is dominated by the reduced table, and $\min_\mu\Psi$ at the certified $\theta$ (60-digit decimals) is positive. The smallest margin of these 67 is 0.0995. I also checked the scheme with the smallest margin overall (6 special points, $q=\frac1{16}$, $q_D=\frac{15}{16}$, $\lambda=\frac7{16}$) by brute force. Its value is $0.013464$ bits at $\theta=2221265/701008$, $\theta q=0.198$, so the note's 0.0135 is right. Its window is narrow, $(3.077,3.243)$.
- *The example by hand.* $t(r)=t(w)=g_1$ and $t(z)=e_0$. The new class gives $(0,\{g_0,d_1\})$ and $(0,\{g_0,d_1,e_0\})$, both in $T$. $\lambda=\frac12$, $q_D=\frac34$, $q=\frac18$, and $\sum(1-c_p)=-\log\frac43$. The maximum is at $\theta=2$, with value $1-\log\frac43=\log\frac32$; the binding patterns are the identity and $r$ alone. At $\theta=8$, Theorem 240's value would be negative.

**4. Family (ii).** The 55 and the 233 are described with the right caveats: floating point, an unproved second moment with an $E$ tail, hubs outside Theorem 223, and "mid" optimistic. I checked the example of section 4 by hand: $\theta=2/(\lambda+m_e)=3.2$, $\theta m_e=0.4$, value $0.356$. One technical point is missing. Making all bulk points see $E$ needs $|E|\ge(1+\beta)\log n$, not $\log n$ as in section 4 (at $\log n$ a bounded number of bulk points miss $E$, and the 2-types without $e_0$ are not in $T$). This is the margin $\beta$ of Theorem 241; it costs $\tau_\beta-\tau_0\to0$ and changes no count. The table of section 5 is right: the 233 are correctly not counted among the "left" 1,024, but they are only a diagnostic.

**5. The critical types and the heuristic nevers.** Both are worded as heuristic, and the "exactly 0" values are flagged as floating point. Two wording points:
- (W3) Section 7 says the small-pool configuration is the extremal one "for most critical types". It is the extremal one for 493 of 1,173 (42%); 517 of 1,173 counting both families.
- (W4) For the 224 heuristic nevers where the family value meets the upper rate, the match says the heuristic bound is attained by a countable configuration (it is tight there). Better "consistent with never" than "supports never", since the evidence for never is the negative upper bound itself.

**Gaps and wording points, by severity** (none affects a count):
- (W1, minor) **The main risk in section 8 is misplaced.** The second moment needs no joint high-probability event for the pools of $Z$ and $Z'$. As in Theorem 240, $Y^*\le Y$, $E[Y^*]=(1-o(1))E[Y]$ and $E[Y^{*2}]\le E[Y^2]$. The events about $G$ enter only through $E[Y^*]$, as conditional probabilities given $D_Z$, uniformly in $Z$. So the slow rate $k2^{-0.03k}$ is harmless, and Lemma 1 is untouched. What actually has to be rewritten is (W1) of Lemma 2 and the remark in (c). Both are covered by the note's items (a) to (c).
- (W2, minor) In item (b) of section 8, the phrase "against $2^{O(k^2)}$ configurations" is unnecessary: no union bound over configurations is needed, only a conditional bound uniform in $Z$.
- (W3, W4) Wording, section 7 (see 5).
- (W5, minor) The $(1+\beta)\log n$ margin for the $E$ tail of family (ii) (see 4).

**Recommendation: yes, family (i) as the next theorem**, for the 507 types (433 at all sizes) (*done: [Theorem 245](statements/245-the-two-block-criterion-with-a-small-pool.md)*). It is Theorem 240 with these changes:
- (K1) gains the forced class $(0,\{g_0,d_1\}\cup\mathrm{seen}(A))$, $A\subseteq P$, and (K2) has $\theta q<1$.
- Lemma 1 is unchanged.
- (W1) of Lemma 2 is replaced by: $|G|=(1\pm\varepsilon)\theta qk$; every small point, every point of $U(S)$ and of $G$, and every special point that is not excluded sees $G$; and for every $A$ some bulk point with profile $A$ misses $G$ and receives an arrow from $r$.
- In (c), drop the sentence that every $v_{K,A,M}$ sees a class $\gamma$.

The thinnest margins (0.0135 bits) are certified exactly and do not depend on the size of $\theta q$, so they are not a special risk.
