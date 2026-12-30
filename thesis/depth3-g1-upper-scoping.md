# A three-block upper bound for the 3-types with $g_1$: a scoping (27 December 2026)

*By an AI session, not reviewed by a person. A heuristic computation, **not a proof**: the counts below say which types a first moment of the kind of [Theorem 220](statements/220-a-general-first-moment-criterion.md), refined by the blocks $G$ and $E$, would show never realised, if the steps marked heuristic hold. Script: [`scripts/depth3_g1_upper.py`](scripts/depth3_g1_upper.py) (standard library; about 4 minutes, plus about 15 minutes once for the realised sets of Theorems 223, 226, 227, which it caches).*

This is step (1) of the plan in [depth-three-types.md](depth-three-types.md), last section: an upper-bound criterion with the three blocks $D$, $G$, $E$ and special points, for the 19,759 unclassified normal forms of depth 3 with one variable (all with $g_1$; pattern (A) 12,568, pattern (B) 7,189, two others).

## 1. The criterion

Notation as in Theorems 220 and 221: $p=\frac12$, $L=\log_2n$, 1-types $g_0,g_1,d_1,e_0$, a 3-type $\tau=(c,T)$ in normal form, $\rho_1$ the 1-type and $\rho$ the 2-type of the point $r$, $t(\sigma)$ the 1-type of a 2-type $\sigma$.

**Configuration.** Fix a witness set $Q$ as in Theorem 220 (2-types $\sigma\in T$ with $\sigma\neq\rho$, $t(\sigma)\neq d_1$); the special points are $r$ (unless $\rho_1=d_1$) and one successor $w_\sigma$ of $r$ of 2-type $\sigma$ for each $\sigma\in Q$. Under the valuation of a realisation let

- $D$ = the points of type $d_1$ ($r$ included if $\rho_1=d_1$), $s=|D|$: independent, no arrow into a point of colour 1;
- $G$ = the non-special points of type $g_1$, $h=|G|$: $G\subseteq N(D)$, the points that $D$ does not hit;
- $E$ = the non-special points of type $e_0$, $m=|E|$: $E\subseteq M(D)$, the points that do not see $D$, and $E$ misses $G$ and the special points of colour 1. $E$ is *determined* by $D$, $G$ and the special points: it is exactly the set of the non-special points of $M(D)$ that miss $G$ and the specials of colour 1.

Every other point has colour 0 and type $g_0$ (whp every point sees a $g_0$ point), and its 2-type is **exact**: $(0,\{g_0\}\cup\{d_1\text{ if it sees }D\}\cup\{g_1\text{ if it sees }G\text{ or a }g_1\text{ special}\}\cup\{e_0\text{ if it sees }E\text{ or an }e_0\text{ special}\}\cup t(\text{specials it sees}))$. Theorem 220 only used "some 2-type of $T$ contains what it sees"; the exact type is what makes the patterns (A), (B), (C) visible. The cuts of a special point $p$ of 2-type $(c_p,S_p)$: $\mathrm{cut}_D=[c_p=1]+[d_1\notin S_p]$ (as in 220), $\mathrm{cut}_G=[g_1\notin S_p]$ ($p\not\to G$), $\mathrm{cut}_E=[e_0\notin S_p]$ ($p\not\to E$); for $r$ with $S_r$ the 1-types of its successors. A 1-type that occurs in $\tau$ (in some $S_\sigma$, as $t(\sigma)$ or as $\rho_1$) has a point (Theorem 221, fact (1)); if its block is empty, that point is special.

**Regimes** (relative to $Q$; sizes in units of $L$).

1. *Forced-only shapes:* $s=\sigma L$ with $\sigma<1$ (or $s=o(L)$), any $h=\eta L$, $E$ then determined (polynomial if $\sigma+\eta<1$, bounded if $>1$, of order $L$ if $=1$). The number of configurations is superpolynomial (or every class is linear), so polynomial costs do not matter. A class of successors of $r$ is *forced* if its expected size is $n^{c}$, $c>0$, that is $1-\sigma[\text{misses }D]-\eta[\text{misses }G]-\mu[\text{misses }E]>0$; in a forced class every pattern of arrows to the special points occurs, so all the exact 2-types it produces must be in $T$, else the cost is $\exp(-n^{c})$ against at most $2^{O(L^2)}$ configurations. If $E$ is polynomial, every point sees it, so every $\sigma\in T$ must contain $e_0$, $r$ must see $E$, and the 2-types $(0,\{g_0,e_0\}\cup\ldots)$ of $r$'s successors in $E$ are forced. The shapes are a grid of $(\sigma,\eta,\mu)$ reduced to sign patterns (11 distinct ones).
2. *Critical $D$:* $s=L-\log L-\log\theta$, so $|M(D)|\approx|N(D)|\approx\theta L$. The bulk (the points that see $D$) has forced classes as in 1. The exponent of $n$ of the first moment is
$$F=\log_2(e\theta)+\log_2q_D+\sum_{p\text{ special}}(1-\mathrm{cut}_D(p))-\frac{\theta\,p_M}{\ln2}+\Phi_E+\Phi_G ,$$
 - $\log_2(e\theta)$: the choices of $D$, as in 220;
 - $q_D=1-\frac12\beta_D$: each point of $D$ that $r$ sees must have its 2-type $(1,\{g_0\}\cup\ldots)$ in $T$ (new; 220 ignores $r$'s successors in $D$);
 - $p_M$: the probability that a point of $M(D)$ outside $E$ is a successor of $r$ with an exact 2-type not in $T$;
 - **P2a** ($h$ bounded, counted exactly, a polylogarithmic factor; or $h=o(L)$): $\Phi_G=0$, and $E$ has the Poisson law of mean $\theta_EL$, $\theta_E=\theta2^{-h}2^{-\#(g_1\text{ specials})}$: $\Phi_E=\mu\log_2(e\theta_Eq'/\mu)-\theta_E/\ln2$ for $m=\mu L$ ($q'$: $r$'s successors in $E$ good, specials cut from $E$), $\Phi_E=-\theta_E/\ln2$ for $m$ bounded;
 - **P2b** ($|G|=\eta L$, $\eta\in(0,1)$ or $\ge1$; $E$ bounded): $G$ is **not counted as a choice** (every subset of $N(D)$ is a valuation, and counting them all overcounts by $2^{\theta L}$; that first version declared $T_2$ open). Only its existence is paid: the points of $N(D)$ allowed in $G$ (missed by the specials cut from $G$ and by the $E$-points; if $r$ sees one, its 2-type $(1,\{g_0,d_1,g_1\}\cup\ldots)$ in $T$) form a Poisson set of mean $\theta qL$, so for $\eta=1$: $\Phi_G=-\frac1{\ln2}\big(\ln\frac1{\theta q}-1+\theta q\big)^+$; then $M(D)$ sees $G$ (up to $O(1)$ points).

 $F$ is maximised over $\theta$ (and $\mu$) in each regime: P2a with $h\in\{0,\dots,6,8,o(L)\}$ and $m\in\{0,\dots,4,6\}$, $\mu\in(0,1)$, $\mu\ge1$; P2b with $\eta<1$, $\eta\ge1$ and $0$ to $3$ $E$-points.

**The condition.** For a witness set $Q$ let $V(Q)$ be the largest value over all shapes and regimes ($+\infty$ if a forced-only shape survives, $-\infty$ for a regime killed by a forced class). Any $Q$ gives a valid bound, and the regimes depend on $Q$ (a bounded block may or may not contain a witness), so the bound is $\min_QV(Q)$ over a family of $Q$ (prefixes by 1-type sorted by cuts, and the family of Theorem 220). The type is
- **never realised** if $\min_QV(Q)<0$: $p_n(\tau)\le n^{\min_QV(Q)+o(1)}$ (or faster, if every regime is killed at a superpolynomial rate);
- **critical** if $\min_QV(Q)=0$ (a polylogarithmic bound, as for $T_2$);
- **open** if $\min_QV(Q)>0$ (the first moment says nothing).

**Proof sketch** (at the level of the statement files 220/221/236).
- *Structure.* As in 220, steps 1 to 5, plus: the exact 2-type of a point outside the blocks and the specials, the inclusions $G\subseteq N(D)$, $E\subseteq M(D)$, $E$ misses $G\cup P_1$, and fact (1) of 221 for the 1-types that occur.
- *Forced classes.* For fixed $(D,G,\text{specials})$ the profiles of the points of a class are independent, so a class of $n^c$ points contains every profile of positive probability among $r$'s successors except with probability $\exp(-n^{c'})$. Union over at most $2^{O(L^2)}$ configurations, and over $G$ when it is not enumerated (at most $2^{\theta L}$ subsets of $N(D)$).
- *Critical $D$.* The first moment of 220 with the classes of $M(D)$ refined (exact types, the $E$-region split off as the Poisson law of $|E|$), the factor for $r$'s successors in $D$, $G$ enumerated when bounded, and, when $|G|\ge(1-\varepsilon)L$, a Chernoff bound for the pool of points allowed in $G$, which concerns arrows ($D\to v$, $r\to v$, $p\to v$, $v$'s own arrows) disjoint from those of the other events up to $O(1)$ points.

**Where it is heuristic** (what a proof needs):
1. The list of regimes is claimed exhaustive: sizes between them (e.g. $s=L-\omega(\log L)$, $\theta\to0$ or $\infty$ slowly) are taken as limits, and the critical classes $|G|\approx L-\log L$, $|E|\approx L-\log L$ as dominated by the regime just above (their only effect is an extra cost). A proof must cover all sizes uniformly, as 220(b) does for $s$.
2. P2b: that $M(D)$ sees $G$ up to $O(1)$ points uses that each point of $M(D)$ that misses $G$ halves the pool; the joint count over those exceptions is not written out. The independence of the pool event from the $M(D)$ and bulk events is up to $O(1)$ shared arrows.
3. The forced-class union bound over $G$ when $G$ is not enumerated (fine at the scale $\exp(-n^c)$, but not written out), and the Poisson approximations (exact asymptotically, as in 220).
4. The criterion is a computation on exact type data; the numerical maximisation (golden section on concave functions; closed forms for the bounded regimes) is exact up to $10^{-7}$. "Critical" means $0$ within $10^{-7}$; all critical values come from closed forms.

## 2. Checks

- **Realised types** (Theorems 223, 226, 227 and the 758 known types: 34,916 normal forms; the sets recomputed, 12,227 / 32,816 / 12,849 as in the statements): **none declared never, none critical**. (A first version, which took $\max$ over regimes of $\min$ over $Q$, declared 59 realised types never; the regimes depend on $Q$, and the corrected order $\min_Q\max_{\text{regimes}}$ removed them all.)
- **Quantitative:** for 1,500 sampled types of each of Theorems 223 and 227, where the witnesses of the scheme are admissible here (468 and 465), the value of this bound with the same $Q$ is at least the exponent of that theorem's first moment, as an upper bound must be.
- **Recovery:** all 3,840 normal forms of Theorem 220 are declared never (2,880 at a polynomial rate, 960 at a superpolynomial one); all 2,048 of Theorem 221 and all 8,192 of Theorem 236 are killed at a superpolynomial rate. (Before the fact-(1) rule, 8 types of 236 escaped through regimes without any point of type $g_1$ or $e_0$.)
- **Known cases:** $T_2$ critical (as Theorems 209, 213), $\tau^*$ never with rate $0.17$ (Theorem 215: never; 220 had it critical), $\tau^\dagger$ superpolynomial (it is covered by 236), $t$ open (Theorem 207: realised).
- **Sensitivity:** a wider grid ($h\le12$, $m\le10$, up to 6 $E$-points) changes no verdict. Without the factor $q_D$, 1,172 of the new "never" become open (672) or critical (500); without the fact-(1) rule, 719 become critical or open.

## 3. Results on the 19,759 unclassified types

| | never | critical | open |
|---|---|---|---|
| (A), open for 220 (11,328) | 3,811 | 832 | 6,685 |
| (A), critical for 220 (1,240) | 899 | 341 | 0 |
| (B), open for 220 (6,583) | 6,106 | 0 | 477 |
| (B), critical for 220 (606) | 606 | 0 | 0 |
| **total** (19,757; 2 not $D$-forced) | **11,422** | **1,173** | **7,162** |

- None of the unclassified types survives a forced-only shape: every one needs critical $D$.
- The "never" rates: from $n^{-0.018}$ to $n^{-11}$, median $n^{-1.59}$; 538 below $0.1$ and 283 below $0.05$, the most fragile ones.
- Of the 1,846 types critical for Theorem 220, 1,505 become never and 341 stay critical.
- Pattern (B) is almost entirely never (6,712 of 7,189). Its realisations need $|E|\ge L$ (the bulk must see $e_0$) and so a $g_1$ special, and the points of $M(D)$ that see it have a 2-type of the form $Y^e$, which is not in $T$.

**The open types, by the regimes with a positive exponent** (for the best $Q$):

| regime with $F>0$ | (A) | (B) |
|---|---|---|
| only two large blocks: $D$ critical, $|G|\ge L$, $E$ bounded (the regime of Theorem 227) | 4,577 | 0 |
| only $|G|\ge L$ or $|E|\ge L$ | 420 | 0 |
| only $|E|\ge L$ with $G$ bounded or empty (Theorem 223 with a large $E$) | 26 | 477 |
| also a regime with $G$ and $E$ bounded or $o(L)$ (the regimes of Theorems 223, 226) | 1,662 | 0 |

**The critical types** (1,173, all of pattern (A)) by the regime that attains $0$: 349 only the two-large-block regime, 117 that one and others, 707 others (bounded or $o(L)$ blocks, or $|G|=\eta L$ with $\eta<1$).

## 4. Judgment

- **The never part looks reachable.** If the heuristic is right, 11,422 of the 19,759 types are never realised, and with Theorems 220, 221, 236 the never-realised normal forms would go from 11,076 to about 22,500. (*Added 30 December 2026:* this is now proved, at the heuristic's rates: [Theorem 239](statements/239-a-three-block-first-moment-criterion.md) proves 11,086 of the 11,422, those for which a block is forced to be large, and [Theorem 246](statements/246-the-three-block-first-moment-without-a-forced-block.md) the other 336 (pattern (A), $X,Z^e,W_0\in T$), where the need points turned out to follow from the definition of $E$ and large $E$ is handled by splitting its sizes at a constant; the never-realised normal forms are 22,498. Both refereed by an AI session, not reviewed by a person.) The criterion is one first moment of the kind of 220, with four new ingredients:
  - exact types in forced classes;
  - the Poisson law of the determined set $E$;
  - an existence tail instead of a count for a large $G$;
  - $r$'s successors in $D$.

  Making it a theorem is work of the size of 220 and 221 together: mainly the regime lemma (point 1 of the heuristic list) and the P2b step (point 2), then a rigorous re-run of the computation. The most fragile cases are the 283 with rate below $n^{-0.05}$. Each such type is outside $L$ by Theorem 225, so these would be many more axioms of $ML^{as}$ that $L$ does not derive.
- **Two large blocks: about 5,000 types.** 4,577 open types (all pattern (A)) have a positive first moment only in the two-large-block regime. That regime is Theorem 227's ($G$ almost all of $N(D)$), so step (2) of the plan, a realisation criterion with two large blocks generalising 227 to other allowed subsets of $N(D)$ and to 223's profiles, is the natural tool. It is aimed at these 4,577, plus the 420 that also allow $|E|\ge L$. Here the pool of points allowed in $G$, of mean $\theta qL$, must exceed $L$, which is 227's condition $\theta>2^e$ in general form; so a second moment like 227's (Lemma 1 of 223) is plausible.
- **Large $E$ and small blocks: about 2,200 types.**
  - 503 types (477 of pattern (B)) need $|E|\ge L$ with $G$ bounded: Theorem 223 with $\theta m_e>1$ is close to that, but its (H1) fixes the bulk types.
  - 1,662 have positive exponents with small blocks too, and Theorem 223 presumably fails on them only through (H1)/(H3) and its choice of witnesses.
- **Critical: 1,173 types, the bottleneck.** Each critical type needs what Theorems 228 to 235 and 238 did for single types: a sharp first moment at the critical sizes, a second moment, and, for the finite frame property, frames with hundreds to thousands of points. No general version of those theorems exists. Their pattern (oscillation, formula in $ML^d\setminus ML^{as}$) suggests most of the 1,173 oscillate. A case-by-case treatment is not realistic, so a parametrised critical theorem would be needed first.
- **Overall.** Completing depth 3 with one variable means two general theorems (this upper bound, and a two-block realisation criterion) for about 18,600 of the 19,759 types, and a third, new kind of theorem for the 1,173 critical ones. The first two look realistic in the sense of 220 to 227. The third is the real obstacle. It decides whether $ML^{as}=\Lambda$ at depth 3 with one variable can be settled this way.
- **Caveats.**
  - "Open" means only that the first moment does not decay; the open types are candidates for realisation, not shown realised.
  - "Never" rests on the heuristic steps of section 1.
  - The counts are by an AI session and have not been rechecked by a second session.

## Referee check (27 December 2026)

*Checked by a second AI session (Claude Opus 5.5) with its own implementation, not reviewed by a person; still a heuristic, not a proof.* **Verdict: no error that changes a verdict; the counts are credible as a first-moment heuristic.**
- **Independent recount:** a separate implementation from the text (only the normal-form enumeration reused; every sub-multiset of witness signatures as Q, wider grids, μ optimised in closed form) agrees on all 19,759 types: 11,422 never, 1,173 critical, 7,162 open, 2 out of scope; the table of section 3 reproduced exactly; where both values are finite they differ by at most 10^{−15}.
- **On paper:** the order min over Q of max over the regimes, the step with |G| ≥ L (G not counted, its existence paid), the factor q_D, the rule "every 1-type of τ has a point" and the exact 2-types are sound at the level of a heuristic. **One gap:** the shapes with only forced classes miss a feasible shape with σ < 1, |G| ≈ L and a deliberately large E ⊆ M(D) (|E| ≈ (1−σ)L − log L, G inside the points that miss E). It forces Y^e, which no type in scope contains, so no verdict changes; a proof of the regime lemma must include it.
- **Sanity tests:** none of 1,543 realised types (all 43 of pattern (B), 1,200 random of pattern (A), 300 others) comes out never or critical; for the 86 of Theorem 227 with a finite value the bound is at least 227's margin; samples of the never types of Theorems 220, 221, 236 all recovered; T₂, τ₂, τ₂″ critical, τ* −0.17 (the idealised form of Theorem 215's −0.11), τ† never, t, ψ₁, ψ₂, υ₂, υ₃, ψ₃, τ₂′ open, υ₁ critical (proved never by Theorem 232: the bound is not tight, by up to a factor n); the slowest never type recomputed by hand (−0.0179 bits).
- **Risks:** (1) the regime lemma, uniform over all block sizes, carries every verdict; (2) the step with |G| ≥ L decides all 538 nevers within 0.1 of zero; (3) resolution: the smallest value among the sampled realised types is 0.19 bits, and about 2,500 types lie within ±0.2 of zero, so a systematic error of 0.1 to 0.2 bits would go unnoticed and move hundreds of verdicts; (4) the 283 rates slower than n^{−0.05} need ε-sharp constants in a proof.
- **Suggested first test:** an exact first moment at finite n, like the sum of Theorem 215, for a few of the slowest types decided with |G| ≥ L.

## Exact check at finite n (27 December 2026)

*By an AI session, not reviewed by a person; numerical, not a proof.* [depth3-g1-exact-check.md](depth3-g1-exact-check.md), script [`scripts/depth3_g1_exact.py`](scripts/depth3_g1_exact.py): for the regime with |G| ≥ L and E bounded, an exact first-moment sum at n = 2^L (L up to 1000) that pays for the existence of G by a union over G ∩ pool1 and sums all sizes of G. Its slopes agree with the values above to within 0.0005 bits on seven test types (the slowest never type −0.0179, classes at −0.030, −0.059, −0.097, −0.170, a critical control, a type realised by Theorem 227 at +0.356) and to within 0.0009 bits on all 538 never types within 0.1 of zero; no verdict moves. Counting G instead of paying for its existence gives positive exponents, as expected. Not tested: |E| ≥ 4, sizes between the regimes, other witness sets, the shapes with only forced classes. Polylog prefactors are large: for the class at −0.030 the first moment stays above 1 up to about n = 2^1000, so "never realised" is asymptotic only.

## The critical types (27 December 2026)

*By an AI session, not reviewed by a person; heuristic, not a proof; not yet refereed.* [depth3-g1-critical-structure.md](depth3-g1-critical-structure.md), script [`scripts/depth3_g1_critical.py`](scripts/depth3_g1_critical.py) (about 15 s): the 1,173 critical types are variants of the configuration of T₂ (Theorems 209, 213, 214), not of τ₂ (Theorems 228, 229): in every critical regime the type is critical exactly when A = 2^C (three cases: A = 1/2, 1/4, 3/8), and the first moment at the critical sizes grows like s^{a*} with a* = (number of special points) − 1/2 in a model, from 1/2 to 4 (1,157 types), except 16 types where it decays like L^{−1/2}; none is bounded like τ₂. Four tiers: plain 948, boundary (T₂'s own case) 101, a pool of G with a large deviation 60, a block E of size o(L) 64; 70 finer groups. A parametrised version of Theorems 209, 213 and 214 would cover about 1,049 (89%); the outcome expected is ¬τ̂ ∈ ML^d \ ML^as for about 1,157 types (each with an oscillating frame) and 16 new axioms of ML^as. **Corrected by the referee check below: the 16 decaying types very likely grow, so there are no new axioms among the critical types; a* is only the union-bound order; the tier counts are not reliable.** Limitation noted: the bound above does not charge the positive requirement of d₁-witnesses (why υ₁ comes out critical though Theorem 232 proves it never realised); it changes no critical verdict here.
