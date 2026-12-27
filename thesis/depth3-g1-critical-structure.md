# The structure of the 1,173 critical 3-types with $g_1$ (27 December 2026)

> **Corrected after a referee check (27 December 2026; see the section "Referee check" at the end and [depth3-g1-upper-scoping.md](depth3-g1-upper-scoping.md)):** the closed form and the criticality condition (A = 2^C, decided exactly) stand. The polylog order a* is only the union-bound order, not a tight one; the 16 "decaying" types very likely grow (about s^{1.5}), so the claim of 16 new axioms is withdrawn; the tiers and the coverage count 1,049 do not check positive requirements and are not reliable (with a feasibility filter about 953).

*By an AI session, not reviewed by a person. A heuristic analysis, **not a proof**: it reads the critical regimes of the three-block upper bound of [depth3-g1-upper-scoping.md](depth3-g1-upper-scoping.md), which is itself heuristic, and estimates the polylogarithmic order of the first moment at the critical sizes. Script: [`scripts/depth3_g1_critical.py`](scripts/depth3_g1_critical.py) (standard library; about 15 seconds in two processes, plus seconds for the exact sums; it needs the per-type output `depth3_g1_upper_results.pkl` of `depth3_g1_upper.py`).*

Notation as in the scoping and in Theorems 209, 220, 221 and 228: $p=\frac12$, $L=\log_2n$, $s=|D|$, $\theta=n2^{-s}/s$, the 1-types $g_0,g_1,d_1,e_0$, a witness set $Q$, the blocks $D$, $G$, $E$, $M(D)$ (the points that do not see $D$) and $N(D)$ (the points that $D$ does not hit). A special point (r or a witness) is written with its 1-type and its cuts $(\mathrm{cut}_D,\mathrm{cut}_G,\mathrm{cut}_E)$, for example $g_1{:}201$. Some 2-types: $X=(0,\{g_0,g_1,d_1\})$, $X^e=(0,\{g_0,g_1,d_1,e_0\})$, $B=(1,\{g_0,g_1\})$ (the second 2-type of $T_2$), $B^e=(1,\{g_0,g_1,e_0\})$.

## Summary

- **One mechanism, Theorem 209's.** At the optimum of every critical regime the exponent is $\log_2(e\theta)+C-\theta A/\ln2$, so the type is critical exactly when the dyadic identity $A=2^C$ holds. Here $C=\sum(1-\mathrm{cut}_D)+\log_2q_D$ over the special points, and $A$ is the rate at which a point of $M(D)$ kills the configuration. Only three cases occur: $A=\frac12$ with $C=-1$ ($\theta^*=2$, 705 types), $A=\frac14$ with $C=-2$ ($\theta^*=4$, 408), and $A=\frac38$ with $C=-1$ and a tight pool (optimum $\theta=4$, 60). $q_D=1$ in all of them. The $s$-th term of the first moment is then $(\text{poly }s)\,e^{s(1+\ln x-x)}$ with $x=A\theta$: the exponent $g$ of Theorem 209 (for $T_2$, $A=\frac12$).
- **No type has τ₂'s configuration.** In τ₂ a block $E$ is forced to at least $L$ points that special points must miss; this is the regime "$|E|=\mu L$, $\mu\ge1$", and it is critical for none of the 1,173. In Theorem 228 that configuration doubles the exponent and makes the first moment **bounded**.
- **The first moments grow polylogarithmically, as for $T_2$.** Each special point contributes a factor $\theta s$ ($n$ choices times $2^{-s\,\mathrm{cut}_D}$, with $n=\theta s2^s$), and the choice of $D$ contributes $1/\sqrt{2\pi s}$. So the first moment at $n=\theta^*s2^s$ is about $s^{a^*}$ with $a^*=(\text{number of special points})-\frac12$, minus corrections for large-deviation and limit blocks. The estimate $a^*$ is:
  - $\geq\frac12$ for 1,157 types (class (iii): growing, like $T_2$ with $a^*=\frac12$, or $\upsilon_2$);
  - $-\frac12$ for 16 types (class (i): the first moment tends to 0 like $L^{-1/2}$, never realised; the heuristic is not tight there, as for $\upsilon_1$);
  - **0 for none** (class (ii), bounded like τ₂, does not occur).
- **Exact sums agree.** Wherever the exact finite-$n$ union bound of `depth3_g1_exact.py` covers the critical regime, its fitted polylogarithmic exponent agrees with the model's union-bound form to within 0.1 (section 5).
- **Four tiers, 70 groups.** By the simplest critical regime available:
  - *plain* (Theorem 209's mechanism, all other blocks typical or tilted): 948 types;
  - *boundary* ($G$ of at least $L$ points in a pool of mean exactly $L$, $T_2$'s own case): 101;
  - *pool-LD* (the pool of $G$ must deviate upwards, a second exponent): 60;
  - *limit* (the exponent reaches 0 only as a block of size $o(L)$ grows): 64.

  Finer, by $(\theta^*,$ the cuts of $r$, the smallest critical $Q)$, there are 70 groups. The twelve largest hold 686 types.
- **Proposal: one parametrised theorem.** The proposal is a parametrised version of Theorems 209, 213 and 214 (not of 228 to 230): a first moment with the off-window decay, a second moment in the window, and frames read off the configuration. Its hypothesis is a script-testable condition on the type (section 6). It would cover the plain and boundary tiers, 1,049 types (89%). Extensions for pool-LD (60) and the limit tier (48 growing, 16 never) would follow. The expected outcome for 1,157 types is $\neg\hat\tau\in ML^d\setminus ML^{as}$ with an oscillating frame, so they are not counterexamples to the finite frame property. For 16 types the expected outcome is new axioms of $ML^{as}$ outside $L$.

## 1. What was computed

For each of the 1,173 critical types (the scoping's per-type results):

1. **Smallest critical witness sets.** Every subset of the witness candidates (one per 2-type with $t(\sigma)\ne d_1$, as in Theorem 220) is tried by increasing size. The first size with a set of value exactly 0 is kept. This is a wider family than the scoping's (prefixes and Theorem 220's family) and gives smaller sets: 1,093 types have one smallest critical set, 60 have two and 20 have three. No subset has a negative value, so all 1,173 stay critical, in agreement with the referee's recount over all sub-multisets. In a smallest set every witness is essential: without it the value is positive. So the union bound over that witness is not an overcount at the polylogarithmic scale (heuristically: given $D$ and $r$, the expected number of candidates is $n^{-\varepsilon}$ times a polylog).
2. **Ingredients of each critical regime.** For each regime at 0 the script records $p_M$, $\varepsilon_E$, $q_D$, $C$, $A$, $\theta^*$, the pool $q$ of $G$ and $\lambda=\theta^*q$, and the cuts of the special points. Then it assigns a tier and the heuristic exponent $a^*$ (section 4).
3. **Exact sums for one representative per group.** The script runs the finite-$n$ union bound of `depth3_g1_exact.py` with the smallest $Q$ (all $s$, $|E|\le3$, any $G$, $G$'s existence paid) along $n=\theta^*s2^s$ and fits $\log_2(\text{sum})=FL+a\log_2L+b$ on the envelope.

## 2. What makes the exponent exactly 0

In every critical regime the maximisation over $\theta$ is in closed form.

- **Without a pool tail.** $\max_\theta\big(\log_2(e\theta)-\theta A/\ln2\big)=-\log_2A$, attained at $\theta^*=1/A$, so $F=C-\log_2A$. This covers:
  - the regimes with $G$ bounded or $o(L)$;
  - $G\ge L$ with a pool of mean at least $L$;
  - $E$ bounded.

  The regimes with $|E|=\mu L$, $\mu<1$, add nothing new. $E$ is determined by $D$ and $G$, and $\sum_m\mathrm{Pois}(\lambda;m)x^m=e^{-\lambda(1-x)}$, so the block only changes $A$ into $A_{\rm eff}=p_M+\varepsilon_E(1-q')$.
- **With a tight pool**, $\theta q<1$ at the optimum. Then $F=\log_2(4q/(p_M+q)^2)+C$, attained at $\theta=2/(p_M+q)$.

So "critical" is a dyadic identity between probabilities of arrow patterns. All the probabilities are dyadic, so whether a type is critical is decided exactly. Only three cases occur:

| $A$ | $C$ | $\theta$ at the optimum | types | typical reading |
|---|---|---|---|---|
| $\frac12$ | $-1$ | 2 | 705 | every successor of $r$ in $M(D)$ is bad, or bad unless seen by a $B$-witness that costs $n2^{-2s}$; as $T_2$ (Theorem 209: $r$ sees no point of $M(D)$) |
| $\frac14$ | $-2$ | 4 | 408 | two special points with $\mathrm{cut}_D=2$ (colour 1, not seeing $D$: $r$ of colour 1 and a $B$- or $B^e$-witness), and a successor of $r$ in $M(D)$ is bad unless one of them sees it |
| $\frac38$ | $-1$ | 4 (tight pool, $q=\frac18$, $\lambda=\frac12$) | 60 | $e_0$-witnesses $(0,\{g_0,e_0\})$, $(0,\{g_0\})$ and a $g_1$-witness; the pool of $G$ has mean $L/2$ and must reach $L$ |

Near the optimum the $s$-th term is $(\text{poly }s)\exp\big(s(1+\ln x-x)\big)$ with $x=A\theta$. This is Theorem 209's $g$ with the scale $A$ (for $T_2$: $g(\theta)=1+\ln\frac\theta2-\frac\theta2$, so $A=\frac12$). For the tight pool a second term of the same kind is added for the pool's Poisson tail. The window of sizes is $|A\theta_s-1|\lesssim\sqrt{\ln s/s}$, which has density 0. Outside it the first moment tends to 0 whatever the polylogarithmic factor.

## 3. The groups

**Tiers** (the simplest regime at 0 over the smallest critical witness sets):

| tier | regime | types | $a^*$ |
|---|---|---|---|
| plain | Theorem 209's exponent only: $G$ bounded, or inside a pool of mean $>L$, or of size $o(L)$ inside a pool of order $L$; $E$ bounded or Poisson-tilted ($\mu L$, $\mu<1$) | 948 | $\frac12$ (73), $\frac32$ (509), $\frac52$ (366) |
| boundary | $G\ge L$ in a pool of mean exactly $L$ at $\theta^*$ ($T_2$'s case; Theorem 213 shifts the sizes by $\sqrt{2\ln s/s}$) | 101 | $\frac12$ (16), $\frac32$ (56), $\frac52$ (29) |
| pool-LD | $G\ge L$ in a pool of mean $\lambda L$, $\lambda=\frac12$: a Poisson large deviation, a second exponent | 60 | 1 (3), 2 (24), 3 (27), 4 (6) |
| limit | the value is 0 only in the limit $|E|\to\infty$ with $|E|=o(L)$ (the values for $|E|=m$ are about $-0.74\cdot2^{-m}$); special points cut from $E$ pay $2^{-|E|}\approx1/L$ each | 64 | $-\frac12$ (16), $\frac12$ (32), $\frac32$ (16) |

The number of special points ($r$ included) in the smallest critical set: 1 (89 types), 2 (597), 3 (430), 4 (24), 5 (27), 6 (6). By (tier, $\theta^*$, number of special points): plain-2-2 323, plain-4-3 186, plain-4-2 186, plain-2-3 180, plain-2-1 73, boundary-2-2 38, limit-2-3 32, limit-2-2 32, pool-LD-4-5 27, pool-LD-4-4 24, boundary-4-3 18, boundary-4-2 18, boundary-2-1 16, boundary-2-3 11, pool-LD-4-6 6, pool-LD-4-3 3.

**The largest groups** (tier, $\theta^*$, the point $r$ as colour, 1-type and cuts, the smallest critical $Q$), with a representative (the group's type with the fewest 2-types):

| types | tier, $\theta^*$ | $r$ | $Q$ | $a^*$ | representative |
|---|---|---|---|---|---|
| 124 | plain, 4 | colour 1, $g_1{:}200$ | $\{B\}$ | 1.5 | $(1,\{(0,\{g_0,e_0\}),X^e,X,(0,\{g_0,g_1\}),(1,\{g_0,g_1,d_1,e_0\}),B\})$ |
| 80 | plain, 2 | colour 0, $g_0{:}000$ | $\{B^e,B\}$ | 2.5 | $(0,\{(0,\{g_0,d_1,e_0\}),(0,\{g_0,d_1\}),(0,\{g_0,e_0\}),X^e,X,(1,\{g_0,e_0\}),B^e,B\})$ |
| 80 | plain, 2 | colour 1, $g_1{:}100$ | $\{B\}$ | 1.5 | $(1,\{(0,\{g_0,d_1,e_0\}),(0,\{g_0,d_1\}),(0,\{g_0,e_0\}),X^e,X,(1,\{g_0,e_0\}),B\})$ |
| 62 | plain, 4 | colour 0, $g_0{:}100$ | $\{B^e,B\}$ | 2.5 | $(0,\{(0,\{g_0,e_0\}),X^e,X,(0,\{g_0,g_1\}),(1,\{g_0,g_1,d_1,e_0\}),B^e,B\})$ |
| 62 | plain, 4 | colour 1, $g_1{:}100$ | $\{B^e,B\}$ | 2.5 | (nine 2-types) |
| 62 | plain, 4 | colour 1, $g_1{:}201$ | $\{B^e\}$ | 1.5 | $(1,\{X^e,X,(0,\{g_0,g_1\}),(1,\{g_0,g_1,d_1,e_0\}),B^e\})$ |
| 48 | plain, 2 | colour 0, $g_0{:}100$ | $\{B\}$ | 1.5 | $(0,\{(0,\{g_0,d_1,e_0\}),(0,\{g_0,d_1\}),(0,\{g_0,e_0\}),X^e,X,B\})$ |
| 42 | plain, 2 | colour 1, $g_1{:}201$ (as $T_2$'s $r$) | $\emptyset$ | 0.5 | $(1,\{X,(1,\{g_0,g_1,d_1\})\})$ |
| 32 | plain, 2 | colour 1, $g_1{:}100$ | $\{B^e\}$ | 1.5 | |
| 32 | plain, 2 | colour 1, $g_1{:}101$ | $\{B^e\}$ | 1.5 | |
| 31 | plain, 2 | colour 1, $g_1{:}200$ | $\emptyset$ | 0.5 | |
| 31 | plain, 4 | colour 0, $g_0{:}101$ | $\{B^e,B\}$ | 2.5 | $(0,\{X^e,X,(0,\{g_0,g_1\}),(1,\{g_0,g_1,d_1,e_0\}),B^e,B\})$ |

The other 58 groups have 1 to 31 types each; the full list is printed by the script. Every witness in a smallest critical set is $B$, $B^e$, $(0,\{g_0\})$, $(0,\{g_0,e_0\})$, $(1,\{g_0,d_1\})$, $(1,\{g_0,d_1,e_0\})$ or $(1,\{g_0,g_1,d_1\})$. How often each occurs: $B$ 728, $B^e$ 634, $(0,\{g_0\})$ 133, $(1,\{g_0,d_1\})$ 67, $(0,\{g_0,e_0\})$ 60, $(1,\{g_0,g_1,d_1\})$ 24, $(1,\{g_0,d_1,e_0\})$ 21. The two $e_0$-witnesses $(0,\{g_0\})$ and $(0,\{g_0,e_0\})$ appear together in exactly the 60 pool-LD sets; $(0,\{g_0\})$ also appears without $(0,\{g_0,e_0\})$ in 73 plain sets. In words, the configurations are **$T_2$'s configuration with at most five extra witnesses, mostly one or two of colour 1 of type $B$ or $B^e$**: an independent $D$ at the critical size, $r$ cut off from $D$, and the successors of $r$ in $M(D)$ forbidden unless seen by a witness. The rest of the type's 2-types are all realised by forced or typical classes and cost $O(1)$.

**Is $r$'s structure always $T_2$'s?** No. $r$ has colour 0 in 415 types and colour 1 in 758, with $\mathrm{cut}_D(r)\in\{0,1,2\}$. The identity $A=2^C$ balances the cut-$2$ special points (each a factor $n2^{-2s}$) against $A$.

## 4. The polylogarithmic order at the critical sizes

**Model.** Write $n=\theta s2^s$. A special point with $\mathrm{cut}_D=c$ contributes $n2^{-cs}=\theta s\cdot2^{(1-c)s}$; the powers of 2 go into the exponent, so $\theta s$ is left. The choice of $D$ contributes $\binom ns2^{-s^2}\approx(e\theta)^s/\sqrt{2\pi s}$. So at $\theta_s=\theta^*$ the first moment is of order
$$s^{a^*},\qquad a^*=k-\tfrac12-[\text{pool-LD}]\big(\tfrac12+\log_2\tfrac1\lambda\big)-[\text{limit}]\Big(\sum\mathrm{cut}_E\Big),$$
where $k$ is the number of special points ($r$ included).

- *Pool-LD:* the pool's Poisson tail has a Stirling factor $s^{-1/2}$. The pool must reach $L=s+\log_2s+O(1)$, not $s$, and each extra point costs $\lambda$, which gives $\lambda^{\log_2s}=s^{\log_2\lambda}$.
- *Limit:* the optimal size of the $o(L)$ block is about $\log_2L$. Each special point cut from it pays $2^{-|E|}\approx1/L$.
- *Plain:* blocks at typical sizes cost $O(1)$, and so does a needed $E$- or $G$-point, since there are $\theta s$ candidates.
- *Union-bound form.* The union bound of `depth3_g1_exact.py` counts each enumerated $E$-point as a choice, a factor $\theta s$. Its form is therefore $a^*+m$ for $m$ enumerated $E$-points.

**Checks against the known critical types** (run through the same script with `--type`):

| type | the model | known |
|---|---|---|
| $T_2$ | boundary, $k=1$: $a^*=\frac12$; exact union bound $0.58$ | Theorem 209: $e_s\le\frac e{\sqrt{2\pi}}\theta\sqrt s\,e^{sg}$, so $s^{1/2}$; Theorem 213: $s^{1/4}$ at the shifted sizes, realised whp |
| C1 of the exact check | boundary, $k=3$, one enumerated $E$-point: union-bound form $3.5$ | exact union bound $3.58$ (section 5) |
| τ₂ (no $g_1$; out of scope) | regime $|E|=\mu L$, $\mu\ge1$ ($E$-LD, not modelled here) | Theorem 228/229: $k=2$, $-\frac12$ (D), $-\frac12$ (Stirling for $E$), $-1$ ($y$ cut from $E$: $2^{-|E|}=a/n$, about $s^{-1}$), total 0: **bounded** |
| υ₁ (no $g_1$) | critical in the scoping, $a^*=1.5$ here | Theorem 232: never, $p_n=O(\log n/n)$. The scoping does not charge the $d_1$-witness $(1,\{g_0\})$, which must miss an $E$ of at least $L$ points, a factor $a/n$. See section 8 |

**The tiers by class:**
- **(iii) growing** ($a^*>0$): 1,157 types, with $a^*$ from $\frac12$ to $4$. All of the plain, boundary and pool-LD tiers and 48 of the limit tier.
- **(ii) bounded** ($a^*=0$): none.
- **(i) decaying** ($a^*<0$): 16 types, all in one group: limit tier, $\theta^*=2$, $r$ of colour 1 with cuts $g_1{:}101$, $Q=\{B\}$. $r$ and the $B$-witness must both miss the $o(L)$ block $E$, which gives $L^{1.5-2}$. A semi-exact sum over $|E|=m$ (the scoping's exponent at $m$ times $L^{3/2}2^{-2m}$, $L$ up to 16,000) has slope $-0.50$, and $+0.50$ for the sibling group with one cut. All 16 are of the form
  $$(1,\{(0,\{g_0,d_1,e_0\}),(0,\{g_0,d_1\}),X^e,X,(1,\{g_0,e_0\}),B,\dots\}),$$
  where the dots are some of $(1,\{g_0,d_1,e_0\})$, $(1,\{g_0,d_1\})$, $(1,\{g_0,g_1,d_1,e_0\})$, $(1,\{g_0,g_1,d_1\})$. The script prints them.

**The $d_1$-witness gap (the υ₁ effect) does not move these classes.** 351 critical types contain the $d_1$-witness $(1,\{g_0\})$, which must miss $E$. Every one of them also has a critical regime with $E$ bounded, where that requirement costs $O(1)$. No type with $(1,\{g_0\})$ is critical only through an unbounded $E$.

## 5. Exact sums for the representatives

These are the union bounds of `depth3_g1_exact.py` (all $s$, $|E|\le3$, any $G$, $G$ not counted). The envelope uses 16 sizes per octave and $L=32$ to $1000$. They are upper bounds of the union-bound form, not of $a^*$.

| group (types) | regime used | union-bound form | exact: $F$; $a$ (free fit) | $\log_2$ sum at $n=\theta^*s2^s$, $s=30,120,500,1000$ |
|---|---|---|---|---|
| plain 4, $g_1{:}200$, $\{B\}$ (124) | $G\ge L$, $E=1$ | 2.5 | $-0.0004$; 2.65 | 11.4, 16.5, 21.7, 24.2 |
| plain 4, $g_0{:}100$, $\{B^e,B\}$ (62) | $G\ge L$, $E=1$ | 3.5 | $-0.0004$; 3.67 | 17.3, 24.4, 31.6, 35.1 |
| plain 4, $g_1{:}201$, $\{B^e\}$ (62) | $G\ge L$, $E=1$ | 2.5 | $-0.0004$; 2.65 | 11.8, 16.9, 22.1, 24.6 |
| plain 2, $g_1{:}201$, $\emptyset$ (42) | $G\ge L$, $E=0$ | 0.5 | $-0.0001$; 0.51 | 1.1, 2.1, 3.2, 3.7 |
| plain 2, $g_0{:}101$ and $g_1{:}101$, $\{B\}$ (22+22) | $G\ge L$ or $o(L)$, $E=0$ | 1.5 | $-0.0002$; 1.56 | 6.0, 9.0, 12.1, 13.6 |
| boundary 4, $g_1{:}200$, $\{B\}$ (12) | $G\ge L$, $E=1$ | 2.5 | $-0.0006$; 2.72 | 9.2, 14.6, 20.1, 22.8 |
| boundary 2, $g_1{:}200$, $\emptyset$ (10) | $G\ge L$, $E=1$ | 1.5 | $-0.0004$; 1.66 | 3.3, 6.7, 10.2, 11.8 |
| pool-LD, 3 to 6 special points | $G\ge L$, $E=0$, $\lambda=\frac12$ | 1.0, 2.0, 3.0, 4.0 | $-0.0006$ to $-0.0008$; 1.05 (fit with $F=0$), 2.05, 3.07, 4.08 | |
| plain 2, $\{B^e,B\}$, $E$ tilted (80; and the other "$E=\mu L$" groups) | needs $|E|$ of order $L$ | 2.5 | not applicable: the sum with $|E|\le3$ decays ($F\approx-0.095$) | |
| limit (64) | needs $|E|\to\infty$ | | not applicable (decays); with large $|E|$ the union over the $E$-sets overcounts and grows faster than any polylog | |

- Where the exact sum applies, its exponent is 0 to within $6\cdot10^{-4}$ and its polylogarithmic exponent is the union-bound form plus 0.05 to 0.2. This is the bias of the three-parameter fit: with $F$ fixed at 0 the excess is 0.00 to 0.10.
- For the plain groups whose dominant regime is "$G=0$, $E=\mu L$", the exact sum with $|E|\le3$ either decays (the regime needs $E$ of order $L$) or gives a larger $a$ (about $a^*+3$, the overcount by enumerated $E$-points). Neither is a test. Their $a^*$ rests on the identity of section 2, which makes the tilted $E$-block cost exactly $e^{-\lambda(1-x)}$ with no polylogarithmic factor.
- These sums are upper bounds. They confirm the bookkeeping (each special point $\theta s$, $D$ $s^{-1/2}$, each enumerated $E$-point $\theta s$, the pool-LD correction), not that the growth is real. Real growth needs a lower bound: a canonical valuation and a second moment, as in Theorem 213.

## 6. A parametrised theorem

The 1,157 growing types look like $T_2$, not like τ₂. So the right model is the chain of Theorems **209 / 213 / 214** ($T_2$: first moment, second moment at the critical sizes, an oscillating frame with 16 points), and for the boundary case 213's shift of the sizes. It is not the chain 228 / 229 / 230.

**Hypothesis (H), testable by the script per type.** There is a witness set $Q$ and a critical regime $R$ of tier plain or boundary with:
- $A_{\rm eff}=2^C$, $q_D=1$;
- in $R$, $E$ bounded, or $E$ a Poisson-tilted block of size $\mu L$ with $\mu<1$;
- in $R$, $G$ bounded, or $G$ inside a pool of mean $\theta^*qL$ with $\theta^*q\ge1$;
- every 2-type of $T$ either is the 2-type of a special point, or is forced or typical in a class of polynomially many successors of $r$, so that its positive requirement costs $O(1)$;
- no $d_1$-witness of $T$ lacks $e_0$ while $E$ is unbounded in $R$.

`type_tier` and `tier` in the script compute the first three conditions. The fourth is the scoping's forced-class check, and the fifth was checked above for all 1,173.

**Statement (shape).** Let $\tau$ satisfy (H) with $k$ special points and $\theta^*=1/A$. Then:
- (a) *(Structure and first moment.)* $p_n(\tau)\le\sum_s\binom ns2^{-s^2}\prod_{\text{specials}}(n2^{-\mathrm{cut}_D(p)\,s}c_p)\,(1-A2^{-s})^{n-O(s)}+o(1)$. In particular $p_n\to0$ outside $W=\bigcup_s\{n:|n2^{-s}/s-\theta^*|<c\sqrt{\ln s/s}\}$, a set of density 0, so $\neg\hat\tau\in ML^d$. This is Theorem 209's (b) and (c) with $g(x)=1+\ln x-x$ at $x=A\theta$; it needs the scoping's regime lemma.
- (b) *(Second moment.)* Along $n_s=\lceil\theta^*(1+\delta_s)s2^s\rceil$ ($\delta_s=0$ for plain, $\sqrt{2\ln s/s}$ for boundary), the number $Z$ of canonical configurations ($D$, $r$, the witnesses of $Q$, $G=$ the whole pool, $E$ determined) has $EZ\asymp s^{a^*}\to\infty$ and $EZ^2\le(1+o(1))(EZ)^2$. So $p_{n_s}\to1$ and $\neg\hat\tau\notin ML^{as}$.
- (c) *(Frames.)* The frame $\mathcal F_\tau$ read off the configuration has a partition with probability tending to 1 along $n_s$ and to 0 outside $W$, so it oscillates. Its points are:
  - $r$ and the witnesses;
  - small points for $D$ and for $G$ (as $q_a,u_a$ in $\mathcal F_2$);
  - big points indexed by their profile: colour, and arrows to $D$, $G$ and the special points.

  $\tau$ is then not a counterexample to the finite frame property.

**What each part needs in general.**
- (a) is the critical-regime specialisation of the scoping's upper bound. It inherits that bound's regime lemma (heuristic point 1 of the scoping), which the "never" theorem for the 11,422 types needs anyway.
- (b) is Theorem 213's Lemma 3 structure with more cases. Pairs of configurations are split by $|D\cap D'|=i$:
  - $i=0$: the $M(D)$ conditions are almost independent; the correction comes from points in $M(D)\cap M(D')$, about $\theta^2s^22^{-s}$;
  - $1\le i<s$: the ratio $\sum_i\binom si\binom{n}{s-i}2^{i^2}\cdots/\binom ns$, as in 213, with the $M$-sets sharing $2^{-(s-i)}$ of their points;
  - $i=s$: the same $D$, with $r$ and the witnesses partly shared. Each shared special point gives a factor $1/(\theta s)$ against the $n^{-\varepsilon}$ rarity of the witness events.

  With $a^*\ge\frac32$ for 948 of the 1,049 types, the margins are wider than in Theorem 213, where the first moment was $s^{1/4}$. The new work is uniformity over the cut patterns of up to six special points, plus a canonical valuation that gives $r$ exactly $\tau$ (the positive requirements, checked per type by a script on the exact 2-types, as in Theorems 223 to 227).
- (c) generalises Theorem 214 together with Theorem 224's read-off of frames from schemes. The profile classes number about $2^{k+2}$, so frames have tens to a few hundred points ($\mathcal F_2$ has 16). The partition lemma is 214's Lemma 2 for graphs with a planted partition. A blow-up test per frame goes in the script, as in `thm224_check.py` and `thm238_check.py`.
- For the finite frame property alone, (c) is enough, and (a) is not needed: a type realised by a frame that is not absent is harmless (Proposition 218).

**Coverage.**
- (H) as stated: plain 948 + boundary 101 = **1,049 types (89%)**.
- Pool-LD (60): extend (b) and (c) by the pool's large deviation, conditioned as $E$ was in Theorem 229 ($G$ is chosen, so the upper tail of the pool is what must be controlled). $a^*\in[1,4]$, so they still grow.
- Limit (64): a separate small theorem. Its first moment is a sum over $|E|=m$ around $\log_2L$, with costs $2^{-m\sum\mathrm{cut}_E}$:
  - the 48 growing types (as $L^{1/2}$ or $L^{3/2}$) need a second moment with blocks of size $\log L$;
  - the 16 decaying ones need only the first moment, a polylog-precise version of the scoping's bound in the spirit of Theorem 232. That gives new axioms of $ML^{as}$ outside $L$ (Theorem 225).

**Effort** (by the scale of earlier work):
- (b) with its per-type script is about the size of Theorem 223 (a realisation criterion over many types, with a second moment);
- (c) is about the size of Theorem 224 plus Theorem 214;
- (a) is small once the scoping's upper bound is a theorem.

That is two to three statements with scripts and independent referees, comparable to Theorems 223 and 224 together. Pool-LD and limit add one statement each.

## 7. Judgment

- **Settling the critical types looks realistic.** They are not 1,173 separate problems. They are five closely related variants of one configuration, $T_2$'s, with at most five extra special points, one exponent $g(x)=1+\ln x-x$, three values of $A$ and $\theta^*\in\{2,4\}$. In the model none of them has τ₂'s bounded first moment, which was what made Theorems 228 to 231 and 238 delicate: second moments of order 1, sign patterns, frames with up to 13,814 points. A parametrised 209/213/214 should cover 89% of them with first moments that grow like $s^{1/2}$ to $s^{5/2}$, which is easier than 213's $s^{1/4}$ ($T_2$'s shifted sizes).
- **The expected answers.**
  - About 1,157 types are realised along subsequences of sizes and not at almost all sizes. Their formulae $\neg\hat\tau$ are in $ML^d\setminus ML^{as}$, without limiting probability, and each needs an oscillating frame. Assuming the frames exist, they are not counterexamples to $ML^{as}=\Lambda$.
  - 16 types are never realised (first moment about $L^{-1/2}$): new axioms of $ML^{as}$ outside $L$, at a polylogarithmic rate.
- **What would be left after the parametrised theorem.**
  - The 60 pool-LD and 64 limit types: two smaller extensions.
  - The regime lemma of the scoping, shared with the never part.
  - The 7,162 open types, which are the business of the two-block realisation criterion, not of this one.
- **Risks.**
  - $a^*$ is a heuristic. The exact sums check the union-bound bookkeeping, not tightness. If the canonical valuation of (b) fails for some types (a positive requirement that costs more than $O(1)$, as the $d_1$-witness did for $\upsilon_1$), those types move to class (i). They do not move to (ii): no configuration here has an $E$ of order $L$ that special points must miss, which is the source of the $-1$ in τ₂.
  - The second moment for six special points has many overlap cases. A script that enumerates them (as `thm229_check.py` did for the correction terms) is advisable.
  - The window of the boundary tier needs 213's shift, and $T_2$ itself is in that tier.

## 8. Remarks on the existing files (not changed)

- **No error found** in `depth3-g1-upper-scoping.md`, `depth3_g1_upper.py`, `depth3-g1-exact-check.md` or `depth3_g1_exact.py`. The critical set is reproduced: every critical type has value exactly 0 also over all subsets of witnesses, and none has a negative value.
- **Two limitations that matter here but not for the scoping's verdicts:**
  1. The scoping excludes $d_1$-witnesses from $Q$, so the positive requirement "$r$ has a successor in $D$ of 2-type $(1,\{g_0\})$" is not charged. When $E$ has at least $L$ points this costs a factor $n$. That is why υ₁ comes out critical while Theorem 232 proves it never. Among the 1,173 it changes nothing (section 4), but a proof must charge it.
  2. In the regimes with a block of size $o(L)$ (`('a','inf',...)` and `('m','inf')`), the cuts of the special points from that block are not charged. They are subpolynomial, so no verdict changes, but they decide the polylogarithmic order: 16 types have $a^*<0$ only because of them.
- `depth3_g1_exact.py` is not a valid tool when $E$ must be unbounded. It enumerates the $E$-points while $G$ is not counted, so $E$ is not determined and the union over the $E$-sets overcounts; with $|E|$ up to $0.9s$ it grows faster than any polylog. Its report already restricts it to $|E|\le3$.

## 9. Not done

- No second moment and no frame was computed; $a^*$ is a model.
- No planted-configuration test of the canonical valuation (which would check the positive requirements of (H) on actual frames).
- No exact finite-$n$ sum for the regimes with $E$ of order $L$ or $o(L)$ that determines $E$ from $G$.
- The numbers here have not been rechecked by a second session.

## Referee check (27 December 2026)

*By a second AI session (Claude Opus 5.5), not reviewed by a person; its own scripts (a positive-requirement check, a feasibility search over all witness sets, a simulation), not kept in the repository.*
- **Correct and exact:** the closed form C − log₂A at θ* = 1/A in every critical regime (also with E = μL and with a tight pool), the s-th term with Theorem 209's exponent, and criticality iff A = 2^C: all inputs are dyadic, the largest |value| among the critical types is 4·10^{−16}, the nearest non-zero value among all types 0.0179. A = 2^C confirmed by hand for three groups.
- **The 16 "decaying" types: an artefact.** The model charges 2^{−|E|} ≈ 1/L for each special point cut off from the o(L) block E; but E is determined by G, which the valuation chooses, so E can be steered inside the non-successors of the special points. Worked by hand for the smallest of the 16: what remains after the critical cost is a domination problem at scale log s − log log s with superpolynomially many candidates; a randomised greedy search found such a configuration in 40 of 40 trials at s = 64, 128, 256, 512. So its first moment is about s^{1.5}, growing; the "semi-exact sum" of section 4 integrated the model's own assumption. The claim of 16 new axioms is withdrawn; the 48 other limit-tier types are also undercounted.
- **Positive requirements not checked.** Hypothesis (H) and the choice of tier test only that the forced classes produce 2-types inside T, not that every 2-type of T is produced. 435 of the 948 "plain" types are placed in the regime G = ∅, E = μL, which cannot produce one of their 2-types (for example colour-1 points that see D, which need g₁ and so a G or a special point); 124 violate (H)'s own last condition in the regime used. Every type still has some feasible critical regime, so none moves to "never"; re-tiered over feasible regimes: plain 852, boundary 101, limit 160, pool-LD 60; coverage by a parametrised 209/213/214 about 953 (coarse class model). The same feasibility check finds no feasible regime for υ₁ (consistent with Theorem 232) and puts T₂ in the boundary tier with a* = 1/2.
- **a* is not tight in either direction:** group 124 is s^{2.5}, not s^{1.5} (the exact sum's slope agrees); witnesses whose 2-type a large class already produces are cheap (affects 4 types strictly). a* is the union-bound order; a lower bound needs per-type analysis and a second moment.
- **What stands:** the critical types are variants of T₂'s configuration; every one has a feasible critical regime without a block E of order L, so "none is τ₂-like" holds in that narrow sense.
