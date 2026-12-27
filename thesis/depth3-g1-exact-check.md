# An exact first moment at finite n for the step P2b of the three-block upper bound (27 December 2026)

*By an AI session, not reviewed by a person. A numerical check of [depth3-g1-upper-scoping.md](depth3-g1-upper-scoping.md), as its referee suggested ("an exact first moment at finite n, like the sum of Theorem 215, for a few of the slowest types decided with |G| ≥ L"). Not a proof of any verdict. Script: [`scripts/depth3_g1_exact.py`](scripts/depth3_g1_exact.py) (standard library; the seven test types in about a minute, `--check` in about 15 seconds).*

**Verdict.** For every test type the exact finite-n sum decays (or grows) like $n^{F}$ with $F$ equal to the scoping's P2b value to within $5\cdot10^{-4}$ bits (within $10^{-4}$ for the fits over $L\ge256$), and on a coarser grid all 538 types that P2b declares never with a value above $-0.1$ agree to within $9\cdot10^{-4}$ bits (section 4). There is no systematic offset. No verdict moves: even an offset of 0.01 bits would move none (the slowest never type has $-0.0179$). The check concerns the regime of the step P2b ($E$ bounded, any $G$); the regime lemma (heuristic point 1 of the scoping) is not tested.

## 1. What is summed, and why it is not an overcount

Notation as in the scoping and in Theorems 220 and 221: $p=\frac12$, $L=\log_2n$, a 3-type $\tau=(c,T)$ in normal form with $r$ not of type $d_1$, a witness set $Q$. Under the valuation of a realisation, $D$ = the points of type $d_1$ ($s$ points), $E$ = the non-special points of type $e_0$ ($m$ points), $G$ = the non-special points of type $g_1$. The *enumerated* points $X$ are $r$, one witness $w_\sigma$ for each $\sigma\in Q$, and the $m$ points of $E$. The bound is for realisations with $m\le3$; $D$ and $E$ are enumerated as sets, $G$ is not.

**Structure lemma** (the necessary conditions used; all are exact consequences of "$r$ has the type $\tau$", with allowed$(w_\sigma)=S_\sigma$, allowed$(r)=\{t(\sigma):\sigma\in T\}$, allowed$(e)=\{g_0,e_0\}$):

- (S0) every 1-type that occurs in $\tau$ has a point (Theorem 221, fact (1)); used for $e_0$: if $e_0$ occurs, some point of $X$ has the 1-type $e_0$.
- (S1) no arrow inside $D$; none from $D$ to a point of colour 1 of $X$; none from $x\in X$ into $D$ unless $d_1\in$ allowed$(x)$.
- (S2) inside $X$: $x\to y$ is absent if the 1-type of $y$ is not allowed for $x$; $r\to w_\sigma$ is present; $r\not\to r$ unless $\rho\in T$; each $e\in E$ seen by $r$ has its 2-type $(0,\{g_0\}\cup\{e_0\text{ if it sees an }e_0\text{-point of }X\})$ in $T$.
- (S3) each point of $D$ seen by $r$ has its 2-type $(1,\{g_0\}\cup\{e_0\text{ if it sees an }e_0\text{-point of }X\})$ in $T$ (the factor $q_D$).
- (S4) every other point $v$ is of colour 0 and type $g_0$, or in $G$. Its profile is: hit by $D$; sees $D$; $r\to v$; the set $Y$ of the 1-types of the points of $X$ it sees; and whether a point of $X$ that cannot see $g_1$ has an arrow to it. From the profile alone it is classified:
  - *pool0*: may be in $G$;
  - *pool1*: may be in $G$ only if it misses $G$ ($r\to v$ and only the 2-type without $g_1$ is in $T$);
  - *need*: of colour 0 and must have an arrow into $G$. These are the successors of $r$ that see $D$ and whose 2-type needs $g_1$, and the points of $M(D)$ that see no special point of colour 1 (a colour-0 point that sees no colour 1 is of type $e_0$, so it would be in $E$);
  - *bad*: neither option is possible. For example a successor of $r$ in $M(D)$ whose 2-type, which contains $g_1$, is not in $T$;
  - *free*: otherwise.

  The exact 2-types are those of the scoping.
- (S5) $G\subseteq$ pool0 $\cup$ pool1, and $G_1=G\cap$ pool1 has no arrow inside it and none into $G_0=G\cap$ pool0.

**The existence of $G$, without counting it.** Every need point has an arrow into $G\subseteq\mathrm{Pool}_0(G_1)\cup G_1$, where $\mathrm{Pool}_0(G_1)$ is the set of the pool0 points that $G_1$ does not hit. So the event is contained in a union over $G_1$ only, and $G_0$ is not a choice. Given the profiles, the arrows inside $G_1$, from $G_1$ to pool0, and from the need points to the pools are distinct fair coins. With $\varphi,\pi_0,\pi_1,\zeta$ the probabilities of bad, pool0, pool1 and need for one point, and $n'=n-s-|X|$:

$$\Pr(\cdots)\le\sum_{j\ge0}\binom{n'}{j}\pi_1^j2^{-j^2}\sum_{K\ge0}\binom{n'-j}{K}a_j^K\big(1-\varphi-a_j-\zeta2^{-(K+j)}\big)^{n'-j-K},\qquad a_j=\pi_02^{-j}.$$

Here $K$ is the number of surviving pool0 points, with its exact binomial law; this is the finite-$n$ form of the scoping's Chernoff tail. The full sum is over $s$ and $m\le3$ of

$$\binom ns(n-s)_k\binom{n-s-k}m\,2^{-(s^2+s\cdot\mathrm{cut}+\text{prescribed arrows in }X)}\,q_D^s\,q_E^m\times(\text{the above}),$$

with no asymptotic approximation: binomial coefficients and probabilities in log space, as in `frame215_expected.py`. Every $G$ size is included, so the critical sizes $|G|\approx L-\log L$ are summed rather than taken as a limit. So is the step "M(D) sees $G$ up to $O(1)$ points" (heuristic point 2 of the scoping): the points of $M(D)$ that miss $G$ are exactly the $m$ enumerated $E$-points, or need points that fail.

*Rigour.* The sum is an upper bound for the probability of a realisation with these witnesses and $|E|\le3$, up to an additive $n2^{-n}$ (a point without successors, which the classification does not allow for). Three things are numerical: floating point; $s$ restricted to $[L-\log_2L-14,\,L+6]$, outside which the terms are tiny; and terms whose cheap upper bound is $e^{-60}$ below the largest are added as that bound. Where it is not tight: positive requirements, such as each witness seeing every 1-type of its 2-type, are dropped, and the requirement that a pool0 point in $G$ see $G$ is dropped.

*Counting $G_0$ instead* (option `--count`: the first moment over the valuations) gives positive exponents: $+0.32$ for T1, $+0.58$ for T3 and $+1.00$ for T5. That is the overcount by the subsets of the pool that the scoping avoided; paying only the existence of $G$ is essential.

## 2. Checks of the script

- **Structure lemma and classification** (`--check`, part 1): 32,438 random cases on random frames with 7 to 12 points, each with a random valuation, a point $r$ whose 3-type is in scope, and a random witness set. In every case (S1) to (S5) hold for the actual $D$, $E$ and $G$: no bad point, every need point sees $G$, $G$ lies in the pools, and pool1 points of $G$ miss $G$. No violations.
- **The per-configuration formula** (part 2): Monte Carlo with 30,000 frames each, for T1 to T5, $m=0,1$, $(n,s)=(14,2),(16,3)$. These are 20 comparisons of the formula with the mean of $[\text{no bad point}]\cdot\#\{G_1\}$, with the prescribed arrows imposed. All agree within $2.1$ standard errors, for example 0.1661 against 0.1661±0.0021 and 0.0505 against 0.0490±0.0013.
- **Per $m$**: the exact slopes for a single $m$ reproduce the scoping's P2b value for that $m$:
  - T1: $-1.0050,-2.0018,-3.0012$ against $-1.0050,-2.0013,-3.0003$ for $m=1,2,3$;
  - T2: $-0.2397,-0.7007$ against $-0.2398,-0.7007$ for $m=2,3$;
  - T5: $-0.6442,-1.3398$ against $-0.6439,-1.3399$ for $m=2,3$.

  $m=4$ continues the decrease ($-4.01$, $-1.38$, $-3.00$, $-2.18$ for T1, T2, T3, T5).

## 3. The test types

$X=(0,\{g_0,g_1,d_1\})$, $X^e=(0,\{g_0,g_1,d_1,e_0\})$, $Z^e=(0,\{g_0,d_1,e_0\})$. The value classes are those of the 538 never types within 0.1 of zero: $-0.018$ (8 types), $-0.030$ (266), $-0.046$ (9), $-0.059$ (207), $-0.072$ (18), $-0.079$ (3), $-0.088$ (3), $-0.097$ (24), $-0.101$ (6); and $-0.170$ has 309 types. In the table:

- per point the probabilities are in units of $2^{-s}$ for bad, pool0 and pool1, and absolute for need;
- "cut" is $\sum$cut$_D$ over the special points, $k$ their number;
- $m^*$ is the number of $E$-points of the dominant configuration.

| | type | scoping | $k$, cut | $m^*$ | $q_D$ | bad | pool0 | pool1 | need |
|---|---|---|---|---|---|---|---|---|---|
| T1 | $(0,\{X^e,Z^e,X,(0,\{g_0,e_0\}),(0,\{g_0\}),(1,\{g_0,d_1\}),(1,\{g_0\})\})$ | never $-0.0179$ | 4, 3 | 0 | 5/8 | 1/2 | 1/16 | 1/128 | 1/16 |
| T2 | $(0,\{X^e,Z^e,X,(1,\{g_0,g_1,d_1,e_0\}),(1,\{g_0,g_1,e_0\})\})$ | never $-0.0297$ | 3, 4 | 1 | 1 | 1/2 | 3/8 | 0 | 1/16 |
| T3 | $(1,\{X^e,X,(1,\{g_0,d_1\}),(1,\{g_0\})\})$ | never $-0.0589$ | 2, 2 | 1 | 3/4 | 1/2 | 1/8 | 1/64 | 1/8 |
| T4 | $(0,\{X^e,X,(0,\{g_0,e_0\}),(0,\{g_0\}),(1,\{g_0,d_1,e_0\}),(1,\{g_0,g_1,d_1\})\})$ | never $-0.0970$ | 4, 4 | 0 | 1 | 1/2 | 5/64 | 3/128 | 1/4 |
| T5 | $(0,\{X^e,X,(1,\{g_0,g_1,e_0\})\})$ | never $-0.1699$ | 2, 3 | 1 | 1 | 1/2 | 1/4 | 0 | 1/4 |
| C1 | $(0,\{X^e,Z^e,X,(0,\{g_0,e_0\}),(0,\{g_0,g_1\}),(1,\{g_0,g_1,e_0\}),(1,\{g_0,g_1\})\})$ | critical $0$ | 3, 5 | 1 | 1 | 1/4 | 1/4 | 0 | 1/16 |
| C2 | $(1,\{X^e,X,(0,\{g_0,e_0\}),(0,\{g_0,g_1\}),(0,\{g_0\}),(1,\{g_0,g_1,d_1,e_0\}),(1,\{g_0,g_1,d_1\})\})$ | open $0.3561$; realised (Theorem 227) | 3, 3 | 0 | 1 | 3/8 | 1/4 | 0 | 1/4 |

Witness sets (the scoping's best):

- T1: $(1,\{g_0,d_1\}),(0,\{g_0,e_0\}),(0,\{g_0\})$;
- T2: $(1,\{g_0,g_1,d_1,e_0\}),(1,\{g_0,g_1,e_0\})$;
- T3: $(1,\{g_0,d_1\})$;
- T4: $(1,\{g_0,d_1,e_0\}),(0,\{g_0,e_0\}),(0,\{g_0\})$;
- T5: $(1,\{g_0,g_1,e_0\})$;
- C1: $(1,\{g_0,g_1,e_0\}),(1,\{g_0,g_1\})$;
- C2: $(0,\{g_0,e_0\}),(0,\{g_0\})$.

T1 to T5 are the slowest types of the classes $-0.018$, $-0.030$, $-0.059$, $-0.097$ and $-0.170$. C1 is a P2b-decided critical type. C2 is realised by Theorem 227 and has P2b as its largest regime.

**The structure in brief**, for T1, which the others vary. The successors of $r$ in $M(D)$ have a 2-type with $g_1$ and without $d_1$, and none is in $T$. So $r$ sees no point of $M(D)$ outside $E$ (bad $=\frac12$, the scoping's $p_M$). The bulk successors of $r$ that see none of $w_1,w_2,w_3$ have $(0,\{g_0,d_1\})\notin T$, so they must see $G$ (need $=\frac1{16}$), and therefore $G$ needs about $L$ points. $G$ lies among the points of $N(D)$ that $w_1,w_2,w_3$ do not hit (pool0 $=\frac1{16}$, the scoping's $q$). Points that $r$ sees qualify only with the 2-type $(1,\{g_0,d_1\})$, so they must miss $G$ (pool1), which halves the pool for each such point in $G$ and contributes nothing at the exponent. The scoping's $F(\theta)=\log_2(e\theta)+\log_2\frac58+1-\frac{\theta}{2\ln2}-\frac{1}{\ln2}\big(\ln\frac{16}{\theta}-1+\frac{\theta}{16}\big)$ has its maximum $-0.0179$ at $\theta=3.556$. The exact sum is dominated by $\theta\approx3.56$ at $L=1000$ (3.80 at $L=32$).

**Results** (log₂ of the sum; the envelope is the maximum over 32 values of $n$ in $[2^L,2^{L+1})$, since $s$ is an integer and $\theta$ jumps by factors of 2; the fit is $\log_2(\text{sum})=FL+a\log_2L+b$ on the envelope):

| | P2b value (this $Q$) | exact $F$, $L\in[32,1000]$ | exact $F$, $L\ge256$ | polylog $a$ | envelope at $L=32,128,512,1000$ | below 1 from |
|---|---|---|---|---|---|---|
| T1 | $-0.0179$ | $-0.0180$ | $-0.0179$ | 0.9 | 3.5, 3.6, −1.5, −9.5 | $L\approx449$ (max $2^{3.8}$ at $L\approx65$) |
| T2 | $-0.0297$ | $-0.0302$ | $-0.0298$ | 2.9 | 11.3, 14.7, 9.2, −2.5 | $L\approx1000$ (max $2^{14.7}$ at $L\approx128$) |
| T3 | $-0.0589$ | $-0.0592$ | $-0.0590$ | 0.8 | −2.0, −6.0, −27.0, −55.1 | everywhere ($L\ge32$) |
| T4 | $-0.0970$ | $-0.0972$ | $-0.0970$ | 1.3 | −1.0, −7.7, −42.4, −88.5 | everywhere ($L\ge32$) |
| T5 | $-0.1699$ | $-0.1703$ | $-0.1698$ | 1.6 | 1.0, −11.7, −73.6, −154.9 | $L\approx49$ |
| C1 | $0$ (critical) | $-0.0004$ | $-0.0002$ | 3.6 | 16.3, 23.6, 30.8, 34.2 | not in range (grows like $L^{3.6}$) |
| C2 | $0.3561$ (realised) | $0.3554$ | $0.3562$ | 1.3 | 14.1, 51.5, 191.1, 366.2 | never (grows like $n^{0.356}$) |

- The sums for T1 and T2 first grow and then decrease, because of the polylogarithmic prefactors: $a\approx0.9$ and $2.9$. T3, T4 and T5 decrease from the start. The local slopes approach $F$ slowly: for T2 they are $+0.08$ at $L\approx40$, $-0.015$ at $L\approx290$ and $-0.025$ at $L\approx950$. The three-parameter fit, however, is stable to $\pm0.0005$.
- Within one octave of $n$ the sum varies by a large factor: for T1 at $L=1000$ it is between $2^{-175}$ and $2^{-9.5}$. So the bound is far smaller than the envelope at most $n$.
- The critical control C1 has $F=0$ to within $4\cdot10^{-4}$ with a growing polylogarithmic factor, as a critical type should. The realised control C2 has $F=0.356$, which is the scoping's value and consistent with realisation.

## 4. All the fragile types

`--batch` ran the same computation (grid $L=128,\dots,1000$, 8 values of $n$ per octave) for all 538 types that P2b declares never with a value above $-0.1$, each with the scoping's best $Q$ (about 10 minutes in two processes, `--part 0/2` and `1/2`).

- All 538 are computed; none has $r$ of type $d_1$.
- The exact slope minus the P2b value for the same $Q$ lies between $-0.0009$ and $+0.0009$. The extremes are the class $-0.072$ (exact $-0.0730$) and the class $-0.030$ (exact $-0.0288$; $-0.0298$ on the finer grid of section 3). So the spread comes from the coarser grid and the fit, not from the model.
- Every exact slope is negative. The largest is $-0.0174$, for P2b $-0.0179$.

## 5. Verdict, and what is not tested

- **The P2b values are confirmed**, to within $5\cdot10^{-4}$ bits on the test types and $9\cdot10^{-4}$ on all 538 fragile ones (coarser grid). This covers four points:
  - the Poisson/Chernoff tail for the pool, now an exact binomial law of $K$, with need points of every $G$ size;
  - "M(D) sees $G$ up to $O(1)$ points", now exact with the $E$-points enumerated;
  - the $r$-successors in $G$ that must miss $G$, which the scoping excludes from the pool;
  - the factors $q_D$ and the special-point counts.

  The polylogarithmic prefactors are $L^{0.8}$ to $L^{3}$ for the never types. A systematic error of 0.1 to 0.2 bits, the referee's risk (3), does not occur in this regime. The number of never verdicts an offset $\delta$ would move is 0 for $\delta\le0.01$, 8 for $0.02$, 274 for $0.03$, 283 for $0.05$ and 538 for $0.1$. The observed offset is below $0.001$.
- **Not tested:**
  - the regime lemma: realisations with $|E|\ge4$ (in particular $|E|$ of order $L$), sizes between regimes for $E$, and other witness sets. The sum is for one $Q$ and $|E|\le3$, and its values per $m$ fall by about 0.2 to 1 bit per extra $E$-point for these types;
  - the scoping's forced-only shapes;
  - types with $r$ of type $d_1$, which this script does not handle.

  Nor is the computation a proof: it is a union bound evaluated numerically for $L\le1000$, and for T1 and T2 the bound is above 1 for $L$ below about 450 and 1000.
- **An existing file:** no error found in the scoping file or in `depth3_g1_upper.py`.
