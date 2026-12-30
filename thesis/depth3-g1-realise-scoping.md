# A two-block realisation criterion for the 3-types with $g_1$: a scoping (27 December 2026)

*By an AI session, not reviewed by a person. A heuristic computation, **not a proof**, and not yet refereed. The counts say which of the 7,162 types left open by the three-block upper bound ([depth3-g1-upper-scoping.md](depth3-g1-upper-scoping.md)) a realisation criterion with two large blocks would show realised, if its second moment can be proved in the form described in section 2. Script: [`scripts/depth3_g1_realise.py`](scripts/depth3_g1_realise.py) (standard library; about 1.5 minutes with 2 processes over all 65,761 normal forms; `--frames` adds the cluster-frame check and `--check239` runs Theorem 239's exact criterion on every passing type, together about 8 minutes more). It needs the two pickles written by `depth3_g1_upper.py` (`--cache`, `--upper`).*

*Added 27 December 2026:* **the levels "plain" and "refined" are now [Theorem 240](statements/240-a-two-block-realisation-criterion.md)**, by the single-stage second moment over overlap patterns that the referee below proposed (not by the two-stage route of section 2): 984 of the 7,162 types are realised by random frames and by frames that are not absent (the 619 plain, the 299 refined, and 66 that this scoping listed under "tail"). The tail levels (1,237 and 721 types left) are not covered; they need the decoupling lemma. The counts below are those of the scoping.

*Added 28 December 2026:* **the tail levels "tail" and "refined-tail" are now [Theorem 241](statements/241-the-two-block-criterion-with-a-pool-large-deviation.md)**: the pool made large by a large deviation paid in each configuration, with a decoupling lemma for two pools (conditioning on the shared pool points, Harris' inequality, log-concavity of binomial tails), so $p_n\to1$. All 1,237 + 721 types left at these levels pass, exactly this scoping's lists, and no other type; they are realised by random frames and by frames that are not absent (1,551 at all sizes). With Theorem 240 every type that this scoping would realise is now proved realised; left are its 4,220 types not realised at any level (3,743 of pattern (A), 477 of (B)). *Added later the same day:* [Theorem 242](statements/242-the-two-block-criterion-with-self-designation.md) extends the schemes by self-designation (a designated witness of 2-type $(0,\{g_0,e_0\})$ sees itself, so the auxiliary point $z$ is not needed) and realises 846 of the 3,741 types of pattern (A) below whose best scheme had every exponent $\le0$; 3,374 are left (2,897 of (A), 477 of (B)). *Added 29 December 2026:* [Theorem 243](statements/243-the-two-block-criterion-with-the-joint-pool-rate.md) charges a pair of overlapping configurations the joint large deviation of its two pools instead of the full tail of one and realises 652 more of pattern (A); 2,722 are left (2,245 of (A), 477 of (B)). [Theorem 244](statements/244-the-two-block-criterion-counted-in-two-stages.md) counts in two stages, the cheap inert witnesses chosen after the rest of the configuration (a first stage that contains $r$ and everything the forbidden events see, so not the two-stage count rejected below), and realises 903 more of pattern (A); 1,819 are left (1,342 of (A), 477 of (B)). [Theorem 245](statements/245-the-two-block-criterion-with-a-small-pool.md) takes the schemes of Theorems 240 and 242 to a small pool, $\theta q<1$, whose missing bulk points form one more forced class, so there is no pool tail ([depth3-small-pool-scoping.md](depth3-small-pool-scoping.md), family (i)), and realises 507 more of pattern (A), 433 at all sizes; 1,312 are left (835 of (A), 477 of (B)).

This is step (2) of the plan in [depth-three-types.md](depth-three-types.md) ("The types with $g_1$: a scoping"): a realisation criterion with two large blocks that generalises [Theorem 227](statements/227-colouring-the-points-that-the-independent-set-misses.md), aimed at pattern (A).

## 1. The criterion

Notation as in Theorems 223 and 227: $p=\frac12$, $n=\theta k2^k$, 1-types $g_0,g_1,d_1,e_0$, a 3-type $\tau=(c,T)$ in normal form, bit sets $\mathrm{seen}(A)=\{t(p):p\in A\}$ for a set $A$ of special points. Exponents are in bits per $k$ (so $n^{x}$ means $2^{xk}$ up to polynomial factors in $k$).

**Configuration** $Z=(S,P)$:

- $S$: an independent set of $k$ points, no arrow from $S$ to a special point of colour 1 (type $d_1$). $U(S)$: the points outside $Z$ that $S$ does not hit, about $\theta k$ of them. *Small points*: the points outside $Z$ without an arrow into $S$, about $\theta k$ of them.
- $P$: the special points: $r$ (colour $c$), one witness $w_\sigma$ for each $\sigma=(c_\sigma,X)$ in a witness set $W\subseteq T$, and optionally the auxiliary point $z$. The flags of a witness are read off $X$ as in Theorem 227: arrows into $S$ iff $d_1\in X$; *excluded* iff $g_1\notin X$; arrows to the designated points other than itself iff $e_0\in X$; no other arrows among $P$ except $r\to w_\sigma$. $z$ has colour 0, no arrows into $S$, is excluded, and $r$ does not see it. A special point is *designated* if it has colour 0, is excluded, has no arrows into $S$ and sees no special point of colour 1; the designated points are the only points of type $e_0$.
- The choices for $r$:
  - towards $S$: *none* (no arrow into $S$: one block of $k$ prescribed arrows); *partial*: $r$ sees exactly those points $s\in S$ whose profile $I$ (the colour-0 special points $s$ sees) gives a 2-type $(1,\{g_0\}\cup\mathrm{seen}(I))\in T$. This is a per-point event of probability $q_D=1-\frac12\Pr[\text{profile bad}]$, so it costs $-\log_2q_D$ blocks. It replaces the parameter $\delta$ of Theorem 227 and is never worse; or *in $S$*: $r$ is a point of $S$, possible when $c=1$ and $r$ sees no colour 1;
  - towards $U(S)$: *excluded* ($r$'s successors are kept out of $G$, Theorem 227's $x_r=1$), or *partial*: a successor $v$ of $r$ in $U(S)$ is put into $G$ iff its profile $A$ gives $(1,\{g_0,g_1,d_1\}\cup\mathrm{seen}(A))\in T$. Theorem 227's $x_r=0$ is the case where every profile is good;
  - a loop at $r$ (optional), which makes $r$ a successor of itself with its own 2-type $\rho$. Theorems 223 and 227 forbid loops at special points.

**Valuation.** True exactly on $S\cup G\cup P_1$, with
$$G=\{v\in U(S):\ \text{no excluded special point sees }v,\ \text{and if }r\to v\text{ then }v\text{'s profile is good}\}.$$
The other points of $U(S)$ have colour 0 and behave like bulk points. The *pool fraction* is $q=\Pr[v\in G\mid v\in U(S)]=2^{-e'}\cdot\rho_r$, where $e'$ is the number of excluded special points other than $r$, and $\rho_r=\frac12$ ($r$ excluded), $\frac{1+w_G}2$ ($r$ partial, with $w_G$ the probability of a good profile) or $1$ ($r$ in $S$). So $|G|\approx\theta qk$, and $G$ has more than $\log n$ points, so that everyone sees it, when $\theta q>1$.

**The 2-types among the successors of $r$** (the set $T_2(\Sigma)$):

- *bulk* (forced): $(0,\{g_0,g_1,d_1\}\cup\mathrm{seen}(A))$ for all $A$, that is $X$, and also $X^e$ if there is a designated point;
- *small points*: $(0,\{g_0,g_1\}\cup\mathrm{seen}(A))$ for the $A$ for which this 2-type lies in $T$. $r$ avoids the others, at the cost $\lambda=\frac12\Pr[\text{that 2-type}\notin T]$ per small point (Theorem 227's $\lambda$);
- *$G$-points* if $r$ is partial on $G$: the good $(1,\{g_0,g_1,d_1\}\cup\mathrm{seen}(A))$;
- *$S$-points* if $r$ is partial on $S$: the good $(1,\{g_0\}\cup\mathrm{seen}(I))$;
- the witnesses: $W$;
- $\rho$, if there is a loop at $r$.

**Costs.** $c_p$ is the number of blocks of $k$ prescribed arrows of the special point $p$:

- $c_r=[c=1]+(1$ if $r$ sees no point of $S$, $-\log_2q_D$ if $r$ is partial on $S)$;
- $c_w=[c_\sigma=1]+[d_1\notin X]$ for a witness;
- $c_z=1$.

The *excess* is $\sum_p\max(0,c_p-1)$; it generalises Theorem 223's $N_2$.

**First moment.** As in Theorem 223, $\log_2E[Y]=k\big(\log_2(e\theta)-\theta\lambda/\ln2+\sum_p(1-c_p)\big)+O(\log k)$. The cost $\lambda$ is charged once by the count of $S$; $G$ costs nothing, since it is defined from the arrows and not chosen.

**The criterion** (for a scheme $\Sigma$ = the choices above and $W$):

- (K1) $T_2(\Sigma)=T$, and the forced bulk types lie in $T$;
- (K2) one of these, at some $\theta$ (each maximised over $\theta$):
  - *plain*: $\theta q>1$ and $H=\log_2(e\theta)-\theta\lambda/\ln2-\text{excess}>0$, which is (K2) of Theorem 227 with fractional costs;
  - *tail*: $G$ exists only by a large deviation of the pool, $\theta q<1$, and $H-\tau(\theta q)>0$ with $\tau(x)=(\ln\frac1x-1+x)/\ln2$, the Poisson tail of the pool reaching $\log n$ (as in the regime P2b of the upper bound);
  - *refined* (and *refined-tail*): $H^*=\log_2(e\theta)+\min\big(0,\,a_r-\theta\lambda/\ln2\big)-\sum_{p\ne r}\max(0,c_p-1)\;[-\tau(\theta q)]>0$ with $a_r=1-c_r$. For fixed $S$ there are about $2^{k(a_r-\theta\lambda/\ln2)}$ good choices of $r$, so when $r$ is abundant (a colour-0 $r$ partial on $S$ has $a_r=1+\log_2q_D>0$), it absorbs the cost $\lambda$ that Theorems 223 and 227 charge in full. $H^*\ge H$.

The closed forms are those of the scoping: with tail, $\sup_\theta[\log_2(e\theta)-\theta\lambda/\ln2-\tau(\theta q)]=\log_2\frac1\lambda$ if $q\ge\lambda$ and $\log_2\frac{4q}{(\lambda+q)^2}$ if $q<\lambda$. Without tail the supremum is over $\theta>1/q$. Window of ratio $>2$: the type is realised along all $n$ (part (b) of Theorems 223 and 227); otherwise along $\lceil\theta k2^k\rceil$, which is enough for $\neg\hat\tau\notin ML^{as}$.

**Relation to Theorem 227.** Theorem 227 is the special case: $r$ none or partial on $S$ with every $S$-profile good ($q_D=1$); $r$ excluded or seeing all of $U(S)$; no loop; the plain level; and its $\delta\in\{\text{all},\text{none}\}$, which the partial-$S$ option dominates (cost $-\log_2q_D\le0.42$ instead of one block). The script finds every one of the 12,849 types of Theorem 227 at the plain level.

**Relation to Theorem 223.** In Theorem 223, $G$ is a chosen set of $h$ points with all its arrows to $G\cup P$ prescribed, so it costs $2^{-h^2}$. With $h\ge\log n$ that is unpayable, so the large block must be *defined* from $S$, not chosen; that is Theorem 227's idea, and the reason the second block lies in $U(S)$. Once $|G|>\log n$, every point sees $G$:

- the bit $b$ of Theorem 223's profiles is always 1;
- $E$ consists only of designated special points, so Theorem 223's e0-like profiles and its "witnesses that must miss $e_0$" become prescribed arrows to the designated points;
- $m_e$ and (H2) disappear.

Theorem 223's $\lambda$ restricted to $b=1$ is this $\lambda$. Theorem 226 exchanges the blocks the other way ($D$ bounded, $G$ critical), which is a different regime (the forced-only shapes of the scoping).

## 2. Second moment: what carries over and what is new

Write $Y$ for the number of configurations with the event $D_Z$, which consists of:

- (Y1) $S$ is independent and has no arrow to $P_1$;
- (Y2) the prescribed blocks;
- (Y3) the per-point events of $r$ on $S$ (probability $q_D$ each; arrows $r\to s$, $s\to P_0$);
- (Y4) the arrows among $P$, the loop included;
- (Y5) no small point is forbidden (probability $q_0=2^{-k}\lambda$ each).

$G$ is a function of the arrows and enters only Lemma 2.

- **Plain: Theorem 223's Lemma 1 carries over almost verbatim** (as it did for Theorem 227). The ratio $R(Z,Z')$ is bounded by overlap $i=|S'\cap Z|$ and the set $Q$ of roles of $Z'$ whose points lie in $Z$. The only new items:
  - (Y3) for shared points of $S$ when $r'=r$ adds a factor $q_D^{-i}\le2^i$, which is harmless in the small-overlap range and is the fractional cost $c_r$ in the large-overlap range;
  - so the large overlaps give $n^{\sum_{\rho\in Q}(c_\rho-1)}/(Me^{-u\lambda})\le n^{\text{excess}}/(Me^{-u\lambda})$, and the condition is $H>0$;
  - the loop is one arrow.

  Lemma 2 is Theorem 227's, with (W1) for $G$: a non-small point's pattern is uniform given $D_Z$, so $|G|$ is binomial with mean $\theta qk$, and $\theta q>1$ makes every point other than the excluded special points see $G$. The new structural facts are that $r$'s successors in $G$ and in $S$ have exactly the good profiles, and that each good profile class has $\Theta(k)$ points. **Effort: low; this is Theorem 227 with fractional costs.**
- **Tail: one new lemma.** $D_Z$ now contains the global event $|G|\ge\log n+2\log\log n$, of probability $2^{-k\tau(\theta q)+o(k)}$. (The margin above $\log n$ makes the points that miss $G$ disappear.)
  - Large overlaps: drop the tail event of $Z'$. The bound picks up $1/\pi_{\rm tail}$, which is exactly what $E[Y]$ lost, so the condition is $H-\tau>0$.
  - Small overlaps ($i\le k-2\log k$): needs a *decoupling lemma*. The two pools share an expected $u q^22^{-(k-i)}=o(1)$ points, and conditional on the shared part $C$ the two tails are independent binomial tails. Each shared point tilts them by at most $1/(\theta q)$, so the joint tail is the product times $E[(\theta q)^{-2|C|}]=1+o(1)$.
  - Lemma 2 in the tilted law: the class sizes are a multinomial conditioned on the total, still $\Theta(k)$ each.

  **Effort: moderate; new but standard.**
- **Refined: a two-stage second moment, new relative to Theorems 223 and 227.** Count $Y_S$ = the independent sets $S$ (with the rare special points, those with $c_p>1$) for which a good $r$ and the abundant witnesses exist.
  - *Stage 1, given $S$:* the events of different candidates $r$ use disjoint arrows ($r\to v$, $v\to r$ for small $v$, $r\leftrightarrow S$). So the number of good $r$ is binomial given $S$, with mean $2^{k(a_r-\theta\lambda/\ln2)+o(k)}$ uniformly over the typical $S$ ($|{\rm small}(S)|\le(1+\varepsilon)\theta k$). If that mean tends to infinity, a good $r$ exists with probability $1-o(1)$, and so do the witnesses with $c_w\le1$.
  - *Stage 2:* the second moment of $Y_S$ is Lemma 1 without $\lambda$ and without $r$. The factor $e^{u\lambda2^{-(k-i)}}$ of the large overlaps is replaced by $1/P(\exists r\mid S)=1+o(1)$. The condition is $H^*>0$.
  - Lemma 2 must hold for some good $r$: the expected number of good $r$ that violate it is a $2^{-\Theta(k)}$ fraction.

  **Effort: moderate.** It also shows that (H3) of Theorem 223 and (K2) of Theorem 227 are conservative when $r$ has colour 0 and arrows into $S$; those types are realised already, so this changes no count there.
- **What does not work: a joint abundance of all special points.** The estimate $J=\log_2(e\theta)+\min(0,\sum_p(1-c_p)-\theta\lambda/\ln2)$ lets every cheap witness absorb $\lambda$ too. It passes 170 types that Theorem 220 proves never realised, and 1,773 heuristic or proved (Theorem 239) never types. So it is **not** a valid criterion: the witnesses' multiplicity cannot be used against $\lambda$ in general, and the script keeps $J$ only as this negative control. The upper bound of the scoping counts exactly these multiplicities ($n$ per witness), which is why it stays positive on many types that this criterion cannot realise.

## 3. Results

**Consistency** (over all 65,761 normal forms):

- *Theorem 227:* all 12,849 types pass at the plain level, as they must.
- *Never types:* none of the never types of Theorems 220 (3,840), 221 (2,048) or 236 (8,192), none of the 11,422 heuristic never types of the scoping (which contain the 11,086 of Theorem 239), and none of the 1,173 critical types passes at any of the four levels.
- *Theorem 239, exact:* run on all 19,788 passing types, it declares none never.
- *Upper bound:* for every passing unclassified type, the value $H$ (or $H^*$) is at most the scoping's upper bound.
- *Theorems 223 and 226* (realised in other regimes): 5,838 of 12,227 and 15,345 of 32,816 pass too. This is not required; the others lie outside the configuration ($G$ bounded, or $D$ bounded).
- *Cluster frames:* for every passing unclassified type, and for 300 random types of Theorem 227, whose scheme has at most 5 witnesses (2,476 of them; 766 skipped), the finite frame with one point per class (as in the check of Theorem 223; $X\to Y$ meaning "every point of $X$ has a successor in $Y$") realises exactly $\tau$ at $r$. There were no exceptions. This checks the bookkeeping of the 2-types by a second route; it is not independent of the structural claims (Lemma 2), which it builds in.

**The 7,162 open types**, by pattern and by the regime class of the scoping (R1: positive only with two large blocks; R2: only $|G|\ge L$ or $|E|\ge L$; R3: only $|E|\ge L$ with $G$ bounded; R4: also small blocks):

| | total | plain | tail | refined | refined-tail | not realised here |
|---|---|---|---|---|---|---|
| (A), R1 | 4,577 | 539 | 976 | 287 | 565 | 2,210 |
| (A), R2 | 420 | 35 | 147 | 1 | 73 | 164 |
| (A), R3 | 26 | 0 | 0 | 0 | 0 | 26 |
| (A), R4 | 1,662 | 45 | 180 | 11 | 83 | 1,343 |
| (B), R3 | 477 | 0 | 0 | 0 | 0 | 477 |
| **total** | **7,162** | **619** | **1,303** | **299** | **721** | **4,220** |

- **Passing: 2,942 of 7,162 (41%)**: 1,922 with Theorem 223's second moment (plain and tail), 1,020 more with the two-stage one. In R1, the class aimed at, 2,367 of 4,577 (52%).
- **Margins** (bits per $k$):

  | level | types | min | median | below 0.05 | below 0.1 | window ratio $>2$ (all $n$) |
  |---|---|---|---|---|---|---|
  | plain | 619 | 0.0105 | 0.142 | 275 | 279 | 68 |
  | tail | 1,303 | 0.044 | 0.356 | 8 | 231 | 1,033 |
  | refined | 299 | 0.0105 | 0.519 | 42 | 44 | 71 |
  | refined-tail | 721 | 0.0055 | 0.322 | 25 | 87 | 596 |

  The plain margins pile up at exactly $0.0105$ because they come from closed forms like $\log_2(e\theta)-\theta\lambda/\ln2$ at $\theta=1/q=16/3$, $\lambda=\frac12$: $1+\ln\frac{16}3-\frac83>0$ iff $\frac{16}3>e^{5/3}=5.2945$. They are positive exactly, but a theorem must decide them in rational arithmetic, as `thm239_check.py` does.
- **Which ingredients matter** (rerunning on the 7,162 with one option switched off):
  - without $r$ partial on $G$: 1,995 pass instead of 2,942 (plain falls from 619 to 160, tail from 1,303 to 1,052);
  - without $r$ partial on $S$: 1,335 pass (all at plain or tail; the refined levels need it);
  - without the loop at $r$: 2,882;
  - without $r$ in $S$: unchanged.

  The most common best schemes are tail with $r$ partial on $G$ and excess 1 or 2 (402), and plain with partial $G$ as the only new option (310).
- **Not realised here: 4,220.**
  - 479 have no closing scheme. 477 are all of pattern (B): $X\notin T$, so the bulk must see a point of type $e_0$, and that needs $|E|\ge L$, which this configuration does not have. The other 2 are of pattern (A).
  - 3,741 close but have every exponent $\le0$. Their best schemes need many witnesses (median 5), most of them excluded (the pool $q$ is $1/16$ to $1/64$) or of colour 1 without arrows into $S$ (an excess of 1 to 3).
  - On all 3,741 the scoping's upper bound, even with the same witnesses, stays positive, because it multiplies by $n$ for each witness. So for these neither side decides.

## 4. Frames

**Yes, Theorem 224's read-off extends**, by the route of Theorem 227(c). The frame has:

- the special points, $r$ with its loop if there is one;
- the $S$-parts $S_{I,b}$ (profile $I$, $b=[r\to s]$, $b=1$ only for good $I$);
- the classes $G_{A,b}$ ($b=1$ only for good $A$);
- the small classes $N_{A,b}$ ($b=1$ only if the small 2-type is in $T$);
- bulk clusters $V_{K,A,b,M}$, sorted by the $S$-parts $K$ they see, the special points $A$ they see, the arrow from $r$, and the set $M$ of the classes $N$ and $G$ they miss.

All classes have $\Theta(k)$ points, so the proof of Theorem 224 (partition lemma, genericity over the class weights, (P6)) applies as in 227(c). The new random requirements are the same in kind: the $O(k)$ points of $G$, of the classes $N$, and the special points that are not excluded must see each class $G_{A,b}$. Two remarks:

- In the tail regime the class sizes are those of the tilted (conditioned) law, still $\Theta(k)$.
- In the refined regime the frame is read off from one configuration $(S,r,\dots)$, so nothing changes. The two-stage count only has to produce, with probability tending to 1, a configuration for which the partition events (P1) to (P6) hold, and these fail with probability $2^{-\Theta(k)}$ per configuration.

The cluster frames above are the special case with one point per class and $M=\emptyset$; that they realise $\tau$ at $r$ is the type computation of part (b). So **every type realised by the criterion would also be realised by a finite frame that is not absent** (along $\lceil\theta k2^k\rceil$, generic $\theta$), and none of the 2,942 is a counterexample to the finite frame property.

## 5. Judgment

- **What it would settle.**
  - **619** at once, with a proof that is Theorem 227 with fractional costs (plain);
  - **1,303** more with a pool large deviation (tail; one decoupling lemma);
  - **1,020** more with a two-stage second moment (refined; one new lemma, which also simplifies the bookkeeping).

  Together 2,942 of the 7,162 open types, all of pattern (A), each with a frame that is not absent (section 4). The unclassified total would fall from 8,673 to about 5,730.
- **What is left.**
  - The 477 of pattern (B), which need a large $E$ ($|E|\ge L$, $G$ bounded): Theorem 223 with $\theta m_e>1$ is the starting point, and its (H1) is what fails.
  - 3,743 of pattern (A): 2,210 of R1, 164 of R2, 26 of R3, 1,343 of R4.
    - For R4 a broader Theorem 223 (small blocks, other witness choices) is the natural tool.
    - For the rest the gap is between the upper bound, which multiplies by $n$ per witness, and this criterion, which can use the abundance only of $r$. The negative control $J$ shows that "every cheap witness absorbs $\lambda$" is false in general. So either a sharper upper bound (the S-level first moment, charging each witness at most "it exists") proves many of them never realised, or a finer joint second moment over $(r,\text{witnesses})$ realises some. That is the next question, and it should be scoped before anything is proved.
  - The 1,173 critical types and the 336 uncovered heuristic nevers, as before.
- **Effort for a theorem.**
  - (i) The plain level as a theorem (call it the two-block criterion): statement, proof adapting Theorem 227 Lemma 1/2 and 227(c), a check script with exact rational margins (the 275 margins at $0.0105$ make this necessary), and an independent referee. About one session plus one referee session.
  - (ii) The tail level: the decoupling lemma, half a session to a session plus a referee.
  - (iii) The refined level: the two-stage second moment, about a session plus a referee.

  Doing (i) to (iii) as one theorem with three parts is realistic in 3 to 4 sessions including referees, at the level of Theorems 223, 227 and 239.
- **Caveats.**
  - The witness search is greedy, as in Theorem 227's script: every missing 2-type becomes a witness, and the options are $r$ none/partial/in $S$, excluded/partial on $G$, $z$, loop. Other witness choices or an "excluded witness pays $2^{-|G|}$" option might pass more.
  - $E$ is bounded (designated points only).
  - The level "refined" rests on a lemma that is not written out.
  - The counts are by one AI session and have not been rechecked by a second.

## Check

*Run of 27 December 2026:* `python3 scripts/depth3_g1_realise.py --frames --check239`, with the pickles of the scoping (`depth3_g1_upper.py`) in the scratch directory of that day; all numbers above are from its output. The per-type results are written next to those pickles (`depth3_g1_realise_results.pkl`, not kept in the repository). Not yet checked by a second session.

## Referee check (27 December 2026)

*By a second AI session (Claude Opus 5.5) with its own implementation, not reviewed by a person; still a heuristic, not a proof.* **No verdict changes; the proof plan for the refined levels must change.**
- **Recount:** an independent implementation from the text (profiles enumerated as explicit subsets of special points) agrees on all 7,162 open types (values to 10^{−5}); controls rerun: no type proved or heuristically never realised, no critical type passes (36,518 types); all 12,849 of Theorem 227 pass; Theorem 239's exact check declares none of the 2,942 never. The configuration was checked by hand at each level, and G is well defined from S, the special points and r's arrows.
- **The two-stage plan for "refined" (1,020 types) does not work:** the supremum of H* is always reached where a good r is rare for each S, so "a good r exists given S" fails there; the rate for a typical S is larger than the averaged one; and the tail cannot be charged at the level of S. **A correct route:** Theorem 223's single-stage Lemma 1 on (S, W, r) jointly, crediting the fractional cost of r when the pair shares r, and with the sharpened correlation λ₂(Q) and a factor ρ_D(Q) when it does not; every one of the 1,020 passes (smallest margin 0.0055 bits per k; for 71 the margin is lower than reported, by up to 0.086). This is why the refined level is valid and the rejected joint absorption is not: different r have nearly independent forbidden events, while different witnesses with the same r share them.
- **Plain and tail:** a correlation term was missing (r ≠ r′ with shared colour-0 special points entering the profiles on S); with it the margins of 2 plain types drop by up to 0.152, none fails.
- **The tail lemma** (the riskiest step) must give (1+o(1))π² for small overlaps, by conditioning on the shared part of the pools (empty with probability 1 − o(1)) and a Poisson coupling.
- **Frames:** the read-off of Theorem 224 by the route of 227(c) is plausible at every level; for the tail level the total weight of G is pinned and genericity must be argued separately.
- 326 of the 2,942 have a margin below 0.02 bits per k: a theorem needs exact arithmetic. Suggested order: plain (619), then refined by the sharpened Lemma 1, then the tail levels with the decoupling lemma.
