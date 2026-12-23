# Theorem 232: Three more types without $g_1$: one never realised (a new axiom of $ML^{as}$ outside $L$), two not realised at almost all sizes

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. The method of [Theorem 228](228-three-types-with-a-bounded-first-moment.md), extended to the types in which $r$ has successors in $D$, in $E$ and in the bulk. Not reviewed by a person. [Index and notation](README.md).*

Let $p=\frac12$, logarithms to base 2, types as in [Proposition 219](219-the-three-types-with-one-variable.md), and $A=(0,\{g_0,d_1,e_0\})$. Among the 25,016 normal forms left unclassified after Theorem 227, exactly nine mention no 1-type $g_1$ in any 2-type: the three types of Theorem 228 and six more. This theorem settles three of the six:

$$\upsilon_1=(0,\{A,(0,\{g_0\}),(1,\{g_0\})\}),$$
$$\upsilon_2=(0,\{A,(0,\{g_0,e_0\}),(0,\{g_0\}),(1,\{g_0\})\}),$$
$$\upsilon_3=(0,\{A,(0,\{g_0\}),(1,\{g_0,e_0\}),(1,\{g_0\})\}).$$

Theorem 220 leaves all three open. As in Theorem 228:
- $D$ is the set of the points of colour 1, and $E$ the set of the points outside $D$ with no arrow into $D$;
- $T$ is the rest;
- $H$ is the event that every two points are joined by a path of length 2;
- $e''_{k,m}=e^{\tau_2''}_{k,m}$ is the first-moment term of Theorem 228(b) for $\tau_2''$;
- $\beta_m=1-2^{-m-1}$, $u=n2^{-k}$ and $a=n2^{-m}$.

**Theorem 232.** (a) *(Structure.)* Suppose that on a frame in $H$ a point $r$ has one of the types $\upsilon_i$ under some valuation. Then $D\ne\emptyset$ has no arrow inside it. Moreover $r$ has the colour 0, and there are points $y_C\in D$ and $y_B\in E$ with $r\to y_C$, $r\to y_B$, neither of which has an arrow into $E$; in particular $r\notin D\cup E$. Every successor of $r$ in $T$ has an arrow into $E$. In addition:
- for $\upsilon_1$, every successor of $r$ in $D$ and every successor of $r$ in $E$ has no arrow into $E$;
- for $\upsilon_2$, every successor of $r$ in $D$ has no arrow into $E$;
- for $\upsilon_3$, every successor of $r$ in $E$ has no arrow into $E$.

(b) *(First moment.)* $p_n(\upsilon_i)\le n^2(3/4)^{n-2}+\sum_{k\ge1,m\ge1}e^{\upsilon_i}_{k,m}$, where, with $h=\frac12(1+2^{-m})$,

$$e^{\upsilon_i}_{k,m}=\binom nk\,k\,(n-k)(n-k-1)\,2^{-k^2-k-2}\,4^{-m}\binom{n-k-2}{m-1}2^{-k(m-1)}(1-2^{-k})^{n-k-1-m}\beta_m^{\,n-k-1-m}\cdot\eta_i,$$

with $\eta_1=h^{k-1}h^{m-1}$, $\eta_2=h^{k-1}$ and $\eta_3=h^{m-1}$.

(c) *(Comparison.)* With $c_{k,m}=(1-2^{-k})^{-1}\beta_m^{-1}\le4$:

$$e^{\upsilon_1}_{k,m}\le c_{k,m}\,a2^{-k}(1+2^{-m})^{k-1}e''_{k,m},\quad e^{\upsilon_2}_{k,m}\le c_{k,m}\,\frac u2(1+2^{-m})^{\max(0,k-m)}e''_{k,m},\quad e^{\upsilon_3}_{k,m}\le c_{k,m}\,\frac a2e''_{k,m}.$$

(d) *(Consequences.)*
1. $p_n(\upsilon_1)=O(\log n/n)$. So $\neg\hat\upsilon_1\in ML^{as}$, and every finite frame with a central point on which some point has the type $\upsilon_1$ is absent. $\upsilon_1$ occurs on simple frames of every size from 6 non-central points on ([Theorem 225](225-l-at-depth-three-with-one-variable.md); it is neither a kernel nor a complete type). So $\neg\hat\upsilon_1\notin L=ML^r\oplus\kappa$: it is an axiom of $ML^{as}$ at depth 3 with one variable that is not in the logic of Conjecture 4.5.
2. $\sum_{k,m}e^{\upsilon_3}_{k,m}$ is bounded, and tends to 0 outside the set $W$ of Theorem 228.
3. $\sum_{k,m}e^{\upsilon_2}_{k,m}$ tends to 0 outside the set $W_8=\bigcup_k\{n:|n2^{-k}/k-2|<8\sqrt{\ln k/k}\}$, which has density 0 (the set $W$ of [Theorem 209](209-a-critical-type.md), with $\delta_k=8\sqrt{\ln k/k}$; here called $W_8$).

So $\neg\hat\upsilon_2,\neg\hat\upsilon_3\in ML^d$, and $\neg\hat\upsilon_3\in ML^{as}_A$ along $\lceil2\sqrt2\,k2^k\rceil$. The same holds for $\neg\hat\upsilon_2$ with the sizes $\lceil2.8\,k2^k\rceil$ of Theorem 209. No frame that realises $\upsilon_2$ or $\upsilon_3$ is present.

## Proof of (a)

On $H$, as in Theorem 228(a):
- every point has one of the 1-types $g_0,d_1,e_0$;
- the points of colour 1 form the independent set $D$ of the points of type $d_1$;
- the points of type $e_0$ are those of $E$;
- the points of $T$ have the type $g_0$.

$r$ has the colour 0. It has a successor $y_C$ of 2-type $(1,\{g_0\})$, which has the colour 1, so $y_C\in D$; and $y_C$ sees only $g_0$, so it has no arrow into $E$. Since $r\to y_C\in D$, $r\notin E$.

$r$ also has a successor $y_B$ of 2-type $(0,\{g_0\})$. It sees only $g_0$, so it has no arrow into $D$ or $E$; hence $y_B\in E$.

A successor of $r$ in $T$ has the colour 0 and sees $d_1$. Its 2-type is therefore $A$, so it sees $e_0$.

A successor in $D$ has a 2-type $(1,S)$ with $S\subseteq\{g_0,e_0\}$; $S=\{g_0\}$ iff it has no arrow into $E$. A successor in $E$ has a 2-type $(0,S)$ with $S\subseteq\{g_0,e_0\}$, likewise. The allowed 2-types of each type give the listed conditions:
- in $\upsilon_1$, $(1,\{g_0,e_0\})$ and $(0,\{g_0,e_0\})$ are both missing;
- in $\upsilon_2$, only $(1,\{g_0,e_0\})$ is missing;
- in $\upsilon_3$, only $(0,\{g_0,e_0\})$ is missing.

**Q.E.D.**

## Proof of (b)

Count quadruples $(D,r,y_C,y_B)$: there are $\binom nk\,k\,(n-k)(n-k-1)$ of them.
- *The patterns.* No arrows inside $D$ ($2^{-k^2}$); no arrow from $y_B$ into $D$ ($2^{-k}$). Each of the other $n-k-2$ points outside $D$ lies in $E$ with probability $2^{-k}$, independently, and $|E|=m$ including $y_B$.
- *Given the patterns, the remaining conditions:*
  - $r\to y_C$ and $r\to y_B$: $2^{-2}$;
  - $y_C$ and $y_B$ have no arrow into $E$: $4^{-m}$;
  - each $d\in D\setminus\{y_C\}$, for $\upsilon_1,\upsilon_2$: $r\not\to d$ or no arrow into $E$, probability $h$;
  - each $v\in E\setminus\{y_B\}$, for $\upsilon_1,\upsilon_3$: likewise, probability $h$;
  - each $v\in T\setminus\{r\}$: $r\not\to v$ or an arrow into $E$, probability $\beta_m$.

These concern different arrows. The conditions at $r$ itself, and the existence of successors of the 2-types $(0,\{g_0,e_0\})$ and $(1,\{g_0,e_0\})$, are dropped, which gives an upper bound. **Q.E.D.**

## Proof of (c)

$e''_{k,m}=\binom nk\,k(n-k)\,2^{-k^2-k-1}2^{-m}h^{m-1}\binom{n-k-1}{m-1}2^{-k(m-1)}(1-2^{-k})^{n-k-m}\beta_m^{\,n-k-m}$. Dividing,

$$\frac{e^{\upsilon_i}_{k,m}}{e''_{k,m}}=\frac{(n-k-1)\,2^{-1-m}\,\eta_i}{h^{m-1}}\cdot\frac{\binom{n-k-2}{m-1}}{\binom{n-k-1}{m-1}}\cdot c_{k,m}.$$

The ratio of the binomials is at most 1, and $(n-k-1)2^{-1-m}\le a/2$. So:
- for $\upsilon_3$, $\eta_3/h^{m-1}=1$;
- for $\upsilon_1$, $\eta_1/h^{m-1}=h^{k-1}=2^{-(k-1)}(1+2^{-m})^{k-1}$;
- for $\upsilon_2$, $\eta_2/h^{m-1}=2^{m-k}(1+2^{-m})^{k-m}$, and $\frac a2\,2^{m-k}=\frac u2$.

Finally $c_{k,m}\le(1-\frac12)^{-1}(1-\frac14)^{-1}<4$. **Q.E.D.**

## Proof of (d)

Use the proof of Theorem 228(c) for $\tau_2''$, with its Steps 1 to 4 and its estimate (E), $e''_{k,m}\le C\theta^{-1}e^{2kg(\theta)}\theta^{\,j-k}a^2e^{-a/4}/\sqrt{kj}$. Here $g(\theta)=1+\ln\frac\theta2-\frac\theta2$, $\theta=u/k$ and $j=m-1$.

*$\upsilon_3$.* The extra factor is $a/2\le a$. In the range of (E) it turns $a^2e^{-a/4}$ into $a^3e^{-a/4}$, whose sum over the geometric sequence of values of $a$ is still bounded. Steps 2 and 3 are unaffected, since there $a\le n$ against bounds of order $e^{-(\log n)^3/4}$ and $e^{-0.86k}$ with $\sum_m$ already geometric. In Step 1, which drops the factor $\beta_m$, the generating-function bound with the factor $a=n2^{-m}$ becomes
$$\sum_m n\binom Nj(2^{-k}/8)^j(1-2^{-k})^{N-j}\le n\,e^{-7N2^{-k}/8}.$$
So the terms with $k<\frac12\log n$ or $\theta\ge3.5$ still tend to 0 (at $\theta\approx3.5$ only as $n\cdot k^4e^{-0.81k}=n^{-0.17+o(1)}$). Hence the sum is bounded, and it tends to 0 outside $W$, exactly as for $\tau_2''$.

*$\upsilon_2$.* The extra factor is $\frac u2(1+2^{-m})^{\max(0,k-m)}$. For $m\ge\log n-3\log\log n$ the second factor is $1+o(1)$; for smaller $m$ it is handled as for $\upsilon_1$ below (by $\beta_m$ for $m<\log k$, and it is at most $e$ otherwise). In the range of (E), $u\le3.5k$, and the bound (2) of Theorem 228 becomes
$$\sum_me^{\upsilon_2}_{k,m}\le C\,u\,e^{2kg(\theta)}k^{\log\theta-1}\le C\,k^{\log\theta}e^{2kg(\theta)}.$$
For $|\theta-2|\ge8\sqrt{\ln k/k}$ and $1.5\le\theta<3.5$, $2kg(\theta)\le-128\ln k/24.5<-5.2\ln k$, so the bound is at most $Ck^{1.81-5.2}\to0$. For $\frac12\le\theta<1.5$ it decays exponentially. In Step 1 the factor $u=\theta k$ is absorbed by the generating function: the bound becomes $C\,k^2u^{k+2}(1+u)e^{-3u/4}/k!\le Ck^5\theta^3e^{-0.37k}$, which still tends to 0 for $\theta\ge3.5$. In Step 3, $u\le n$ against $k^4e^{-0.86k}=n^{-1.24+o(1)}$, and Step 2 is superpolynomially small. $W_8$ has density 0 (Theorem 209). For the sizes $\lceil2.8\,k2^k\rceil$: $g(2.8)<-0.063$ and $g(1.4)<-0.056$.

*$\upsilon_1$.* The extra factor is $a2^{-k}(1+2^{-m})^{k-1}$.
- *Main range.* In the range of (E) (Step 4), $(1+2^{-m})^{k-1}\le e$ and $2^{-k}=\theta k/n$. So, as for $\upsilon_3$, $\sum_me^{\upsilon_1}_{k,m}\le C\,\theta k\,e^{2kg(\theta)}k^{\log\theta-1}/n$. By the "Bounded" step of Theorem 228, $k^{\log\theta-1}e^{2kg(\theta)}\le C$ uniformly for $\frac12\le\theta<3.5$, so over the at most three such $k$ this is $O(k/n)=O(\log n/n)$.
- *$\theta<\frac12$.* The bound decays like $e^{-1.27k}$ times $k^{O(\log\log k)}$, which is $n^{-1.83+o(1)}$.
- *Step 2.* The bound is $n^5e^{-(\log n)^3/4}$.
- *Step 3.* Here $m\ge j+1>2k$, so $a2^{-k}=n2^{-m-k}\le n2^{-3k}=O((\log n)^3/n^2)$ and $(1+2^{-m})^{k-1}\le e$. The terms are therefore $O(k^4e^{-0.86k}(\log n)^3/n^2)=o(1/n)$. For $m>\sqrt n$ the bound $n^{-\sqrt n/3}$, times $a\le n$, is negligible.
- *Step 1.* Use the generating function as for $\upsilon_3$, with the extra $2^{-k}$, and $(1+2^{-m})^{k-1}\beta_m^{\,n-k-1-m}\le1$ for $m<\log k$ (as for $\tau_2'$ in Theorem 228). This gives at most $C\,k\,u^{k+2}e^{-7u/8}/k!$ (one factor $u$ from $w=ku$, one from $a2^{-k}=u2^{-m}$). For $\theta\ge3.5$ this is at most $Ck^3\theta^2e^{-k(7\theta/8-1-\ln\theta)}\le Ck^3\theta^2e^{-0.81k}$, which at the largest such $k$ ($k\ge\log n-\log\log n-3$) is $n^{-1.17+o(1)}$; the terms with smaller $k$ decrease geometrically, since $\theta$ more than doubles when $k$ drops by 1, so their sum is $o(1/n)$. For $k<\frac12\log n$, $u\ge\sqrt n$ and the terms are $e^{-\Omega(\sqrt n)}$.
- *$k\ge\log n+1$.* Here $n\ge3k+m+1$ may fail, so use $a2^{-k}(1+2^{-m})^{k-1}=a\,h^{k-1}/2\le a/2$ with $h=\frac12(1+2^{-m})\le\frac34$. The generating function gives $\sum_m\le C\,n\,k\,u^{k+1}/k!\le Ck/k!$, and the sum over $k\ge\log n$ is $n^{-\omega(1)}$.

Altogether $p_n(\upsilon_1)=O(\log n/n)+o(1/n)=O(\log n/n)$, of the order of the peaks (numerically $n\sum e^{\upsilon_1}\approx0.7\log n$ there).

*The logics.* This is as in Theorem 228(d): a frame validates $\neg\hat\upsilon$ iff no point has the type $\upsilon$, and partitions preserve types. For $\upsilon_1$, $p_n\to0$ gives $\neg\hat\upsilon_1\in ML^{as}$, and a frame realising $\upsilon_1$ has partition probability at most $p_n\to0$, so it is absent. **Q.E.D.**

## Remarks

- **Why $\upsilon_1$ is never realised.** It combines the requirements of $\tau_2'$ and $\tau_2''$. Like $\tau_2'$, it needs a successor $y_C\in D$ that misses $E$, while all other successors of $r$ in $D$ must miss $E$; so $r$ must miss almost all of $D$, a cost of $2^{-k}$. Like $\tau_2''$, it needs a successor $y_B\in E$ that misses $E$, while all its other successors in $E$ must miss $E$, a cost of $2^{-m}$. With $r$ outside $E$ there is no compensating choice: the first moment is that of $\tau_2''$ times $a2^{-k}$, of order $\log n/n$. Numerically its largest value over a period is $2^{-35.4}$, $2^{-153}$ and $2^{-631}$ near $n=2^{40}$, $2^{160}$ and $2^{640}$.
- **$\upsilon_2$ and $\upsilon_3$.**
  - $\upsilon_3$ frees the successors of $r$ in $D$, which removes the cost $2^{-k}$ but keeps the witness $y_C$. Its first moment behaves like that of $\tau_2$: the largest value over a period is $2^{-2.35}$ near $2^{40}$ and $2^{-2.19}$ near $2^{640}$.
  - $\upsilon_2$ frees the successors of $r$ in $E$. Its first moment grows like $k$ in the window: the largest value over a period is $2^{2.7}$ near $2^{40}$ and $2^{7.1}$ near $2^{640}$. That is the regime of $T_2$ (Theorems 209 and 213).
  - Presumably $\upsilon_3$ behaves like $\tau_2$ (Theorems 229 and 230), and $\upsilon_2$ like $T_2$, realised with probability tending to 1 along a sequence of sizes. [Theorem 235](235-the-last-three-types-without-g1-are-realised.md) shows both realisation statements (probability at least $0.0143$ for $\upsilon_3$ and tending to 1 for $\upsilon_2$ along $\lceil2k2^k\rceil$); frames are still missing. (*Added 11 December 2026:* frames that are not absent: [Theorem 238](238-frames-for-the-last-three-types-without-g1.md).)
- **The other three types without $g_1$**:
  - $(0,\{A,(0,\{g_0\}),(1,\{g_0,e_0\})\})$;
  - $(0,\{A,(1,\{g_0,e_0\}),(1,\{g_0\})\})$;
  - $(0,\{A,(0,\{g_0,e_0\}),(0,\{g_0\}),(1,\{g_0,e_0\}),(1,\{g_0\})\})$.

  In each the cost of order $2^{-k}$ on the successors of $r$ in $D$ disappears without a compensating witness. So the first moment is larger by a factor of order $2^k$, with exponent $2k\,g(\theta)+k\ln2$, which is positive for $\theta$ between about $0.77$ and $4.1$, a range wider than a factor 2. For the first two this is right: [Theorem 233](233-two-types-without-g1-realised-at-all-sizes.md) shows that they are realised with probability tending to 1 at all sizes. For the third it is misleading: there the first moment over $(D,r,y_C,y_B)$ is large only because, given $D$, $y_C$ and $y_B$, about $n/4$ points can serve as $r$; counted without $r$ it behaves like the first moment of $T_2$ (see the remarks of Theorem 233). An earlier version of this remark said that all three are presumably realised at all sizes.

## Check

- [`scripts/thm232_check.py`](../scripts/thm232_check.py) (standard library, about 10 seconds).
  - (a) by brute force, for every valuation and every point of one of the three types. This covers all frames with 3 and 4 points and 24,000 random frames with 5 and 6 points; 7,683 of them lie in $H$ (916, 115 and 38 occurrences).
  - The exact sums of (b) for $n$ from $2^{40}$ to $2^{640}$.
  - The inequalities of (c), exactly in rational arithmetic for $n=40,100,300$ and all $k\le8$, $1\le m\le11$ (largest ratio $0.99$). In floating point they hold for $n$ up to $2^{640}$, up to rounding of order $10^{-7}$ in the logarithm.
- The count of nine: a scratch run of the classification of `depth3_table.py` restricted to the 43 normal forms without $g_1$ leaves exactly these nine unclassified, all open for Theorem 220. (Normal forms exchange the colours only when a 1-type sees colour 1 alone, so a type without $g_1$ up to the exchange of colours is one without $g_0$ in normal form; there is one such normal form, $(0,\{(0,\{e_0\})\})$, a no-$D$ type of a different kind.)
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with corrections (made): in (d) for $\upsilon_1$, Step 1 has the factor $u^{k+2}$ and gives $o(1/n)$, not a bound smaller than every power of $n$; the range $k\ge\log n+1$ added; Step 3 rewritten ($m>2k$, so $a2^{-k}=O((\log n)^3/n^2)$); the bound sharpened to $O(\log n/n)$ by the uniform bound of Theorem 228; for $\upsilon_2$, the factor $u$ in Step 1 absorbed by the generating function instead of the wrong remark about $u\le n$; the name $W_8$ explained; "with a central point" in (d)1; script labels and the case $m=1$. The referee rederived (b) and checked it against an exhaustive enumeration of all frames with 4 and 5 points (27 cases, exact), checked (a) and (c) by hand, and confirmed $\upsilon_1\notin L$ from Theorem 225. Its run of the count of nine failed; the count above was made afterwards in the main session.
- *Corrected 12 December 2026, from chapter 14 of the monograph and its referee (AI sessions):* the bound from the "Bounded" step of Theorem 228 is $k^{\log\theta-1}e^{2kg(\theta)}\le C$ (it said $k^{\log\theta}$, which fails at $\theta=2$); with the factor $\theta k/n$ this gives $O(\log n/n)$ as stated. The count of unclassified types was 25,016 after Theorem 227 (it said 25,013 after Theorem 231).
- *Lean: verified (a), (b), (d) (21 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S232.S232a₁`–`S232a₃`, `S232b₁`–`S232b₃`, `S232d₁_MLas`, `S232d₁_absent`, `S232d₂_MLd`, `S232d₃_MLd` (`Maths/Statements/S232.lean`, `Maths/Random/S232*.lean`), at p = 1/2, the limit only; the sums are bounded directly, without the comparison (c); (a) and (b) do not use A ∈ T. **Not verified:** (c), the rate O(log n/n), ¬υ̂₁ ∉ L. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: a corollary of Theorem 225 (23 December 2026)*, `Modal.S225Cor` (`Maths/Statements/S225Cor.lean`): ¬υ̂₁ ∈ ML^as \ L at p = 1/2 (`S225Cor_ups1`); the formulae of υ₂, υ₃ are in ML^d and not in L (`S225Cor_ups2`, `S225Cor_ups3`). By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
