# Theorem 217: A second type that random frames do not realise, with a short proof; Conjecture 4.5 fails by a wider margin

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: parts (a), (c), (d) every p; (b) and (e) p = 1/2. A witness for [Theorem 216](216-conjecture-4-5-fails.md) that does not need the delicate estimate of [Theorem 215](215-a-type-that-random-frames-do-not-realise.md). [Index and notation](README.md).*

Let $p=\frac12$; a random frame $\mathcal G$ has $n$ points and each of the $n^2$ arrows independently with probability $\frac12$. Logarithms are to base 2. Types are for a valuation of one variable (colour $1$ where it is true): the 1-types $g_0,g_1$ (colour $0$ or $1$, sees both colours), $d_1$ (colour $1$, sees only colour $0$), $e_0$ (colour $0$, sees only colour $0$); 2-types and 3-types as in [Proposition 206](206-one-variable-depth-three.md). Put

$$A^e=(0,\{g_0,g_1,d_1,e_0\}),\qquad B=(1,\{g_0,g_1\}),\qquad C'=(0,\{g_0\}),\qquad\tau^\dagger=(1,\{A^e,B,C'\}).$$

$\varphi^\dagger$ is the formula of depth 3 with one variable that holds at a point iff it does not have the type $\tau^\dagger$. $L$, $\Lambda$ and $\kappa$ are as in Theorems 215 and 216.

**The frames $\mathcal R_k$** ($k\ge0$). Points: the central point $x$; $q$, $z$, $d$, $r$; and $w_1,\dots,w_k$. Arrows among the non-central points: $q\to q$; $d\to z$; $r\to q$ and $r\to z$; $w_1\to r$ and $w_i\to w_{i-1}$ for $i\ge2$. No others. $\mathcal R_k$ has $k+5$ points.

**Theorem 217.** (a) *(Structure.)* Let a point $r$ have the type $\tau^\dagger$ in a model on a frame and let $D$ be the set of the points of type $d_1$. Then $D\ne\emptyset$, $r\notin D$, and

- (b1) there is no arrow inside $D$, none between $r$ and $D$ in either direction, and $r\not\to r$;
- (b2) $r$ has a successor of 2-type $B$, and every such successor $q$ has $q\ne r$, $q\notin D$ and no arrow between $q$ and $D$ in either direction;
- (b3) for every such $q$, every successor $v\notin D$ of $r$ satisfies one of: $v$ has an arrow into $D$; or there is no arrow between $v$ and $D$ in either direction; or $v$ has no arrow to $r$, none to $q$ and none into $D$.

(b) *(Random frames.)* The probability that $\mathcal G$ has a valuation and a point of type $\tau^\dagger$ is at most

$$\sum_{s\ge1}\binom ns(n-s)(n-s-1)\,2^{-s^2-4s-2}\Big(1-\tfrac38\,2^{-s}(1-2^{-s})\Big)^{n-s-2},$$

and this tends to $0$; it is at most $n^{-\log(3/2)+o(1)}=n^{-0.58+o(1)}$.

(c) *(The frames.)* In $\mathcal R_k$ the point $r$ has the type $\tau^\dagger$ under the valuation true at all non-central points except $z$. $\mathcal R_k$ has no kernel.

(d) *(Images.)* The only congruences of $\mathcal R_k$ are the one with a single block and the one whose blocks are single points. So the p-morphic images of $\mathcal R_k$ are $\mathcal R_k$ and the frame with one point and a loop.

(e) *(Consequences.)* $\varphi^\dagger\in ML^{as}$ at $p=\frac12$, and $\varphi^\dagger\notin ML^r\oplus\{\chi_{\mathcal F}:\mathcal F\in\mathfrak F\}$ for every finite set $\mathfrak F$ of finite frames none of which is the frame with one point and a loop (for every $p$). So $\varphi^\dagger\in ML^{as}\setminus L$: Conjecture 4.5 of Goranko (2020) fails at $p=\frac12$, as in Theorem 216, now on the basis of the first-moment bound (b) alone. Also $\varphi^\dagger\notin ML^r\oplus\kappa$, and every finite frame with a central point that realises $\tau^\dagger$ is absent.

## Proof of (a)

A point of type $d_1$ has the colour $1$ and only successors of colour $0$: no arrow inside $D$, none from $D$ to a point of colour $1$. $r$ has the colour $1$. It has a successor $q$ of 2-type $B$, of colour $1$; so $r$ is not of type $d_1$, $r\notin D$, and $D$ has no arrow to $r$ or to $q$. All successors of $q$ have the types $g_0,g_1$, so $q$ has no arrow into $D$; and $q$ sees a point of colour $1$, so $q\notin D$. A successor of $r$ in $D$ would have the colour $1$ and only successors of colour $0$; its 2-type would have the colour $1$ and not contain $g_1$, so it is none of $A^e,B,C'$: $r$ has no arrow into $D$. $r$ has a successor $y$ of 2-type $C'$: colour $0$, at least one successor, all successors of type $g_0$, hence of colour $0$; so $y$ has the 1-type $e_0$. If $r\to r$, the 2-type of $r$ would be one of the three and have the colour $1$, hence $B$; but $r$ sees $y$, of type $e_0$. So $r\not\to r$, and $q\ne r$. $r$ has a successor of 2-type $A^e$, which sees a point of type $d_1$: $D\ne\emptyset$. This is (b1), (b2).

(b3): let $v\notin D$ be a successor of $r$. If its 2-type is $A^e$, it has an arrow into $D$. If it is $B$: $v$ has the colour $1$, so $D$ has no arrow to $v$, and $v$ sees only points of the types $g_0,g_1$, so it has no arrow into $D$. If it is $C'$: all successors of $v$ have the colour $0$, and $r$, $q$ and the points of $D$ have the colour $1$. **Q.E.D.**

## Proof of (b)

**The first moment.** For a set $D$ of $s\ge1$ points and two different points $r,q\notin D$ let $F(D,r,q)$ be the event: no arrow inside $D$ ($s^2$ arrows); none between $r$ and $D$, none between $q$ and $D$ ($4s$); $r\to q$; $r\not\to r$; and no point $v\notin D\cup\{r,q\}$ is *bad*, where $v$ is bad if $r\to v$, $v$ has no arrow into $D$, $v$ receives an arrow from $D$, and $v$ has an arrow to $r$ or to $q$. By (a), if $\tau^\dagger$ is realised, $F(D,r,q)$ holds for some triple: a successor $v$ of $r$ outside $D\cup\{r,q\}$ that is bad violates all three alternatives of (b3). "$v$ is bad" concerns the arrows $r\to v$, the $s$ arrows from $v$ into $D$, the $s$ arrows from $D$ to $v$, and $v\to r$, $v\to q$, and has the probability $\frac12\cdot2^{-s}(1-2^{-s})\cdot\frac34$; these arrows are different for different $v$ and are not among the $s^2+4s+2$ prescribed ones. So $P(F(D,r,q))=2^{-s^2-4s-2}(1-\frac382^{-s}(1-2^{-s}))^{n-s-2}$, and the union bound over the $\binom ns(n-s)(n-s-1)$ triples is the sum $\sum_sE_s$ of the statement.

**The estimate.** Put $u=n2^{-s}$, $\theta=u/s$.

*$s<\frac12\log n$.* $E_s\le n^{s+2}\exp(-(n-s-2)\frac3{16}2^{-s})\le n^{\log n}e^{-\sqrt n/6}$ for large $n$; fewer than $\log n$ terms.

*$s\ge\frac12\log n$.* $\binom ns2^{-s^2}\le u^s/s!\le(e\theta)^s/\sqrt{2\pi s}$; $(n-s)(n-s-1)2^{-4s-2}\le\frac14u^22^{-2s}$; and the last factor is at most $\exp(-\frac38(n-s-2)2^{-s}(1-2^{-s}))\le e\cdot e^{-3u/8}$, as $u2^{-s}=n4^{-s}\le1$ and $(s+2)2^{-s}\le\frac32$. So

$$E_s\le\frac e{4\sqrt{2\pi}}\,\theta^2s^{3/2}\,e^{s\,h(\theta)},\qquad h(\theta)=1+\ln\theta-2\ln2-\tfrac38\theta .$$

$h$ is concave with its maximum at $\theta=\frac83$, where $h=\ln\frac23<-0.405$. For $\theta\le16$: $E_s\le70\,s^{3/2}(2/3)^s$, and these $s$ are at least $s_0:=\log n-\log\log n-4$ ($2^s\ge n/(16s)$); their sum is $O(s_0^{3/2}(2/3)^{s_0})\to0$. For $\theta>16$: $h(\theta)\le h(16)-\frac5{16}(\theta-16)\le-\theta/5$, so $E_s\le\theta^2s^{3/2}e^{-u/5}\le e^{-u/10}$ for large $n$ ($u\ge16s\ge8\log n$); as $s$ decreases by one, $u$ at least doubles, so these terms sum to $o(1)$. The rate: $(2/3)^{s_0}=2^{-\log(3/2)s_0}=n^{-\log(3/2)+o(1)}$. **Q.E.D.**

## Proof of (c), (d), (e)

**(c)** Under the valuation, $x$ and $z$ have the colour $0$ and the other points the colour $1$. $z$ sees only $x$: type $e_0$. $x$ sees both colours: $g_0$. $d$ sees $x$ and $z$: $d_1$. $q$ sees $x$ and $q$; $r$ sees $x$, $q$, $z$; $w_1$ sees $x$, $r$; $w_i$ sees $x$, $w_{i-1}$: all $g_1$. So $x$, which sees every point, has the 2-type $(0,\{g_0,g_1,d_1,e_0\})=A^e$; $q$ has $(1,\{g_0,g_1\})=B$; $z$ has $(0,\{g_0\})=C'$. The successors of $r$ are $x,q,z$: type $\tau^\dagger$. *No kernel:* a kernel (a non-empty set without arrows inside it into which every point outside it has an arrow) cannot contain $x$ or $q$, which have loops; and the successors of $q$ are $x$ and $q$.

**(d)** Let a congruence with at least two blocks be given, $[v]$ the block of $v$ and $A=[x]$; every point of $A$ sees every block. Write $w_0=r$.

*$A=\{x\}$.* The successors of $z$ are in $A$, so $z\notin A$ (else there is only one block). If $q\in A$, its successors $x,q$ are in $A$: one block. If $d\in A$: $d$ sees only $A$ and $[z]$, so $[z]$ is the only other block and contains $q$; but $q$ sees its own block and $z$ does not. If $r\in A$: the other blocks are among $[q]$, $[z]$; $z$ sees no block but $A$ and $q$ sees $[q]\ne A$, so $[q]\ne[z]$; $d\notin A$ is in one of them; $d$ sees $[z]$, which $z$ does not (so $d\notin[z]$) and $q$ does not (so $d\notin[q]$). If $w_i\in A$, $i\ge1$: it sees only $A$ and $[w_{i-1}]$, so there is one other block, containing $q$ and $z$, which is impossible as before.

*$[z]=\{z\}$.* A point of $[z]$ sees no block but $A$. But $q$ sees $[q]$, $d$ sees $[z]$, $r$ sees $[q]$, $w_i$ sees $[w_{i-1}]$, none of which is $A$.

*$[q]=\{q\}$.* A point of $[q]$ sees $[q]$ and no other block but $A$. $d$ and $r$ see $\{z\}$. If $w_i\in[q]$, then $[w_{i-1}]=[q]$; descending, $r\in[q]$.

*$[d]=\{d\}$.* A point of $[d]$ sees exactly $\{z\}$ besides $A$. $r$ sees $\{q\}$ too; $w_i$ sees $[w_{i-1}]\ne\{z\}$.

*$[r]=\{r\}$.* A point of $[r]$ sees exactly the two blocks $\{q\}$, $\{z\}$ besides $A$; $w_i$ sees one.

*$[w_i]=\{w_i\}$*, by induction on $i\ge1$: if $w_j\in[w_i]$ with $j>i$, both see exactly one block besides $A$, $\{w_{i-1}\}$ and $[w_{j-1}]$; so $w_{j-1}=w_{i-1}$.

The images are the quotients by the congruences ([Proposition 167](167-congruences-and-images.md)(a)).

**(e)** $\varphi^\dagger\in ML^{as}$ by (b). The rest is the proof of Theorem 216(c), (d) with $\mathcal R_k$ in the place of $\mathcal G_N$: $\mathcal R_k$ has a central point, so it validates $ML^r$ and is 2-step complete; by (d) it maps onto no frame of $\mathfrak F$ when it has more points than each of them, so it validates every $\chi_{\mathcal F}$, $\mathcal F\in\mathfrak F$ (fact (i) of [Proposition 95](095-finite-frames-of-mlas.md)); and it refutes $\varphi^\dagger$ by (c). A derivation in $L$ uses finitely many $\chi_{\mathcal F}$, and the frame with one point and a loop is not absent. $\mathcal R_0$ has no kernel, so it validates $\kappa$ ([Proposition 205](205-depth-two.md)(b)). A random frame with a partition onto a frame that realises $\tau^\dagger$ realises it. **Q.E.D.**

## Remarks

- **Why this is easier than Theorem 215.** For $\tau^*$ the forced configuration has one point without arrows to or from $D$, and its expected number is critical ($e^{s\,g(\theta)}$ with $g(2)=0$); the proof needs a second requirement and a large deviation, and ends with the exponent $-0.11s$. For $\tau^\dagger$ two different points $r$ and $q$ are cut off from $D$: the loop that lets one point play both parts for the type $T_2$ is excluded here because $r$ sees a point of type $e_0$ and a point of 2-type $B$ does not. That alone gives $(e\theta)^s\cdot2^{-2s}\cdot e^{-3\theta s/8}=e^{s\,h(\theta)}$ with $h\le\ln\frac23$. The successors of $r$ of 2-type $C'$ weaken the requirement "every successor of $r$ sees $D$" (hence $\frac38$ and not $\frac12$), and the estimate uses nothing else.
- **Simulation, and how fast.** $\tau^\dagger$ is rarer than $\tau^*$ at small sizes, about 1 to 2% of the random frames against about 12%, but simulation does not show the decay either: by the referee's exhaustive search over all valuations the frequency is 0.72%, 1.52%, 2.08%, 2.08%, 2.27%, 1.6%, 1.0% at 8, 10, 12, 14, 16, 18, 20 points (400,000 down to 400 frames), almost always with $|D|=1$. The bound of (b) is at least 1 for $7\le n\le4037$ and below 1 from $4038$ on (exact rational arithmetic, by the referee of the note): $2^{-0.6}$ at $2^{14}$, $2^{-3.8}$ at $2^{20}$, $2^{-23.6}$ at $2^{60}$, $2^{-100.9}$ at $2^{200}$; it is not monotone in $n$ (it oscillates with the integer $s$), and its exponent oscillates between $\log\frac32=0.585$ and about $0.67$ in the limit (the sum is not of the order $n^{-0.585}$ at every size, only at most that) and is approached slowly ($0.45$ to $0.53$ near $2^{100}$). "Robust" means that every term of the bound is elementary, not that the decay is fast.
- **What it changes.** Theorem 216 rested on Theorem 215(b). With (b) here the refutation of Conjecture 4.5 rests on a union bound whose every term is elementary. Both formulae have one variable and depth 3. (*Added 11 December 2026:* by [Theorem 237](237-conjecture-4-5-fails-for-every-p.md)(a), $\tau^\dagger$ is never realised at every $p$, so this witness works for every $p$; the bound of (b) here extends only to $p>0.4450$, see the remarks of Theorem 237.)
- **How it was found.** By the count of [depth-three-types.md](../depth-three-types.md): a type is "never" if it needs two net factors $2^{-s}$. Within the types with the 1-types $g_0,g_1,d_1$ the deficit is at most one, because a point of colour 1 that does not see $D$ can be its own successor of type $B$; a fourth 1-type among the successors of $r$ forbids that.

## Check

- [`scripts/thm217_check.py`](../scripts/thm217_check.py) (standard library; about half a minute): $\mathcal R_k$ for $k=0,\dots,4$: no kernel, $\tau^\dagger$ at $r$, and over all divisions into blocks only the congruences with 1 block and with all points as blocks; (a) by brute force on all frames with 4 points (no case) and on random frames with 5 to 7 points (2 cases; the test of (a) is the referee's exhaustive search, below); the bound of (b) for $n=2^4,\dots,2^{100}$; small random frames.
- Checked by a second AI session, not reviewed by a person. Verdict: correct, corrections of wording only (made); no gap in (a) to (e). The referee checked every step by hand and with its own programs: (a) on all $2^{16}$ frames with 4 points (no point of type $\tau^\dagger$) and all $2^{25}$ frames with 5 points (3,240 points $r$, 9,720 triples $(r,q,v)$, no failure), and on 8.6 million random frames with 6 to 8 points (about 19,000 points $r$, with $|D|$ up to 3; no failure), the types computed in two independent ways; the count $s^2+4s+2$ and the independence in (b); the estimate term by term in 40,263 cases; the sum at many sizes, also between powers of 2, with exact rational arithmetic at three; the formula evaluated on $\mathcal R_k$, $k\le8$ (true exactly at $r$); no kernel; all partitions of $\mathcal R_k$ for $k\le5$ (115,975 for $k=5$): only the two trivial congruences; the logic of (e). Not rechecked by it: Goranko's wording (compared by the referee of Theorem 216).
- The note [note/conjecture-4-5-fails.tex](../note/conjecture-4-5-fails.tex) is written around this theorem, with a slightly weaker formula (its $\alpha$ has no clause for all successors; the structure lemma does not need it). Its referee, a further AI session reading only the note, rechecked every step for the note's formulas: the structure lemma on all frames with 4 and 5 points (3,240 cases) and on 3.5 million random frames with 6 to 9 points, the congruences of $\mathcal R_k$ for $k\le5$, the sum, and the quotations from Goranko's paper; it found no mathematical error and corrected a threshold (4038, not 4032) and three places where "is" should be "is at most".
- Validated again on 9 December 2026 with another model (Claude Opus 5.5), on the note [note/conjecture-4-5-fails.tex](../note/conjecture-4-5-fails.tex) and everything it depends on; not reviewed by a person. Every proof step was re-derived by hand: the structure lemma; that a realisation gives the event $\mathcal E(D,r,q)$ for $D$ the set of points of type $d_1$ and every successor $q$ of type $\beta$; the count and independence of the arrows in the union bound; each inequality of the estimate; the congruences of $\mathcal R_k$ case by case; Lemma "chi"; that a frame with a central point validates $ML^r$ (also by a back-and-forth construction of a p-morphism from the countable random frame onto it, independently of the citation); the derivation argument; and the reading of Conjecture 4.5, Definition 2.2, Proposition 3.5 and Proposition 4.6 against the paper, including that Goranko's labelled and unlabelled probabilities coincide. New programs: the implication above on all $2^{25}$ frames with 5 points (3,240 cases) and on random frames with 6 to 9 points, no failure; $\tau$ evaluated as a modal formula on $\mathcal R_k$ for $k\le8$ (true exactly at $r$; over all valuations only at $r$); all partitions of $\mathcal R_k$ for $k\le5$ (only the two trivial congruences); no kernel for $k\le8$; the sum (1) with exact binomials on a grid of step $2^{1/32}$ up to $2^{300}$ (below 1 from $n=4038$, at least 1 for $7\le n\le4037$), and the inequalities of the estimate term by term in 72,108 cases. No error was found.

- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, directory `Maths/Statements/S217/`: (a) `S217a`; (b) `realises_Fev`, `pr_Fev` (the exact probability of the event), `S217b_bound` (the union bound), `dagger_sum_tendsto_zero` and `S217b` (φ† ∈ ML^as at p = 1/2; **limit only**, the rate n^{-0.58} is not verified); (c), (d) `Rk_tau`, `Rk_no_kernel`, `Rk_congruence`, `Rk_mapsOnto`, for every k; (e) `S217e_finite`, `S217e`, `absent_of_realises` and the headline `conjecture_4_5_fails` (φ† ∈ ML^as and φ† ∉ L at p = 1/2, with L admitting the χ_F of all absent finite frames, not only those with a central point). Not formalised: φ† ∉ ML^r ⊕ κ. Only the standard axioms; the Lean statements were read by the author. No error found.
