# Theorem 91: A chain with a hosted point, at the margin of the criterion

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

In [Theorem 90](090-criterion-with-leaves.md) the gains must exceed the costs. This theorem treats one kind of set $S$ for which they are equal: a *chain* of three forced clusters, whose cost is $n^{2}$, and a fourth cluster whose gain is exactly $2$. The definitions and the proof of Theorems [88](088-first-moment-criterion.md) and 90 are used.

## Statement

**Theorem 91.** Let $p=\tfrac12$ and let $\mathcal F$ be a frame with a central point. Suppose there is a set $S_0=\{s,c,b,y\}$ of four points such that

1. $S_0$ is not excluded, and its forced points are $s$, $c$, $b$ (so $y$ is not forced);
2. $s$ has no loop; an arrow between $c$ and $s$ is absent (in at least one direction); an arrow between $c$ and $b$ is absent (in at least one direction);
3. at least two of the points $s,c,b$ have no arrow to $y$;
4. every $S\subsetneq V$ other than $S_0$ is excluded, crudely bounded, or sharply bounded with leaves (for $p=\tfrac12$), also in the sense of Theorems 108 and 109 (addendum to [Theorem 109](109-joint-pairs.md)).

Then, for a constant $C$ and all large $n$,

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le\frac C{\sqrt{\log n}} .
$$

In particular $\mathcal F$ is absent for $p=\tfrac12$.

`CentralFrames.chainTie` checks the hypotheses in a slightly narrower form (exactly one absent arrow between $c$ and $s$ and between $c$ and $b$, none between $s$ and $b$, loops at $c$ and $b$); classifier status TIE.

## Proof

Notation as in the proof of Theorem 88: $L=\log_2n$, $M=|V|$, the thresholds $b=B_j$, $B'=B_{j+1}$, the events $\mathcal E(j,S,(P_t))$, the good configurations ($k_t\ge K_1$ for forced $t$), $\tau$, and $K=\lfloor L-\log_2L\rfloor$, $A=K-K_1$ with $0\le A\le c_0\log_2L$. Write $u_t=n2^{-t}$, $\Lambda=u_K\in[L,2L)$ and $\mu=\Lambda/K\in[1,2.1]$.

By (1) of Theorem 88 the probability of a partition is at most the sum over $j$ and $S$ of the sums over the configurations. For $S\ne S_0$ these are at most $L^{C}n^{-\varepsilon}$ by hypothesis 4 and the proofs of Theorems 88 and 90. So let $S=S_0$ and fix $j$. The bad configurations contribute at most $n^{-Mb}$. For a good configuration write $k=|P_s|$, $c=|P_c|$, $b'=|P_b|$ (we write $b'$ because $b$ is the threshold) and $k_y=|P_y|$; then $k,c,b'\ge K_1$.

### Part 1: $|P_y|\ge2$

$S_0$ has the following choice of roles in the sense of Theorem 90: the core is $\{s\}$ (a point without a loop); $c$ is a leaf of $s$; $b$ is a pendant of $c$, so $c$ is capped and $\delta_s=\log_24=2$; $y$ is paid with the $e\ge2$ pairs $(t,y)$, $t\in\{s,c,b\}$, $t\not\to y$, and has the $i=3-e$ pins $t\to y$. Section 6 of the proof of Theorem 90 applies word for word, except that the sum over the sizes of the paid point $y$ now runs over $k_y\ge2$ only. It gives at most $L^{C}n^{-\gamma'}$ in place of $L^{C}n^{-\gamma_y}$, where

$$
\gamma'=\min_{k\ge2}\Big(k(e-1)+i\log_2\frac1{1-2^{-k}}\Big)\ \ge\ \min\big(2+\log_2\tfrac43,\ 4\big)>2.4 ,
$$

because for $e=2$ there is at least one pin and for $e=3$ the first term is at least $4$. With the cost $n^{2}$ of the chain, the configurations with $k_y\ge2$ contribute at most $L^{C}n^{-0.4}$.

### Part 2: $|P_y|=1$

Let $P_y=\{v\}$. We use these necessary conditions for $\mathcal E$, which concern different arrows:

- no arrow inside $P_s$: probability $2^{-k^{2}}$;
- no arrow from $P_c$ to $P_s$ or none from $P_s$ to $P_c$ (whichever arrow is absent in $\mathcal F$): $2^{-ck}$;
- no arrow from $P_c$ to $P_b$ or none from $P_b$ to $P_c$: $2^{-cb'}$;
- for each $t\in\{s,c,b\}$: if $t\not\to y$, no point of $P_t$ has an arrow to $v$; if $t\to y$, every point of $P_t$ has an arrow to $v$ ((N4) of Theorem 90). In both cases the probability is $2^{-|P_t|}$;
- every outside point has arrows into $P_s$, $P_c$ and $P_b$: by (3) of Theorem 88 at most $2e^{-u_k-u_c-u_{b'}}$.

(Hypothesis 3 is not used in this part: each cluster pays $2^{-|P_t|}$ whether $t$ has an arrow to $y$ or not. It is needed in part 1.)

The number of configurations with these sizes is at most $n\cdot n^{k+c+b'}/(k!\,c!\,b'!)$. As $n^{k}2^{-k^{2}-k}=(u_k/2)^{k}$, $n^{c}2^{-ck-c}=(u_k/2)^{c}$ and $n^{b'}2^{-cb'-b'}=(u_c/2)^{b'}$, the sum over the good configurations with $k_y=1$ is at most $2n\,T$, where

$$
T=\sum_{k\ge K_1}\frac{(u_k/2)^{k}}{k!}e^{-u_k}\ \sum_{c\ge K_1}\frac{(u_k/2)^{c}}{c!}\,D(c),\qquad D(c)=e^{-u_c}\sum_{b'\ge K_1}\frac{(u_c/2)^{b'}}{b'!}e^{-u_{b'}} .
$$

**Claim.** $T\le C\,2^{-K}K^{-3/2}$.

Given the claim, $2nT\le2C\,\Lambda K^{-3/2}\le C'L^{-1/2}$, since $n2^{-K}=\Lambda<2L$. Adding the $M+1$ values of $j$ and the other contributions proves the theorem.

*Notation for the claim.* For $c=K+j$ let $w_j=u_c/K=\mu2^{-j}$, and for $k=K+a$ let $x_a=u_k/K=\mu2^{-a}$; $a,j\ge-A$. Let $\chi(w)=w-1-\ln w\ge0$. We use $t!\ge\sqrt{2\pi t}\,(t/e)^{t}$ and, for integers $i\ge-A$ and $z>0$,

$$
\frac{z^{K+i}}{(K+i)!}\le\frac{z^{K}}{K!}\Big(\frac zK\Big)^{i} \tag{1}
$$

(as in the proof of [Lemma 87](087-cycles-of-absent-arrows.md): $(K+i)!\ge K!\,K^{i}$ for both signs of $i$).

*Step 1: the sum over $b'$.* Let $z=u_c/2=Kw/2$. Always $D(c)\le e^{-u_c}e^{z}=e^{-Kw/2}$. Now let $z\le0.8K$, that is $w\le1.6$.

- The terms with $b'\ge K$ add up to at most $\frac{z^{K}}{K!}\sum_{i\ge0}0.8^{i}=5z^{K}/K!$, by (1).
- For $b'=K-i$ with $1\le i\le A$: $e^{-u_{b'}}=e^{-\Lambda2^{i}}\le e^{-K2^{i}}$, and by (1) the term is at most $\frac{z^{K}}{K!}(K/z)^{i}e^{-K2^{i}}$. If $z\ge Ke^{-K}$ this is at most $\frac{z^{K}}{K!}e^{K(i-2^{i})}\le\frac{z^{K}}{K!}e^{-K}$, and the $A$ terms add up to less than $z^{K}/K!$.

So for $Ke^{-K}\le z\le0.8K$: $D(c)\le6e^{-u_c}z^{K}/K!\le\frac3{\sqrt K}e^{-Kw}(ew/2)^{K}$, that is

$$
D(c)\le\frac3{\sqrt K}\,2^{-K}e^{-K\chi(w)}\qquad(2e^{-K}\le w\le1.6), \tag{2}
$$

because $1+\ln(w/2)-w=-\ln2-\chi(w)$. For $z<Ke^{-K}$ every term is at most $z^{b'}$ and $D(c)\le2z^{K_1}$. And for $w>1.6$: $D(c)\le e^{-Kw/2}=2^{-K}e^{-K(w/2-\ln2)}\le2^{-K}e^{-K/10}e^{-K(w-1.6)/2}$.

Put $D(c)=2^{-K}d_j$. On the lattice $w_j=\mu2^{-j}$ with $1\le\mu\le2.1$:

- $j\le-1$: $w_j\ge2$, so $d_j\le e^{-K/10}e^{-K(2^{|j|}-1.6)/2}\le e^{-K/10}e^{-K|j|/5}$;
- $0\le j\le3$: $d_j\le3/\sqrt K$ by (2) (or by the bound for $w>1.6$);
- $4\le j$ and $z\ge Ke^{-K}$: $w_j\le2.1\cdot2^{-j}$, so $\chi(w_j)\ge j\ln2-1.75\ge j/4$ and $d_j\le\frac3{\sqrt K}e^{-Kj/4}$;
- $z<Ke^{-K}$ (then $j\ge K$): $d_j\le2^{K+1}z^{K_1}\le2^{K+1}(1.05K)^{K_1}2^{-jK_1}\le2^{-jK/3}$ for large $n$, because $K_1\ge0.9K$ and $j\ge K$; and $2^{-jK/3}\le\frac3{\sqrt K}e^{-Kj/5}$ for such $j$.

So in all cases

$$
d_j\le\frac3{\sqrt K}\,e^{-K|j|/5}\quad\text{for }j\notin\{0,1,2,3\},\qquad d_j\le\frac3{\sqrt K}\quad\text{for }j\in\{0,1,2,3\}. \tag{3}
$$

*Step 2: one term.* By (1) and Stirling's bound, with $x=x_a$,

$$
\frac{(u_k/2)^{k}}{k!}\le\frac{(ex/2)^{K}}{\sqrt{2\pi K}}\Big(\frac x2\Big)^{a},\qquad\frac{(u_k/2)^{c}}{c!}\le\frac{(ex/2)^{K}}{\sqrt{2\pi K}}\Big(\frac x2\Big)^{j}.
$$

So the term of $T$ with sizes $k=K+a$, $c=K+j$ is at most

$$
\frac{2^{-K}}{2\pi K}\ e^{-K\eta(x_a)}\Big(\frac{x_a}2\Big)^{a+j}d_j,\qquad\eta(x)=x-2-2\ln\frac x2=2\chi\Big(\frac x2\Big)\ge0 ,
$$

because $2(1+\ln(x/2))-x=-\eta(x)$.

*Step 3: the sum over $a$ and $j$.* Here $a,j\ge-A$, but they are not bounded above. We have $|\ln(x_a/2)|\le(|a|+1)\ln2$, so $(x_a/2)^{a+j}\le2^{(|a|+1)(|a|+|j|)}$. This is used only when $|a|\le A$ or $|a|\le2$. In the remaining case, $a>A$, we have $x_a/2<1$ and $a+j>0$, so $(x_a/2)^{a+j}\le1$. And:

- for $a\ge3$: $x_a/2\le1.05\cdot2^{-a}$, so $\eta(x_a)\ge2(a\ln2-1.05)\ge a/2$;
- for $a\le-3$: $x_a/2\ge4$, and $\chi(t)\ge t/4$ for $t\ge4$, so $\eta(x_a)\ge2^{|a|}/4\ge|a|/2$.

Let $n$ be so large that $K\ge40(A+2)$. Note $A\ge2$, because $n2^{-(K-2)}=4\Lambda<8L\le\tau$; so $a>A$ implies $a\ge3$, and the cases $a>A$, $3\le|a|\le A$, $|a|\le2$ cover everything. For $a>A$ the term $e^{-K\eta(x_a)}(x_a/2)^{a+j}d_j$ is at most $e^{-Ka/2}d_j\le\frac3{\sqrt K}e^{-(|a|+|j|)}$ by (3). For $3\le|a|\le A$ and any $j$:

$$
e^{-K\eta(x_a)}\Big(\frac{x_a}2\Big)^{a+j}d_j\le\frac3{\sqrt K}\exp\Big(-\frac{K|a|}2+(|a|+1)(|a|+|j|)\ln2-\frac{K|j|}5\,[j\notin\{0,..,3\}]\Big)\le\frac3{\sqrt K}e^{-(|a|+|j|)},
$$

because $(|a|+1)|a|\ln2\le(A+1)|a|\le K|a|/40$, and $(|a|+1)|j|\ln2\le(A+1)|j|\le K|j|/40$ when $j\notin\{0,..,3\}$, and at most $3(|a|+1)\le K|a|/40$ when $j\in\{0,..,3\}$. For $|a|\le2$: the factor $(x_a/2)^{a+j}$ is at most $2^{3(2+|j|)}$, $e^{-K\eta}\le1$, and $d_j$ is bounded by (3); so the term is at most $\frac3{\sqrt K}2^{15}$ for $j\in\{0,..,3\}$ and at most $\frac3{\sqrt K}2^{6}e^{-|j|}$ otherwise.

Hence the sum over all $a,j\ge-A$ of $e^{-K\eta(x_a)}(x_a/2)^{a+j}d_j$ is at most $C_1/\sqrt K$ for an absolute constant $C_1$, and

$$
T\le\frac{2^{-K}}{2\pi K}\cdot\frac{C_1}{\sqrt K}.
$$

This is the claim. **Q.E.D.**

## Remarks

- **Why it is a tie, and why it is absent all the same.** A random frame has about $e^{K\Phi_1(x)}$ chains ($\Phi_1(x)=2+2\ln x-x\le2\ln2$), at most $4^{K}\approx n^{2}/L^{2}$. The point $v$ can be chosen in $n$ ways and must be tied to each of the three clusters, which costs $2^{-K}$ for each: $n\cdot2^{-3K}\approx L^{3}n^{-2}$. The powers of $n$ cancel. What decides is the powers of $L$: each of the three clusters has a prescribed size, which costs $K^{-1/2}$ each by Stirling's formula, and the third cluster must be larger than it would be on its own. The proof keeps the three factors $K^{-1/2}$ and gets $L\cdot L^{-3/2}$.
- **The true rate is $L^{-3/2}$.** The exact value of $2nT$ (with all sizes from $1$), maximised over a period of sizes, is $1.7\times10^{-3}$, $5.6\times10^{-4}$, $2.1\times10^{-4}$, $8.0\times10^{-5}$, $3.0\times10^{-5}$, $1.1\times10^{-5}$ at $L\approx20,40,80,160,320,640$: it falls by a factor of about $2^{-1.45}$ when $L$ doubles. Correspondingly $T\,2^{K}K^{3/2}$, which the claim bounds by a constant, is $1.5\times10^{-3}$ at $L\approx20$ and falls to $1.2\times10^{-4}$ at $L\approx640$. (The cluster $P_b$ has about $L$ points, not $K$, which gives the further factor $1/L$ that the proof does not use.) At the other sizes the value is smaller by a power of $n$.
- **Compare [Theorem 71](071-almost-absent.md).** There the powers of $n$ also cancel at one position of the lattice, but the point is chosen among the about $L$ points of a class and is not tied to a third cluster; the expected number grows like $\sqrt L$ at those sizes, and the frames oscillate ([Corollary 74](074-oscillating-at-half.md)). Here it falls, and the frames are absent.
- **What it settles.** 14 six-point classes (16 with the addendum to Theorem 109) that no other theorem settles (status TIE; the hypotheses also hold for 14 classes that have a kernel), for example class 8361975 (absent arrows 14 32 34 35 54 55): $y_1$ is the host of $y=y_4$; $s=y_5$ has no loop, $c=y_3$ ($y_3\not\to y_5$), $b=y_2$ ($y_3\not\to y_2$); $y_3$ and $y_5$ have no arrow to $y_4$, and $y_2$ has one. It holds for no class with fewer points.
- **The bound is a first-moment bound of order $1/\sqrt{\log n}$**, far weaker than the powers of $n$ of the other absence theorems. For any $n$ that can be examined, the probability of a partition is small for a different reason: $n\cdot2^{-3K}4^{K}$ is small.
- *Checked by a second AI session, not reviewed by a person.* It recomputed both parts and the claim, evaluated $T$ exactly up to $n=2^{640}$ (the values above), wrote the hypotheses in their general form as a program (it finds the same 28 six-point classes as `chainTie`), and found that none of them satisfies a presence rule. It corrected the numbers in the remark on the true rate, which were too small by a factor $4$.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the bound holds at every $n$, including the exceptional sizes. The proof's sum, evaluated exactly at the worst positions (located analytically, $n2^{-k}/(2K)=1+O(\log L/L)$), is $2nT\cdot L^{3/2}\to0.183$, so the first moment falls like $L^{-3/2}$ ($1.67\cdot10^{-3}$, $2.12\cdot10^{-4}$, $1.08\cdot10^{-5}$, $4.95\cdot10^{-7}$, $2.21\cdot10^{-8}$ at $L\approx20,80,640,5120,40960$); the same computation with a mutual pair as head (class 16103279 of Corollary 94) rises towards $0.09$, so the method does tell the two kinds apart. What separates an absent tie from an oscillating one is a count of polynomial factors at the size where the powers of $n$ cancel: a factor $K^{-1/2}$ for each cluster whose size is pinned to a lattice point or to a large deviation, against the polynomial gain of a single-point cluster. Here: in Theorems 71 and 73 only $S$ is pinned and the hosted point has about $2K$ places, total $\sqrt K$; here the third forced cluster $b$ hangs on $c$, so $c$ is pinned and $b$ needs a large deviation, total $L\cdot K^{-3/2}\cdot L^{-1}$; inequality (2) carries exactly this factor. **Statement precision:** hypothesis 4 as written (Theorems 88 and 90) gives 14 six-point classes; the classifier counts 16, the two others (8101627, 8363771) by the addendum to Theorem 109, whose argument is sound (this proof uses the thresholds only through $A=O(\log L)$, $K_1\ge0.9K$ and $A\ge2$). The classifier rule now allows exactly Theorems 88, 90, 108 and 109 for the other sets.
- *Lean: verified (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S091` and the corollary for 14 of the 16 classes; `Maths/Statements/S091.lean`, `Maths/Random/S091*.lean`, at p = 1/2, with a weaker rate than the book's (extra log log n factors); the sets other than S₀ must satisfy the criterion of Theorem 90 (not 108–110). No error found. **Not verified:** classes 8101627 and 8363771 (they need the addendum to Theorem 109). Only the standard axioms; the Lean statement was read by the author.
- *Lean: the addendum (14 December 2026)*: classes 8101627 and 8363771 too, in the Lean project [`lean/`](../../lean), `Modal.Random.S091A`, `S091A_cor` (`Maths/Statements/S091Add.lean`, `Maths/Random/S091Add*.lean`), at p = 1/2, with the refined criterion (Theorems 90, 108–110, 144) for the sets other than S₀; with this all 23 TIE classes are covered. Only {y₃,y₄,y₅} needs Theorem 109 (the sentence of the monograph made precise). Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claims of the TIE classes verified (26 December 2026)* (`Maths/Statements/S091AxData.lean`, `S091Ax.lean`; theorems `S091Ax_axiom`, `S091Ax_images`, `S091Ax_independent`): all 23 TIE classes (Theorems 91, 106, 145, 111 and the addendum) are axiom frames at p = 1/2, every proper congruence certified by a map from a frame proved present. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
