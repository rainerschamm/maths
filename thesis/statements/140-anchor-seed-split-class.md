# Theorem 140: An anchor with a seed whose class is split by the anchor

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

In [Theorem 64](064-anchor-with-seed.md) the class $C=Z(S)\setminus S$ of the seed is one cluster, and all its points send an arrow to the anchor $v$. Here the class consists of two clusters, told apart by the anchor: the points of $C$ send an arrow to $v$, the points of $R$ have no arrow to or from $v$. The seed determines $C\cup R$ and the anchor determines the split, so the proof of Theorem 64 goes through with one more set in every count. If moreover $y$ has no arrow to $s$, the anchor itself lies in $Z(S)$.

## Statement

**Theorem 140.** Let $p=\tfrac12$. Let $\mathcal F$ have the non-central points $y,h,s,c,z$ such that

- (J1) $h$ is a host for $y$, and $y$ has a loop;
- (J2) $s$ has no loop; $c\not\to s$ and $z\not\to s$; $h\to s$; the arrow $y\to s$ is arbitrary;
- (J3) every point has an arrow to $c$;
- (J4) every point other than $y$ has an arrow to $z$, and $y\not\to z$;
- (J5) $z\not\to y$ and $c\to y$; the arrow $s\to y$ is arbitrary.

All other arrows are present ($h\to y$ is absent by (J1)). By [Lemma 38](038-set-equations.md):

$$
N_s=\{s,c,z\}\cup\{y:y\not\to s\},\qquad N_c=\emptyset,\qquad N_z=\{y\},\qquad N_y=\{h,z\}\cup\{s:s\not\to y\},\qquad N_h=N_x=\emptyset .
$$

Then $\mathcal F$ is present.

**Corollary 140.** The four frames of this kind are six-point classes that were open, and they are present at $p=\frac12$:

| Class | absent arrows | $y$ | $h$ | $s$ | $c$ | $z$ | $y\to s$ | $s\to y$ |
|---|---|---|---|---|---|---|---|---|
| 8232439 | 14 25 34 35 43 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | yes | no |
| 16113147 | 13 25 34 43 45 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | yes | yes |
| 7708151 | 14 25 34 35 43 45 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | no | no |
| 16096759 | 14 25 34 35 43 45 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | no | yes |

*Proof.* The labellings are checked directly from the absent arrows; the classifier rule `CentralFrames.anchorSeedSplitClass` accepts exactly these four classes among all frames with at most six points. **Q.E.D.**


## Proof

Notation as in Theorem 64: $L=\log_2n$, $\mathrm{Pre}(v)$, $\mathrm{Zv}(v)$, the event $E_*$ (with $P(\neg E_*)\to0$). Put $\iota=1$ if $y\not\to s$ and $\iota=0$ if $y\to s$.

### Sizes and configurations

Let $k$ be the smallest integer with $U:=n2^{-k}\le4.2L$, and $c=\ell=\lceil L\rceil+1$. So

$$
2.1L<U\le4.2L,\qquad L-\log_2L-3<k<L-\log_2L-1,\qquad \mu:=n2^{-c}=n2^{-\ell}\in(\tfrac14,\tfrac12] .
$$

A **configuration** is a tuple $\omega=(v,S,C,R)$ of a point $v$ and disjoint sets $S,C,R$ of $k,c,\ell$ points that do not contain $v$. Write $T=S\cup C\cup R$. Let $H_\omega$ be the event that

- (h1) $S$ is independent;
- (h2) no point of $C\cup R$ sends an arrow into $S$; if $\iota=1$, $v$ sends no arrow into $S$;
- (h3) for $u\in S$ the arrow $u\to v$ is present iff $s\to y$; for $u\in C$ it is present; for $u\in R$ the arrows $u\to v$ and $v\to u$ are both absent;
- (h4) $v$ has a loop;
- (h5) every point outside $T\cup\{v\}$ sends an arrow into $S$, and so does $v$ if $\iota=0$;
- (h6) every point sends an arrow into $C$;
- (h7) every point other than $v$ sends an arrow into $R$.

(h1), (h2), (h5) concern arrows that end in $S$; (h3), (h4) arrows that end at $v$, and the arrows from $v$ to $R$; (h6) arrows into $C$; (h7) arrows into $R$ that do not start at $v$. These are disjoint sets of arrows. (h1)–(h4) prescribe the state of every arrow of

$$
F_\omega=(T\times S)\cup\big(\{v\}\times S\ \text{if }\iota=1\big)\cup\big((T\cup\{v\})\times\{v\}\big)\cup(\{v\}\times R),\qquad f:=|F_\omega|=(k+c+\ell)k+\iota k+(k+c+\ell+1)+\ell,
$$

so

$$
\pi:=P(H_\omega)=2^{-f}(1-2^{-k})^{n-k-c-\ell-\iota}(1-2^{-c})^{n}(1-2^{-\ell})^{n-1},\qquad E[W]=N\pi,\quad N=n\binom{n-1}k\binom{n-1-k}c\binom{n-1-k-c}\ell,
$$

where $W$ is the number of configurations for which $H_\omega$ holds.

**$S$ determines $C\cup R$, and $v$ the split.** If $H_\omega$ holds, then $Z(S)\setminus S=C\cup R\cup\{v:\iota=1\}$ by (h1), (h2), (h5); and given $v$, $C$ consists of the points of $Z(S)\setminus(S\cup\{v\})$ that send an arrow to $v$, and $R$ of the others (h3). So for a given $S$ at most $n$ configurations have $H_\omega$, one for each $v$; if $\iota=1$, at most $c+\ell+1$, because then $v\in Z(S)\setminus S$.

### A configuration gives a partition

Suppose $E_*$ and $H_\omega$ hold. Put

$$
P_y=\{v\},\quad P_s=S,\quad P_c=C,\quad P_z=R,\quad P_h=\mathrm{Zv}(v)\setminus T,\quad A=\mathrm{Pre}(v)\setminus T .
$$

These six sets are disjoint and cover all points. Since $|T|<3L+6<5L$, $E_*$ gives $Z(P_h)=Z(A)=\emptyset$. Lemma 38:

- $Z(S)=S\cup C\cup R\,[\cup\{v\}]$ by (h1), (h2), (h5); this is $\bigcup_{t\in N_s}P_t$.
- $Z(C)=\emptyset$ by (h6).
- $Z(R)=\{v\}$: $v$ sends no arrow into $R$ (h3), every other point sends one (h7).
- $Z(\{v\})$: the points of $P_h$ (by definition), of $R$ (h3), of $S$ iff $s\not\to y$ (h3); the points of $C$ send an arrow to $v$ (h3), $v$ has a loop (h4), and the points of $A$ send one by definition. This is $\bigcup_{t\in N_y}P_t$.

So it suffices to show $P(W=0)\to0$.

### The expected number

As in Theorem 64: $(1-2^{-k})^{n}\ge e^{-U-U^{2}/n}$, $(1-2^{-c})^{n},(1-2^{-\ell})^{n}\ge e^{-1/2-o(1)}$, the binomial coefficients are at least $\frac12n^{k}/k!$ etc., and $n^{k}2^{-k^{2}}=U^{k}$, $n^{c}2^{-ck}=U^{c}$, $n^{\ell}2^{-\ell k}=U^{\ell}$. The remaining factors of $2^{-f}$ are $2^{-k}$ (arrows $S\to v$), $2^{-c}$ ($C\to v$), $2^{-2\ell}$ ($R\to v$ and $v\to R$), $\frac12$ (loop) and $2^{-\iota k}$. So

$$
E[W]\ge\frac1{100}\,n\,2^{-\iota k}\,\frac{(U/2)^{k}}{k!}\,\frac{(U/2)^{c}}{c!}\,\frac{(U/4)^{\ell}}{\ell!}\,e^{-U}.
$$

Write $U=\gamma L$, $\gamma\in(2.1,4.2]$. Then $e\gamma/2>1$, so $(eU/2k)^{k}\ge(e\gamma/2)^{k}\ge L^{-C}(e\gamma/2)^{L}$; $(eU/2c)^{c}\ge e^{-3}(e\gamma/2)^{L}$ as in Theorem 64; and $(eU/4\ell)^{\ell}=(e\gamma/4)^{\ell}(L/\ell)^{\ell}\ge e^{-3}(e\gamma/4)^{L}$ (as $e\gamma/4>1$). With $2^{-\iota k}\ge(U/n)^{\iota}$,

$$
E[W]\ge\frac{c_1}{L^{C}}\exp\big(L\,[\Psi(\gamma)-\iota\ln2]\big),\qquad\Psi(\gamma)=3+3\ln\gamma-3\ln2-\gamma .
$$

The terms of $\Psi$: $\ln2$ for the anchor, $1+\ln\gamma-\ln2$ each for the seed and for $C$, $1+\ln\gamma-2\ln2$ for $R$ (the terms $-\ln2$ are the prescribed arrows at $v$), and $-\gamma$ for the class having exactly $c+\ell$ points. $\Psi$ is concave with maximum $\Psi(3)=3\ln1.5=1.216$; $\Psi(2.1)=1.046$ and $\Psi(4.2)=1.026$. So the exponent is at least $1.02$ for $\iota=0$ and at least $0.33$ for $\iota=1$:

$$
E[W]\ge n^{1.4}\ (\iota=0),\qquad E[W]\ge n^{0.45}\ (\iota=1),\qquad\text{for large }n. \tag{1}
$$

### The second moment

$E[W^{2}]=\sum P(H_\omega\wedge H_{\omega'})$ over pairs $\omega=(v,S,C,R)$, $\omega'=(v',S',C',R')$. Let $i=|S\cap S'|$, $m=k-i$. Three ranges, as in Theorem 64.

A preliminary remark. If $v\in S'$, then $H_\omega$ prescribes the loop at $v$ present and $H_{\omega'}$ prescribes it absent (h1); so $P(H_\omega\wedge H_{\omega'})=0$. The same if $v'\in S$. These cases are left out below.

**Range I: $m>L/2$.** Then $2^{i}<2^{k}n^{-1/2}=n^{1/2}/U$.

*One pair.* Let $D=T\cup T'\cup\{v,v'\}$, $|D|\le7L$. Keep the prescribed arrows of both configurations and, for every $u\notin D$, the requirements that $u$ sends an arrow into each of $S,C,R,S',C',R'$. With $e_0=(1-2^{-k})(1-2^{-c})(1-2^{-\ell})$ and $\Delta=\exp\big(4n\sum_{X,X'}2^{-|X|-|X'|+|X\cap X'|}\big)$ (over $X\in\{S,C,R\}$, $X'\in\{S',C',R'\}$), the argument of Theorem 64 (one pair) gives

$$
P(H_\omega\wedge H_{\omega'})\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta,\qquad\Lambda=|F_\omega\cap F_{\omega'}|, \tag{2}
$$

with $\Delta\le e^{36U}\le e^{152L}$ always and $\Delta\le e^{C/L}$ without a large overlap ($|X\cap X'|>|X'|-2\log_2L$ for some $X,X'$), since $n2^{-|X|}\le U$ for all three sizes.

*The number $\Lambda$.* Let $A$ be the sum of the eight cells $|X\cap Y'|$, $X\in\{S,C,R\}$, $Y'\in\{S',C',R'\}$, other than $S\cap S'$; so $|T\cap T'|=i+A$. An arrow of $F_\omega\cap F_{\omega'}$ that neither starts nor ends at $v$ or $v'$ lies in $(T\times S)\cap(T'\times S')=(T\cap T')\times(S\cap S')$. The others are counted by the statements (α) $v=v'$, (β) $v\in C'\cup R'$, (γ) $v'\in C\cup R$ (the cases $v\in S'$, $v'\in S$ are excluded; (α) excludes the other two, so at most two hold):

- (α): the common arrows that end at $v$ start in $(T\cup\{v\})\cap(T'\cup\{v\})$: at most $i+A+1$. Those that start at $v$ end in $(R\cup S)\cap(R'\cup S')\subseteq T\cap T'$: at most $i+A$.
- (β): $v\in T'\setminus S'$. An arrow of $F_{\omega'}$ that starts at $v$ ends in $S'$ or is $v\to v'$; an arrow of $F_\omega$ that starts at $v$ ends in $R\cup S\cup\{v\}$. Common: at most $i+A+1$. An arrow of $F_{\omega'}$ that ends at $v$ is $v'\to v$ (if $v\in R'$); at most $1$.
- (γ): symmetrically at most $i+A+2$.

So

$$
\Lambda\le i^{2}+iA+z\,(2i+2A+2), \tag{3}
$$

with $z\le2$ the number of statements that hold.

*Counting.* As (4) of Theorem 64, with one more class on each side: the number of $\omega'$ with given cells and given statements is at most $(1+o(1))\,N\,(2L^{2}/n)^{i+A}(3L/n)^{z}$ (for (α) one choice of $v'$ instead of $n$; for (β) one of the at most $2L+4$ places of $v$ in $C'\cup R'$ is fixed, which saves a factor $n/(3L)$; for (γ) $v'$ is one of the $c+\ell$ points of $C\cup R$). There are at most $(A+1)^{8}$ patterns of the eight cells with a given $A$.

*Summing.* By (2), (3) and the counting, the pairs with given cells and statements contribute, relative to $E[W]^{2}$, at most $(1+o(1))\Delta$ times

$$
\Big(\frac{2L^{2}2^{i}}n\Big)^{i}\Big(\frac{2L^{2}2^{\,i+2z}}n\Big)^{A}\Big(\frac{12L\,2^{2i}}n\Big)^{z}\le\Big(\frac{L}{\sqrt n}\Big)^{i}\Big(\frac{16L}{\sqrt n}\Big)^{A}\Big(\frac{3}{L}\Big)^{z},
$$

using $2^{i}<\sqrt n/U$ and $U>2.1L$ (so $12L\,2^{2i}/n<12L/U^{2}<3/L$). Without a large overlap ($\Delta\le e^{C/L}$) the sum over all $i$, $A$, the patterns and the at most $5$ combinations of statements is $1+o(1)$: the term $i=A=z=0$ gives $1$, and everything else is $O(L/\sqrt n+1/L)$. A large overlap is not $S\cap S'$ (as $i<k-L/2$), so it has more than $L/2$ points counted in $A$, and these pairs contribute at most $e^{152L}\sum_{A>L/2}(A+1)^{8}(16L/\sqrt n)^{A}\cdot O(1)\to0$. So range I contributes at most $(1+o(1))E[W]^{2}$.

**Range II: $1\le m\le L/2$.** Fix $S$ and $S'$ with $|S\cap S'|=i$. For the given $S'$ at most $b$ configurations $\omega'$ can have $H_{\omega'}$, with $b=n$ if $\iota=0$ and $b=c+\ell+1\le3L$ if $\iota=1$, and only if $S'$ is independent. So the pairs with these sets contribute at most $b\sum_\omega P(H_\omega\wedge S'\text{ independent})$, summed over the $\omega$ with first set $S$.

"$S'$ independent" prescribes the $k^{2}$ arrows of $S'\times S'$. Since $v\notin S'$ (preliminary remark), the ones among them already prescribed by $H_\omega$ are those of $(T\cap S')\times(S\cap S')$, $(i+a_3)\,i$ arrows, where $a_3=|(C\cup R)\cap S'|$ (points of $S'\setminus S$). Drop (h5), (h6), (h7) for the points of $S'$; the remaining requirements concern arrows that start outside $S'$ or are prescribed, and dropping at most $3k$ factors costs $1+O(L^{2}/n)$. So

$$
P(H_\omega\wedge S'\text{ independent})\le(1+o(1))\,\pi\,2^{-m(2k-m)}\,2^{\,i\,a_3}.
$$

The number of $\omega$ with the given $S$ and $a_3$ is at most $(1+o(1))\,n\binom{n-1-k}c\binom{n-1-k-c}\ell\big(\frac{2mM}{n-2M}\big)^{a_3}$ with $M=L+2$, and $\frac{2mM}{n}2^{i}\le\frac{2mM}U\le m$. So

$$
\sum_\omega P(H_\omega\wedge S'\text{ independent})\le(1+o(1))\,n\binom{n-1-k}c\binom{n-1-k-c}\ell\,\pi\,2^{-m(2k-m)}\,2m^{m}.
$$

There are $\binom nk\binom km\binom{n-k}m$ pairs $(S,S')$, so as in Theorem 64 the pairs with a given $m$ contribute at most

$$
4\,b\,E[W]\Big(\frac{m\,k\,U^{2}\,2^{m}}n\Big)^{m}\le4\,b\,E[W]\Big(\frac{18L^{4}}{\sqrt n}\Big)^{m}
$$

(using $\binom km\binom{n-k}m\le(kn)^{m}$, $n2^{-2k}=U^{2}/n$, $kU^{2}\le18L^{3}$, $2m\le L$, $2^{m}\le\sqrt n$). For $m=1$ the bracket is $kU^{2}2/n\le36L^{3}/n$. Relative to $E[W]^{2}$ the sum over $m$ is $O\big(b\,L^{3}/(n\,E[W])+b\,L^{8}/(n\,E[W])\big)$, which tends to $0$: for $\iota=0$ by (1) ($b=n$), for $\iota=1$ because $b\le3L$ and $E[W]\to\infty$.

**Range III: $S=S'$.** Then $C\cup R\cup\{v:\iota=1\}=C'\cup R'\cup\{v':\iota=1\}=Z(S)\setminus S$. The pairs with $\omega=\omega'$ contribute $E[W]$. Let $v'\ne v$.

- $\iota=0$: then $C\cup R=C'\cup R'$, so $T=T'$ and $v'\notin T$. $H_{\omega'}$ prescribes the $k+c+\ell$ arrows from $T$ to $v'$. They end at a point outside $T\cup\{v\}$; the requirements of $H_\omega$ concern arrows that end in $S$, $C$, $R$ or at $v$, and arrows from $v$ to $R$, so none of these arrows is involved, and $P(H_\omega\wedge H_{\omega'})\le\pi\,2^{-k-c-\ell}$. Count pointwise: given $H_\omega$, at most $n$ of the configurations $\omega'$ with $S'=S$ can satisfy $H_{\omega'}$ (once $v'$ is chosen, the split of $C\cup R$ into $C'$ and $R'$ is fixed by the arrows to $v'$), so these pairs contribute at most $n\,E[W]=o(E[W]^{2})$, since $E[W]\ge n^{1.4}$ by (1). (Summing per pair instead, one must count the $\binom{c+\ell}c$ splits and the $\ell$ prescribed arrows from $v'$ to $R'$; this gives at most $E[W]\,U2^{-\ell}$, also $o(E[W])$.)
- $\iota=1$: $v'\in Z(S)\setminus S$, so there are at most $c+\ell$ choices of $v'$ for each $\omega$, and given $H_\omega$ at most one split for each $v'$ can hold (the arrows to $v'$ determine it); counting pointwise, these pairs contribute at most $(c+\ell)\,E[W]=O(L)\,E[W]$.

**Conclusion.** $E[W^{2}]\le(1+o(1))E[W]^{2}+O(L)E[W]$. Since $E[W]\to\infty$ faster than any power of $L$ by (1), Chebyshev's inequality gives $P(W=0)\to0$, and with $P(\neg E_*)\to0$ the theorem follows. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full, following Theorem 64 step by step. Taken over from there without repetition: the bound for one pair in range I (the outside points, inequality $P(E\wedge E')\le e_0^{2}(1+4P(\neg E\wedge\neg E'))$, $e_0^{-2|D|}=1+o(1)$), the counting bound (4), and the lower bounds for the binomial coefficients and the factorials.
- **Where it differs from Theorem 64.** (i) Arrows from $v$ are prescribed (to $R$, and to $S$ if $\iota=1$), so a common arrow can start at $v$; this doubles the $v$-terms in (3), and the bound $2^{2i}/n<1/U^{2}$ of range I still makes them small. (ii) $v\in S'$ is impossible, because $y$ has a loop; this is why (J1) asks for the loop, and it removes the $\zeta$-terms of range II of Theorem 64. (iii) For $\iota=1$ the expected number is only about $n^{0.45}$, too small for the factor $n$ in range II of Theorem 64; but then $v$ is one of the $c+\ell+1$ points of $Z(S)\setminus S$, which replaces that factor by $3L$.
- **The exact expected number** (`scripts/thm139_140_expected.py`, 64 positions of $n$ per unit of $L$): minimum and maximum of $\ln E[W]$ over $L_0\le L<L_0+1$, for $L_0=20,40,80,160,320,640$:
  - $y\to s$ (8232439, 16113147): $7.6$ to $13.4$, $26.8$ to $36.6$, $66.4$ to $84.0$, $146.8$ to $180.0$, $309.3$ to $373.3$, $635.8$ to $761.2$; positive from $L\approx11.6$;
  - $y\not\to s$ (7708151, 16096759): $-2.1$ to $3.1$, $3.9$ to $13.1$, $16.5$ to $33.4$, $42.2$ to $74.7$, $94.4$ to $157.7$, $199.9$ to $324.5$; positive from $L\approx28.9$ (a grid of $1/32$ misses dips at $L=27.86$ and $28.92$).
  At $L=640$ the ratios $\ln E[W]/L$ are about $1.0$ to $1.2$ and $0.31$ to $0.5$, against the bounds $1.02$ and $0.33$ of (1).
- **Why the window $U\in(2.1L,4.2L]$.** $R$ has $U/4$ candidates in expectation and must have $\ell\approx L$ points; $\Psi$ has its maximum at $\gamma=3$, and any window of ratio $2$ around it works. Nothing was simulated.
- **The classifier.** The predicate `CentralFrames.anchorSeedSplitClass` (`A2.a23` in the scratch program of the time) accepts exactly the four classes of the corollary among all frames with at most six points; all four had status OPEN, none is absent, oscillating or almost absent by any rule.
- *Added 11 December 2026:* **Contained in Theorem 142.** [Theorem 142](142-anchor-seed-two-parts.md) generalises this theorem (the anchor may lack a loop, and the two parts of the class may have any arrows to and from $y$), and its predicate `anchorSeedTwoParts` accepts the four classes of the corollary. The rule of this theorem comes first, so they keep the status ANCHORED by it.
- Checked by a second AI session, not reviewed by a person. It found one counting slip in range III (the case $\iota=0$ counted one configuration per $v'$; now counted pointwise, with the same conclusion) and no other error; it rebuilt the frames of the hypotheses independently (exactly these four classes), re-derived bound (3) case by case, recomputed the expected numbers, and found no absence rule of the classifier that holds for any of the four classes.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct, in full: bound (3) case by case for ($\alpha$), ($\beta$), ($\gamma$), the factor $(12L2^{2i}/n)^z<(3/L)^z$, ranges II and III, and the exclusion of $v\in S'$ by the loop at $y$.
- *Lean: verified (24 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S140_full`, `S140_full_chi`, `S140_classes` (`Maths/Statements/S140.lean`, `Maths/Random/S142Part.lean`, `Maths/Random/S142SM*.lean`, on the pattern second-moment engine): the theorem as stated, at p = 1/2, limit only, and every class of the corollary (checked by `decide`), as a corollary of Theorem 142 (c₁ = c, c₂ = z, case (D)); two ranges of pairs instead of three, cruder constants, a slightly different window. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
