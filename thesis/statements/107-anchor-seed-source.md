# Theorem 107: An anchor with a seed and a source

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for [six-point-frames.md](../six-point-frames.md). [Index and notation](README.md).*

This extends [Theorem 64](064-anchor-with-seed.md) (an anchor with a seed) by a source that only the seed misses, the situation of [Lemma 103](103-adding-a-source.md). Lemma 103 does not apply: the new cluster must lie among the points that send an arrow to the anchor, so it has only about $U/2$ candidates ($U/4$ if $y\not\to z$), less than the $(1+\delta)L$ that Lemma 103 needs at some positions of $n$. Instead the new cluster is taken to be *all* of these candidates, with a prescribed size, and the proof of Theorem 64 is repeated with one more determined level.

## Statement

**Theorem 107.** Let $p=\tfrac12$. Let $\mathcal F$ have the non-central points $y,h,s,c,z$ such that

- **(I1)–(I3)** $y,h,s,c$ satisfy the hypotheses of Theorem 64: $h$ is a host for $y$; among $h,s,c$ the only absent arrows are $c\to s$ and the loop at $s$; $y$ has arrows to $s$ and to $c$;
- **(I4)** $z$ has arrows to every point, $s\not\to z$, and every point other than $s$ and $y$ has an arrow to $z$; the arrow $y\to z$ may be present or absent.

Then $\mathcal F$ is present. (So $z\to y$ holds; the loop at $y$ and the arrows $s\to y$, $c\to y$ are arbitrary, as in Theorem 64.)

**Corollary 107.** Eleven six-point classes are present at $p=\tfrac12$: with $y\to z$, 8370173 (absent arrows 12 32 35 54 55), 4193527 (14 24 25 53 54 55), 8370109 (12 22 32 35 54 55), 3931383 (14 24 25 44 53 54 55), 3931639 (14 25 44 53 54 55); with $y\not\to z$, 8369917 (12 24 32 35 54 55), 8369839 (15 22 24 32 35 54 55), 8371901 (12 22 24 35 54 55), 4062455 (14 24 25 43 53 54 55), 3800311 (14 24 25 43 44 53 54 55), 3800567 (14 25 43 44 53 54 55).

*Proof of the corollary.* In 8370173 and 8370109: $y=y_2$, $h=y_1$, $c=y_3$, $s=y_5$, $z=y_4$ (in 8370109 $y$ has no loop). In 4193527, 3931383 and 3931639: $y=y_4$, $h=y_1$, $s=y_5$, $z=y_3$, $c=y_2$ (in the last two $y$ has no loop; in 3931639 also $y_2\to y_4$). In 8369917 and 8371901: $y=y_2$, $h=y_1$, $c=y_3$, $s=y_5$, $z=y_4$, and $y_2\not\to y_4$. In 8369839: $y=y_5$, $h=y_1$, $s=y_2$, $c=y_3$, $z=y_4$. In 4062455, 3800311, 3800567: $y=y_4$, $h=y_1$, $s=y_5$, $c=y_2$, $z=y_3$. For all eleven, `CentralFrames.anchorSeedSource` finds a labelling satisfying (I1) to (I4) (classifier status SOURCE). Five further six-point classes satisfy (I1) to (I4) and were already known to be present (4062711, 4193783, 8371965, 8372191, 8372157). **Q.E.D.**

By Lemma 38: $N_z=\{s\}$ if $y\to z$ and $N_z=\{s,y\}$ otherwise, $N_s=\{s,c\}$, $N_c=N_h=N_x=\emptyset$, and $N_y$ consists of $h$, of $s$ and $c$ if they have no arrow to $y$, and of $y$ if it has no loop ($z\to y$ holds).

## Proof

Notation as in the proof of Theorem 64: $q=\tfrac12$, $L=\log_2n$, $\mathrm{Pre}(v)$, $\mathrm{Zv}(v)$, the sizes $k,c$ with $U=n2^{-k}\in(\sqrt2L,2\sqrt2L]$ and $\mu=n2^{-c}\in(\frac14,\frac12]$, configurations $\omega=(v,S,C)$ with $T=S\cup C$, the events (h1) to (h6) and their probability $\pi$, the event $E_*$. Let $e=\lceil L\rceil$, so $n2^{-e}\le1$.

### Configurations and the partition

An **extended configuration** is $\omega^{+}=(v,S,C,Q)$ with $(v,S,C)$ a configuration and $Q$ a set of $e$ points disjoint from $T\cup\{v\}$. Let $H^{+}_\omega$ be the event that (h1) to (h6) hold and

- (h7) every point of $Q$ sends an arrow to $v$; no point of $S$ sends an arrow into $Q$; if $y\not\to z$, also $v$ sends no arrow into $Q$; and every point $u\notin T\cup Q\cup\{v\}$ that sends an arrow to $v$ (and, if $y\not\to z$, receives none from $v$) receives an arrow from $S$;
- (h8) every point outside $S$ (outside $S\cup\{v\}$ if $y\not\to z$) sends an arrow into $Q$ (this includes $C$ and $Q$ itself, and $v$ if $y\to z$).

So $Q$ is the set of points outside $T\cup\{v\}$ that send an arrow to $v$, receive none from $S$ and, if $y\not\to z$, receive none from $v$; it is determined by $(v,S)$, and for a given $S$ at most $n$ extended configurations have $H^{+}$, one for each $v$ (with $C=Z(S)\setminus S$ as in Theorem 64). Let $W$ be the number of extended configurations with $H^{+}$.

*A configuration gives a partition.* Suppose $E_*$ and $H^{+}_\omega$. Put $P_y=\{v\}$, $P_s=S$, $P_c=C$, $P_z=Q$, $P_h=\mathrm{Zv}(v)\setminus T$, $A=\mathrm{Pre}(v)\setminus(T\cup Q)$. As $|T\cup Q|<5L$, $Z(P_h)=Z(A)=\emptyset$. By (h1), (h2), (h5): $Z(S)=S\cup C$ (the points of $Q$ send into $S$ by (h5)). By (h6): $Z(C)=\emptyset$. By (h7), (h8): $Z(Q)=S$, respectively $S\cup\{v\}=P_s\cup P_y$ if $y\not\to z$. The points that send no arrow to $v$ are those of $P_h$, of $S$ and $C$ as (h3) prescribes, and $v$ iff it has no loop; the points of $Q$ send one (h7); this is $\bigcup_{t\in N_y}P_t$. By Lemma 38 this is an $\mathcal F$-partition. So it suffices to show $P(W=0)\to0$.

### The expected number

The requirements (h7), (h8) concern arrows that (h1) to (h6) do not: (h7) arrows from $Q$ to $v$, from $S$ to points outside $T$, and from points outside $T\cup\{v\}$ to $v$; (h8) arrows into $Q$. Let $d=\frac12$ if $y\to z$ and $d=\frac14$ if $y\not\to z$ (the probability that a point has the prescribed arrows to and from $v$). For a point $u\notin T\cup\{v\}$, the last part of (h7) fails with probability $d\cdot2^{-k}$, independently for different $u$. So

$$
P(H^{+}_\omega)\ge\pi\cdot d^{e}\,2^{-ke}\,(1-d2^{-k})^{n-k-c-e-1}\,(1-2^{-e})^{n-k}\ \ge\ \pi\,d^{e}2^{-ke}e^{-dU-1-o(1)} ,
$$

and with $\binom{n-1-k-c}e\ge\frac12n^{e}/e!$ and $n^{e}d^{e}2^{-ke}=(dU)^{e}$,

$$
E[W]\ \ge\ \tfrac1{2\exp(1)}\,E[W_{64}]\;\frac{(dU)^{e}}{e!}e^{-dU},
$$

where $E[W_{64}]=N\pi$ is the expected number of Theorem 64. With $U=\gamma L$ and $e\le L+1$, Stirling's formula gives $\frac{(dU)^{e}}{e!}e^{-dU}\ge\frac c{L}\exp\big(L(1+\ln(d\gamma)-d\gamma)\big)$. With (1) of Theorem 64 the exponent of $E[W]$ per $L$ is at least $f_d(\gamma)=\Phi_1(\gamma)-\ln2+1+\ln(d\gamma)-d\gamma$, which is concave in $\ln\gamma$; on $(\sqrt2,2\sqrt2]$ its minimum is $0.490$ for $d=\frac12$ (at $\gamma=2\sqrt2$) and $0.193$ for $d=\frac14$ (at $\gamma=\sqrt2$): explicitly $f_{1/2}(\gamma)=3-2\ln2+3\ln\gamma-1.5\gamma$ and $f_{1/4}(\gamma)=3-3\ln2+3\ln\gamma-1.25\gamma$, with $f_{1/4}(\sqrt2)=0.193$ and $f_{1/4}(2\sqrt2)=0.504$. So

$$
E[W]\ \ge\ \frac{c_2}{L^{4}}\,e^{0.19L}\ \ge\ n^{0.25}\qquad\text{for large }n. \tag{1}
$$

### The second moment

$E[W^{2}]=\sum P(H^{+}_\omega\wedge H^{+}_{\omega'})$ over pairs $\omega=(v,S,C,Q)$, $\omega'=(v',S',C',Q')$. Let $i=|S\cap S'|$ and $m=k-i$, and $\varepsilon=\frac1{100}$. Four ranges.

**Range I: $i\le\varepsilon L$.** As in range I of Theorem 64, keep the prescribed arrows of both configurations and, for each point $u$ outside $D=T\cup T'\cup Q\cup Q'\cup\{v,v'\}$, its requirements: arrows into $S,C,Q$ and the last part of (h7) for $\omega$, and the same for $\omega'$. The prescribed arrows of $\omega$ form $F^{+}_\omega=(T\times S)\cup(S\times Q)\cup\big((T\cup Q\cup\{v\})\times\{v\}\big)$, together with $\{v\}\times Q$ if $y\not\to z$, and their probability is $2^{-|F^{+}_\omega\cup F^{+}_{\omega'}|}=2^{-2f^{+}+\Lambda}$ with $\Lambda=|F^{+}_\omega\cap F^{+}_{\omega'}|$. For the outside points, the bound (2) of Theorem 64 holds with $\Delta$ now summing over the pairs of failures of the requirements: "no arrow into $X\cup X'$" ($X\in\{S,C,Q\}$, $X'\in\{S',C',Q'\}$), "$u\to v$, $u\to v'$ and no arrow from $S\cup S'$ to $u$" (probability at most $2^{-|S\cup S'|}$), and mixed pairs in opposite directions (probability at most $(3L/n)^{2}$). As there, $\Delta\le e^{C U}$ always and $\Delta\le e^{C/L}$ without a large overlap ($|X\cap X'|>|X'|-2\log_2L$ for some $X,X'$). So $P(H^{+}_\omega\wedge H^{+}_{\omega'})\le(1+o(1))\,(\pi^{+})^{2}\,2^{\Lambda}\Delta$.

*The number $\Lambda$.* With $x_{XY'}=|X\cap Y'|$ and $a$ the sum of all $x_{XY'}$ over the cells other than $S\cap S'$ (classes $S,C,Q$ and $S',C',Q'$),

$$
F^{+}_\omega\cap F^{+}_{\omega'}\subseteq\big((T\cap T')\times(S\cap S')\big)\cup\big((S\cap S')\times(Q\cap Q')\big)\cup\big((T\cap S')\times(S\cap Q')\big)\cup\big((S\cap T')\times(Q\cap S')\big)\cup V,
$$

where $V$ is the set of common prescribed arrows that start or end in $v$ or $v'$; $V$ is nonempty only if $v=v'$, or $v\in T'\cup Q'$, or $v'\in T\cup Q$, and then has at most $2(i+a+1)$ elements per such statement. So, with $z\le2$ the number of these statements that hold,

$$
\Lambda\le i^{2}+i\,a+x_{CS'}x_{SQ'}+x_{SC'}x_{QS'}+2z(i+a+1)\le i^{2}+i\,a+\tfrac M2\,a+2z(i+a+1),
$$

using $xy\le M\min(x,y)\le\frac M2(x+y)$ for $x,y\le M=L+2$.

*Counting.* As (4) of Theorem 64 (with $Q$ one more class of at most $M$ points): the number of $\omega'$ with given overlaps is at most $(1+o(1))N^{+}(2L^{2}/n)^{i+a}(3L/n)^{z}$, where $N^{+}$ is the number of extended configurations.

*Summing.* A pair with given overlaps contributes, relative to $E[W]^{2}$, at most $(1+o(1))\Delta$ times

$$
\Big(\frac{2L^{2}2^{i}}n\Big)^{i}\Big(\frac{2L^{2}2^{\,i+M/2+2z}}n\Big)^{a}\Big(\frac{3L\,2^{2(i+1)}}n\Big)^{z}\le\Big(\frac{2L^{2}}{n^{0.99}}\Big)^{i}\Big(\frac{C L^{2}}{n^{0.48}}\Big)^{a}\Big(\frac{12L}{n^{0.98}}\Big)^{z},
$$

since $2^{i}\le n^{\varepsilon}$ and $2^{M/2}\le2\sqrt n$. Without a large overlap ($\Delta\le e^{C/L}$) the sum over all $i\le\varepsilon L$, $a$, $z$ and patterns (at most $(a+1)^{8}$ for a given $a$) is $1+o(1)$. A large overlap other than $S\cap S'$ has more than $L/2$ points counted in $a$, and then $e^{CU}(CL^{2}n^{-0.48})^{L/2}\to0$ faster than any power of $n$. So range I contributes at most $(1+o(1))E[W]^{2}$.

**Range II: $\varepsilon L<i\le L/2$.** For given $S,S'$ at most $n^{2}$ pairs of extended configurations have $H^{+}$, and only if both sets are independent. So these pairs contribute at most $n^{2}\,E[\#\{(S,S')\text{ independent},|S\cap S'|=i\}]=n^{2}E[I]^{2}h_i2^{i^{2}}$, with $I$ the number of independent $k$-sets and $h_i$ as in [Lemma 47](047-pairs-of-independent-sets.md). By Lemma 47 (a), $h_i2^{i^{2}}\le(2L^{2}/\sqrt n)^{i}$. Since $E[W]=nE[I]\rho$ with $\rho\ge1/(nE[I])\ge n^{-5.2}$ (as $E[W]\ge1$ and $E[I]\le e^{U}\le n^{4.1}$), the contribution relative to $E[W]^{2}$ is at most $(2L^{2}/\sqrt n)^{\varepsilon L}n^{10.4}\to0$.

**Range III: $1\le m\le L/2$.** As range II of Theorem 64. For given $S'$ at most $n$ extended configurations have $H^{+}$, so the pairs contribute at most $n\sum_\omega P(H^{+}_\omega\wedge S'\text{ independent})$. Drop the requirements (h5), (h6), (h8) and the last part of (h7) for the points of $S'$ (a factor $1+O(L^{2}/n)$). The arrows of $S'\times S'$ prescribed by $H^{+}_\omega$ are those of $(T\cap S')\times(S\cap S')$, of $(S\cap S')\times(Q\cap S')$ and, if $v\in S'$, of $((T\cup Q\cup\{v\})\cap S')\times\{v\}$ and (if $y\not\to z$) of $\{v\}\times(Q\cap S')$, which adds $a_4$ to the exponent below; with it the sum over $a_3,a_4,\zeta$ is at most $C(8m^{2})^{m}\le C(3m)^{2m}$. With $a_3=|C\cap S'|$, $a_4=|Q\cap S'|$ (points of $S'\setminus S$) and $\zeta=1$ if $v\in S'$:

$$
P(H^{+}_\omega\wedge S'\text{ independent})\le(1+o(1))\,\pi^{+}\,2^{-m(2k-m)}\,2^{\,i(a_3+a_4)+\zeta(i+a_3+a_4+1)+\zeta\delta a_4} ,\quad\delta=[y\not\to z],
$$

The number of extended configurations with the given $S$, $a_3$, $a_4$, $\zeta$ is at most $(1+o(1))N^{+}/\binom{n-1}k\cdot\big(\frac{mM}{n-M}\big)^{a_3+a_4}\cdot(m/n)^{\zeta}$. As in Theorem 64, $\frac{mM}{n}2^{i}\le m\frac M U\le m$ and $m2^{i+a_3+a_4+1}\le2n2^{a_3+a_4}$, so the sum over $a_3,a_4\le m$ and $\zeta$ is at most $C(3m)^{2m}$, and the pairs with a given $m$ contribute relative to $E[W]^{2}$ at most

$$
\frac{C\,n}{E[W]}\Big(\frac{9m^{2}kU^{2}2^{m}}n\Big)^{m}\le\frac{C\,n}{E[W]}\Big(\frac{C'L^{5}}{\sqrt n}\Big)^{m}.
$$

For $m=1$ the bracket is $9kU^{2}2/n\le C''L^{3}/n$, so the term is at most $CC''L^{3}/E[W]$; for $m\ge2$ the bound with $2^{m}\le\sqrt n$ gives a sum $O(L^{10}/E[W])$. Both tend to $0$ by (1). (So this range needs only that $E[W]$ grows faster than a power of $L$, not $E[W]\ge\sqrt n$.)

**Range IV: $S=S'$.** Then $C=C'$. The pairs with $\omega=\omega'$ contribute $E[W]$. If $v'\ne v$ and $v'\in Q$: since $Q$ is determined by $(v,S)$, there are at most $e$ such $v'$ for each $\omega$, and these pairs contribute at most $e\,E[W]=O(L)E[W]$. If $v'\notin Q\cup T\cup\{v\}$: drop the last part of (h7) for $u=v'$ (a factor $1+O(L/n)$); then $\omega'$ prescribes the $k+c$ arrows from $T$ to $v'$, which the remaining requirements of $H^{+}_\omega$ do not involve, so $P(H^{+}_\omega\wedge H^{+}_{\omega'})\le(1+o(1))P(H^{+}_\omega)2^{-k-c}$, and these pairs contribute at most $E[W]\,n2^{-k-c}(1+o(1))=O(E[W]\,U\mu/n)$. ($v'\in C$ is impossible, as $C=C'$.)

**Conclusion.** $E[W^{2}]\le(1+o(1))E[W]^{2}+O(L)\,E[W]$; with (1) and Chebyshev's inequality $P(W=0)\to0$, and with $P(\neg E_*)\to0$ the theorem follows. **Q.E.D.**

## Remarks

- *Added 11 December 2026:* **Contained in Theorem 139.** [Theorem 139](139-anchor-seed-source-without-arrow-to-anchor.md) drops the arrow $z\to y$; its case $z\to y$ is this theorem, and its classifier predicate `anchorSeedSourceFree` accepts all sixteen six-point classes of this one (the eleven of the corollary and five known before). The rule `anchorSeedSource` is kept, placed just before it, so the eleven classes keep the status SOURCE by this theorem.
- **The margin.** For $y\to z$: the exponent of $E[W]$ is at least $0.490L$ (the exact exponent is $3+3\ln\gamma-1.5\gamma-2\ln2$, minimum at $\gamma=2\sqrt2$); for $y\not\to z$: at least $0.193L$ (minimum at $\gamma=\sqrt2$); for $y\to z$ the exact $\ln E[W]/L$ lies between $0.28$ and $0.67$ for $60\le L\le800$ (smallest at $L\approx60.4$, just before a change of $k$) (much smaller for small $L$, e.g. $0.014$ at $L=15$); for $y\not\to z$, $\ln E[W]>0$ for all $L>51.2$, and the ratio approaches $0.193$ slowly (minimum $0.137$ over $200\le L\le800$); the anchored tree model (`scripts/anchored_tree_check.py`, [six-point-frames.md](../six-point-frames.md)) finds $+0.51$ for 8370173 with sizes optimised.
- **Why the range split.** Theorem 64 needs only two ranges because its prescribed arrows give no quadratic gain except through $S\cap S'$. The set $Q$ adds the cross terms $x_{CS'}x_{SQ'}+x_{SC'}x_{QS'}$, which cost up to $2^{M/2}\approx\sqrt n$ per overlapping point; so range I is restricted to $i\le\varepsilon L$, and the gap up to $i=L/2$ is closed by the crude bound of range II, which works because $E[I]$ and $1/\rho$ are polynomial.
- **Extension to $y\not\to z$.** Added after the first version: the new cluster must then also receive no arrow from the anchor, which leaves about $U/4$ candidates; the exponent drops to $0.193L$, which suffices because range III needs only $E[W]\to\infty$ faster than a power of $L$ (the sharper bound for $m=1$, noted by the check of the first version).
- *Checked by a second AI session, not reviewed by a person.* The extension to $y\not\to z$ was checked by a third session, which found no mathematical error (only the missing $a_4$ term in range III, now added, and wrong numbers in the margin remark, now corrected). It found a false claim in range IV (the arrows from $T$ to $v'$ are involved when $v'\in Q$, and through the last part of (h7) otherwise; now fixed, at the cost of a term $O(L)E[W]$), and three further open classes covered by the theorem (with no loop at $y$), now in the corollary. A second check confirmed the corrected proof, the corollary and the classifier rule.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the partition, the first moment (both functions concave; minima $0.490$ and $0.193$), the count of coinciding arrows (re-derived and tested arrow by arrow on 200,000 pairs, including $v=v'$ and $v$ in the other configuration's sets), and ranges I to IV; ranges II and III overlap for $i\in[k-L/2,L/2]$, which only double counts in an upper bound. The last part of (h7) is not needed for the partition; it makes $Q$ determined by $(v,S)$. (The displayed bound of range III omits the term $\zeta a_4$ for $y\not\to z$ that the sentence before it mentions.)
- *Corrected 12 December 2026, from the referee of appendix A1 of the monograph (an AI session):* the display of range III omitted the term $\zeta\delta a_4$ (the arrows from $v$ into $Q\cap S'$ when $y\not\to z$), which the sentence before it adds; its second referee check had noted this. The bound $C(8m^2)^m$ for the sum already covers it.
- *Lean: verified (24 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S107_count`, `S107_full`, `S107_full_chi`, `S107_classes` (`Maths/Statements/S107Full.lean`, with the reduction in `Maths/Statements/S107.lean`, `Maths/Random/S107Part.lean`, the engine `Maths/Random/PatSM.lean`, `PatSMFar.lean` and `Maths/Random/S107SM*.lean`): the theorem under (I1)–(I4) as stated, at p = 1/2, limit only, and the eleven classes of the corollary. Two ranges of pairs instead of four (far pairs with |S∩S'| < ⌊7L/16⌋ by a cruder count, all others close with a factor at most 126L⁴); a second anchor outside U paid for by the arrows from C instead of from S; a binomial pool factor instead of the Poisson factor; the exponent 0.19L as in the book (its minimum 0.1925 confirmed), cruder lower-order terms. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
