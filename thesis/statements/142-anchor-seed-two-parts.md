# Theorem 142: An anchor with a seed whose class has two parts

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This generalises [Theorem 140](140-anchor-seed-split-class.md). There the class $Z(S)\setminus S$ of the seed consists of two clusters $C$, $R$ with fixed arrows to and from the anchor $v$, and $v$ has a loop. Here the anchor may lack a loop, and the two clusters $c_1,c_2$ may have any arrows to and from $y$, as long as **each pair (anchor, seed) carries at most one configuration**: either the anchor tells the two parts apart, or the two parts are twins and are split by a fixed rule (the lower half by the numbering of the points). The remainder without $y$ is frame 30591 (frame 215 with a further point, whose class splits in two). That condition is what makes the count of configurations honest. For class 3382511, the same shape with one more prescribed arrow per point, the count of configurations (with a free split) grows, but the count of pairs falls, and the class is absent (merged leaves of [Theorem 90](090-criterion-with-leaves.md)). Here every configuration is fixed by its pair $(v,S)$, so the expected number below *is* the expected number of pairs (with sizes fixed), and it grows like $n^{0.45}$ or faster.

## Statement

**Theorem 142.** Let $p=\tfrac12$. Let $\mathcal F$ have the non-central points $y,h,s,c_1,c_2$ such that

- (E1) $h$ is a host for $y$ (so $h\not\to y$ and every other arrow to or from $h$ is present); the loop at $y$ is arbitrary;
- (E2) $s$ has no loop; $c_1\not\to s$, $c_2\not\to s$; every point other than $s,c_1,c_2,y$ has an arrow to $s$; the arrow $y\to s$ is arbitrary; put $\iota=1$ if $y\not\to s$ and $\iota=0$ otherwise;
- (E3) every point other than $y$ has arrows to $c_1$ and to $c_2$;
- (E4) the arrows $s\to y$, $c_i\to y$ and $y\to c_i$ are arbitrary. Write $a_i=1$ if $c_i\to y$, $b_i=1$ if $y\to c_i$, and $0$ otherwise.

All other arrows among $h,s,c_1,c_2$ are present (this follows from (E1) to (E3)). Assume one of:

- **(D)** $(a_1,b_1)\ne(a_2,b_2)$, and $\iota+\rho_1+\rho_2\le2$, where $\rho_i=1$ if $b_i=0$ or $a_1=a_2$, and $\rho_i=0$ otherwise;
- **(T)** $(a_1,b_1)=(a_2,b_2)$ with $b_1=b_2=1$, and $\iota=0$.

Then $\mathcal F$ is present.

By [Lemma 38](038-set-equations.md):

$$
N_s=\{s,c_1,c_2\}\cup\{y:\iota=1\},\quad N_{c_i}=\{y:b_i=0\},\quad N_y=\{h\}\cup\{y:\text{no loop}\}\cup\{s:s\not\to y\}\cup\{c_i:a_i=0\},\quad N_h=N_x=\emptyset .
$$

**Corollary 142.** The following 26 six-point classes were open; they satisfy the hypotheses (labelling as given) and so are present at $p=\tfrac12$. "Case" is (D) or (T); the last column is $\iota+\rho_1+\rho_2$ in case (D).

| Class | absent arrows | $y$ | $h$ | $s$ | $c_1$ | $c_2$ | case | loop at $y$ | $y\to s$ | $s\to y$ | $c_1\to y$ | $y\to c_1$ | $c_2\to y$ | $y\to c_2$ | $\iota+\rho_1+\rho_2$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 3382775 | 14 25 34 35 44 45 53 54 55 | $y_5$ | $y_2$ | $y_4$ | $y_1$ | $y_3$ | D | no | no | no | yes | yes | no | no | 2 |
| 3398895 | 15 24 25 34 44 45 53 54 55 | $y_5$ | $y_1$ | $y_4$ | $y_2$ | $y_3$ | D | no | no | no | no | yes | yes | no | 2 |
| 3534331 | 13 25 33 43 45 53 54 55 | $y_5$ | $y_2$ | $y_3$ | $y_1$ | $y_4$ | D | no | no | yes | yes | yes | no | no | 2 |
| 3601839 | 15 22 25 32 42 45 53 54 55 | $y_5$ | $y_1$ | $y_2$ | $y_3$ | $y_4$ | D | no | yes | no | yes | no | no | no | 2 |
| 3602351 | 15 22 32 42 45 53 54 55 | $y_5$ | $y_1$ | $y_2$ | $y_3$ | $y_4$ | D | no | yes | yes | yes | no | no | no | 2 |
| 3923183 | 15 24 25 34 44 53 54 55 | $y_5$ | $y_1$ | $y_4$ | $y_2$ | $y_3$ | D | no | no | yes | no | yes | yes | no | 2 |
| 7712111 | 15 23 25 33 35 43 45 54 55 | $y_5$ | $y_1$ | $y_3$ | $y_2$ | $y_4$ | D | no | yes | no | no | yes | no | no | 2 |
| 7712251 | 13 25 33 35 43 45 54 55 | $y_5$ | $y_2$ | $y_3$ | $y_1$ | $y_4$ | D | no | yes | no | yes | yes | no | no | 1 |
| 7716087 | 14 24 25 35 43 45 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | D | yes | no | no | no | yes | yes | no | 2 |
| 7728495 | 15 23 25 33 43 45 54 55 | $y_5$ | $y_1$ | $y_3$ | $y_2$ | $y_4$ | D | no | yes | yes | no | yes | no | no | 2 |
| 7728635 | 13 25 33 43 45 54 55 | $y_5$ | $y_2$ | $y_3$ | $y_1$ | $y_4$ | D | no | yes | yes | yes | yes | no | no | 1 |
| 7978231 | 14 24 25 35 43 44 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | D | no | yes | no | no | yes | yes | no | 1 |
| 7978487 | 14 25 35 43 44 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | D | no | yes | no | yes | yes | yes | no | 2 |
| 8101111 | 14 24 25 34 35 44 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | T | no | yes | no | no | yes | no | yes | - |
| 8109559 | 14 25 35 44 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | T | no | yes | no | yes | yes | yes | yes | - |
| 8166903 | 14 25 34 35 42 43 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | D | yes | yes | no | yes | no | no | no | 2 |
| 8232183 | 14 24 25 34 35 43 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | D | yes | yes | no | no | yes | no | no | 2 |
| 8240375 | 14 24 25 35 43 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | D | yes | yes | no | no | yes | yes | no | 1 |
| 8252783 | 15 23 25 33 43 54 55 | $y_5$ | $y_1$ | $y_3$ | $y_2$ | $y_4$ | D | no | yes | yes | no | yes | yes | no | 1 |
| 8363255 | 14 24 25 34 35 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | T | yes | yes | no | no | yes | no | yes | - |
| 16102907 | 13 25 32 35 43 45 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | D | yes | no | yes | yes | no | no | yes | 2 |
| 16111099 | 13 25 32 34 43 45 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | D | yes | yes | yes | yes | no | no | no | 2 |
| 16113019 | 13 23 25 34 43 45 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | D | yes | yes | yes | no | yes | no | no | 2 |
| 16117103 | 15 23 25 33 43 45 55 | $y_5$ | $y_1$ | $y_3$ | $y_2$ | $y_4$ | T | no | yes | yes | no | yes | no | yes | - |
| 16119291 | 13 25 32 43 45 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | D | yes | yes | yes | yes | no | no | yes | 1 |
| 16121211 | 13 23 25 43 45 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | T | yes | yes | yes | no | yes | no | yes | - |

*Proof.* The labellings can be checked directly against the absent arrows. The predicate `E1.anchorSeedTwoParts` accepts 43 classes with at most six points (none with four or five). These are the 26 above and 17 that were already present (ANCHOR 7577079, 7839223, 8101367, 8363511, 16104955, 16117243, 16121339; ANCHORED 7708151, 8232439, 8240631, 8371703, 16096759, 16113147, 16236285, the four of Theorem 140 among them; SEED 16236477, 16236511; SOURCE 8252923). None is absent, oscillating or almost absent. **Q.E.D.**

## Proof

Notation: $L=\log_2n$; for a point $v$, $\mathrm{Pre}(v)$ is the set of points $\ne v$ with an arrow to $v$, and $\mathrm{Zv}(v)$ the set of points $\ne v$ with none. $E_*$ is the event of [Theorem 64](064-anchor-with-seed.md): for all points $v,w$, $w$ has at least $5L$ successors in $\mathrm{Pre}(v)$ and at least $5L$ in $\mathrm{Zv}(v)$; $P(\neg E_*)\to0$.

### Sizes and configurations

Let $k$ be the smallest integer with $U:=n2^{-k}\le4.2L$, and $c=\lceil L\rceil+1$. So $2.1L<U\le4.2L$, $L-\log_2L-3<k<L-\log_2L-1$, $\mu:=n2^{-c}\in(\frac14,\frac12]$ (as in Theorem 140).

A **configuration** is a tuple $\omega=(v,S,C_1,C_2)$ of a point $v$ and disjoint sets $S,C_1,C_2$ of $k,c,c$ points not containing $v$. Write $K=C_1\cup C_2$ and $T=S\cup K$. **In case (T)** a configuration must in addition have $C_1$ equal to the set of the $c$ smallest points of $K$ (the points are numbered $1,\dots,n$); then $\omega$ is determined by $(v,S,K)$.

The *prescribed arrows from $v$*: let $R=\bigcup\{C_i:\rho_i=1\}$ in case (D), and $R=\emptyset$ in case (T). For $u\in C_i\subseteq R$ the arrow $v\to u$ is prescribed to be present iff $b_i=1$. (In case (D), $\rho_i=1$ with $b_i=1$ happens only when $a_1=a_2$, and then $b_1\ne b_2$.)

Let $H_\omega$ be the event that

- (h1) $S$ is independent;
- (h2) no point of $K$ sends an arrow into $S$; if $\iota=1$, $v$ sends no arrow into $S$;
- (h3) for $u\in S$ the arrow $u\to v$ is present iff $s\to y$; for $u\in C_i$ it is present iff $a_i=1$; for $u\in R\cap C_i$ the arrow $v\to u$ is present iff $b_i=1$;
- (h4) $v$ has a loop iff $y$ has one;
- (h5) every point outside $T\cup\{v\}$ sends an arrow into $S$, and so does $v$ if $\iota=0$;
- (h6) for $i=1,2$: every point other than $v$ sends an arrow into $C_i$, and so does $v$ if $b_i=1$ and $\rho_i=0$.

(h1) to (h4) prescribe the state of every arrow of

$$
F_\omega=(T\times S)\cup\big(\{v\}\times S\text{ if }\iota=1\big)\cup\big((T\cup\{v\})\times\{v\}\big)\cup(\{v\}\times R),\qquad f:=|F_\omega|=(k+2c)k+\iota k+(k+2c+1)+(\rho_1+\rho_2)c
$$

(with $\rho_1=\rho_2=0$ in case (T)). (h5) concerns arrows into $S$ that start outside $T$, and start at $v$ only if $\iota=0$; (h6) concerns arrows into $C_i$ that do not start at $v$, or start at $v$ only if $\rho_i=0$. So the three groups concern disjoint sets of arrows, and

$$
\pi:=P(H_\omega)=2^{-f}(1-2^{-k})^{n-k-2c-\iota}(1-2^{-c})^{n-\rho_1}(1-2^{-c})^{n-\rho_2},\qquad E[W]=N\pi,
$$

where $W$ is the number of configurations with $H_\omega$, and $N=n\binom{n-1}k\binom{n-1-k}c\binom{n-1-k-c}c$ in case (D), $N=n\binom{n-1}k\binom{n-1-k}{2c}$ in case (T).

**Each pair $(v,S)$ carries at most one configuration.** If $H_\omega$ holds then, by (h1), (h2), (h5), $Z(S)\setminus S=K\cup\{v:\iota=1\}$. So $S$ and $v$ determine $K$. The split is determined too: in case (D) with $a_1\ne a_2$, $C_i=\{u\in K:u\to v\text{ iff }a_i=1\}$ by (h3); in case (D) with $a_1=a_2$ (then $\rho_1=\rho_2=1$, $b_1\ne b_2$), $C_i=\{u\in K:v\to u\text{ iff }b_i=1\}$ by (h3); in case (T) by the rule. Hence for a given $S$ at most $n$ configurations have $H_\omega$, one for each $v$; if $\iota=1$, at most $2c+1$, since then $v\in Z(S)\setminus S$.

### A configuration gives a partition

Suppose $E_*$ and $H_\omega$. Put $P_y=\{v\}$, $P_s=S$, $P_{c_i}=C_i$, $P_h=\mathrm{Zv}(v)\setminus T$, $A=\mathrm{Pre}(v)\setminus T$. These six sets are disjoint, non-empty and cover all points. Lemma 38:

- $Z(S)=S\cup K\cup\{v:\iota=1\}=\bigcup_{t\in N_s}P_t$ by (h1), (h2), (h5).
- $Z(C_i)$: if $b_i=0$ then $\rho_i=1$, $v$ sends no arrow into $C_i$ (h3) and every other point sends one (h6): $Z(C_i)=\{v\}$. If $b_i=1$: $v$ sends an arrow into $C_i$, by (h3) if $\rho_i=1$ (all arrows $v\to C_i$ present) and by (h6) if $\rho_i=0$; with (h6), $Z(C_i)=\emptyset$. This is $\bigcup_{t\in N_{c_i}}P_t$.
- $Z(\{v\})$: all of $P_h$ (definition), the points of $S$ iff $s\not\to y$, of $C_i$ iff $a_i=0$ (h3), $v$ iff $y$ has no loop (h4); the points of $A$ send an arrow to $v$. This is $\bigcup_{t\in N_y}P_t$.
- $Z(P_h)=Z(A)=\emptyset$ by $E_*$, since $|T|\le3L+5<5L$.

So it suffices to show $P(W=0)\to0$.

### The expected number

As in Theorem 140: $(1-2^{-k})^n\ge e^{-U-U^2/n}$, $(1-2^{-c})^n\ge e^{-1/2-o(1)}$, $\binom{n-1}k\ge\frac12n^k/k!$ and so on, $n^k2^{-k^2}=U^k$, $n^{2c}2^{-2ck}=U^{2c}$. The remaining factors of $2^{-f}$ are $2^{-k}$ (arrows $S\to v$), $2^{-2c}$ (arrows $K\to v$), $\frac12$ (loop), $2^{-\iota k}$ and $2^{-(\rho_1+\rho_2)c}$. In case (T), $\binom{n-1-k}{2c}\ge\frac12 n^{2c}/(2c)!$ and $(2c)!\le4^{c}(c!)^2$, so case (T) gives the same bound as case (D) with $\rho_1=\rho_2=1$. Hence, with $\rho_i$ replaced by $1$ in case (T),

$$
E[W]\ge\frac1{100}\,n\,2^{-\iota k}\,\frac{(U/2)^k}{k!}\,\frac{(U/2^{1+\rho_1})^c}{c!}\,\frac{(U/2^{1+\rho_2})^c}{c!}\,e^{-U}.
$$

With $U=\gamma L$, $\gamma\in(2.1,4.2]$, $n2^{-\iota k}\ge n^{1-\iota}U^\iota$, and the estimates of Theorem 140 ($(eU/2k)^k\ge L^{-C}(e\gamma/2)^L$; $(eU/2^{1+\rho}c)^c\ge e^{-3}(e\gamma/2^{1+\rho})^L$ since $e\gamma/4>1$):

$$
E[W]\ge\frac{c_1}{L^{C}}\exp\Big(L\big[3+3\ln\gamma-\gamma-(2+\iota+\rho_1+\rho_2)\ln2\big]\Big).
$$

In case (D) $\iota+\rho_1+\rho_2\le2$, and in case (T) it is $0+1+1=2$. So the bracket is at least $\Psi(\gamma)-\ln2$ with $\Psi(\gamma)=3+3\ln\gamma-3\ln2-\gamma$ of Theorem 140, which is at least $1.026-0.693=0.333$ on the window. So

$$
E[W]\ge n^{0.45}\quad\text{for large }n, \tag{1}
$$

and $E[W]\ge n^{1.4}$ if $\iota+\rho_1+\rho_2\le1$. The terms: $\ln2$ for the anchor, $1+\ln\gamma$ for each of the three sets, $-\gamma$ for the class having exactly $2c$ points, and $-\ln2$ for each prescribed arrow per point (one at $v$ for each point of $T$, one more for $S$ if $\iota=1$ and for $C_i$ if $\rho_i=1$; in case (T) the factor $4^{-c}$ for the fixed split plays the role of $\rho_1=\rho_2=1$).

**Exact values** (`scripts/thm142_expected.py`, 64 positions of $n$ per unit of $L$; min and max of $\ln E[W]$ over $L_0\le L<L_0+1$):

| parameters (classes) | $L_0=20$ | 40 | 80 | 160 | 320 | 640 | $\ln E[W]>0$ from |
|---|---|---|---|---|---|---|---|
| (D), $\iota=1$, $\rho_1+\rho_2=1$ (3382775, 3398895, 3534331, 3923183, 7716087, 16102907) | $-2.1..3.1$ | $3.9..13.1$ | $16.5..33.4$ | $42.2..74.7$ | $94.4..157.7$ | $199.9..324.5$ | $L\approx28.9$ |
| (D), $\iota=0$, $\rho_1+\rho_2=2$ (3601839, 3602351, 7712111, 7728495, 7978487, 8166903, 8232183, 16111099, 16113019) | $-7.6..-1.8$ | $-2.3..7.5$ | $9.5..27.2$ | $34.5..67.8$ | $86.1..150.1$ | $190.8..316.2$ | $L\approx48.7$ |
| (D), $\iota+\rho_1+\rho_2=1$ (7712251, 7728635, 7978231, 8240375, 8252783, 16119291) | $7.6..13.4$ | $26.8..36.6$ | $66.4..84.0$ | $146.8..180.0$ | $309.3..373.3$ | $635.8..761.2$ | $L\approx11.6$ |
| (T) (8101111, 8109559, 8363255, 16117103, 16121211) | $-5.5..0.3$ | $0.2..10.0$ | $12.3..30.0$ | $37.7..70.9$ | $89.6..153.6$ | $194.6..320.0$ | $L\approx39.4$ |

The first and third rows coincide with the two rows of Theorem 140 (the same exponent). At $L=1000$ the ratios $\ln E[W]/L$ are $0.35$, $0.34$, $1.03$, $0.34$.

### The second moment

$E[W^2]=\sum P(H_\omega\wedge H_{\omega'})$ over pairs $\omega=(v,S,C_1,C_2)$, $\omega'=(v',S',C_1',C_2')$; $i=|S\cap S'|$, $m=k-i$. Unlike Theorem 140, $v\in S'$ and $v'\in S$ are possible (if $y$ has no loop), and arrows *from* $v$ to both parts of the class may be prescribed. The three ranges are those of Theorems 64 and 140.

**Range I: $m>L/2$.** Then $2^i<2^kn^{-1/2}=\sqrt n/U$.

*One pair.* Exactly as in Theorem 140 (one pair), with $D=T\cup T'\cup\{v,v'\}$, $|D|\le7L$: keep the prescribed arrows of both configurations, and for $u\notin D$ the requirements that $u$ sends an arrow into each of $S,C_1,C_2,S',C_1',C_2'$ (all other requirements are dropped). This gives

$$
P(H_\omega\wedge H_{\omega'})\le(1+o(1))\,\pi^2\,2^{\Lambda}\,\Delta,\qquad\Lambda=|F_\omega\cap F_{\omega'}|, \tag{2}
$$

with $\Delta=\exp(4n\sum_{X,X'}2^{-|X|-|X'|+|X\cap X'|})$ over $X\in\{S,C_1,C_2\}$, $X'\in\{S',C_1',C_2'\}$; $\Delta\le e^{36U}\le e^{152L}$ always, and $\Delta\le e^{C/L}$ when there is no large overlap ($|X\cap X'|>|X'|-2\log_2L$), since all sizes are at least $k$ and $n2^{-k}\le U$. Nothing here uses the loop or the arrows at $v$: $F_\omega\subseteq(T\cup\{v\})^2$, so the prescribed arrows lie inside $D$.

*The number $\Lambda$ (new).* Let $A$ be the sum of the eight cells $|X\cap Y'|$ other than $S\cap S'$, so $|T\cap T'|=i+A$. The arrows of $F_\omega$ are of four kinds: (a) $x\to w$, $x\in T$, $w\in S$; (b) $v\to w$, $w\in S$ (if $\iota=1$); (c) $x\to v$, $x\in T\cup\{v\}$; (d) $v\to w$, $w\in R$. Since $v\notin T$, an arrow of $F_\omega$ touches $v'$ only if $v'\in T\cup\{v\}$, and an arrow of $F_{\omega'}$ touches $v$ only if $v\in T'\cup\{v'\}$.

- A common arrow touching neither $v$ nor $v'$ is of kind (a) for both: it lies in $(T\cap T')\times(S\cap S')$. At most $(i+A)i$.
- Consider the statements (α) $v=v'$; (β) $v\in T'$; (γ) $v'\in T$. If none holds, no common arrow touches $v$ or $v'$. At most two hold, and (α) excludes the other two.
- (α): common arrows ending at $v$ start in $(T\cup\{v\})\cap(T'\cup\{v\})$: at most $i+A+1$. Common arrows starting at $v$ and ending elsewhere end in $(S\cup R)\cap(S'\cup R')\subseteq T\cap T'$: at most $i+A$.
- (β): the arrows of $F_{\omega'}$ that touch $v$ are $v\to w$ with $w\in S'$ (kind (a'), as $v\in T'$), $v\to v'$ (kind (c')), and, if $v\in S'$, $x\to v$ with $x\in T'$; and $v'\to v$ (kinds (b'), (d')). The arrows of $F_\omega$ that start at $v$ end in $S\cup R\cup\{v\}$, and those that end at $v$ start in $T\cup\{v\}$. So the common arrows starting at $v$ end in $(S'\cap(S\cup R))\cup(S'\cap\{v\})\cup(\{v'\}\cap(S\cup R\cup\{v\}))$: at most $i+A+2$; the common arrows ending at $v$ and not starting at $v$ start in $(T\cap T')\cup(\{v'\}\cap T)$: at most $i+A+1$. Total at most $2i+2A+3$.
- (γ): symmetric, at most $2i+2A+3$.

(Arrows between $v$ and $v'$ may be counted twice; this only weakens the bound.) So

$$
\Lambda\le i^2+iA+z\,(2i+2A+3), \tag{3}
$$

with $z\le2$ the number of statements that hold. (Theorem 140 has $2i+2A+2$ and only $v\in C'\cup R'$ under (β); Theorem 64 has $i+A+1$.)

*Counting.* As (4) of Theorem 64 and the counting of Theorem 140: the number of $\omega'$ with given cells and given statements is at most $(1+o(1))N(5L^2/n)^{i+A}(4L/n)^z$. For (α) $v'$ has one choice instead of $n$; for (β) $v$ is one of the at most $k+2c\le4L$ points of $T'$; for (γ) $v'$ is one of the at most $4L$ points of $T$. In case (T) the cells are taken against $S'$ and $K'$ (the configuration is determined by $(v',S',K')$), and the count is relative to $N$ for case (T); the products of sizes are at most $k\cdot2c$, $(2c)^2\le5L^2$. There are at most $(A+1)^8$ cell patterns with a given $A$ and $5$ combinations of statements.

*Summing.* By (2), (3) and the counting, relative to $E[W]^2$ the pairs with given cells and statements contribute at most $(1+o(1))\Delta$ times

$$
\Big(\frac{5L^22^i}n\Big)^i\Big(\frac{5L^2\,2^{\,i+2z}}n\Big)^A\Big(\frac{32L\,2^{2i}}n\Big)^z\le\Big(\frac{3L}{\sqrt n}\Big)^i\Big(\frac{40L}{\sqrt n}\Big)^A\Big(\frac8L\Big)^z,
$$

using $2^i<\sqrt n/U$ and $U>2.1L$ (so $32L\,2^{2i}/n<32L/U^2<8/L$). Without a large overlap the sum over everything is $1+o(1)$ (the term $i=A=z=0$ is $1$, the rest is $O(L/\sqrt n+1/L)$). A large overlap is not $S\cap S'$ (as $i<k-L/2$), so $A>L/2$, and these pairs contribute at most $e^{152L}\sum_{A>L/2}(A+1)^8(40L/\sqrt n)^A\cdot O(1)\to0$. Range I contributes at most $(1+o(1))E[W]^2$.

**Range II: $1\le m\le L/2$ (changed).** Fix $S,S'$ with $|S\cap S'|=i$. For the given $S'$ at most $b$ configurations $\omega'$ have $H_{\omega'}$ ($b=n$ if $\iota=0$, $b=2c+1\le3L$ if $\iota=1$), and only if $S'$ is independent. So the pairs with these sets contribute at most $b\sum_\omega P(H_\omega\wedge S'\text{ independent})$, over the $\omega$ with first set $S$.

For such $\omega$ let $a_3=|K\cap S'|$ (points of $S'\setminus S$) and $\zeta=1$ if $v\in S'$ (then $v\in S'\setminus S$), $\zeta=0$ otherwise. "$S'$ independent" prescribes the $k^2$ arrows of $S'\times S'$; those already prescribed by $H_\omega$ form $F_\omega\cap(S'\times S')$, which consists of $(T\cap S')\times(S\cap S')$ ($(i+a_3)i$ arrows) and, if $\zeta=1$, of arrows touching $v$: from $(T\cup\{v\})\cap S'$ to $v$ (at most $i+a_3+1$), from $v$ to $S\cap S'$ if $\iota=1$ (at most $i$), from $v$ to $R\cap S'$ (at most $a_3$). Dropping (h5), (h6) for the points of $S'$ costs a factor $1+O(L^2/n)$, and the rest of $H_\omega$ concerns arrows outside $S'\times S'$. So

$$
P(H_\omega\wedge S'\text{ independent})\le(1+o(1))\,\pi\,2^{-m(2k-m)}\,2^{\,ia_3+\zeta((1+\iota)i+2a_3+1)} .
$$

The number of $\omega$ with the given $S$, $a_3$, $\zeta$ is at most $(1+o(1))\,N_K\,(4mL/n)^{a_3}$ times $n$ (if $\zeta=0$) or $m$ (if $\zeta=1$), where $N_K=N/(n\binom{n-1}k)$. With $2^i\le n/U$: $(4mL/n)2^i\le4mL/U\le2m$; and the factor for $\zeta=1$ relative to $n$ is $m2^{(1+\iota)i+1}4^{a_3}/n\le4^{a_3}\cdot(2m/U)$ if $\iota=0$ and $\le4^{a_3}\cdot2mn/U^2$ if $\iota=1$. Summing over $a_3\le m$ and $\zeta$:

$$
\sum_\omega P(H_\omega\wedge S'\text{ independent})\le C\,nN_K\,\pi\,2^{-m(2k-m)}(8m)^m\,\big(1+\iota\,2mn/U^2\big).
$$

With $\binom nk\binom km\binom{n-k}m\le2\binom{n-1}k(kn)^m$ pairs $(S,S')$, the pairs with a given $m$ contribute, relative to $E[W]^2$, at most

$$
\frac{C'\,b}{E[W]}\Big(\frac{8mkU^22^m}n\Big)^m\big(1+\iota\,2mn/U^2\big).
$$

- $\iota=0$ ($b=n$): for $m=1$ this is $O(L^3)/E[W]$; for $m\ge2$, with $2^m\le\sqrt n$, $kU^2\le18L^3$, $2m\le L$, it is at most $n\,(72L^4/\sqrt n)^m/E[W]$, summing to $O(L^8)/E[W]$.
- $\iota=1$ ($b\le3L$): for $m=1$, $3L\cdot O(L^3/n)\cdot O(n/L)/E[W]=O(L^3)/E[W]$; for $m\ge2$, $3L\,(72L^4/\sqrt n)^m\,O(n/L)/E[W]$, summing to $O(L^8)/E[W]$.

All tend to $0$ by (1). (In Theorem 140 $\zeta=1$ was impossible because of the loop; in Theorem 64 no arrows from $v$ were prescribed, so the $\zeta$-factor was $2^{i+a_3+1}$.)

**Range III: $S=S'$ (changed).**

- $\iota=0$: $K=K'=Z(S)\setminus S$, so $T=T'$ and $v,v'\notin T$. If $v=v'$ the split is the same (determined by $v$ in case (D), by the rule in case (T)), so $\omega=\omega'$; these pairs give $E[W]$. If $v'\ne v$, $H_{\omega'}$ prescribes the $k+2c$ arrows from $T$ to $v'$; they end at a point outside $T\cup\{v\}$, while every arrow prescribed or required by $H_\omega$ ends in $S$, in $K$ or at $v$. So $P(H_\omega\wedge H_{\omega'})\le\pi\,2^{-k-2c}$. Per $\omega$ there are fewer than $n$ choices of $v'$ and at most $\binom{2c}c\le4^c$ splits (one in case (T)), so these pairs contribute at most $E[W]\,n\,4^c2^{-k-2c}=U\,E[W]=o(E[W]^2)$.
- $\iota=1$ (case (D) only): $K\cup\{v\}=K'\cup\{v'\}=Z(S)\setminus S$. If $v=v'$ then $\omega=\omega'$. If $v'\ne v$ then $v'\in K$, at most $2c$ choices, and given $H_\omega$ and $v'$ at most one $\omega'$ can hold (its class and split are determined by $S$ and $v'$). Counting pointwise, these pairs contribute at most $2c\,E[W]=O(L)E[W]$.

**Conclusion.** $E[W^2]\le(1+o(1))E[W]^2+O(L)E[W]$, and $E[W]\to\infty$ by (1). Chebyshev's inequality gives $P(W=0)\to0$, and with $P(\neg E_*)\to0$ the theorem follows. **Q.E.D.**

## Remarks and checks

- **Why the count is honest.** The brief for these classes warned that for frame 215 with an anchor the expected number of configurations misleads (class 3382511). The difference is the split. In 3382511 (absent arrows 15 24 25 34 35 44 45 53 54 55; here $\iota=1$, $c_1\not\to y$, $c_2\not\to y$, $y\not\to c_1$, $y\to c_2$) the points of the class that have no arrow from $v$ may go to either part, and the count of (anchor, seed, division) counts every division. Counting pairs instead, the class must be split by $v$ as in case (D) with $a_1=a_2$, which costs $\rho_1=\rho_2=1$, so $\iota+\rho_1+\rho_2=3$: the exponent is $\Psi-2\ln2<0$ (about $-0.17L$ at $\gamma=3$), in agreement with the falling count of pairs in `scripts/frame215_anchor_seeds.py` and with the merged-leaves rule of Theorem 90. Here each $(v,S)$ has at most one configuration, so $E[W]$ is the expected number of pairs with these sizes.
- **Where the condition $\iota+\rho_1+\rho_2\le2$ comes from.** The exponent is $3+3\ln\gamma-\gamma-(2+\iota+\rho_1+\rho_2)\ln2$, at most $3\ln3-(\iota+\rho_1+\rho_2+2)\ln2$ at $\gamma=3$: positive ($0.52$) for $\iota+\rho_1+\rho_2=2$, negative ($-0.17$) for $3$. Among the six-point classes of this shape (79 classes), every class with the value $\ge3$ (and every twin class not covered by (T)) is either already absent or has $c_1\to y$, $c_2\to y$ (six of those are present by other constructions: 7847415, 8109815, 16236023, 7716343, 16104951, 3923447; two were open, 4126639 and 16236157, and both are absent by [Theorem 144](144-merged-leaves-as-pins.md)); no class with value $\le2$ is absent. So the condition is close to the truth for this shape, but it is not claimed that the classes with value $3$ are absent.
- **How fully this is written out.** The new parts in full: the configurations with two class parts and the rule for twins, the bound (3) with $v\in S'$, $v'\in S$ and arrows from $v$, range II with $\zeta=1$ and prescribed arrows from $v$, range III with the splits. Taken over from Theorem 140 (and through it from Theorem 64) without change: the bound for one pair (2) and the estimates for the binomial coefficients and factorials.
- **Simulation.** The sizes from which $E[W]>1$ at all positions are $n\approx2^{12}$ to $2^{49}$ (thresholds on a grid of $1/1024$ in $L$). The referee simulated 3382775 (case D, $\iota=1$) with a direct test of the definition of a partition over all independent $S$ and all anchors: a partition in 15 of 40 frames at $n=64$ and 8 of 16 at $n=128$, against exact expected numbers summed over all sizes of $0.48$ and $0.80$; the classes with $\iota=0$, $\rho_1+\rho_2=2$ and the twin case cannot be tested at reachable sizes.
- **The classifier.** The classifier rule `CentralFrames.anchorSeedTwoParts` accepts no class with four or five points and 43 six-point classes: the 26 of the corollary (all OPEN before) and 17 already present. None is absent, oscillating or almost absent.
- Checked by a second AI session, not reviewed by a person. It found no mathematical error in any case; it generated the frames of the hypotheses independently (79 classes of the shape, 43 accepted, the same 26 open ones), checked each row of the corollary table, the twin rule and its cost $4^{-c}$, bound (3) case by case, every range of the second moment, and every Lemma 38 equation (also by planting the configurations in 400 random frames per class: no failure), and corrected the thresholds of the exact table (a grid of $1/32$ missed dips).

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the first moment at every position (exponent $0.353$ at $\gamma=2.1$ and $0.333$ at $4.2$ when $\iota+\rho_1+\rho_2=2$; the fixed rule of the twin case costs exactly $(c!)^2/(2c)!\ge4^{-c}$); $(v,S)$ determines the configuration and the second moment is taken on $W$ itself, so nothing is overcounted; bound (3) on $\Lambda$ was derived again case by case and tested arrow by arrow on 60,000 pairs (including $v=v'$ and $v\in T'$); ranges I to III. No requirement here has probability bounded away from $1$, so dropping the requirements of the points of $D$ is legitimate; unlike Theorem 107 there are no cross terms, so no intermediate range is needed. (In range II, $\iota=1$, $m=1$, the bound is $O(L^2)/E[W]$; $O(L^3)$ is valid but loose.)
- *Corrected 12 December 2026, from the referee of appendix A1 of the monograph (an AI session):* the closed form at $\gamma=3$ was wrong (it gave $1.91$ and $1.22$); $3\ln3-(2+\iota+\rho_1+\rho_2)\ln2$ gives the stated values $0.52$ and $-0.17$.
- *Lean: verified (24 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S142_full`, `S142_full_chi`, `S142_classes` (`Maths/Statements/S142.lean`, `Maths/Random/S142Part.lean`, `Maths/Random/S142SM*.lean`, on the pattern second-moment engine): the theorem as stated, at p = 1/2, limit only, and every class of the corollary (checked by `decide`); in case (T) every split of the class is counted and paid from the first moment instead of fixing it by a rule; two ranges of pairs instead of three, cruder constants, a slightly different window. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
