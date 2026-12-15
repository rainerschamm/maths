# Theorem 64: An anchor with a seed without a loop

*Formerly Theorem I of eight-frames.md. Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Theorem 64.** Let $p=\tfrac12$. Let $\mathcal F$ have exactly the non-central points $y,h,s,c$, such that

- **(I1)** $h$ is a host for $y$;
- **(I2)** among $h,s,c$ the only absent arrows are $c\to s$ and the loop at $s$;
- **(I3)** $y$ has arrows to $s$ and to $c$.

Then $\mathcal F$ is present. The loop at $y$ and the arrows $s\to y$, $c\to y$ may be present or absent.

The five-point frames of this kind that were open before are 15163, 15227, 16187, 30167 and 30205.

Throughout, $q=\tfrac12$ and $L=\log_2n$. By (I1) to (I3) the sets of [Lemma 38](038-set-equations.md) are $N_s=\{s,c\}$, $N_c=N_h=N_x=\emptyset$, and $N_y$ consists of $h$, of $s$ and $c$ if they have no arrow to $y$, and of $y$ if it has no loop.

### Configurations

The cluster of $y$ will be a single point $v$. For a point $v$ let $\mathrm{Pre}(v)$ be the set of points other than $v$ that send an arrow to $v$, and $\mathrm{Zv}(v)$ the set of points other than $v$ that send none.

**Sizes.** Let $k$ be the smallest integer with $U:=n2^{-k}\le2\sqrt2\,L$, and $c=\lceil L\rceil+1$. So

$$
\sqrt2\,L<U\le2\sqrt2\,L,\qquad L-\log_2L-2<k<L,\qquad L+1\le c<L+2,\qquad\mu:=n2^{-c}\in(\tfrac14,\tfrac12].
$$

A **configuration** is a triple $\omega=(v,S,C)$ of a point $v$ and disjoint sets $S$, $C$ of $k$ and $c$ points that do not contain $v$. Write $T=S\cup C$. Let $H_\omega$ be the event that

- (h1) $S$ is independent;
- (h2) no point of $C$ sends an arrow into $S$;
- (h3) for every point $u$ of $S$ the arrow $u\to v$ is present if $s\to y$ is an arrow of $\mathcal F$ and absent otherwise; the same for the points of $C$ with $c\to y$;
- (h4) $v$ has a loop iff $y$ has one;
- (h5) every point outside $T$ sends an arrow into $S$ (this includes $v$);
- (h6) every point sends an arrow into $C$.

Let $W$ be the number of configurations $\omega$ for which $H_\omega$ holds.

The six requirements concern disjoint sets of arrows. (h1) to (h4) prescribe the state of every arrow in

$$
F_\omega=(T\times S)\ \cup\ \big((T\cup\{v\})\times\{v\}\big),\qquad|F_\omega|=f:=(k+c)k+k+c+1 .
$$

(h5) concerns arrows from outside $T$ into $S$, and (h6) arrows into $C$. So

$$
\pi:=P(H_\omega)=2^{-f}\,(1-2^{-k})^{n-k-c}\,(1-2^{-c})^{n},\qquad E[W]=N\pi,\qquad N=n\binom{n-1}k\binom{n-1-k}c .
$$

**$S$ determines $C$.** If $H_\omega$ holds then $C=Z(S)\setminus S$: by (h2) the points of $C$ send no arrow into $S$, and by (h5) every point outside $T$ sends one. So for a given set $S$ at most $n$ configurations $(v,S,C)$ have $H_\omega$, one for each $v$.

### A configuration gives a partition

Let $E_*$ be the event that for all points $v,w$ (equal or not), $w$ has at least $5L$ successors in $\mathrm{Pre}(v)$ and at least $5L$ in $\mathrm{Zv}(v)$. For a point $z\notin\{v,w\}$ the two arrows $w\to z$ and $z\to v$ are different arrows, and for different $z$ they are different again. So the number of successors of $w$ in $\mathrm{Pre}(v)$ is at least a binomial variable with $n-2$ trials and success probability $\frac14$; the same for $\mathrm{Zv}(v)$. Hence $P(\neg E_*)\le2n^{2}e^{-n/40}$ for large $n$.

Suppose $E_*$ and $H_\omega$ hold. Put

$$
P_y=\{v\},\qquad P_s=S,\qquad P_c=C,\qquad P_h=\mathrm{Zv}(v)\setminus T,\qquad A=\mathrm{Pre}(v)\setminus T .
$$

These five sets are disjoint and cover all points. Since $|T|<2L+2<5L$, every point sends an arrow into $P_h$ and into $A$: $Z(P_h)=Z(A)=\emptyset$. By (h1), (h2), (h5), $Z(S)=S\cup C$. By (h6), $Z(C)=\emptyset$. The points that send no arrow to $v$ are those of $P_h$, those of $S$ or $C$ as (h3) prescribes, and $v$ itself iff it has no loop (h4); this is $\bigcup_{t\in N_y}P_t$. By [Lemma 38](038-set-equations.md) it is an $\mathcal F$-partition.

So it suffices to show $P(W=0)\to0$.

### The expected number

For $0\le x\le\frac12$, $1-x\ge e^{-x-x^{2}}$. So $(1-2^{-k})^{n}\ge e^{-U-U^{2}/n}$ and $(1-2^{-c})^{n}\ge e^{-\mu-\mu^{2}/n}\ge\frac12$ for large $n$. Also $\binom{n-1}k\ge\frac12n^{k}/k!$ and $\binom{n-1-k}c\ge\frac12n^{c}/c!$ for large $n$. Since $n^{k}2^{-k^{2}}=U^{k}$ and $n^{c}2^{-ck}=U^{c}$,

$$
E[W]\ \ge\ \frac1{20}\;n\;\frac{(U/2)^{k}}{k!}\;\frac{(U/2)^{c}}{c!}\;e^{-U}.
$$

Write $U=\gamma L$ with $\gamma\in(\sqrt2,2\sqrt2\,]$, and use $r!\le e\sqrt r\,(r/e)^{r}$. Then $1<\frac{e\gamma}2<4$, and

- $\big(\frac{eU}{2k}\big)^{k}\ge\big(\frac{e\gamma}2\big)^{k}\ge\big(\frac{e\gamma}2\big)^{L}4^{-\log_2L-2}=\frac1{16L^{2}}\big(\frac{e\gamma}2\big)^{L}$, because $k<L$ and $k>L-\log_2L-2$;
- $\big(\frac{eU}{2c}\big)^{c}=\big(\frac{e\gamma}2\big)^{c}\big(\frac Lc\big)^{c}\ge\big(\frac{e\gamma}2\big)^{L}e^{-3}$, because $c\ge L$ and $(L/c)^{c}\ge(1-\frac2c)^{c}\ge e^{-3}$ for large $n$.

With $n=e^{L\ln2}$ this gives, for a constant $c_1>0$,

$$
E[W]\ \ge\ \frac{c_1}{L^{3}}\exp\Big(L\big[\ln2+2+2\ln\gamma-2\ln2-\gamma\big]\Big)=\frac{c_1}{L^{3}}\,e^{L(\Phi_1(\gamma)-\ln2)},\qquad\Phi_1(\gamma)=2+2\ln\gamma-\gamma .
$$

$\Phi_1$ is concave, with $\Phi_1(\sqrt2)=1.2789$ and $\Phi_1(2\sqrt2)=1.2510$. So $\Phi_1(\gamma)-\ln2\ge0.557$, and

$$
E[W]\ \ge\ \frac{c_1}{L^{3}}\,e^{0.557L}\ \ge\ n^{0.8}\quad\text{for large }n. \tag{1}
$$

The three terms of the exponent are: $\ln2$ for the choice of the anchor; $\Phi_1$ for the seed and its class, as for frame 215; and $-2\ln2$ because the roughly $2L$ points of $S\cup C$ must each be on a prescribed side of $v$.

`scripts/eight_frames_sizes.py` gives $\ln E[W]>0$ for all $L>14$ and $\ln E[W]\ge0.50L$ for $200\le L<1000$.

### The second moment

$E[W^{2}]=\sum_{\omega,\omega'}P(H_\omega\wedge H_{\omega'})$ over all pairs of configurations $\omega=(v,S,C)$, $\omega'=(v',S',C')$. Split the pairs by $m=k-|S\cap S'|$ into three ranges: $m>L/2$, $1\le m\le L/2$ and $m=0$. We show that the first contributes at most $(1+o(1))E[W]^{2}$, the second $o(E[W]^{2})$ and the third $(1+o(1))E[W]$.

**Range I: $m>L/2$.** Write $i=|S\cap S'|=k-m$; then $2^{i}<2^{k}n^{-1/2}=n^{1/2}/U$.

*One pair.* Let $D=T\cup T'\cup\{v,v'\}$; $|D|\le5L$. Keep of $H_\omega\wedge H_{\omega'}$ only

- the states prescribed by (h1) to (h4) for $\omega$ and for $\omega'$, that is the arrows of $F_\omega\cup F_{\omega'}$;
- for every point $u\notin D$: $u$ sends an arrow into each of $S$, $C$, $S'$, $C'$.

The first kind are arrows inside $D$, the second kind lead from outside $D$ into $D$. The first has probability at most $2^{-|F_\omega\cup F_{\omega'}|}=2^{-2f+\Lambda}$ with $\Lambda=|F_\omega\cap F_{\omega'}|$ (and probability $0$ if the two prescriptions disagree on an arrow).

For $u\notin D$ let $E_u$ be "$u$ sends an arrow into $S$ and into $C$" and $E'_u$ the same for $S'$, $C'$. Then $P(E_u)=P(E'_u)=e_0:=(1-2^{-k})(1-2^{-c})\ge\frac12$, and

$$
P(E_u\wedge E'_u)=1-P(\neg E_u)-P(\neg E'_u)+P(\neg E_u\wedge\neg E'_u)\le e_0^{2}+P(\neg E_u\wedge\neg E'_u)\le e_0^{2}\big(1+4P(\neg E_u\wedge\neg E'_u)\big),
$$

using $2e_0-1\le e_0^{2}$. If $\neg E_u\wedge\neg E'_u$, then $u$ sends no arrow into $X\cup X'$ for some $X\in\{S,C\}$ and $X'\in\{S',C'\}$. So

$$
P(\neg E_u\wedge\neg E'_u)\le\sum_{X,X'}2^{-|X|-|X'|+|X\cap X'|},\qquad n\,2^{-|X|-|X'|+|X\cap X'|}\le U\cdot2^{-(|X'|-|X\cap X'|)},
$$

because $n2^{-|X|}\le U$ for both sizes. Put

$$
\Delta=\exp\Big(4n\sum_{X,X'}2^{-|X|-|X'|+|X\cap X'|}\Big).
$$

Then $\Delta\le e^{16U}\le e^{46L}$ in every case. Say that the pair has a *large overlap* if $|X\cap X'|>|X'|-2\log_2L$ for one of the four choices of $X,X'$. Without a large overlap every term of the sum is at most $U/(nL^{2})\le3/(nL)$, and $\Delta\le e^{48/L}$.

The events for different $u$ are independent of each other and of the first kind. Since $e_0\ge1-2U/n$ and $|D|\le5L$, we have $e_0^{-2|D|}=1+O(L^{2}/n)$, and $e_0^{\,2n}\le\big[(1-2^{-k})^{n-k-c}(1-2^{-c})^{n}\big]^{2}$. Altogether

$$
P(H_\omega\wedge H_{\omega'})\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta, \tag{2}
$$

where the $o(1)$ depends only on $n$.

*The number $\Lambda$.* Let

$$
a_1=|S\cap C'|,\quad a_2=|C\cap C'|,\quad a_3=|C\cap S'|,\quad A=a_1+a_2+a_3,
$$

so that $|T\cap T'|=i+A$. Let $z$ be the number of the following three statements that hold: $v'\in S$; $v\in S'$; $v=v'$. (The third excludes the other two, so $z\le2$.) From $F_\omega=(T\times S)\cup((T\cup\{v\})\times\{v\})$ and the same for $\omega'$,

the set $F_\omega\cap F_{\omega'}$ is the union of four parts:

- $(T\cap T')\times(S\cap S')$, with $(i+A)\,i$ elements;
- $\big(T\cap(T'\cup\{v'\})\big)\times\{v'\}$ if $v'\in S$, and empty otherwise;
- $\big((T\cup\{v\})\cap T'\big)\times\{v\}$ if $v\in S'$, and empty otherwise;
- $\big((T\cup\{v\})\cap(T'\cup\{v'\})\big)\times\{v\}$ if $v=v'$, and empty otherwise.

Each of the last three has at most $|T\cap T'|+1=i+A+1$ elements. Hence

$$
\Lambda\le i^{2}+iA+z\,(i+A+1). \tag{3}
$$

*Counting.* Fix $\omega$, and count the $\omega'$ with given $i$, $a_1$, $a_2$, $a_3$ and given truth values of the three statements.

- $S'$ consists of $i$ points of $S$, $a_3$ points of $C$, the point $v$ if $v\in S'$, and other points. With $\zeta=1$ if $v\in S'$ and $\zeta=0$ otherwise, the number of choices is at most $\binom ki\binom c{a_3}\binom n{k-i-a_3-\zeta}\le(1+o(1))\binom{n-1}k\,k^{i}c^{a_3}\big(\tfrac k{n-k}\big)^{i+a_3+\zeta}$, because $\binom n{k-j}\le\binom nk\big(\frac k{n-k}\big)^{j}$ and $\binom nk=\frac n{n-k}\binom{n-1}k$.
- $C'$ has $a_1$ points of $S$ and $a_2$ of $C$: at most $\binom k{a_1}\binom c{a_2}\binom n{c-a_1-a_2}\le(1+o(1))\binom{n-1-k}c\big(\tfrac{kc}{n-c}\big)^{a_1}\big(\tfrac{c^{2}}{n-c}\big)^{a_2}$.
- $v'$: at most $n$ choices; at most $k$ if $v'\in S$; one if $v'=v$.

Since $k<c<L+2$, each of $\frac{k^{2}}{n-k}$, $\frac{kc}{n-c}$, $\frac{c^{2}}{n-c}$ is at most $2L^{2}/n$ and $\frac k{n-k}\le\frac{2L}n$, for large $n$. So the number of such $\omega'$ is at most

$$
(1+o(1))\,N\,\Big(\frac{2L^{2}}n\Big)^{i+A}\Big(\frac{2L}n\Big)^{z}. \tag{4}
$$

*Summing.* By (2), (3), (4), the pairs with given $i$, $a_1,a_2,a_3$ and given statements contribute to $E[W^{2}]/(N\pi)^{2}$ at most $(1+o(1))\,\Delta$ times

$$
\Big(\frac{2L^{2}}n\Big)^{i+A}\Big(\frac{2L}n\Big)^{z}2^{\,i^{2}+iA+z(i+A+1)}=\Big(\frac{2L^{2}2^{i}}n\Big)^{i}\Big(\frac{2L^{2}2^{i+z}}n\Big)^{A}\Big(\frac{4L\,2^{i}}n\Big)^{z}\le\Big(\frac{2L}{\sqrt n}\Big)^{i}\Big(\frac{6L}{\sqrt n}\Big)^{A}\Big(\frac3{\sqrt n}\Big)^{z},
$$

using $2^{i}/n<1/(U\sqrt n)\le1/(\sqrt2\,L\sqrt n)$ and $z\le2$. For a given $A$ there are at most $(A+1)^{2}$ triples $(a_1,a_2,a_3)$, and there are at most $5$ combinations of the three statements, one of them with $z=0$.

- *Pairs without a large overlap.* Here $\Delta\le e^{48/L}$, and the sum over all $i\ge0$, $A\ge0$ and all combinations is at most
  $$
  e^{48/L}\Big(1-\frac{2L}{\sqrt n}\Big)^{-1}\sum_{A\ge0}(A+1)^{2}\Big(\frac{6L}{\sqrt n}\Big)^{A}\Big(1+\frac{12}{\sqrt n}\Big)=1+o(1).
  $$
- *Pairs with a large overlap.* The overlap is not $S\cap S'$, because $i<k-L/2<k-2\log_2L$. So it is one of $a_1,a_2,a_3$, and $A>k-2\log_2L>L/2$ for large $n$. With $\Delta\le e^{46L}\le n^{67}$ these pairs contribute at most $2n^{67}\sum_{A>L/2}(A+1)^{2}(6L/\sqrt n)^{A}\to0$.

So range I contributes at most $(1+o(1))(N\pi)^{2}=(1+o(1))E[W]^{2}$.

**Range II: $1\le m\le L/2$.** Fix $S$ and $S'$ with $|S\cap S'|=i=k-m$. For the given $S'$ at most $n$ configurations $\omega'$ can have $H_{\omega'}$, and only if $S'$ is independent. So

$$
\sum_{\omega,\omega'}1[H_\omega]\,1[H_{\omega'}]\le n\sum_{\omega}1[H_\omega\wedge S'\text{ independent}],
$$

where the sums are over the configurations with these sets $S$, $S'$.

For $\omega=(v,S,C)$ let $a_3=|C\cap S'|$ and $\zeta=1$ if $v\in S'$, $\zeta=0$ otherwise. The event "$S'$ independent" prescribes the $k^{2}$ arrows of $S'\times S'$. Of these, $F_\omega\cap(S'\times S')$ are prescribed by $H_\omega$ already; that set is $\big((T\cap S')\times(S\cap S')\big)\cup\big(((T\cup\{v\})\cap S')\times(\{v\}\cap S')\big)$ and has $(i+a_3)\,i+\zeta\,(i+a_3+1)$ elements. Drop the requirements (h5) and (h6) for the points of $S'$. Those that remain concern arrows that start outside $S'$, so they are independent of "$S'$ independent"; and dropping at most $k$ factors $1-2^{-k}$ and $k$ factors $1-2^{-c}$ from $\pi$ costs a factor $1+O(L^{2}/n)$. Since $k^{2}-i^{2}=m(2k-m)$,

$$
P(H_\omega\wedge S'\text{ independent})\le(1+o(1))\,\pi\,2^{-m(2k-m)}\,2^{\,i\,a_3+\zeta(i+a_3+1)} .
$$

The points of $C\cap S'$ lie in $S'\setminus S$, which has $m$ points; so does $v$ if $\zeta=1$. The number of $\omega$ with the given $S$ and given $a_3$, $\zeta$ is therefore at most

$$
(1+o(1))\,\binom{n-1-k}c\Big(\frac{mc}{n-c}\Big)^{a_3}\cdot\begin{cases}n&\zeta=0\\ m&\zeta=1.\end{cases}
$$

Now $2^{i}\le2^{k}=n/U$, so $\frac{mc}{n-c}2^{i}\le m\cdot\frac{c}{U}\cdot\frac n{n-c}\le m$ for large $n$ (as $c/U<(L+2)/(\sqrt2L)$), and $m\,2^{i+a_3+1}\le n\,\frac{2m}U\,2^{a_3}\le2n\,2^{a_3}$. Summing over $\zeta$ and $a_3\le m$:

$$
\sum_{\omega}P(H_\omega\wedge S'\text{ independent})\le(1+o(1))\,n\binom{n-1-k}c\,\pi\,2^{-m(2k-m)}\sum_{a_3=0}^{m}m^{a_3}\big(1+2\cdot2^{a_3}\big)\le7\,n\binom{n-1-k}c\,\pi\,2^{-m(2k-m)}(2m)^{m},
$$

because $\sum_{a=0}^{m}3(2m)^{a}\le6(2m)^{m}$.

There are $\binom nk\binom km\binom{n-k}m$ pairs $(S,S')$, and $\binom nk\le2\binom{n-1}k$. So the pairs of configurations with a given $m$ contribute to $E[W^{2}]$ at most

$$
14\,n\cdot N\pi\cdot\binom km\binom{n-k}m2^{-m(2k-m)}(2m)^{m}\le14\,n\,E[W]\,\Big(\frac{2m\,k\,U^{2}\,2^{m}}{n}\Big)^{m},
$$

using $\binom km\binom{n-k}m\le(kn)^{m}$ and $n2^{-2k}=U^{2}/n$. Here $kU^{2}\le8L^{3}$, $2m\le L$ and $2^{m}\le\sqrt n$. Dividing by $E[W]^{2}$, the contribution of $m$ is at most

$$
\frac{14\,n}{E[W]}\Big(\frac{8L^{4}}{\sqrt n}\Big)^{m}.
$$

For $m=1$ this is $112\,L^{4}\sqrt n/E[W]$, and the sum over $m\ge2$ is at most $2\cdot14\cdot64\,L^{8}/E[W]$. Both tend to $0$ by (1).

**Range III: $S=S'$.** Then $H_\omega\wedge H_{\omega'}$ forces $C=C'=Z(S)\setminus S$. The pairs with $\omega=\omega'$ contribute $E[W]$. If $v\ne v'$, then (h3) for $\omega'$ prescribes the $k+c$ arrows from $T$ to $v'$. They end in a point outside $T\cup\{v\}$, so none of them is involved in $H_\omega$, and $P(H_\omega\wedge H_{\omega'})\le\pi\,2^{-k-c}$. There are fewer than $n$ choices of $v'$, so these pairs contribute at most $E[W]\cdot n2^{-k-c}=E[W]\cdot U\mu/n$.

**Conclusion.** $E[W^{2}]\le(1+o(1))E[W]^{2}+(1+o(1))E[W]$. Since $E[W]\to\infty$, Chebyshev's inequality gives $P(W=0)\le E[W^{2}]/E[W]^{2}-1\to0$. With $P(\neg E_*)\to0$ the theorem follows. **Q.E.D.**

**How fully this is written out.** In full. The proof does not rely on Lemmas [47](047-pairs-of-independent-sets.md), [48](048-frame-215-few-common.md) or [63](063-determined-few-common.md); the one step taken over from Lemma 48 (the bound for the points outside both configurations) is repeated above. Compared with the proof of [Theorem 45](045-frame-215-present.md) it needs one range fewer: because $E[W]\ge n^{0.8}$, the crude bound of range II reaches down to $|S\cap S'|\ge k-L/2$, where range I takes over.

**Simulation** (`scripts/anchor_seed_sim.py`: all independent sets $S$, all anchors $v$, and a direct test of the definition of a partition): number of frames with a partition, and mean number of partitions.

| Frame | $n=64$ | $n=128$ | $n=256$ |
|---|---|---|---|
| 30205 | 57 of 100; 0.99 | 37 of 50; 1.4 | 24 of 24; 4.2 |
| 30167 | 57 of 100; 0.86 | 40 of 50; 1.9 | 22 of 24; 3.6 |
| 16187 | 59 of 100; 1.2 | 39 of 50; 1.8 | 24 of 24; 4.0 |
| 15163 | 55 of 100; 1.0 | 38 of 50; 1.6 | 22 of 24; 3.3 |
| 15227 | 55 of 100; 0.90 | 36 of 50; 1.8 | 23 of 24; 2.5 |

For frame 30205 the exact expected number of pairs $(v,S)$, summed over all sizes, is $1.16$, $1.91$, $3.71$, $7.34$ at $n=64,\dots,512$, against observed means $1.01$, $1.66$, $3.20$, $6.50$ (the observed ones also require the conditions on the two large clusters); at $n=512$ all of 12 frames had a partition.

**Other values of $p$.** The exponent is $\ln\frac1q+\Phi_1(\gamma)+\ln\pi_s+\ln\pi_c$, where $\pi_s$ and $\pi_c$ are $p$ or $q$ according to the sides of $s$ and $c$. So for $p\ne\tfrac12$ the five frames differ from each other. Only $p=\tfrac12$ is claimed.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for $p=\frac12$, fully written out; the bound for $\Lambda$ was confirmed by brute force on 200,000 pairs. The classifier rule `anchorSeed` accepts further points and then applies [Theorem 83](083-anchor-families.md) (a), not this theorem.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S064`, `S064_codes` (`Maths/Statements/S064.lean`, `Maths/Random/S064*.lean`), at p = 1/2, the limit only; frames 15163, 15227, 16187, 30167, 30205 present; the second moment of Theorem 79 generalised to prescribed present arrows; a cruder first moment (e^(L/5) instead of n^0.8). **Not verified:** the three-range split as given here, the rate. No error found. Only the standard axioms; the Lean statement was read by the author.
