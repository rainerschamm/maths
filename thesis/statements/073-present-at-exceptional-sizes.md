# Theorem 73: Present at the exceptional sizes

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

[Theorem 71](071-almost-absent.md) shows that for four five-point frames the probability of a partition tends to $0$ unless the lattice $\Lambda_n$ has a point very close to $2$. This theorem treats the sizes that Theorem 71 leaves out. Together they show that these frames have no limiting probability at $p=\tfrac12$ ([Corollary 74](074-oscillating-at-half.md)).

**Theorem 73.** Let $p=\tfrac12$. Let $\mathcal F$ have the non-central points $y,h,s,c$ such that

- **(O1)** $h$ is a host for $y$;
- **(O2)** among $h,s,c$ the only absent arrows are $c\to s$ and the loop at $s$;
- **(O3)** $y$ has an arrow to $c$ and none to $s$, and $c$ has no arrow to $y$.

The loop at $y$ and the arrow $s\to y$ may be present or absent. Let $K>0$ and let $(n_i)$ be an increasing sequence of sizes such that for every $n=n_i$ there is an integer $k$ with

$$
\big|\,n2^{-k}-2L\,\big|\le K\sqrt L,\qquad L=\log_2n .
$$

Then the probability that a random frame of size $n_i$ has an $\mathcal F$-partition tends to $1$.

The four frames are 14139 (loop at $y$, no arrow $s\to y$), 30077 (loop, arrow), 13111 (no loop, no arrow) and 15159 (no loop, arrow); they are the frames of [Theorem 71](071-almost-absent.md). The condition on $n$ says that $\Lambda_n$ has a point $\gamma$ with $|\gamma-2|\le KL^{-1/2}$.

The hypotheses differ from those of [Theorem 64](064-anchor-with-seed.md) only in (O3): there $y$ has an arrow to $s$ and the arrow $c\to y$ is free. The proof has the same plan. The difference is in the numbers. In Theorem 64 the expected number of configurations is at least $n^{0.8}$ and crude bounds suffice. Here it is of order $\sqrt L$, so every range of the second moment has to be bounded with nothing to spare, and one of the four frames (13111) needs a further argument.

Throughout, $q=\tfrac12$. By (O1) to (O3) the sets of [Lemma 38](038-set-equations.md) are $N_s=\{s,c,y\}$, $N_c=N_h=N_x=\emptyset$, and $N_y$ consists of $h$ and $c$, of $s$ if $s$ has no arrow to $y$, and of $y$ if it has no loop.

### Configurations

**Sizes.** Fix $n=n_i$ and the integer $k$ of the hypothesis. Put $U=n2^{-k}$ and $\lambda=U/2$, so $|\lambda-L|\le\frac K2\sqrt L$. For large $n$: $1.9L\le U\le2.1L$ and $L-\log_2L-2<k<L$. The size $c$ of the class will range over the **window**

$$
\mathcal C=\{c\in\mathbb Z:\ L\le c\le L+\sqrt L\}.
$$

For $c\in\mathcal C$: $\mu_c:=n2^{-c}\le1$ and $c<1.1L$ for large $n$.

For a point $v$ let $\mathrm{Pre}(v)$ be the set of points other than $v$ that send an arrow to $v$, and $\mathrm{Zv}(v)$ the set of points other than $v$ that send none.

A **configuration** is a triple $\omega=(v,S,C)$ of a point $v$ and disjoint sets $S$, $C$ that do not contain $v$, with $|S|=k$ and $|C|\in\mathcal C$. Write

$$
T=S\cup C,\qquad S^{+}=S\cup\{v\},\qquad T^{+}=T\cup\{v\}.
$$

Let $H_\omega$ be the event that

- (h1) $S$ is independent, and no point of $C\cup\{v\}$ sends an arrow into $S$;
- (h2) no point of $C$ sends an arrow to $v$; for every point $u$ of $S$ the arrow $u\to v$ is present if $s\to y$ is an arrow of $\mathcal F$ and absent otherwise; and $v$ has a loop iff $y$ has one;
- (h3) every point outside $T^{+}$ sends an arrow into $S$;
- (h4) every point sends an arrow into $C$.

Let $W$ be the number of configurations for which $H_\omega$ holds.

(h1) and (h2) prescribe the state of every arrow of $F_\omega=T^{+}\times S^{+}$, which has $f_c=(k+c+1)(k+1)$ elements when $|C|=c$. (h3) concerns arrows from outside $T^{+}$ into $S$ and (h4) arrows into $C$; the three sets of arrows are disjoint. So for $|C|=c$

$$
\pi_c:=P(H_\omega)=2^{-f_c}\,(1-2^{-k})^{n-k-c-1}\,(1-2^{-c})^{n},\qquad E[W]=\sum_{c\in\mathcal C}N_c\pi_c,\qquad N_c=n\binom{n-1}k\binom{n-1-k}c .
$$

**$S$ determines the rest up to the choice of $v$.** If $H_\omega$ holds then $Z(S)\setminus S=C\cup\{v\}$, by (h1) and (h3). So for a given set $S$ the configurations with $H_\omega$ correspond to points $v$ of $Z(S)\setminus S$, and there are at most $|Z(S)\setminus S|\le2L$ of them (for large $n$, since $|C|<1.1L$).

Write $H_\omega^{-}$ for the event defined like $H_\omega$ without (h4). Since $(1-2^{-c})^{-n}\le e^{2\mu_c}\le8$,

$$
P(H_\omega^{-})\le8\,\pi_c . \tag{1}
$$

### A configuration gives a partition

Let $E_*$ be the event that for all points $v,w$ (equal or not), $w$ has at least $5L$ successors in $\mathrm{Pre}(v)$ and at least $5L$ in $\mathrm{Zv}(v)$. As in [Theorem 64](064-anchor-with-seed.md), $P(\neg E_*)\le2n^{2}e^{-n/40}$.

Suppose $E_*$ and $H_\omega$ hold. Put

$$
P_y=\{v\},\qquad P_s=S,\qquad P_c=C,\qquad P_h=\mathrm{Zv}(v)\setminus T,\qquad A=\mathrm{Pre}(v)\setminus T .
$$

These sets are disjoint and cover all points. Since $|T|<5L$, every point sends an arrow into $P_h$ and into $A$. By (h1) and (h3), $Z(S)=S\cup C\cup\{v\}$. By (h4), $Z(C)=\emptyset$. The points that send no arrow to $v$ are those of $P_h$, those of $C$, those of $S$ if $s$ has no arrow to $y$, and $v$ if it has no loop (h2); that is $\bigcup_{t\in N_y}P_t$. By [Lemma 38](038-set-equations.md) this is an $\mathcal F$-partition.

So it suffices to show $P(W=0)\to0$.

### The expected number tends to infinity

For $0\le x\le\frac12$, $1-x\ge e^{-x-x^{2}}$. So $(1-2^{-k})^{n}(1-2^{-c})^{n}\ge\frac13e^{-U}$ for large $n$ (recall $\mu_c\le1$), and $N_c\ge\frac12\,n\,n^{k+c}/(k!\,c!)$. With $f_c=k^{2}+kc+2k+c+1$, $n^{k}2^{-k^{2}}=U^{k}$ and $n^{c}2^{-kc}=U^{c}$,

$$
N_c\pi_c\ \ge\ \frac1{12}\;n\,\frac{(U/4)^{k}}{k!}\,\frac{(U/2)^{c}}{c!}\,e^{-U}=\frac{\lambda}{6}\;\cdot\;\frac{\lambda^{k}e^{-\lambda}}{k!}\;\cdot\;\frac{\lambda^{c}e^{-\lambda}}{c!},
$$

because $n=U2^{k}$ gives $n(U/4)^{k}=2\lambda\cdot\lambda^{k}$. The last two factors are Poisson probabilities with mean $\lambda$. For an integer $r\ge1$, $r!\le e\sqrt r\,(r/e)^{r}$ gives

$$
\frac{\lambda^{r}e^{-\lambda}}{r!}\ \ge\ \frac1{e\sqrt r}\,\exp\!\Big(-\lambda\,g\big(\tfrac r\lambda\big)\Big),\qquad g(t)=t\ln t-t+1\le(t-1)^{2}.
$$

Both $k$ and every $c\in\mathcal C$ differ from $\lambda$ by at most $(K+2)\sqrt L$ for large $n$ (for $k$: $|k-L|\le\log_2L+2$). So $\lambda\,g(r/\lambda)\le(r-\lambda)^{2}/\lambda\le2(K+2)^{2}$ for $r=k$ and for $r=c$, and

$$
N_c\pi_c\ \ge\ c_K:=\frac1{60}\,e^{-4(K+2)^{2}}\quad\text{for every }c\in\mathcal C,\qquad E[W]\ \ge\ c_K\,(\sqrt L-1)\ \longrightarrow\infty. \tag{2}
$$

So each size of the class contributes a number of order $1$, and only their number, about $\sqrt L$, makes the expectation large. (Without the condition on $n$ the Poisson probability of $k$ is exponentially small in $L$; that is Theorem 71.)

### The second moment

$E[W^{2}]=\sum_{\omega,\omega'}P(H_\omega\wedge H_{\omega'})$ over all pairs of configurations $\omega=(v,S,C)$ and $\omega'=(v',S',C')$, with $|C|=c$ and $|C'|=c'$ in $\mathcal C$. Split the pairs by $m=k-|S\cap S'|$ into three ranges: $m>L/2$, $1\le m\le L/2$, and $m=0$. We show that they contribute at most $(1+o(1))E[W]^{2}$, $o(E[W])$ and $(1+o(1))E[W]$. Write $i=|S\cap S'|=k-m$, $I=S\cap S'$, $M=S\setminus S'$ and $M'=S'\setminus S$.

**Range I: $m>L/2$.** Then $2^{i}<2^{k}n^{-1/2}=\sqrt n/U$.

*One pair.* Let $D=T^{+}\cup T'^{+}$; $|D|\le5L$. Keep of $H_\omega\wedge H_{\omega'}$ only the states prescribed on $F_\omega\cup F_{\omega'}$ and, for every point $u\notin D$, that $u$ sends an arrow into each of $S,C,S',C'$. The first has probability at most $2^{-f_c-f_{c'}+\Lambda}$ with $\Lambda=|F_\omega\cap F_{\omega'}|$. For the second, let $E_u$ be "$u$ sends an arrow into $S$ and into $C$" and $E'_u$ the same for $\omega'$; $P(E_u)=e:=(1-2^{-k})(1-2^{-c})$ and $P(E'_u)=e':=(1-2^{-k})(1-2^{-c'})$, both at least $\frac12$. Then

$$
P(E_u\wedge E'_u)=e+e'-1+P(\neg E_u\wedge\neg E'_u)\le e\,e'\,\big(1+4P(\neg E_u\wedge\neg E'_u)\big),
$$

because $e+e'-1\le ee'$. If $\neg E_u\wedge\neg E'_u$, then $u$ sends no arrow into $X\cup X'$ for some $X\in\{S,C\}$, $X'\in\{S',C'\}$; and $n2^{-|X|}\le U$. With

$$
\Delta=\exp\Big(4n\sum_{X,X'}2^{-|X|-|X'|+|X\cap X'|}\Big)
$$

we get $\Delta\le e^{16U}\le n^{50}$ always. Say the pair has a *large overlap* if $|X\cap X'|>|X'|-2\log_2L$ for one of the four choices; without one, $\Delta\le e^{16U/L^{2}}\le e^{34/L}$. As in the proof of [Theorem 64](064-anchor-with-seed.md) (range I),

$$
P(H_\omega\wedge H_{\omega'})\le(1+o(1))\,\pi_c\,\pi_{c'}\,2^{\Lambda}\,\Delta, \tag{3}
$$

with an $o(1)$ that depends only on $n$.

*The number $\Lambda$.* Since $F_\omega=T^{+}\times S^{+}$,

$$
\Lambda=|T^{+}\cap T'^{+}|\cdot|S^{+}\cap S'^{+}| .
$$

Let $a_1=|S\cap C'|$, $a_2=|C\cap C'|$, $a_3=|C\cap S'|$ and $A=a_1+a_2+a_3$. Let $w$ be the number of the following statements that hold: $v\in S'$; $v\in C'$; $v'\in S$; $v'\in C$; $v=v'$. At most one of them concerns $v$ alone and one $v'$ alone, and the last excludes the others, so $w\le2$. Then $|S^{+}\cap S'^{+}|\le i+w$ and $|T^{+}\cap T'^{+}|=i+A+w$, so

$$
\Lambda\le(i+w)(i+A+w)\le i^{2}+iA+w\,(2i+A+2). \tag{4}
$$

*Counting.* Fix $\omega$. As in [Theorem 64](064-anchor-with-seed.md), the number of $\omega'$ with given $c'$, given $i,a_1,a_2,a_3$ and given truth values of the five statements is at most

$$
(1+o(1))\,N_{c'}\Big(\frac{2L^{2}}n\Big)^{i+A}\Big(\frac{2L}n\Big)^{w}: \tag{5}
$$

each prescribed common point of two of the sets $S,C,S',C'$ costs a factor at most $(1.1L)^{2}/(n-2L)$, and each of the statements a factor at most $1.1L/(n-2L)$.

*Summing.* By (3), (4), (5), the pairs with given $c$, $c'$, $i$, $a_1,a_2,a_3$ and given statements contribute to $E[W^{2}]$ at most $(1+o(1))\,N_c\pi_c\,N_{c'}\pi_{c'}\,\Delta$ times

$$
\Big(\frac{2L^{2}}n\Big)^{i+A}\Big(\frac{2L}n\Big)^{w}2^{\,i^{2}+iA+w(2i+A+2)}=\Big(\frac{2L^{2}2^{i}}n\Big)^{i}\Big(\frac{2L^{2}2^{i+w}}n\Big)^{A}\Big(\frac{8L\,4^{i}}n\Big)^{w}\le\Big(\frac{2L}{\sqrt n}\Big)^{i}\Big(\frac{5L}{\sqrt n}\Big)^{A}\,\rho_{i,w},
$$

where $\rho_{i,w}=(8L\,4^{i}/n)^{w}$, using $2^{i}/n<1/(U\sqrt n)$ and $U\ge1.9L$. Here $\rho_{i,0}=1$; $\rho_{0,w}\le8L/n$ for $w\ge1$; and $\rho_{i,w}\le1$ always, because $4^{i}/n<1/U^{2}$. There are at most $11$ combinations of the statements, and at most $(A+1)^{2}$ triples $(a_1,a_2,a_3)$ with a given sum.

- *Without a large overlap*, $\Delta\le e^{34/L}$, and the sum over $i$, $A$ and the combinations is at most
  $$
  e^{34/L}\sum_{A\ge0}(A+1)^{2}\Big(\frac{5L}{\sqrt n}\Big)^{A}\Big[1+\frac{88L}n+11\sum_{i\ge1}\Big(\frac{2L}{\sqrt n}\Big)^{i}\Big]=1+o(1).
  $$
- *With a large overlap*: it is not $S\cap S'$, because $i<k-L/2$. So $A>k-2\log_2L>L/2$, and with $\Delta\le n^{50}$ these pairs contribute at most $N_c\pi_cN_{c'}\pi_{c'}$ times $24\,n^{50}\sum_{A>L/2}(A+1)^{2}(5L/\sqrt n)^{A}\to0$.

Summing over $c,c'\in\mathcal C$: range I contributes at most $(1+o(1))E[W]^{2}$.

**Range II: $1\le m\le L/2$.** Fix $S$ and $S'$. For the given $S'$, at most $2L$ configurations $\omega'$ can have $H_{\omega'}$, and only if $S'$ is independent.

For $\omega=(v,S,C)$ with $|C|=c$ let $a_3=|C\cap S'|$, and $\zeta=1$ if $v\in S'$, $\zeta=0$ otherwise. "$S'$ independent" prescribes the $k^{2}$ arrows of $S'\times S'$ as absent. Of these, the arrows of $F_\omega\cap(S'\times S')=(T^{+}\cap S')\times(S^{+}\cap S')$ are prescribed by $H_\omega$ already; there are $(i+a_3+\zeta)(i+\zeta)$ of them. Drop (h3) and (h4) for the points of $S'$; what remains of them concerns arrows that start outside $S'$. Since $k^{2}-i^{2}=m(2k-m)$,

$$
P(H_\omega\wedge S'\text{ independent})\le(1+o(1))\,\pi_c\,2^{-m(2k-m)}\,2^{\,i\,a_3+\zeta(2i+a_3+1)}, \tag{6}
$$

and the same bound with $8\pi_c$ in place of $\pi_c$ holds for $H^{-}_\omega$, by (1).

The points of $C\cap S'$, and $v$ if $\zeta=1$, lie in $M'$, which has $m$ points. So the number of $\omega$ with the given $S$, $c$, $a_3$ and $\zeta$ is at most $(1+o(1))\binom{n-1-k}c\big(\frac{mc}{n-c}\big)^{a_3}$ times $n$ (if $\zeta=0$) or $m$ (if $\zeta=1$). Also $2^{i}=n/(U2^{m})$, so $\frac{mc}{n-c}2^{i}\le m$ for large $n$ (as $c<1.1L<U$).

*The configurations with $\zeta=0$.* Summing (6) over $a_3\le m$ with $\sum_{a\le m}m^{a}\le(2m)^{m}$, and then over the $\binom nk\binom km\binom{n-k}m$ pairs $(S,S')$:

$$
\sum_{S,S'}\ \sum_{\omega:\,\zeta=0}P(H_\omega\wedge S'\text{ independent})\le3\,N_c\pi_c\Big(\frac{2m\,k\,U^{2}2^{m}}n\Big)^{m}\le3\,N_c\pi_c\Big(\frac{5L^{4}}{\sqrt n}\Big)^{m}, \tag{7}
$$

using $\binom km\binom{n-k}m2^{-m(2k-m)}\le(kn2^{-2k}2^{m})^{m}$, $n2^{-2k}=U^{2}/n$, $kU^{2}\le5L^{3}$, $2m\le L$ and $2^{m}\le\sqrt n$. Each such $\omega$ is paired with at most $2L$ configurations $\omega'$. So these pairs contribute to $E[W^{2}]$ at most $6L\sum_{m\ge1}(5L^{4}/\sqrt n)^{m}\cdot E[W]=o(E[W])$.

*The configurations with $\zeta=1$.* Then $v\in S'$. Together with "$S'$ independent" this contradicts $H_\omega$ unless $v$ has no loop and the arrows from $I$ to $v$ are absent ($I\ne\emptyset$ because $i\ge k-L/2$). So it occurs only if $y$ has no loop and $s$ has no arrow to $y$, that is for frame 13111; for the other three frames range II is finished.

For frame 13111 the bound "at most $2L$" is not enough, because (6) is now larger by the factor $2^{2i+a_3+1}$. Indeed $S\cup\{v\}$ is then an independent set of $k+1$ points, and each of its $k$-subsets is independent. In the sum of (6) over $a_3$ the term for $a_3$ is now $\big(2\cdot\frac{mc}{n-c}2^{i}\big)^{a_3}\le(2m)^{a_3}$, and $\sum_{a\le m}(2m)^{a}\le2\,(2m)^{m}$. With the $m$ choices of $v$ and $2^{2i}=n^{2}/(U^{2}4^{m})$ this gives, in place of (7),

$$
\sum_{S,S'}\ \sum_{\omega:\,\zeta=1}\pi_c^{-1}\,(\text{the bound (6)})\ \le\ 3\,N_c\Big(\frac{5L^{4}}{\sqrt n}\Big)^{m}\cdot\frac{4m\,n}{U^{2}4^{m}}. \tag{8}
$$

Now consider the possible anchors $v'$ of $\omega'$. Since $v'\notin S'$, either $v'\notin S\cup S'$ or $v'\in M$. For each $v'$ at most one $\omega'$ has $H_{\omega'}$.

- *$v'\notin S\cup S'$.* Then $v'\ne v$, because $v\in S'$; so either $v'\in C$ or $v'\notin T^{+}$. The bound below is for the one configuration $\omega'$ with anchor $v'$, whatever the size of its class. For frame 13111, $H_{\omega'}$ requires that there are no arrows between $v'$ and $S'$ in either direction, in particular none between $v'$ and $I$. If $v'\in C$, the arrows from $v'$ to $I$ are absent by (h1), and the $i$ arrows from $I$ to $v'$ are not prescribed by $H^{-}_\omega$ or by "$S'$ independent". If $v'\notin T^{+}$, drop also (h3) for the point $v'$; then none of the $2i$ arrows between $v'$ and $I$ is prescribed. So the probability of $H_\omega\wedge H_{\omega'}$ is at most the bound (6) times $8\cdot2^{-i}$, respectively $8\,(1+o(1))\,4^{-i}$. Summing over $v'$: the factor is at most
  $$
  8\,(1+o(1))\big(c\,2^{-i}+n\,4^{-i}\big)\le17\cdot\frac{4^{m}U^{2}}n .
  $$
  With (8), these pairs contribute at most $204\,m\,(5L^{4}/\sqrt n)^{m}N_c\pi_c$.
- *$v'\in M$.* Suppose $H_\omega\wedge H_{\omega'}$ holds and $x$ is a point outside $T^{+}\cup S'$ that sends no arrow into $S'$. Then $x\in Z(S')\setminus S'=C'\cup\{v'\}$ and $x\ne v'$, so $x\in C'$ and $x$ sends no arrow to $v'$. Hence for every $x\notin T^{+}\cup S'$ the event
  $$
  G_x:\quad\text{not}\ \big(x\text{ sends no arrow into }S'\ \text{ and }\ x\to v'\big)
  $$
  holds. Since $v'\in S$, an arrow $x\to v'$ is an arrow into $S$; and $v'\notin S'$. So
  $$
  P\big(x\text{ sends an arrow into }S,\ \text{and }G_x\big)=1-2^{-k}-2^{-k}\cdot\tfrac12\le(1-2^{-k})(1-2^{-k-1}).
  $$
  These events for the at least $n-3L$ points $x$ are independent of each other, of the prescriptions on $F_\omega$ and of "$S'$ independent". So $P(H^{-}_\omega\wedge S'\text{ independent}\wedge\bigcap_xG_x)$ is at most the bound (6) times $8\,(1+o(1))\,e^{-U/2}$. There are $m$ choices of $v'$. With (8), these pairs contribute at most
  $$
  100\,m^{2}\,\frac{n\,e^{-U/2}}{U^{2}4^{m}}\Big(\frac{5L^{4}}{\sqrt n}\Big)^{m}N_c\pi_c\le n\,e^{-U/2}\Big(\frac{5L^{4}}{\sqrt n}\Big)^{m}N_c\pi_c .
  $$
  Here $n\,e^{-U/2}\le\exp\big(-(1-\ln2)L+\tfrac K2\sqrt L\big)\to0$.

Summing over $m\ge1$ and $c\in\mathcal C$: for frame 13111 too, range II contributes $o(E[W])$.

**Range III: $S=S'$.** Then $C\cup\{v\}=C'\cup\{v'\}=Z(S)\setminus S$, so $c=c'$. The pairs with $\omega=\omega'$ contribute $E[W]$. If $v\ne v'$ then $v'\in C$, and $H_{\omega'}$ prescribes the $k$ arrows from $S$ to $v'$ and the $c-1$ arrows from $C\setminus\{v'\}$ to $v'$. None of them is prescribed by $H^{-}_\omega$. So $P(H_\omega\wedge H_{\omega'})\le8\,\pi_c\,2^{-k-c+1}$, and with at most $c$ choices of $v'$ these pairs contribute at most $16\,c\,2^{-k-c}E[W]=o(E[W])$.

**Conclusion.** $E[W^{2}]\le(1+o(1))E[W]^{2}+(1+o(1))E[W]$. By (2), $E[W]\to\infty$ along the sequence $(n_i)$, so $P(W=0)\le E[W^{2}]/E[W]^{2}-1\to0$. With $P(\neg E_*)\to0$ the theorem follows. **Q.E.D.**

## Remarks and checks

**How fully this is written out.** In full, except for three steps that are taken from the proof of [Theorem 64](064-anchor-with-seed.md), where they are written out: the bound $P(\neg E_*)$; the passage from the kept requirements to (3); and the counting (5). The set $F_\omega$ is different here ($T^{+}\times S^{+}$ instead of $(T\times S)\cup(T^{+}\times\{v\})$), which is why (4) and range II differ.

**It has not been reviewed by a person.** After it was written, a second AI session was given the proof without the reasoning behind it and asked to check it line by line and to recompute every formula; it found no error in the mathematics and four imprecise sentences, which were corrected. That is a check of the kind a careful proof-reader gives, not a review. This theorem and [Corollary 74](074-oscillating-at-half.md) make the strongest claim of the five-point classification, and the margin is small: the expected number is only of order $\sqrt{\log n}$. The proof should be read with that in mind. The places where it could fail are the three ranges of the second moment, and in particular the claim that every overlap of two configurations other than $S\cap S'$ costs a power of $n$.

**Why the count is not clumped.** For a fixed anchor $v$ the configuration is an independent set $S$ that lies among the points with no arrows to or from $v$ in the prescribed way, receives an arrow from every point of $\mathrm{Pre}(v)$, and misses about $L$ points of $\mathrm{Zv}(v)$. The expected number of such sets for one $v$ is of order $\sqrt L/n$. Two different anchors interact only through arrows at the two points.

**Simulation and exact numbers** (`scripts/oscillating_frames_sim.py`: all independent sets $S$, every $v$ in the class of $S$, and a direct test of the definition of a partition). The exact expected number of configurations of all sizes is $0.16$, $0.18$, $0.21$, $0.22$, $0.21$ at $n=64,\dots,1024$; it grows like $0.18\sqrt L$ only at the exceptional sizes and only for much larger $n$ ([Theorem 71](071-almost-absent.md) has the table). So the simulation cannot show the probability tending to $1$. What it does show is that the count is right and is not concentrated on few frames:

| Frame | $n=64$ (400 frames) | $n=128$ (200 frames) | $n=256$ (300 frames) |
|---|---|---|---|
| 14139 | 66 with a partition; mean number $0.20$ | 25; $0.13$ | 44; $0.16$ |
| 13111 | 48; $0.17$ | 35; $0.21$ | 51; $0.20$ |
| 15159 | 55; $0.17$ | 37; $0.20$ | 52; $0.21$ |
| 30077 | 79; $0.23$ | 29; $0.16$ | 47; $0.17$ |
| exact expected number | $0.16$ | $0.18$ | $0.21$ |

In every cell the number of frames with a partition is close to the number of partitions found (the mean number times the number of frames), as for a Poisson variable with a small mean.

**What is still open here.** The theorem needs $|\gamma-2|\le KL^{-1/2}$ and [Corollary 72](072-almost-absent-density.md) needs $|\gamma-2|\ge KL^{-1/2}\log L$. In between the expected number is between a negative power of $L$ and $\sqrt L$, and neither argument applies as written. Other values of $p$ are not treated.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for $p=\frac12$, for the sizes $n$ with $|n2^{-k}-2L|\le K\sqrt L$ for some integer $k$ ($K$ fixed; the proof also works for $K=K(n)\to\infty$ slowly). Checked: $P(H_\omega)$ exact; $E[W]$ of order $\sqrt L$ (about $0.12\sqrt L$ at $L\approx800$), so the main term of the second moment must carry only factors $1+o(1)$, and it does; ranges I, II (both values of $\zeta$; the constant $17$ is safe, the true one is about $10.4$) and III; every equation of Lemma 38, and a planted test (200 of 200 for each of the four frames). The convergence to $1$ is slow, of order $1/\sqrt{\log n}$.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S073` (`Maths/Statements/S073.lean`, `Maths/Random/S073*.lean`), at p = 1/2, the limit only; hypothesis (h4) is handled as a separate failure event with a shifted window [L+g, L+2g), so the extra argument for 13111 is not needed. **Not verified:** the rate O(1/√log n). No error found. Only the standard axioms; the Lean statement was read by the author.
