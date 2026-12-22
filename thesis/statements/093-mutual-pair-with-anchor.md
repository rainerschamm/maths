# Theorem 93: A mutual pair with a hosted point: not absent

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

The frames of this theorem have the core of [Theorem 79](079-mutual-pair-frames-present.md): two points $r,q'$ with loops and no arrows between them, and a third point $t$ with a loop and no arrow to $q'$. In addition there is a point $y$ with a host, which has arrows to all three. For six of these frames [Theorem 92](092-ties-almost-absent.md) shows that the probability of a partition tends to $0$ at almost all sizes. This theorem shows that at infinitely many sizes it does not.

## Statement

**Theorem 93.** Let $p=\tfrac12$. Let the non-central points of $\mathcal F$ be $h,y,r,q',t$, such that

- **(P1)** $h$ is a host for $y$;
- **(P2)** among $h,r,q',t$ the only absent arrows are $r\to q'$, $q'\to r$ and $t\to q'$;
- **(P3)** $y$ has arrows to $r$, $q'$ and $t$.

(The loop at $y$ and the arrows from $r,q',t$ to $y$ may be present or absent.) For an integer $q$ let $\mathcal N_q$ be the set of sizes $n$ with

$$
2q+2\log_2q\ \le\ n2^{-q}\ \le\ 2q+2\log_2q+\sqrt q .
$$

Then there are constants $c_*>0$ and $q_0$ such that for every $q\ge q_0$ and every $n\in\mathcal N_q$

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\ge c_* .
$$

In particular $\mathcal F$ is not absent.

By (P1) to (P3) the sets of [Lemma 38](038-set-equations.md) are $N_r=\{q'\}$, $N_{q'}=\{r,t\}$, $N_t=N_h=N_x=\emptyset$, and $N_y$ consists of $h$, of those of $r,q',t$ that have no arrow to $y$, and of $y$ if it has no loop.

## Proof

The proof follows that of Theorem 79, with a single point $v$ as the cluster of $y$ and without the fourth cluster. What is different is written out; what is the same is referred to. Throughout $n\in\mathcal N_q$ and $q$ is large; $L=\log_2n$; $C_0,C_1,\dots$ and $c_0,c_1,\dots$ are positive absolute constants.

### Sizes

Put

$$
\varsigma=n2^{-q},\qquad r=q+1,\qquad\rho=n2^{-r}=\tfrac12\varsigma,\qquad t_0=q+\lceil\log_2q\rceil+3,\qquad I=\{t_0,t_0+1,\dots,t_0+\lfloor\sqrt q\rfloor\},
$$

and $M=t_0+\lfloor\sqrt q\rfloor$. (From here on $r$, $q$, $t$ are numbers, the sizes of the clusters $R$, $Q$, $T$ of the points $r$, $q'$, $t$ of the frame; and $N_t$ below is a number of configurations, not the set of Lemma 38.) Then:

- $2q\le\varsigma\le2.1\,q$, and $L=q+\log_2\varsigma$, so $q+1+\log_2q\le L\le q+1.1+\log_2q$;
- for $t\in I$: $\nu_t:=n2^{-t}\le\varsigma2^{-(\log_2q+3)}\le\tfrac12$;
- all of $q$, $r$ and $t\in I$ lie between $L-\log_2L-2$ and $M\le L+3+\sqrt L$, and $n2^{-q},n2^{-r},n2^{-t}\le3L$.

### Configurations

A **configuration** is a tuple $\omega=(v,R,Q,T)$ of a point $v$ and disjoint sets $R,Q,T$ that do not contain $v$, with $|R|=r$, $|Q|=q$ and $|T|=t\in I$. Write $\mathcal U=R\cup Q\cup T$ and $s=r+q+t$. Let $H_\omega$ be the event that

- (f) there is no arrow from $R$ to $Q$, from $Q$ to $R$, or from $T$ to $Q$;
- (a) for every point $u$ of $R$ the arrow $u\to v$ is present if $r\to y$ is an arrow of $\mathcal F$ and absent otherwise; the same for the points of $Q$ with $q'\to y$ and for those of $T$ with $t\to y$; and $v$ has a loop iff $y$ has one;
- (d1) every point outside $Q$ sends an arrow into $R$;
- (d2) every point outside $R\cup T$ sends an arrow into $Q$;
- (d3) every point sends an arrow into $T$.

Let $W$ be the number of configurations for which $H_\omega$ holds.

**The probability of one configuration.** Sort the arrows by where they end. Those that end in $R$ are subject to (f) if they begin in $Q$ and to (d1) otherwise; those that end in $Q$ to (f) if they begin in $R\cup T$ and to (d2) otherwise; those that end in $T$ to (d3); those that end in $v$ to (a) if they begin in $\mathcal U\cup\{v\}$. So the requirements concern disjoint sets of arrows, and

$$
\pi_t:=P(H_\omega)=2^{-F-s-1}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}(1-2^{-t})^{n},\qquad F=2rq+tq .
$$

The number of configurations with $|T|=t$ is $N_t=n\cdot\dfrac{(n-1)!}{r!\,q!\,t!\,(n-1-s)!}$, and $E[W]=\sum_{t\in I}N_t\pi_t$.

**$v$ and $R$ determine the configuration.** If $H_\omega$ holds, then $Q=Z(R)$ by (f) and (d1), and $R\cup T=Z(Q)$ by (f) and (d2), so $T=Z(Q)\setminus R$. So at most one configuration with given $v$ and $R$ has $H_\omega$.

**A configuration gives a partition.** Let $E_*$ be the event of [Theorem 64](064-anchor-with-seed.md): for all points $v,w$, $w$ has at least $5L$ successors in $\mathrm{Pre}(v)$ (the points other than $v$ with an arrow to $v$) and at least $5L$ in $\mathrm{Zv}(v)$ (those without); $P(\neg E_*)\to0$. Suppose $E_*$ and $H_\omega$ hold. Put

$$
P_y=\{v\},\quad P_r=R,\quad P_{q'}=Q,\quad P_t=T,\quad P_h=\mathrm{Zv}(v)\setminus\mathcal U,\quad A=\mathrm{Pre}(v)\setminus\mathcal U .
$$

This is a cover. $Z(R)=Q$, $Z(Q)=R\cup T$ and $Z(T)=\emptyset$ as just seen. The points that send no arrow to $v$ are those of $\mathrm{Zv}(v)$, and $v$ if it has no loop; by (a) the sets $R,Q,T$ lie in $\mathrm{Zv}(v)$ or in $\mathrm{Pre}(v)$ according to the arrows of $\mathcal F$; so $Z(P_y)=\bigcup_{c\in N_y}P_c$. As $|\mathcal U|\le3M<5L$, on $E_*$ every point sends an arrow into $P_h$ and into $A$: $Z(P_h)=Z(A)=\emptyset$. By Lemma 38 this is an $\mathcal F$-partition. So

$$
P(\text{an }\mathcal F\text{-partition exists})\ge P(W>0)-P(\neg E_*) .
$$

### Step 1: the expected number is bounded below

**Claim.** $E[W]\ge c_1$.

*Proof.* $N_t\ge(1-o(1))\,n^{s+1}/(r!\,q!\,t!)$, and $(1-x)^{n}\ge(1-o(1))e^{-nx}$ for $x\le3L/n$. With $n^{q}2^{-rq}=\rho^{q}$, $n^{r}2^{-rq}=\varsigma^{r}$, $n^{t}2^{-tq}=\varsigma^{t}$ and $n2^{-s}=\varsigma\,2^{-(r+t)}$,

$$
N_t\pi_t\ \ge\ (1-o(1))\ \frac\varsigma2\cdot\frac{\rho^{q}e^{-\rho}}{q!}\cdot\frac{\varsigma^{r+t}e^{-\varsigma}}{(r+t)!}\cdot\binom{r+t}r2^{-(r+t)}\cdot e^{-\nu_t} .
$$

The second, third and fourth factors are the probabilities that a Poisson variable with mean $\rho$ is $q$, that one with mean $\varsigma$ is $r+t$, and that a binomial variable with $r+t$ trials and probability $\tfrac12$ is $r$. There is an absolute constant $c_0>0$ such that a Poisson probability $e^{-\mu}\mu^{j}/j!$ is at least $c_0/\sqrt\mu$ whenever $|j-\mu|\le3\sqrt\mu$, $\mu\ge1$, and a binomial probability $\binom Nj2^{-N}$ is at least $c_0/\sqrt N$ whenever $|j-N/2|\le\sqrt N$. (These are the local limit theorems in their crudest form; they follow from Stirling's formula, $j!\le e\sqrt j\,(j/e)^{j}$, and $\ln(1+x)\ge x-x^{2}$ for $|x|\le\frac12$.) Here:

- $\rho-q\in[\log_2q,\ \log_2q+\tfrac12\sqrt q]$, so $|q-\rho|\le3\sqrt\rho$;
- $r+t\in[2q+\log_2q+4,\ 2q+\log_2q+5+\sqrt q]$ and $\varsigma\in[2q+2\log_2q,\ 2q+2\log_2q+\sqrt q]$, so $|r+t-\varsigma|\le\sqrt q+\log_2q+5\le3\sqrt\varsigma$;
- $\tfrac12(r+t)-r=\tfrac12(t-r)\in[0,\ \tfrac12(\log_2q+4+\sqrt q)]$, which is at most $\sqrt{r+t}$.

And $e^{-\nu_t}\ge e^{-1/2}$. So $N_t\pi_t\ge(1-o(1))\,q\cdot\dfrac{c_0}{\sqrt{1.1q}}\cdot\dfrac{c_0}{\sqrt{2.1q}}\cdot\dfrac{c_0}{\sqrt{2.2q}}\cdot e^{-1/2}\ge\dfrac{c_0^{3}}{4\sqrt q}$, and $I$ has more than $\sqrt q$ elements. **Q.E.D.**

### Step 2: the second moment

$E[W^{2}]=\sum_{\omega,\omega'}P(H_\omega\wedge H_{\omega'})$ over all pairs of configurations (the sizes $t$ of $T$ and $t'$ of $T'$ may differ). We show

$$
E[W^{2}]\le E[W]+(1+o(1))\,E[W]^{2}+o(1)\,E[W]. \tag{1}
$$

Then $P(W>0)\ge E[W]^{2}/E[W^{2}]\ge(1-o(1))\,E[W]/(1+E[W])\ge(1-o(1))\,c_1/(1+c_1)$, because $x/(1+x)$ increases, and the theorem follows with $c_*=c_1/(2+2c_1)$.

The pairs with $\omega'=\omega$ give $E[W]$. A pair with $(v',R')=(v,R)$ and $\omega'\ne\omega$ has probability $0$. The other pairs are divided as follows.

**Pairs with $R'=R$ and $v'\ne v$.** If both events hold, then $Q'=Q$ and $T'=T$. The requirement (a) for $v'$ concerns the $s+1$ arrows from $\mathcal U\cup\{v'\}$ to $v'$, none of which is mentioned in $H_\omega$ (as $v'\notin\mathcal U$). So these pairs contribute at most $\sum_\omega\pi_t\cdot n2^{-s-1}\le E[W]\cdot3L\,2^{-2q}=o(1)E[W]$.

**Pairs with $R'\ne R$.** Use the nine cells $x_{XY'}=|X\cap Y'|$, $X\in\{R,Q,T\}$, $Y'\in\{R',Q',T'\}$, with sum $a$, and call the pair *near* if $x_{RR'}>\tfrac34M$, *swapped* if $x_{QR'}>\tfrac34M$, and *far* otherwise, as in Theorem 79. [Lemma 80](080-coinciding-arrows-mutual-pair.md) applies to the tuples $(R,Q,T,\emptyset)$ and $(R',Q',T',\emptyset)$: all sets have at most $M$ points, and the forbidden arrows are those of (f). For far pairs it gives $\Lambda\le\tfrac34Ma$ or $\Lambda\le Ma-\tfrac18M^{2}$, where $\Lambda$ is the number of arrows forbidden by (f) for both.

*The arrows to $v$ and $v'$.* Call the arrows of (a) the *anchor arrows* of $\omega$. Let $\lambda$ be the number of anchor arrows of $\omega$ whose state is also prescribed by (f) or (a) of $\omega'$, plus the number of anchor arrows of $\omega'$ whose state is prescribed by (f) of $\omega$. An anchor arrow $u\to v$ of $\omega$ is an anchor arrow of $\omega'$ only if $v'=v$ and $u\in(\mathcal U\cap\mathcal U')\cup\{v\}$; it is forbidden by (f) of $\omega'$ only if $v\in\mathcal U'$ and $u\in\mathcal U\cap\mathcal U'$; and these two cases exclude each other. The same holds with the roles exchanged. So

$$
\lambda\le2a+1,\qquad\text{and }\lambda=0\text{ if }a=0\text{ and }v'\ne v. \tag{2}
$$

*One far pair.* As in Theorem 79 (the paragraph "One pair" there), keep of $H_\omega\wedge H_{\omega'}$ the arrows prescribed by (f) and (a) of both configurations, which are $(F+s+1)+(F'+s'+1)-\Lambda-\lambda$ arrows if the prescriptions do not contradict each other, and for every point outside $\mathcal U\cup\mathcal U'\cup\{v,v'\}$ its requirements (d1) to (d3) for $\omega$ and for $\omega'$. With three requirements instead of four for an outside point, the argument there gives

$$
P(H_\omega\wedge H_{\omega'})\le(1+o(1))\,\pi_t\,\pi_{t'}\,2^{\Lambda+\lambda}\,\Delta,\qquad\Delta\le\begin{cases}e^{C_4/L}&\text{without a large overlap}\\ e^{C_4L}&\text{always,}\end{cases} \tag{3}
$$

where a *large overlap* means $|X\cap X'|>|X'|-2\log_2L$ for some $X\in\{R,Q,T\}$, $X'\in\{R',Q',T'\}$. (The dropped requirements of the at most $6M+2$ points of $\mathcal U\cup\mathcal U'\cup\{v,v'\}$ have probability $1-O(L/n)$ each, which is the factor $1+o(1)$.)

*Counting.* Fix $\omega$ and $t'$. The number of $\omega'$ with $|T'|=t'$ and given cells, of sum $a$, is at most $(1+o(1))N_{t'}(M^{2}/n)^{a}$, as in Theorem 79. Among them, those with $v'=v$ are at most the fraction $2/n$.

*Summing over the far pairs.*

- $a=0$, $v'\ne v$: then $\Lambda=\lambda=0$ and there is no large overlap. These pairs contribute at most $(1+o(1))\sum_{t,t'}N_t\pi_tN_{t'}\pi_{t'}=(1+o(1))E[W]^{2}$.
- $a=0$, $v'=v$: $\lambda\le1$; these contribute at most $\frac4n(1+o(1))E[W]^{2}$.
- $a\ge1$ and $\Lambda\le\tfrac34Ma$: by (2) and (3) the pairs with a given pattern of cells contribute at most
  $$
  2E[W]^{2}\Big(\frac{M^{2}}n\Big)^{a}2^{\frac34Ma+2a+1}\Delta\le4E[W]^{2}\big(32M^{2}2^{\sqrt L}n^{-1/4}\big)^{a}\Delta ,
  $$
  because $2^{\frac34M}\le8n^{3/4}2^{\frac34\sqrt L}$. A large overlap has more than $L/3$ points, all counted in $a$, and then $e^{C_4L}(32M^{2}2^{\sqrt L}n^{-1/4})^{a}\le n^{-L/20}$.
- $a\ge1$ and $\Lambda\le Ma-\tfrac18M^{2}$: since $2^{M}/n\le2^{4+\sqrt L}$ and $a\le3M$, the pairs with this pattern contribute at most $4E[W]^{2}(4M^{2}2^{4+\sqrt L})^{3M}2^{-M^{2}/8}e^{C_4L}\le E[W]^{2}n^{-L/9}$.

There are at most $(a+1)^{9}$ patterns with a given $a$. So the far pairs contribute at most $(1+o(1))E[W]^{2}$.

*The device.* For a set $U$ of at most $5M$ points let $H^{-U}_\omega$ be the event defined like $H_\omega$ but without the requirements (d1) to (d3) of the points of $U$. As in Theorem 79, $P(H^{-U}_\omega)\le(1+o(1))\pi_t$, and $H^{-U}_\omega$ says nothing about an arrow that begins and ends in $U$ unless it is prescribed by (f) or (a) of $\omega$.

*The near pairs.* Let $x_{RR'}>\tfrac34M$, and let $M_1,M',m,K,J',j$ and $U=R\cup Q\cup M'\cup J'$ be as in Theorem 79; again $1\le m<r-\tfrac34M<L/4$. Here and in the swapped pairs, $O$ denotes the set of points outside $\mathcal U$. The conditions (N1), (N2) there follow from (f) of $\omega'$ and concern arrows between points of $U$. As shown there, none of the arrows that are used is prescribed by (f) of $\omega$ (the arrows from a point of $M'\cap T$ to $K$ are, and for that reason such a point gets only the factor $2^{-(q-j)}$). Some may be anchor arrows of $\omega$, namely those that end in $v$, if $v\in M'\cup J'$ (note $v\notin\mathcal U$); these we do not use. So:

- if $v\in M'$, of the arrows between $K$ and $v$ only those from $v$ to $K$ are used: $v$ gets the factor $2^{-(q-j)}$, like a point of $T$. The sum of $\prod\gamma_z$ over the $m$-sets $M'$ is then at most $\frac1{m!}\big((t+1)2^{-(q-j)}+n4^{-(q-j)}\big)^{m}\le\frac1{m!}\big(4^{j}\cdot13L^{2}/n\big)^{m}$, because $(t+1)\varsigma+\varsigma^{2}\le13L^{2}$ (here $t\le1.1L$, $\varsigma\le2.1L$);
- if $v\in J'$, we use only the arrows from $v$ to $R\cap R'$ (those from $R\cap R'$ to $v$ are anchor arrows of $\omega$; the arrows between $v$ and $M'$ are simply not used): factor $2^{-(r-m)}$. The sum of $\prod\gamma'_y$ over the $j$-sets $J'$ is then at most $\frac1{j!}\big(n4^{-r}+3M4^{-(r-m)}+2^{-(r-m)}\big)^{j}\le\frac1{j!}\big((2\rho^{2}+\rho2^{m})/n\big)^{j}$.

With the choices of $M_1$ and $K$ as there, the near pairs with a given $\omega$ and $m$ have, summed over the sets $R'$ and $Q'$, total probability at most

$$
(1+o(1))\,\pi_t\,\frac{L^{m}}{m!}\Big(\frac{13L^{2}}n\Big)^{m}\sum_{j\ge0}\frac1{j!}\Big(\frac{L\,(2\rho^{2}+\rho2^{m})\,4^{m}}n\Big)^{j}\le2\pi_t\Big(\frac{13L^{3}}n\Big)^{m},
$$

because $8^{m}<n^{3/4}$.

It remains to sum over $v'$ (the set $T'$ is determined by $R'$ and $Q'$). If $v'=v$ or $v'\in U$, bound the probability of (a) for $\omega'$ by $1$: at most $4M+1\le5M+1$ points. Otherwise the $r+q$ arrows from $R'\cup Q'$ to $v'$ begin in $U$ and end outside $U\cup\{v\}$; they are not prescribed by $H^{-U}_\omega$ (a prescription of $\omega$ for an arrow ending in $v'$ could only be a requirement (d) of its first point, which lies in $U$) and are not among the arrows of (N1), (N2). So (a) costs a further factor $2^{-(r+q)}$ for each such $v'$, and $n2^{-(r+q)}=o(1)$. Hence the near pairs contribute at most

$$
(5M+2)\sum_\omega\sum_{m\ge1}2\pi_t\Big(\frac{13L^{3}}n\Big)^{m}\le\frac{C_5L^{4}}n\,E[W].
$$

*The swapped pairs.* The same, with the argument for swapped pairs of Theorem 79 ($|R'|=r>q=|Q|$ holds here too; the fourth class $V$ is empty). Again the arrows that end in $v$ are not used: if $v\in M'$ it gets the factor $2^{-(q-j)}$ in place of $4^{-(q-j)}$, which multiplies the sum over the sets $M'$ by at most $1+m'2^{q-j}/n\le2$; if $v\in J'$ it gets $2^{-r}$, which adds the term $2^{-r}=\rho/n$ to the sum for $J'$. The bound $2\pi_t(8L^{3}/n)^{m'}$ becomes $4\pi_t(8L^{3}/n)^{m'}$, and the sum over $v'$ is as for the near pairs: at most $\frac{C_5L^{4}}nE[W]$.

This proves (1). **Q.E.D.**

## Remarks

- **How fully this is written out.** The sizes, the configurations, the passage to a partition, step 1 and the treatment of the point $v$ in step 2 are written out. The bound (3) for one far pair and the sums for near and swapped pairs are those of Theorem 79, with the changes stated; a reader has to carry them through. Lemma 80 is used as it stands, with an empty fourth class.
- **The expected number is of order $1$, and that is the point.** In Theorem 79 the expected number of configurations is $e^{1.1L}$. Here the single point $v$ is tied to each of the about $3L$ points of the three clusters, which costs $2^{-3L}$ against the $n$ choices of $v$; what remains is a constant. A constant expected number and a second moment of the same order give a probability bounded away from $0$, not a probability tending to $1$.
- **The numbers.** The exact expected number of configurations of all sizes, at the best sizes $n$, is $0.049$, $0.039$, $0.046$, $0.054$, $0.061$, $0.067$ at $L\approx20,\dots,640$ and $0.085$ at $L\approx40960$ ([Theorem 92](092-ties-almost-absent.md), remarks; `scripts/tie_pair_leaf_expected.py`). With (1) for all sizes, the probability of a configuration at those $n$ would be at least about $\lambda/(1+\lambda)\approx0.08$, and at most $\lambda\approx0.09$. The constant $c_*$ of the proof is much smaller, because step 1 uses only some of the sizes and crude constants.
- **Which frames.** Sixteen six-point classes satisfy (P1) to (P3) (`CentralFrames.anchoredMutualPair`). Six satisfy Theorem 92 as well: see [Corollary 94](094-no-limit-below-one.md). Ten are present by other theorems (five of them were open when this was written; for those the theorem said only that they are not absent).
- **Not simulated.** A partition of this kind needs $n$ far beyond any size that can be examined, and at the sizes of $\mathcal N_q$ only a few percent of the frames would have one.
- *Checked by a second AI session, not reviewed by a person.* It carried the changes through the far, near and swapped arguments of Theorem 79 and found no error. It confirmed the formula for $\pi_t$ by enumerating all $2^{25}$ frames on five points for four choices of the sizes, and the passage to a partition by planting configurations in small frames for all sixteen classes. It computed the expected number $E[W]$ of the proof at sizes in $\mathcal N_q$: between $0.012$ and $0.018$ for $q=20$, rising to between $0.026$ and $0.040$ for $q=320$ and $0.033$ to $0.047$ for $q=1000$; the expected number over all sizes is $0.037$ to $0.061$ at the same $n$.
- *Added in December 2026:* [Corollary 160](160-upper-limit-lower-bound.md) redoes step 1 to the constant with a wider window for $|T|$ and shows that the upper limit is at least $\lambda^*/(1+\lambda^*)=0.08247\ldots$ for the six classes of Corollary 94 (*corrected 12 December 2026, from the referee of chapter 8 of the monograph: it said "gives $c_*=0.0825$"; at the sizes $\mathcal N_q$ the bound is only about 0.074 to 0.079*); [Theorem 159](159-upper-limit-below-one.md) gives the upper bound $0.0899$.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct. Step 1 is complete; step 2, given here by reference to Theorem 79, is proved in full by step 2 of [Corollary 160](160-upper-limit-lower-bound.md), whose argument uses the window only through its facts (S1) to (S6), and these hold for the window and the sizes $\mathcal N_q$ of this theorem.
- *Lean: verified (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S093`, `S093_not_absent`, `S093_frequently` (`Maths/Statements/S093.lean`, `Maths/Random/S093*.lean`), at p = 1/2, on the windows 𝒩_q, with the explicit c* = e^{−35}/(12+8e^{−35}) for q ≥ 40000; E_* replaced by a failure event independent of H_ω and Paley–Zygmund; Lemma 80 with V = ∅ proved; in the near case the arrows J'∩O × M' are not needed. No error found. Only the standard axioms; the Lean statement was read by the author.
