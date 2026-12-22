# Corollary 160: The six frames of Corollary 94: the upper limit is at least 0.0824

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

[Theorem 93](093-mutual-pair-with-anchor.md) gives a lower bound $c_*>0$ for the upper limit, with a constant that is not computed. Its second moment is already sharp: $E[W^{2}]\le E[W]+(1+o(1))E[W]^{2}+o(1)E[W]$. What is lost is in step 1, which uses crude local limit bounds and a window of only $\sqrt q$ sizes for $T$. With the window widened to $A\sqrt q$ and step 1 done to the constant, the lower bound becomes $\lambda(a)/(1+\lambda(a))$, and at the best $a$ it is $\lambda^{*}/(1+\lambda^{*})$, close to the upper bound $\lambda^{*}$ of [Theorem 159](159-upper-limit-below-one.md). The proof below is self-contained: the configurations, both moments and the passage to a partition are written out, and only [Lemma 38](038-set-equations.md), [Lemma 80](080-coinciding-arrows-mutual-pair.md) and standard probability are used.

*Added 11 December 2026:* as a result this corollary is superseded by [Theorem 161](161-poisson-limit.md), which gives the exact upper limit $1-e^{-\lambda^{*}}=0.0860$ and the lower bound $1-e^{-\lambda(a)}$ at the sizes $n_q$. The corollary is still a step: its window, step 1 and the second moment for the wider window are used in the proof of Theorem 161 and in [Corollary 166](166-oscillating-frames-with-complete-points.md).

## Statement

Notation of Theorem 159: $p_\mu(k)=e^{-\mu}\mu^{k}/k!$, $\varphi$ and $\Phi$ the standard normal density and distribution function, $\lambda(a)=\varphi(a)^{2}\Phi(a)$, $\lambda^{*}=\max_a\lambda(a)=0.08989$ at $a^{*}=0.3067$.

**Corollary 160.** Let $p=\tfrac12$ and let $\mathcal F$ satisfy (P1) to (P3) of Theorem 93 (non-central points $h,y,r,q',t$; $h$ is a host for $y$; among $h,r,q',t$ the only absent arrows are $r\to q'$, $q'\to r$, $t\to q'$; $y$ has arrows to $r,q',t$). Fix a real number $a$ and let $n_q=\lceil2^{q+1}(q+a\sqrt q)\rceil$ (for the $q$ with $q+a\sqrt q>0$). Then

$$
\liminf_{q\to\infty}P(\mathcal G_{n_q}\text{ has an }\mathcal F\text{-partition})\ \ge\ \frac{\lambda(a)}{1+\lambda(a)} .
$$

(The version first stated had $a\in[0,1]$; that is the special case. Nothing in the proof depends on the sign or the size of $a$; see the remark on the parameter.)

With $a=a^{*}$: $\limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})\ge\lambda^{*}/(1+\lambda^{*})=0.08247\ldots>0.0824$ (*corrected 22 December 2026, from the Lean proof: it said $0.0825$, a rounding up, here and in the display below*). For the six classes of [Corollary 94](094-no-limit-below-one.md), with Theorem 159,

$$
0.0824\ \le\ \limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})\ \le\ 0.0899 ,
$$

and more precisely, at the sizes $n_q$ with parameter $a\in\mathbb R$, the probability has its limit points in $\big[\lambda(a)/(1+\lambda(a)),\ \lambda(a)\big]$.

(For the sixteen classes of Theorem 93 the corollary is a lower bound only; the ten that are not among the six of Corollary 94 are present by other theorems.)

## Proof

Throughout $p=\frac12$, $L=\log_2n$, "for large $q$" means for $q\ge q_0$ with $q_0$ depending only on $A$ (and, in step 1, on $a$), and $o(1)$ stands for a quantity bounded by an explicit function of $L$ and $A$ that tends to $0$ as $L\to\infty$. Every arrow $u\to w$ (loops included) is present independently with probability $\frac12$. For a set $S$ of points, $Z(S)$ is the set of points that send no arrow into $S$ (Lemma 38).

From here on $r$, $q$, $t$ are numbers, the sizes of the clusters $R$, $Q$, $T$ of the points $r$, $q'$, $t$ of the frame; $N_t$ below is a number of configurations, not the set of Lemma 38. Three letters of Theorems 79 and 93 are renamed to avoid a clash with the statement: the sum of the cells is $\sigma$ (there $a$), the number of coinciding anchor arrows is $\ell$ (there $\lambda$), and the central cluster is $P_x$ (there $A$).

### The frame

By the definition of the central point $x$ (arrows to and from every point) and of a host ($h\ne y$, $h\not\to y$, every other arrow between $h$ and the non-central points present, its loop included), and by (P2), (P3), the sets $N_c$ of Lemma 38 (the non-central points without an arrow to $c$) are

$$
N_r=\{q'\},\quad N_{q'}=\{r,t\},\quad N_t=N_h=N_x=\emptyset,\quad N_y=\{h\}\cup\{c\in\{r,q',t\}:c\not\to y\}\cup\{y\text{ if }y\text{ has no loop}\}.
$$

(For $N_t$: $h,r,q',t\to t$ by (P2) and $y\to t$ by (P3). For $N_h$: $y\to h$ and $h\to h$ as $h$ is a host, $r,q',t\to h$ by (P2).)

### Sizes

Fix $A\ge1$. For integers $q$ and $n$ put

$$
\mu=n2^{-q-1},\qquad\varsigma=n2^{-q}=2\mu,\qquad r=q+1,
$$

$$
t_0=q+\lceil\log_2q\rceil+\lceil\log_2\log_2q\rceil,\qquad I_A=\{t_0,\dots,t_0+\lfloor A\sqrt q\rfloor\},\qquad M=t_0+\lfloor A\sqrt q\rfloor .
$$

**Step 2 is proved under the sole hypothesis $0.95\,q\le\mu\le1.05\,q$**, that is $\varsigma\in[1.9q,2.1q]$. At $n=n_q$ we have $\mu=q+a\sqrt q+\delta$ with $0\le\delta<2^{-q-1}$, so the hypothesis holds for large $q$, for every real $a$. Under it, for large $q$:

- (S1) $L=q+\log_2\varsigma$, so $q+\log_2q+0.92\le L\le q+\log_2q+1.08$. Hence $r=q+1\le L$, and $q\ge L-\log_2L-1.1$.
- (S2) $L-1.1\le t_0\le t\le M$ for $t\in I_A$, and $M\le q+\log_2q+\log_2\log_2q+2+A\sqrt q\le L+2A\sqrt L$; in particular $M\le1.1L$. So all of $q$, $r$ and $t\in I_A$ lie between $L-\log_2L-1.1$ and $M\le L+2A\sqrt L$.
- (S3) As $q<r<t$: $n2^{-t}\le n2^{-r}=\mu\le n2^{-q}=\varsigma\le2.1q\le3L$, so $2^{-|X|}\le3L/n$ for $|X|\in\{q,r,t\}$; and $\mu\le1.1L$, $\varsigma\le2.1L$.
- (S4) For $t\in I_A$: $\nu_t:=n2^{-t}\le\varsigma2^{-(t_0-q)}\le\dfrac{2.1q}{q\log_2q}=\dfrac{2.1}{\log_2q}\to0$.
- (S5) $r-\frac34M\le q+1-\frac34(q+\log_2q)<\frac q4<\frac L4$.
- (S6) $2^{M}/n=2^{M-L}\le2^{2A\sqrt L}$, and $s:=r+q+t\le3M\le3.3L<5L$.

The lower end $\varsigma\ge1.9q$ (rather than $2q$, which holds for $a\ge0$) is used in (S1), for $r\le L$ and $L-q\ge\log_2q+0.92$, and, not essentially, in (S2) for $M\le L+2A\sqrt L$; this is the only place where the sign of $a$ could have mattered. (Raising $t_0$ by $\lceil\log_2\log_2q\rceil$ above $q+\log_2q$ makes $\nu_t\to0$ in (S4); it is not needed for the limit, since the first $O(\log\log q)$ values of $t$ are a vanishing part of the window, but it is harmless.)

### Configurations

A **configuration** is a tuple $\omega=(v,R,Q,T)$ of a point $v$ and disjoint sets $R,Q,T$ not containing $v$, with $|R|=r$, $|Q|=q$, $|T|=t\in I_A$. Write $\mathcal U=R\cup Q\cup T$, $s=r+q+t$, $S_\omega=\mathcal U\cup\{v\}$. Let $H_\omega$ be the event that

- (f) there is no arrow from $R$ to $Q$, from $Q$ to $R$, or from $T$ to $Q$;
- (a) for every $u\in R$ the arrow $u\to v$ is present iff $r\to y$ in $\mathcal F$; the same for $u\in Q$ with $q'\to y$ and for $u\in T$ with $t\to y$; and $v$ has a loop iff $y$ has one;
- (d1) every point outside $Q$ sends an arrow into $R$;
- (d2) every point outside $R\cup T$ sends an arrow into $Q$;
- (d3) every point sends an arrow into $T$.

The arrows of (f) are the *forbidden arrows* of $\omega$, $F=2rq+tq$ of them; those of (a) are its $s+1$ *anchor arrows*. Together they are the *prescribed arrows* of $\omega$: they begin in $S_\omega$, the forbidden ones end in $\mathcal U$ and the anchor ones in $v\notin\mathcal U$, so these are $F+s+1$ different arrows. A loop is never forbidden (a forbidden arrow joins two different sets). Let $W$ be the number of configurations with $H_\omega$.

**Rows.** For a point $x$, the *row* of $x$ is the set of the $n$ arrows that begin at $x$; different rows are disjoint, so events about different rows are independent. $H_\omega=\bigcap_xC_x(\omega)$, where $C_x(\omega)$ is the event on the row of $x$ that the prescribed arrows beginning at $x$ have their prescribed states and that $x$ sends an arrow into each of the sets that (d1) to (d3) require of it: for $x\in R$ into $R$ and $T$; for $x\in Q$ into $Q$ and $T$; for $x\in T$ into $R$ and $T$; for $x\notin\mathcal U$ (including $v$) into $R$, $Q$ and $T$. No prescribed arrow ends in a set that its first point has to hit (forbidden arrows from $R$ or $T$ end in $Q$, from $Q$ in $R$; anchor arrows end in $v\notin\mathcal U$). So

$$
P(C_x(\omega))=2^{-f_x}\prod_{X\in\mathcal D_x}(1-2^{-|X|}),\qquad
\pi_t:=P(H_\omega)=2^{-F-s-1}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}(1-2^{-t})^{n}, \tag{0}
$$

where $f_x$ is the number of prescribed arrows beginning at $x$ and $\mathcal D_x$ the list of sets $x$ has to hit. By (S3) each factor $1-2^{-|X|}$ is at least $1-3L/n$. The number of configurations with $|T|=t$ is $N_t=(n)_{s+1}/(r!\,q!\,t!)$, where $(n)_k=n(n-1)\cdots(n-k+1)$, and $E[W]=\sum_{t\in I_A}N_t\pi_t$.

**$v$ and $R$ determine the configuration.** On $H_\omega$, $Z(R)=Q$ by (f) and (d1), and $Z(Q)=R\cup T$ by (f) and (d2), so $Q=Z(R)$ and $T=Z(Z(R))\setminus R$. Hence for given $(v,R)$ at most one configuration has $H_\omega$, and for given $(v,R,Q)$ the events $H_\omega$ with different $T$ are disjoint.

**A configuration gives a partition.** Let $\mathrm{Pre}(v)$ be the set of points other than $v$ with an arrow to $v$, $\mathrm{Zv}(v)$ the set of points other than $v$ without one, and $E_*$ the event that for all points $v,w$ (equal or not), $w$ has at least $5L$ successors in $\mathrm{Pre}(v)$ and at least $5L$ in $\mathrm{Zv}(v)$. For $z\notin\{v,w\}$ the arrows $w\to z$ and $z\to v$ are two different arrows, and for different $z$ they are different again; so the number of successors of $w$ in $\mathrm{Pre}(v)$ is at least a binomial variable with $n-2$ trials and probability $\frac14$, and the same for $\mathrm{Zv}(v)$. By the Chernoff bound $P(\mathrm{Bin}(N,p)\le Np/2)\le e^{-Np/8}$, and $5L\le(n-2)/8$,

$$
P(\neg E_*)\le2n^{2}e^{-(n-2)/32}\to0 .
$$

Suppose $E_*$ and $H_\omega$ hold, and put $P_y=\{v\}$, $P_r=R$, $P_{q'}=Q$, $P_t=T$, $P_h=\mathrm{Zv}(v)\setminus\mathcal U$, $P_x=\mathrm{Pre}(v)\setminus\mathcal U$. These sets are disjoint and cover all points, and they are non-empty, since $|\mathrm{Pre}(v)|,|\mathrm{Zv}(v)|\ge5L>|\mathcal U|$ by (S6). Check (1) of Lemma 38 for each point $c$ of $\mathcal F$: $Z(P_r)=Z(R)=Q=P_{q'}$; $Z(P_{q'})=R\cup T$; $Z(P_t)=\emptyset$ by (d3); every point has at least $5L>|\mathcal U|$ successors in $\mathrm{Zv}(v)$ and in $\mathrm{Pre}(v)$, so it sends an arrow into $P_h$ and into $P_x$, and $Z(P_h)=Z(P_x)=\emptyset$; finally $Z(P_y)$ consists of $\mathrm{Zv}(v)$ and of $v$ if $v$ has no loop, and by (a) $R$, $Q$, $T$ lie in $\mathrm{Zv}(v)$ exactly when $r$, $q'$, $t$ have no arrow to $y$, and $v$ has no loop exactly when $y$ has none; so $Z(P_y)=\bigcup_{c\in N_y}P_c$. By Lemma 38 this is an $\mathcal F$-partition, and

$$
P(\text{an }\mathcal F\text{-partition exists})\ \ge\ P(W>0)-P(\neg E_*) .
$$

### Step 1: the expected number, to the constant

**Claim 1.** At $n=n_q$: $\displaystyle\liminf_{q\to\infty}E[W]\ \ge\ \lambda_A(a):=\varphi(a)^{2}\big(\Phi(a)-\Phi(a-A)\big)$, and $E[W]\le\frac1{2\pi}+o(1)$ for every $n$ with $0.95q\le\mu\le1.05q$.

*Proof.* Lower bound. $(n)_{s+1}=n^{s+1}\prod_{i\le s}(1-i/n)\ge n^{s+1}\big(1-(s+1)^{2}/n\big)$. In (0), $(1-2^{-r})^{n-q}\ge(1-2^{-r})^{n}$ and $(1-2^{-q})^{n-r-t}\ge(1-2^{-q})^{n}$, and $(1-x)^{n}\ge e^{-nx-nx^{2}}$ for $0\le x\le\frac12$ (as $\ln(1-x)\ge-x-x^{2}$ there), with $nx^{2}\le9L^{2}/n$ for $x\le3L/n$. With $u_k=n2^{-k}$: $u_r=\mu$, $u_q=2\mu$, $u_t=\nu_t$. Moreover, since $r=q+1$ and $\log_2\mu=L-q-1$,

$$
n^{s+1}2^{-F-s-1}=\mu^{s+1}\qquad\big(\text{both have }\log_2=(s+1)L-(s+1)(q+1)\text{, as }2rq+tq+s+1=(s+1)(q+1)\text{ when }r=q+1\big).
$$

Hence

$$
N_t\pi_t\ \ge\ (1-o(1))\,\frac{\mu^{s+1}e^{-3\mu-\nu_t}}{q!\,r!\,t!}=(1-o(1))\,\mu\,p_\mu(q)\,p_\mu(q+1)\,p_\mu(t)\,e^{-\nu_t},
$$

and as $e^{-\nu_t}\ge e^{-2.1/\log_2q}\to1$ by (S4), with $Y$ Poisson with mean $\mu$,

$$
E[W]\ \ge\ (1-o(1))\,\mu\,p_\mu(q)\,p_\mu(q+1)\,P(Y\in I_A).
$$

At $n=n_q$, $\mu=q+a\sqrt q+\delta$, so $(q-\mu)/\sqrt\mu\to-a$ and $(q+1-\mu)/\sqrt\mu\to-a$. By the local limit theorem for the Poisson distribution ($\sup_k|\sqrt\mu\,p_\mu(k)-\varphi((k-\mu)/\sqrt\mu)|\to0$ as $\mu\to\infty$; it follows from Stirling's formula with remainder) and the continuity of $\varphi$, $\mu\,p_\mu(q)\,p_\mu(q+1)\to\varphi(a)^{2}$. By the central limit theorem ($(Y-\mu)/\sqrt\mu$ converges in law to a standard normal $N$, and by Pólya's theorem the distribution functions converge uniformly), and because $(t_0-\mu)/\sqrt\mu\to-a$ (as $t_0-q=O(\log q)=o(\sqrt q)$) and $(t_0+\lfloor A\sqrt q\rfloor-\mu)/\sqrt\mu\to A-a$, $P(Y\in I_A)\to P(-a\le N\le A-a)=\Phi(a)-\Phi(a-A)$. This gives the lower bound, for every real $a$.

Upper bound. $(n)_{s+1}\le n^{s+1}$, and $(1-x)^{m}\le e^{-mx}$ gives $\pi_t\le2^{-F-s-1}e^{-3\mu-\nu_t}e^{q2^{-r}+(r+t)2^{-q}}$, where $q2^{-r}+(r+t)2^{-q}\le3M\cdot3L/n\to0$. So $N_t\pi_t\le(1+o(1))\,\mu\,p_\mu(q)\,p_\mu(q+1)\,p_\mu(t)$, and summing over $t$, $E[W]\le(1+o(1))\,\mu\,p_\mu(q)\,p_\mu(q+1)$. Now $\mu\,p_\mu(q)\,p_\mu(q+1)=\mu^{2q+2}e^{-2\mu}/(q!\,(q+1)!)$ is largest at $\mu=q+1$, where it is $(q+1)\,p_{q+1}(q)\,p_{q+1}(q+1)=(q+1)\,p_{q+1}(q+1)^{2}$; and Stirling's lower bound $m!\ge\sqrt{2\pi m}\,(m/e)^{m}$ gives $p_m(m)\le1/\sqrt{2\pi m}$. So $E[W]\le\frac1{2\pi}+o(1)$ (this is (5) of Theorem 159). **Q.E.D.**

### Step 2: the second moment

**Proposition (step 2).** For every $A\ge1$ there are $q_0(A)$ and a function $\varepsilon_A(L)\to0$ such that for $q\ge q_0(A)$ and every $n$ with $0.95q\le\mu\le1.05q$,

$$
E[W^{2}]\ \le\ E[W]+(1+\varepsilon_A(L))\,E[W]^{2}+\varepsilon_A(L)\,E[W]. \tag{1}
$$

$E[W^{2}]=\sum_{\omega,\omega'}P(H_\omega\wedge H_{\omega'})$ over all ordered pairs of configurations (the sizes $t$ of $T$ and $t'$ of $T'$ in $I_A$ may differ). Write $\omega'=(v',R',Q',T')$, $\mathcal U'$, $s'$, $F'$ for the second one. Every ordered pair falls in exactly one of these classes:

1. $\omega'=\omega$;
2. $(v',R')=(v,R)$, $\omega'\ne\omega$;
3. $R'=R$, $v'\ne v$;
4. $R'\ne R$, with the nine cells $x_{XY'}=|X\cap Y'|$ ($X\in\{R,Q,T\}$, $Y'\in\{R',Q',T'\}$) of sum $\sigma$:
   - **near**: $x_{RR'}>\frac34M$;
   - **swapped**: $x_{QR'}>\frac34M$;
   - **far**: neither; subdivided into $\sigma=0,\ v'\ne v$; $\sigma=0,\ v'=v$; and $\sigma\ge1$.

(Near and swapped exclude each other, since $x_{RR'}+x_{QR'}\le|R'|=r<\frac32M$. A pair with $x_{RR'}\le\frac34M<r$ has $R'\ne R$, so the far class is exactly the set of pairs whose cells satisfy $x_{RR'},x_{QR'}\le\frac34M$. Near and swapped pairs have $\sigma>\frac34M\ge1$.)

Class 1 gives $E[W]$. Class 2 gives $0$, since $v$ and $R$ determine the configuration.

#### Class 3: $R'=R$, $v'\ne v$

If both events hold, $Q'=Z(R)=Q$ and $T'=Z(Q)\setminus R=T$, so $\omega'=(v',R,Q,T)$ and $v'\notin\mathcal U$. $H_{\omega'}$ then implies (a) for $v'$: the $s+1$ arrows from $\mathcal U\cup\{v'\}$ to $v'$ have prescribed states. $H_\omega$ concerns only arrows that end in $S_\omega$ (the prescribed arrows, and the arrows of (d1) to (d3), which end in $R$, $Q$, $T$), and $v'\notin S_\omega$; so the two are independent and $P(H_\omega\wedge H_{\omega'})\le\pi_t2^{-s-1}$. Summing over the at most $n$ points $v'$ and over $\omega$, class 3 contributes at most

$$
\sum_\omega\pi_t\,n2^{-s-1}\le E[W]\cdot\varsigma\,2^{-q-t-2}\le3L\,2^{-2q}\,E[W].
$$

#### The bound for one pair

Let $\Lambda$ be the number of arrows forbidden for both configurations, and $\ell$ the number of anchor arrows of $\omega$ that are also prescribed by $\omega'$ (by its (f) or (a)), plus the number of anchor arrows of $\omega'$ that are forbidden for $\omega$. Then the prescribed arrows of $\omega$ and $\omega'$ together are exactly $(F+s+1)+(F'+s'+1)-\Lambda-\ell$ different arrows: the arrows prescribed by both are those forbidden for both, the anchor arrows of $\omega$ prescribed by $\omega'$, and the forbidden arrows of $\omega$ that are anchor arrows of $\omega'$.

**Lemma A (anchor arrows).** $\ell\le\sigma+1$ if $v'=v$; $\ell\le2\sigma$ if $v'\ne v$. In particular $\ell\le2\sigma+1$ always, and $\ell=0$ if $\sigma=0$ and $v'\ne v$. $\tag{2}$

*Proof.* An anchor arrow $u\to v$ of $\omega$ ($u\in\mathcal U\cup\{v\}$) is an anchor arrow of $\omega'$ only if $v'=v$ and $u\in\mathcal U'\cup\{v\}$, that is $u\in(\mathcal U\cap\mathcal U')\cup\{v\}$: at most $\sigma+1$ arrows. It is forbidden for $\omega'$ only if $u$ and $v$ lie in $\mathcal U'$ and $u\ne v$ (a loop is never forbidden), so $u\in\mathcal U\cap\mathcal U'$ and $v\in\mathcal U'$, which excludes $v'=v$ (as $v'\notin\mathcal U'$): at most $\sigma$ arrows, and only if $v'\ne v$. Symmetrically, an anchor arrow $u\to v'$ of $\omega'$ is forbidden for $\omega$ only if $u\in\mathcal U\cap\mathcal U'$ and $v'\in\mathcal U$, which again excludes $v'=v$: at most $\sigma$ arrows, only if $v'\ne v$. **Q.E.D.**

Say that the pair has a **large overlap** if $x_{XX'}>|X'|-2\log_2L$ for some $X\in\{R,Q,T\}$, $X'\in\{R',Q',T'\}$.

**Lemma B (one pair).** For every pair of configurations,

$$
P(H_\omega\wedge H_{\omega'})\le(1+\eta)\,\pi_t\,\pi_{t'}\,2^{\Lambda+\ell}\,\Delta,\qquad\eta=(1-3L/n)^{-6(6M+2)}-1=O(L^{2}/n),
$$
$$
\Delta=\begin{cases}e^{162L^{2}/n}&\text{if }\sigma=0,\\ e^{54/L}&\text{if there is no large overlap,}\\ e^{54L}&\text{always.}\end{cases} \tag{3}
$$

*Proof.* Both events are intersections of row events, so $P(H_\omega\wedge H_{\omega'})=\prod_xP(C_x(\omega)\wedge C_x(\omega'))$. Let $D=S_\omega\cup S_{\omega'}$, at most $2(3M+1)$ points. All prescribed arrows of both configurations begin in $D$.

For $x\in D$ bound $P(C_x(\omega)\wedge C_x(\omega'))$ by the probability that the prescribed arrows of both configurations that begin at $x$ have their prescribed states. The product of these over $x\in D$ is the probability that all prescribed arrows of both have their states, which is $2^{-(F+s+1)-(F'+s'+1)+\Lambda+\ell}$, or $0$ if the prescriptions contradict each other.

For $x\notin D$ nothing on the row of $x$ is prescribed; $C_x(\omega)=E_x$ is the event that $x$ sends an arrow into each of $R,Q,T$, and $C_x(\omega')=E'_x$ the same for $R',Q',T'$. These are events on one row. From $P(E\wedge E')=1-P(\neg E)-P(\neg E')+P(\neg E\wedge\neg E')$ and the same expansion of $P(E)P(E')$,

$$
P(E_x\wedge E'_x)\le P(E_x)P(E'_x)+P(\neg E_x\wedge\neg E'_x)\le P(E_x)P(E'_x)\big(1+2P(\neg E_x\wedge\neg E'_x)\big),
$$

as $P(E_x)P(E'_x)\ge(1-3L/n)^{6}\ge\frac12$. $\neg E_x\wedge\neg E'_x$ says that $x$ misses some $X$ and some $X'$, that is misses $X\cup X'$; so $P(\neg E_x\wedge\neg E'_x)\le\sum_{X,X'}2^{-|X\cup X'|}$, and $2^{-|X\cup X'|}=2^{-|X|}2^{-(|X'|-x_{XX'})}\le\frac{3L}n2^{-(|X'|-x_{XX'})}$. Hence

$$
\prod_{x\notin D}\big(1+2P(\neg E_x\wedge\neg E'_x)\big)\le\exp\Big(6L\sum_{X,X'}2^{-(|X'|-x_{XX'})}\Big)\le\Delta:
$$

each of the nine terms is at most $1$ always, at most $L^{-2}$ without a large overlap, and at most $2^{-|X'|}\le3L/n$ if $\sigma=0$.

Finally, by (0), $\pi_t=2^{-(F+s+1)}\prod_xP(\text{hits of }x\text{ for }\omega)$ over all points $x$, and for $x\notin D$ the hits are $E_x$; each point's factor is at least $(1-3L/n)^{3}$. So $\prod_{x\notin D}P(E_x)\le2^{F+s+1}\pi_t(1-3L/n)^{-3|D|}$, the same for $\omega'$, and the three bounds multiply to (3). **Q.E.D.**

#### Counting

**Lemma C.** Fix $\omega$, $t'\in I_A$ and numbers $x_{XY'}$ of sum $\sigma$. The number of configurations $\omega'$ with $|T'|=t'$ and these cells is at most $(1+\eta')\,N_{t'}(M^{2}/n)^{\sigma}$, and those among them with $v'=v$ at most $(1+\eta')\,N_{t'}(M^{2}/n)^{\sigma}/n$, where $\eta'=(1-(3M+1)^{2}/n)^{-1}-1=O(L^{2}/n)$.

*Proof.* For each $X,Y'$ choose the $x_{XY'}$ points of $X\cap Y'$: at most $\prod|X|^{x_{XY'}}\le M^{\sigma}$ ways. For each $Y'$ choose its other $|Y'|-x_{\cdot Y'}$ points: at most $n^{|Y'|-x_{\cdot Y'}}/(|Y'|-x_{\cdot Y'})!$ ways, and $1/(k-j)!\le k^{j}/k!\le M^{j}/k!$. Choose $v'$: at most $n$ ways, or one if $v'=v$. Together at most $(M^{2}/n)^{\sigma}n^{s'+1}/(r!\,q!\,t'!)$, and $N_{t'}\ge(1-(s'+1)^{2}/n)\,n^{s'+1}/(r!\,q!\,t'!)$ with $s'+1\le3M+1$. **Q.E.D.**

There are $\binom{\sigma+8}8\le(\sigma+1)^{9}$ patterns of cells with sum $\sigma$, and $\sigma\le s'\le3M$.

#### The far pairs

**Lemma 80** is used in this form. Let $(R,Q,T,V)$ and $(R',Q',T',V')$ be two tuples of disjoint sets, all eight of at most $M$ points, with forbidden pairs $R\to Q$, $Q\to R$, $T\to Q$ and $V\to T$ (type A; the type does not matter here); let $\Lambda$ be the number of arrows forbidden for both and $\sigma$ the sum of the sixteen cells. *If $x_{RR'}\le\frac34M$ and $x_{QR'}\le\frac34M$, then $\Lambda\le\frac34M\sigma$ or $\Lambda\le M\sigma-\frac18M^{2}$.* We apply it with $V=V'=\emptyset$: then the forbidden arrows are those of (f), the seven cells involving $V$ or $V'$ are $0$, and $\sigma$ is the sum of our nine cells. All sets have at most $M$ points by (S2). The lemma has no lower bound on the sizes as a hypothesis (it is a statement about any disjoint sets), so the wider window does not affect it.

Fix $\omega$ and $t'$ and sum over the $\omega'$ with a given pattern; then sum over $t'$ and $\omega$, using $\sum_\omega\pi_t=\sum_{t'}N_{t'}\pi_{t'}=E[W]$.

- **$\sigma=0$, $v'\ne v$.** $\Lambda=0$ (a forbidden arrow has both ends in $\mathcal U$, and $\mathcal U\cap\mathcal U'=\emptyset$), $\ell=0$ by (2), $\Delta=e^{162L^{2}/n}$. By Lemmas B and C these pairs contribute at most
  $$
  (1+\eta)(1+\eta')e^{162L^{2}/n}\,E[W]^{2}=(1+O(L^{2}/n))\,E[W]^{2}.
  $$
- **$\sigma=0$, $v'=v$.** $\Lambda=0$, $\ell\le1$: at most $\frac2n(1+O(L^{2}/n))E[W]^{2}$.
- **$\sigma\ge1$, first alternative $\Lambda\le\frac34M\sigma$.** With $\ell\le2\sigma+1$, the pairs with a given pattern contribute at most
  $$
  2(1+\eta)(1+\eta')\,E[W]^{2}\Big(\frac{4M^{2}2^{\frac34M}}n\Big)^{\sigma}\Delta\le3\,E[W]^{2}\,\theta^{\sigma}\,e^{-54/L}\Delta,\qquad\theta:=4M^{2}2^{2A\sqrt L}n^{-1/4},
  $$
  because $2^{\frac34M}\le n^{3/4}2^{\frac32A\sqrt L}$ by (S2). Note $\theta=n^{-1/4+o(1)}$, so $\theta\le n^{-1/5}$ and $\theta\le2^{-20}$ for large $q$.
  *Without a large overlap* $\Delta=e^{54/L}$: at most $3E[W]^{2}\theta^{\sigma}$, and summed over the patterns and $\sigma\ge1$, at most $3E[W]^{2}\sum_{\sigma\ge1}(\sigma+1)^{9}\theta^{\sigma}\le3\cdot2^{10}\,\theta\,E[W]^{2}$.
  *With a large overlap* some $x_{XX'}>|X'|-2\log_2L\ge L-3\log_2L-1.1>L/2$ (by (S1), (S2); only this lower bound on the sizes is used), so $\sigma>L/2$, and with $\Delta=e^{54L}\le2^{78L}$ the pattern contributes at most $3E[W]^{2}n^{-L/10}2^{78L}\le E[W]^{2}n^{-L/20}$.
- **$\sigma\ge1$, second alternative $\Lambda\le M\sigma-\frac18M^{2}$.** With $\ell\le2\sigma+1$ and $\Delta\le e^{54L}$, the pattern contributes at most
  $$
  3E[W]^{2}\Big(\frac{4M^{2}2^{M}}n\Big)^{\sigma}2^{-M^{2}/8}e^{54L}\le3E[W]^{2}\big(4M^{2}2^{2A\sqrt L}\big)^{3M}2^{-M^{2}/8}2^{78L}=E[W]^{2}\,2^{-M^{2}/8+O(L^{3/2})}\le E[W]^{2}n^{-L/9},
  $$
  using $2^{M}/n\le2^{2A\sqrt L}$ (S6), $1\le\sigma\le3M$, $M\le1.1L$ and $M\ge L-1.1$ (S2).

There are at most $(3M+1)^{10}$ patterns in all. So the far pairs with $\sigma\ge1$ contribute at most $E[W]^{2}\big(3\cdot2^{10}\theta+2(3M+1)^{10}n^{-L/20}\big)=o(1)\,E[W]^{2}$, and the far pairs together at most $(1+o(1))E[W]^{2}$.

#### The device for near and swapped pairs

For a set $U$ of points let $H^{-U}_\omega$ be the event defined like $H_\omega$ but without the requirements (d1) to (d3) of the points of $U$: $H^{-U}_\omega=\bigcap_{x\notin U}C_x(\omega)\cap\bigcap_{x\in U}\{\text{the prescribed arrows of }\omega\text{ at }x\text{ have their states}\}$. By (0), $P(H^{-U}_\omega)=\pi_t\prod_{x\in U}P(\text{hits of }x)^{-1}\le(1-3L/n)^{-3|U|}\pi_t$, which is $(1+o(1))\pi_t$ for $|U|\le4M$. On the rows of the points of $U$, $H^{-U}_\omega$ fixes only the prescribed arrows of $\omega$. So if $N$ is an event that all arrows of a set $\mathcal A$ are absent (or have given states), where every arrow of $\mathcal A$ begins in $U$ and none is prescribed by $\omega$, then
$$
P(H^{-U}_\omega\wedge N)=P(H^{-U}_\omega)\,2^{-|\mathcal A|}. \tag{4}
$$

**Summing over $Q'$, $T'$ and $v'$.** Fix $\omega$ and a set $R'$. If $H_{\omega'}$ holds then (f) of $\omega'$ gives: no arrow between $R'$ and $Q'$, in either direction; and (a) of $\omega'$ gives: the $r+q$ arrows from $R'\cup Q'$ to $v'$ have prescribed states (event $\mathsf A(v',R',Q')$). For given $(v',R',Q')$ the events $H_{\omega'}$ with different $T'$ are disjoint. So the sum of $P(H_\omega\wedge H_{\omega'})$ over the $\omega'$ with first set $R'$ is at most

$$
\sum_{Q'}\sum_{v'}P\big(H_\omega\wedge\{\text{no arrows between }R'\text{ and }Q'\}\wedge\mathsf A(v',R',Q')\big). \tag{5}
$$

In both cases below we take a set $U\supseteq R'\cup Q'$ with $|U|\le4M$, choose a set $\mathcal A$ of arrows between $R'$ and $Q'$, all beginning in $U$ and none prescribed by $\omega$, and bound the summand by $P(H^{-U}_\omega\wedge N_{\mathcal A}\wedge\mathsf A^{*})$, where $\mathsf A^{*}=\mathsf A(v',R',Q')$ if $v'\notin U\cup\{v\}$ and $\mathsf A^{*}$ is the sure event otherwise. If $v'\notin U\cup\{v\}$, the $r+q$ arrows of $\mathsf A$ begin in $U$ and end in $v'$; they are not prescribed by $\omega$ (a prescribed arrow ends in $R\cup Q\subseteq U$ or in $v$) and not in $\mathcal A$ (whose arrows end in $U$). By (4) applied to $\mathcal A\cup\{\text{the arrows of }\mathsf A\}$, the sum over $v'$ in (5) is at most

$$
\big(|U|+1+n2^{-(r+q)}\big)\,P(H^{-U}_\omega)\,2^{-|\mathcal A|}\le(4M+2)(1+o(1))\,\pi_t\,2^{-|\mathcal A|},
$$

as $n2^{-(r+q)}=\mu2^{-q}\to0$.

#### The near pairs

Let $x_{RR'}>\frac34M$, $R'\ne R$. Put $M_1=R\setminus R'$, $M'=R'\setminus R$, $m=|M_1|=|M'|$; then $1\le m=r-x_{RR'}<r-\frac34M<\frac q4<\frac L4$ by (S5). Put $K=Q\cap Q'$, $J'=Q'\setminus Q$, $j=|J'|$, so $|K|=q-j$. Let $O$ be the set of points outside $\mathcal U$ (so $v\in O$), and $U=R\cup Q\cup M'\cup J'\supseteq R'\cup Q'$, $|U|\le2r+2q\le4M$.

No arrows between $R'$ and $Q'$ implies in particular: no arrows between $K$ and $M'$ (both directions); none between $J'$ and $R\cap R'$; none between $J'\cap O$ and $M'$. Let $\mathcal A$ be the set of these arrows minus those prescribed by $\omega$. These three groups of arrows are disjoint (their pairs of end sets differ: $K$, $J'$, $R\cap R'$, $M'$ are pairwise disjoint). Which are prescribed by $\omega$?

- Between $K\subseteq Q$ and $z\in M'$ ($z\notin R$): $K\to z$ is forbidden only if $z\in R$, never; it is an anchor arrow if $z=v$. $z\to K$ is forbidden iff $z\in T$ (as $z\notin R$); it is never an anchor arrow ($K\not\ni v$). So $z$ contributes $q-j$ arrows to $\mathcal A$ if $z\in T$ or $z=v$, and $2(q-j)$ otherwise.
- Between $y\in J'$ ($y\notin Q$) and $R\cap R'$: an arrow between $y$ and $R$ is forbidden only if $y\in Q$, never; it is an anchor arrow iff it is $u\to v$ with $y=v$. So $y$ contributes $r-m$ arrows if $y=v$ and $2(r-m)$ otherwise.
- Between $y\in J'\cap O$, $y\ne v$, and $M'$: $y\notin\mathcal U\cup\{v\}$, so no arrow at $y$ is prescribed (a prescribed arrow has both ends in $S_\omega$): $2m$ arrows. For $y=v$ these arrows are simply not used.

So $2^{-|\mathcal A|}=\prod_{z\in M'}\gamma_z\prod_{y\in J'}\gamma'_y$ with

$$
\gamma_z=\begin{cases}2^{-(q-j)}&z\in T\cup\{v\}\\4^{-(q-j)}&\text{otherwise,}\end{cases}\qquad
\gamma'_y=\begin{cases}4^{-r}&y\in O\setminus\{v\}\\4^{-(r-m)}&y\in\mathcal U\ (\text{then }y\in T\cup M_1)\\2^{-(r-m)}&y=v.\end{cases}
$$

Sum over $R'$ (that is $M_1$, $M'$) and $Q'$ (that is $K$, $J'$), for given $m$ and $j$:

- $M_1$: $\binom rm\le r^{m}/m!\le L^{m}$ choices (as $r\le L$);
- $M'$: the sum of $\prod\gamma_z$ over the $m$-sets is at most $\frac1{m!}\big(\sum_z\gamma_z\big)^{m}$, and $\sum_z\gamma_z\le(t+1)2^{-(q-j)}+n4^{-(q-j)}=\big(2^{j}(t+1)\varsigma+4^{j}\varsigma^{2}\big)/n\le4^{j}\cdot7L^{2}/n$, as $t+1\le1.2L$ and $\varsigma\le2.1L$;
- $K$: $\binom qj\le L^{j}$ choices;
- $J'$: the sum of $\prod\gamma'_y$ over the $j$-sets is at most $\frac1{j!}\big(\sum_y\gamma'_y\big)^{j}$, and $\sum_y\gamma'_y\le n4^{-r}+2M4^{-(r-m)}+2^{-(r-m)}=\big(\mu^{2}+2M4^{m}\mu^{2}/n+2^{m}\mu\big)/n\le2^{m}\cdot3L^{2}/n$, since $2M4^{m}\le n$ (as $4^{m}<n^{1/2}$) and $\mu\le1.1L$.

With the bound for the sum over $v'$, the near pairs with a given $\omega$, $m$ and $j$ contribute at most

$$
(4M+2)(1+o(1))\,\pi_t\,\frac{(7L^{3}/n)^{m}}{m!}\cdot\frac{(8^{m}\cdot3L^{3}/n)^{j}}{j!},
$$

where $4^{jm}$ from the $M'$-sum has been moved into the $J'$-factor. As $8^{m}<n^{3/4}$ (from $m<L/4$), the sum over $j\ge0$ is at most $\exp(3L^{3}n^{-1/4})=1+o(1)$, and the sum over $m\ge1$ is at most $(1+o(1))\,7L^{3}/n$. Summing over $\omega$, with $4M+2\le4.5L$: the near pairs contribute at most

$$
32\,\frac{L^{4}}n\,E[W]
$$

for large $q$.

#### The swapped pairs

Let $x_{QR'}>\frac34M$. Put $Q_0=Q\cap R'$, $M'=R'\setminus Q$, $m'=|M'|=r-|Q_0|$. Since $|Q_0|\le q<r$, $m'\ge1$, and $m'<r-\frac34M<\frac L4$ by (S5). Put $K=Q'\cap R$, $J'=Q'\setminus R$, $j=|J'|$, $|K|=q-j$; $Q'$ is disjoint from $Q_0\subseteq R'$. Let $U=R\cup Q\cup M'\cup J'\supseteq R'\cup Q'$, $|U|\le4M$.

No arrows between $R'$ and $Q'$ implies: none between $K$ and $M'$; for $y\in J'$, none between $y$ and $Q_0$; for $y\in J'\cap O$, $y\ne v$, none between $y$ and $M'$. These groups are disjoint. Prescribed by $\omega$:

- Between $K\subseteq R$ and $z\in M'$ ($z\notin Q$): an arrow between $R$ and $z$ is forbidden only if $z\in Q$, never; anchor iff it is $K\to v$ with $z=v$. So $z$ contributes $2(q-j)$ arrows, or $q-j$ if $z=v$.
- Between $y\in J'$ ($y\notin R$) and $Q_0\subseteq Q$: $y\to Q_0$ is forbidden iff $y\in T$ (as $y\notin R$); $Q_0\to y$ is forbidden only if $y\in R$, never, and is an anchor arrow iff $y=v$. So $y$ contributes $r-m'$ arrows if $y\in T\cup\{v\}$ and $2(r-m')$ otherwise.
- Between $y\in J'\cap O$, $y\ne v$, and $M'$: none prescribed; $2m'$ arrows.

So $2^{-|\mathcal A|}=\prod_{z\in M'}\gamma_z\prod_{y\in J'}\gamma''_y$ with $\gamma_z=4^{-(q-j)}$, or $2^{-(q-j)}$ for $z=v$, and

$$
\gamma''_y=2^{-(r-m')}\ (y\in T\cup\{v\}),\qquad4^{-(r-m')}\ (y\in Q\setminus Q_0),\qquad4^{-r}\ (y\in O\setminus\{v\}).
$$

Sum over $R'$ ($Q_0$, $M'$) and $Q'$ ($K$, $J'$), for given $m'$ and $j$:

- $Q_0$: a subset of $Q$ with $r-m'=q-(m'-1)$ points: $\binom q{m'-1}\le L^{m'-1}$ choices;
- $M'$: $\frac1{m'!}\big(n4^{-(q-j)}+2^{-(q-j)}\big)^{m'}=\frac1{m'!}\big((4^{j}\varsigma^{2}+2^{j}\varsigma)/n\big)^{m'}\le\frac1{m'!}\big(4^{j}\cdot5L^{2}/n\big)^{m'}$;
- $K$: a subset of $R$ with $q-j=r-(j+1)$ points: $\binom r{j+1}\le L^{j+1}$ choices;
- $J'$: $\frac1{j!}\big((t+1)2^{-(r-m')}+q4^{-(r-m')}+n4^{-r}\big)^{j}=\frac1{j!}\big(((t+1)2^{m'}\mu+q4^{m'}\mu^{2}/n+\mu^{2})/n\big)^{j}\le\frac1{j!}\big(2^{m'}\cdot4L^{2}/n\big)^{j}$, as $q4^{m'}\le n$, $(t+1)\mu\le1.32L^{2}$, $2\mu^{2}\le2.42L^{2}$.

So the swapped pairs with given $\omega$, $m'$, $j$ contribute at most

$$
(4M+2)(1+o(1))\,\pi_t\,\frac{(5L^{3}/n)^{m'}}{m'!}\cdot\frac{(8^{m'}\cdot4L^{3}/n)^{j}}{j!}
$$

(the choices of $Q_0$ and $K$ give $L^{m'-1}L^{j+1}=L^{m'}L^{j}$, and $4^{jm'}$ from the $M'$-sum has been moved into the $J'$-factor). As $8^{m'}<n^{3/4}$, the sum over $j$ is $1+o(1)$, and the sum over $m'\ge1$ is $(1+o(1))5L^{3}/n$. Summing over $\omega$: the swapped pairs contribute at most

$$
23\,\frac{L^{4}}n\,E[W].
$$

#### Total

$$
E[W^{2}]\le E[W]+3L2^{-2q}E[W]+\big(1+O(L^{2}/n)+\tfrac2n\big)E[W]^{2}+o(1)E[W]^{2}+55\frac{L^{4}}nE[W],
$$

which is (1), with $\varepsilon_A(L)$ explicit in $L$ and $A$ (through $\theta=4M^{2}2^{2A\sqrt L}n^{-1/4}$, $M\le L+2A\sqrt L$, and the terms $O(L^{4}/n)$, $n^{-L/20}$, $n^{-L/9}$). **Q.E.D.**

### Conclusion

At $n=n_q$: $P(\text{partition})\ge P(W>0)-P(\neg E_*)$, and $P(W>0)\ge E[W]^{2}/E[W^{2}]$ by the Cauchy–Schwarz inequality. By (1), $E[W^{2}]/E[W]\le(1+\varepsilon)(1+E[W])$ with $\varepsilon=\varepsilon_A(L)$, so $P(W>0)\ge(1+\varepsilon)^{-1}E[W]/(1+E[W])$; this does not need $E[W]$ to be bounded. As $x/(1+x)$ increases, Claim 1 gives

$$
\liminf_{q\to\infty}P(\mathcal G_{n_q}\text{ has an }\mathcal F\text{-partition})\ \ge\ \frac{\lambda_A(a)}{1+\lambda_A(a)}\qquad\text{for every }A\ge1 .
$$

Letting $A\to\infty$, $\lambda_A(a)\to\varphi(a)^{2}\Phi(a)=\lambda(a)$. This is the corollary, for every real $a$. The statement with $a=a^{*}$ follows. The upper bound $\lambda(a)$ at the sizes $n_q$ for the six classes is part 3 of Theorem 159, applied with $k_n=q$: $(n_q2^{-q-1}-q)/\sqrt q=a+O(2^{-q})\to a$, for every real $a$. **Q.E.D.**

## Remarks

- **How fully this is written out.** In full. Used as black boxes: [Lemma 38](038-set-equations.md) (a cover is an $\mathcal F$-partition iff $Z(P_c)=\bigcup_{c'\in N_c}P_{c'}$ for every point $c$); [Lemma 80](080-coinciding-arrows-mutual-pair.md), in the form quoted under *The far pairs*, with $V=V'=\emptyset$; a Chernoff bound for the binomial law; Stirling's formula; the local limit theorem and the central limit theorem for the Poisson law; and, only in the comparison with the upper bound, part 3 of [Theorem 159](159-upper-limit-below-one.md). The configurations, the formula (0) for $\pi_t$, the determination by $(v,R)$, the passage to a partition, the bound (3) for one pair (in Theorem 93 taken from Theorem 79 and Lemma 48), the count, and the near and swapped sums (in Theorem 93 taken from Theorem 79 with changes) are proved here. Harris's inequality is not needed: only upper bounds on joint probabilities are used, and the one-row inequality $P(E\wedge E')\le P(E)P(E')+P(\neg E\wedge\neg E')$ is elementary.
- **The parameter.** The corollary was first stated for $a\in[0,1]$. The proof works for every real $a$: the second moment (1) is proved for every $n$ with $0.95q\le\mu\le1.05q$, uniformly, and the only place where $a\ge0$ was used before is $\varsigma\ge2q$, which (S1) replaces by $\varsigma\ge1.9q$ (it gives $r\le L$, and is used, not essentially, in (S2); the lower bound $L-\log_2L-1.1$ on the sizes comes from the upper end, $L-q=\log_2\varsigma\le\log_2(2.1q)$). Step 1 uses only $(q-\mu)/\sqrt\mu\to-a$ and $t_0-q=o(\sqrt q)$; for $a<0$ the window starts above $\mu$, and $\lambda_A(a)=\varphi(a)^{2}(\Phi(a)-\Phi(a-A))$ is still positive and still the right limit. [Theorem 161](161-poisson-limit.md) uses this extension (its Claim 2 and part 4); what its Claim 2 needs are the uniform class-by-class bounds of step 2.
- **Constants differ from Theorem 93.** Writing step 2 out gives the factor per pattern $\theta^{\sigma}$ with $\theta=4M^{2}2^{2A\sqrt L}n^{-1/4}$ (Theorem 93 quotes $32M^{2}2^{\sqrt L}n^{-1/4}$ for its window, and the earlier version of this corollary and Theorem 161 quote $32M^{2}2^{2A\sqrt L}n^{-1/4}$, a larger quantity, so their bounds remain valid), $C_4=54$ in (3), the fraction $1/n$ (there $2/n$) of the $\omega'$ with $v'=v$, and the near and swapped sums $32L^{4}n^{-1}E[W]$ and $23L^{4}n^{-1}E[W]$ (there $C_5L^{4}n^{-1}E[W]$). None of this changes a claim.
- **The gap** (closed since by [Theorem 161](161-poisson-limit.md): the upper limit is $1-e^{-\lambda^*}=0.0860$, and for all sixteen classes with (P1) to (P3) the lower bound improves to $1-e^{-\lambda(a)}$). Lower $\lambda^{*}/(1+\lambda^{*})=0.08247\ldots$, upper $\lambda^{*}=0.0899$; the Poisson value $1-e^{-\lambda^{*}}=0.0860$ lies between (remark in Theorem 159). Closing the gap needs the factorial moments $E[(W)_k]\to\lambda^{k}$ for all $k$, that is, the far/near/swapped analysis of Theorem 93 for $k$-tuples; Bonferroni with $k=2,3$ would already narrow it. (Theorem 161 avoids this with Chen–Stein.)
- **Not numerically tested** beyond the expected numbers of Theorem 159; at the sizes in question ($L$ in the hundreds before the asymptotics take hold) no simulation is possible. The far pairs with $\sigma\ge1$ are controlled by $\theta^{\sigma}$, which is small only once $2A\sqrt L$ is well below $L/4$, that is for $L\gg64A^{2}$.
- **Where a referee should look hardest.** (i) Lemma B: that all prescribed arrows begin in $D$, that the row decomposition makes the bound exact up to the dropped requirements, and the count $\Lambda+\ell$ of arrows prescribed by both. (ii) The lists of prescribed arrows in the near and swapped pairs, in particular the cases $v\in M'$ and $v\in J'$ and the points of $J'$ in $T$, $M_1$ or $Q\setminus Q_0$. (iii) The sum (5): the disjointness over $T'$ for fixed $(v',R',Q')$, and that the arrows of $\mathsf A$ are neither prescribed by $\omega$ nor in $\mathcal A$ when $v'\notin U\cup\{v\}$. (iv) The bookkeeping of $4^{jm}$ between the $M'$ and $J'$ sums.
- *Rewritten in December 2026 as a self-contained proof; step 2 was previously given by reference to Theorem 93.* The earlier text listed the places where the window enters Theorem 93's step 2 ($2^{\frac34M}\le n^{3/4}2^{\frac32A\sqrt L}$, $2^{M}/n\le2^{2A\sqrt L}$, $m,m'<L/4$, $(t+1)\varsigma+\varsigma^{2}\le13L^{2}$, $|\mathcal U|\le3M<5L$, $n2^{-(r+q)}=o(1)$); all of them appear above. The statement was extended at the same time from $a\in[0,1]$ to every real $a$, as Theorem 161 already used it; no other claim changed.
- Checked by a second AI session, not reviewed by a person. It redid step 1 to the constant and went through every place of Theorem 93's step 2 (and of what it inherits from Theorem 79 and Lemma 80) where $M$ or the window enters: Lemma 80, the factors $2^{3M/4}/n$ and $2^M/n$, the bounds on $a$, $m$, $m'$, $t$, $|\mathcal U|$, the dropped requirements, the far pairs and the large overlap, and the step with $R'=R$; the list in the proof is complete, and no weaker fallback is needed. (That check was of the earlier version, before the rewrite; the self-contained step 2 above has not yet been checked by a second session.)
- The self-contained rewrite was checked by a further AI session (not reviewed by a person). It confirmed the extension to every real $a$ and its agreement with what Theorem 161 uses, the sizes (S1) to (S6), the formula for $\pi_t$ by rows, step 1 to the constant, and every class of step 2 (Lemmas A, B, C, the far pairs with Lemma 80, the device and the sum (5), the near and swapped pairs case by case); a randomised test of about 20,000 pairs of small configurations (prescribed and anchor arrows never coincide, the arrows prescribed by both number exactly $\Lambda+\ell$, Lemma A, every prescribed arrow starts in $D$, the exponents in the near and swapped cases) found no counterexample. Every constant here is at most the one Theorem 161 cites.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct, for every real $a$: Claim 1, (S1) to (S6), Lemmas A, B, C, Lemma 80 with $V=V'=\emptyset$, the far pairs (the main term carries only $1+O(L^2/n)$, and the other classes are $o(1)$ additively, since $E[W]$ is bounded), the device and the sum (5), and every sub-case of the near and swapped pairs (constants $32$ and $23$). One justification was inaccurate and is corrected above: prescribed arrows end in $R\cup Q\subseteq U$ or in $v$ ($\mathcal U\subseteq U$ is false, since $T\not\subseteq U$).
- *Lean: verified (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S160`, `S160_liminf`, `S160_limsup`, `S160_num`, `S160_window`, `S160_six` (`Maths/Statements/S160.lean`, `Maths/Random/S160*.lean`), at p = 1/2, in full for every real $a$: the lower bound $\lambda(a)/(1+\lambda(a))$ at the sizes $n_q$ under (P1) to (P3), the upper limit at least $\lambda^{*}/(1+\lambda^{*})$, and the two-sided bounds for the six classes. Numerically Lean proves $\lambda^{*}/(1+\lambda^{*})\ge0.0824$ and $\lambda^{*}\le0.0908$; the statement printed $0.0825$ until 22 December 2026, a rounding up of $0.08247\ldots$; it now has $0.0824$. The local limit and central limit theorems are replaced by exact estimates of Poisson point probabilities, and the second moment of Theorem 93 is reused with the wide window; no explicit $\varepsilon_A(L)$. By an AI session, not reviewed by a person; the Lean statement was read by the author.
