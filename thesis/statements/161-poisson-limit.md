# Theorem 161: The six frames of Corollary 94: the number of partitions is asymptotically Poisson, and the upper limit is 1 − e^{−λ*} = 0.0860

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

[Theorem 159](159-upper-limit-below-one.md) bounds the upper limit of the probability of a partition by $\lambda^{*}=0.0899$, and [Corollary 160](160-upper-limit-lower-bound.md) bounds it from below by $\lambda^{*}/(1+\lambda^{*})=0.08247\ldots$. Both remarks name the Poisson value $1-e^{-\lambda^{*}}=0.0860$ as the conjectured truth. This theorem proves it, and more: at the sizes with parameter $a$ the number of $\mathcal F$-partitions converges in distribution to a Poisson variable with mean $\lambda(a)$.

The new ingredient is a single observation: the event $H_\omega$ of [Theorem 93](093-mutual-pair-with-anchor.md) is determined by the arrows that **end** in the points of $\omega$. The requirements on the outside points (every point sends an arrow into $R$, into $Q$, into $T$) are requirements on arrows that end in $R$, $Q$, $T$. So two configurations with disjoint point sets have independent events, *exactly*, and the configurations form a dependency graph. The Chen–Stein method then needs only the two sums $b_1$, $b_2$ over overlapping pairs, and these are bounded by the pair analysis that Theorem 93 and Corollary 160 already contain.

## Statement

Notation of Theorem 159: $p_\mu(k)=e^{-\mu}\mu^{k}/k!$, $\varphi,\Phi$ the standard normal density and distribution function, $\lambda(a)=\varphi(a)^{2}\Phi(a)$, $\lambda^{*}=\max_a\lambda(a)=0.0898845$ at $a^{*}=0.30671$. Put $\lambda(\pm\infty)=0$. For a size $n$ let $k_n$ be an integer $k\ge1$ that minimises $|n2^{-k-1}-k|/\sqrt k$ (so that $d(n)$ of Theorem 159 is $|a_n|$), and

$$
a_n=\frac{n2^{-k_n-1}-k_n}{\sqrt{k_n}} .
$$

**Theorem 161.** Let $p=\tfrac12$ and let $\mathcal F$ satisfy the hypotheses of Theorem 159 ((P1) to (P3) of Theorem 93, (H1), (H2)); these are the six classes 16096495, 16103279, 16113007, 20315515, 20446587, 20446843. Let $X_n$ be the number of $\mathcal F$-partitions of $\mathcal G_n$ (covers $(P_c)_c$ indexed by the points of $\mathcal F$, as in [Lemma 38](038-set-equations.md)).

1. Along every sequence of sizes $n\to\infty$ with integers $k_n$ such that $(n2^{-k_n-1}-k_n)/\sqrt{k_n}\to a\in\mathbb R$, $X_n$ converges in total variation to a Poisson variable with mean $\lambda(a)$. In particular
   $$
   P(\mathcal G_n\text{ has an }\mathcal F\text{-partition})\to1-e^{-\lambda(a)};
   $$
   for instance at $n_q=\lceil2^{q+1}(q+a\sqrt q)\rceil$, $q\to\infty$.
2. Uniformly in $n$: $P(\mathcal G_n\text{ has an }\mathcal F\text{-partition})\le1-e^{-\lambda(a_n)}+o(1)$, and the probability tends to $0$ along every sequence with $|a_n|\to\infty$.
3. $\displaystyle\limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=1-e^{-\lambda^{*}}=0.08596\ldots$, $\liminf=0$, and the set of limit points of the sequence of probabilities is the whole interval $[0,\,1-e^{-\lambda^{*}}]$.
4. (Lower side only.) If $\mathcal F$ satisfies only (P1) to (P3) of Theorem 93 (sixteen six-point classes), then at the sizes $n_q$ of part 1 the probability has lower limit at least $1-e^{-\lambda(a)}$, for every real $a$.

Part 3 replaces the interval $[0.0824,\,0.0899]$ of Theorem 159 and Corollary 160 by the exact value. The probability still has no limit (Corollary 94): it oscillates between $0$ and $0.0860$, and every value in between is a limit point.

## Proof

Notation of Theorems 93 and 159 and Corollary 160. $L=\log_2n$. For a configuration $\omega=(v,R,Q,T)$ write $\mathcal U=R\cup Q\cup T$ and

$$
S_\omega=\mathcal U\cup\{v\},\qquad|S_\omega|=s+1,\qquad\pi_\omega=P(H_\omega).
$$

All $o(1)$ are as $n\to\infty$; where a statement is about a sequence of sizes, they are along that sequence.

### 1. The dependency graph (new)

**Claim 1.** $H_\omega$ is determined by the arrows that end in a point of $S_\omega$. Consequently, if $\Omega'$ is a set of configurations with $S_{\omega'}\cap S_\omega=\emptyset$ for all $\omega'\in\Omega'$, then $H_\omega$ is independent of the family $(H_{\omega'})_{\omega'\in\Omega'}$.

*Proof.* Go through the requirements of $H_\omega$ (Theorem 93, section *Configurations*): (f) forbids arrows $R\to Q$, $Q\to R$, $T\to Q$, which end in $Q$ or $R$; (a) prescribes the arrows $u\to v$, $u\in\mathcal U\cup\{v\}$, which end in $v$; (d1), (d2), (d3) ask every point (outside $Q$, outside $R\cup T$, respectively every point) to send an arrow into $R$, $Q$, $T$, which concerns only arrows ending in $R$, $Q$, $T$. So $H_\omega$ is measurable with respect to the arrows ending in $S_\omega$, and each $H_{\omega'}$, $\omega'\in\Omega'$, with respect to the arrows ending outside $S_\omega$. The arrows are independent, so the two $\sigma$-fields are independent. **Q.E.D.**

(This is the point that the remark "the outside points make the events dependent" misses: the requirement of an outside point $x$ for $\omega$ concerns the arrows from $x$ *into* $S_\omega$, and those for $\omega'$ the arrows from $x$ into $S_{\omega'}$; for disjoint point sets these are different arrows. Theorem 93's factor $\Delta$ is needed only when the sets overlap.)

### 2. Chen–Stein for the configurations of one window

We use the Chen–Stein theorem in the form of Arratia, Goldstein and Gordon (*Two moments suffice for Poisson approximations: the Chen–Stein method*, Ann. Probab. 17 (1989), Theorem 1). Let $W=\sum_{\alpha\in I}X_\alpha$ be a finite sum of indicators with $p_\alpha=E X_\alpha>0$, $\lambda=EW$, and for each $\alpha$ let $B_\alpha\ni\alpha$ be a set of indices. Put

$$
b_1=\sum_\alpha\sum_{\beta\in B_\alpha}p_\alpha p_\beta,\qquad b_2=\sum_\alpha\sum_{\beta\in B_\alpha\setminus\{\alpha\}}E[X_\alpha X_\beta],\qquad b_3=\sum_\alpha E\big|E[X_\alpha-p_\alpha\mid\sigma(X_\beta:\beta\notin B_\alpha)]\big| .
$$

Then for every set $A$ of integers $|P(W\in A)-P(Z\in A)|\le2(b_1+b_2+b_3)$, $Z$ Poisson with mean $\lambda$. (The theorem gives $2(b_1+b_2)\frac{1-e^{-\lambda}}\lambda+2b_3\min(1,1.4\lambda^{-1/2})$ for the total variation norm, which is twice the supremum over $A$; the bound stated is weaker.)

**The window.** Fix $A\ge1$. For a size $n$ and an integer $q$ let $\mu=n2^{-q-1}$, and let $W_{q,A}$ be the number $W$ of Corollary 160 at the size $n$ with this $q$: the number of configurations $\omega=(v,R,Q,T)$ with $|Q|=q$, $|R|=q+1$, $|T|\in I_A=\{t_0,\dots,t_0+\lfloor A\sqrt q\rfloor\}$, $t_0=q+\lceil\log_2q\rceil+\lceil\log_2\log_2q\rceil$, for which $H_\omega$ holds. Index set: these configurations; $X_\omega=\mathbf 1_{H_\omega}$; $p_\omega=\pi_\omega>0$; and

$$
B_\omega=\{\omega':S_{\omega'}\cap S_\omega\ne\emptyset\}.
$$

**Claim 2.** Let $A_0\ge0$. Along every sequence of sizes $n\to\infty$ with integers $q=q_n$ such that $|\mu-q|\le A_0\sqrt q$ (with $\mu=n2^{-q-1}$),

$$
\sup_{A'}\big|P(W_{q,A}\in A')-P(Z\in A')\big|\to0,\qquad Z\text{ Poisson with mean }E[W_{q,A}] .
$$

*Proof.* **$b_3=0$** by Claim 1, since $\{X_{\omega'}:\omega'\notin B_\omega\}$ are functions of the events $H_{\omega'}$ with $S_{\omega'}\cap S_\omega=\emptyset$.

**The facts of Corollary 160 hold.** Corollary 160 is stated for $\mu=q+a\sqrt q+O(2^{-q})$ with a fixed $a\in[0,1]$, but its step 2 (and Theorem 93's step 2, which it adapts, with Theorem 79 and [Lemma 80](080-coinciding-arrows-mutual-pair.md)) uses the size $n$ only through the facts listed under *Sizes* there and through $M=t_0+\lfloor A\sqrt q\rfloor$. They hold, for $q$ large in terms of $A$ and $A_0$, whenever $|\mu-q|\le A_0\sqrt q$:

- $\varsigma=2\mu\in[1.9q,\,2.1q]$ (Corollary 160 states $[2q,2.1q]$; the lower end $2q$ is used only to get $L\ge q+\log_2q+1$, and $1.9q$ gives $L\ge q+\log_2q+0.9$, which serves equally: it is used for $q\le L$ and in "$q,r,t\ge L-\log_2L-2$", which needs only the upper end, $L-q=\log_2\varsigma\le\log_2L+1.1$);
- $L=q+\log_2\varsigma$, all of $q$, $r=q+1$, $t\in I_A$ lie between $L-\log_2L-2$ and $M\le L+2A\sqrt L$; $n2^{-q}=\varsigma\le3L$, $n2^{-r}=\mu$, $n2^{-t}=\nu_t\le\varsigma/(q\log_2q)\le2.1/\log_2q$; $t\le1.1L$;
- $r-\frac34M=\frac q4-\frac34(\log_2q+\log_2\log_2q+A\sqrt q)+O(1)<L/4$; $2^{M}/n=2^{M-L}\le2^{2A\sqrt L}$; $|\mathcal U|\le3M<5L$.

Every error term in step 2 is an explicit function of $L$ (of the forms $L^{C}/n$, $n^{-L/20}$, $n^{-L/9}$, $e^{C_4/L}$, $(32M^{2}2^{2A\sqrt L}n^{-1/4})^{a}$), so the bounds below hold uniformly over all $n$ with $|\mu-q|\le A_0\sqrt q$ and $q\ge q_0(A,A_0)$. Also $E[W_{q,A}]\le\frac1{2\pi}+o(1)$ (Corollary 160, step 1, from (5) of Theorem 159).

**$b_1$.** Fix $\omega$ and a size $t'\in I_A$. Every point lies in $S_{\omega'}$ for the same number of configurations $\omega'$ with $|T'|=t'$, namely $N_{t'}(s'+1)/n$ (the configurations are permuted transitively by the permutations of the points; $s'=2q+1+t'$). So the number of $\omega'$ with $|T'|=t'$ and $S_{\omega'}\cap S_\omega\ne\emptyset$ is at most $(s+1)(s'+1)N_{t'}/n\le(3M+1)^{2}N_{t'}/n$, and as $\pi_{\omega'}$ depends only on $t'$,

$$
b_1\le\sum_\omega\pi_\omega\sum_{t'\in I_A}\frac{(3M+1)^{2}}n\,N_{t'}\pi_{t'}=\frac{(3M+1)^{2}}n\,E[W_{q,A}]^{2}=o(1).
$$

**$b_2$.** This is the sum of $P(H_\omega\wedge H_{\omega'})$ over the ordered pairs $\omega\ne\omega'$ with $S_\omega\cap S_{\omega'}\ne\emptyset$. Divide them as in step 2 of Theorem 93, where every ordered pair $\omega\ne\omega'$ falls in exactly one class. Write $a$ for the sum of the nine cells $|X\cap Y'|$.

- *$(v',R')=(v,R)$:* probability $0$ ($v$ and $R$ determine the configuration).
- *$R'=R$, $v'\ne v$:* at most $o(1)E[W_{q,A}]$ in all (Theorem 93, the paragraph on these pairs; it uses only $n2^{-s-1}\le3L2^{-2q}$).
- *Near and swapped pairs* (both have $a>\frac34M\ge1$): at most $2C_5L^{4}n^{-1}E[W_{q,A}]$ in all (Theorem 93, with the changes of Corollary 160).
- *Far pairs with $a\ge1$:* at most $o(1)E[W_{q,A}]^{2}$ in all (Theorem 93, the bullets for $a\ge1$ and the count of at most $(a+1)^{9}$ patterns, with the window changes of Corollary 160: per pattern the factor $(32M^{2}2^{2A\sqrt L}n^{-1/4})^{a}$ in the first alternative of Lemma 80, $n^{-L/20}$ with a large overlap, $n^{-L/9}$ in the second alternative).
- *Far pairs with $a=0$ and $v'=v$:* at most $\frac4n(1+o(1))E[W_{q,A}]^{2}$ (Theorem 93: here $\Lambda=0$, $\lambda\le1$, no large overlap, and at most the fraction $2/n$ of the $\omega'$ have $v'=v$).
- *Far pairs with $a=0$, $v'\ne v$ and $S_\omega\cap S_{\omega'}\ne\emptyset$,* that is, $\mathcal U\cap\mathcal U'=\emptyset$, $v\ne v'$, and $v\in\mathcal U'$ or $v'\in\mathcal U$. This class is part of the class "$a=0$, $v'\ne v$" of Theorem 93, which is bounded there by $(1+o(1))E[W]^{2}$ as a whole; we need that this part is $o(1)$. We show $P(H_\omega\wedge H_{\omega'})\le(1+o(1))\pi_\omega\pi_{\omega'}$ directly (it is also (3) of Theorem 93 with $\Lambda=\lambda=0$ and no large overlap). The *prescribed* arrows of $\omega$ are those of (f) (both ends in $\mathcal U$) and of (a) (from $\mathcal U\cup\{v\}$ to $v$); the same for $\omega'$. They are disjoint sets of arrows: an arrow of (f) of both would have both ends in $\mathcal U\cap\mathcal U'=\emptyset$; an arrow of (a) of both would end in $v=v'$; an arrow $x\to v'$ of (a) of $\omega'$ ($x\in\mathcal U'\cup\{v'\}$) that is also of (f) of $\omega$ would have $x\in\mathcal U$, so $x=v'$, and a loop is never an arrow of (f) (which joins two different sets); symmetrically. So the prescriptions of both have probability $2^{-(F+s+1)-(F'+s'+1)}$. Let $D=S_\omega\cup S_{\omega'}$ ($\le6M+2$ points). For a point $x\notin D$ let $E_x$, $E'_x$ be its requirements (d1) to (d3) for $\omega$ and $\omega'$: $x$ sends an arrow into each of $R,Q,T$, respectively $R',Q',T'$. These six sets are pairwise disjoint, and no arrow from $x$ is prescribed by (f) or (a) of either configuration (those arrows begin in $D$). Hence, dropping the requirements of the points of $D$,
  $$
  P(H_\omega\wedge H_{\omega'})\le2^{-(F+s+1)-(F'+s'+1)}\prod_{x\notin D}P(E_x)P(E'_x).
  $$
  By the product formula for $\pi_\omega$ in Theorem 93, $\pi_\omega=2^{-(F+s+1)}\prod_xP(E_x)$ over all points $x$ (with the factors of the sets that $x$ has to hit), and each factor $1-2^{-|X|}$ is at least $1-3L/n$. So $\prod_{x\notin D}P(E_x)\le\pi_\omega2^{F+s+1}(1-3L/n)^{-3(6M+2)}$, the same for $\omega'$, and $P(H_\omega\wedge H_{\omega'})\le(1+o(1))\pi_\omega\pi_{\omega'}$. The number of $\omega'$ with $|T'|=t'$ and $v\in\mathcal U'$ is $N_{t'}s'/n$, and with $v'\in\mathcal U$ it is $N_{t'}s/n$ (transitivity, as for $b_1$). So these pairs contribute at most $(1+o(1))\frac{6M}nE[W_{q,A}]^{2}=o(1)$.

All pairs with $S_\omega\cap S_{\omega'}\ne\emptyset$ lie in one of these classes (a pair of the class "$a=0$, $v'\ne v$" not in the last item has $S_\omega\cap S_{\omega'}=\emptyset$ and is not in $B_\omega$). As $E[W_{q,A}]$ is bounded, $b_2=o(1)$. With $b_1=o(1)$ and $b_3=0$, the theorem of Arratia, Goldstein and Gordon gives the claim. **Q.E.D.**

### 3. The expected numbers

From now on fix a sequence of sizes $n\to\infty$ and integers $k_n$ with $(n2^{-k_n-1}-k_n)/\sqrt{k_n}\to a\in\mathbb R$, and write $q=k_n$, $\mu=n2^{-q-1}$, $a_n'=(\mu-q)/\sqrt q\to a$. Then $q/\mu\to1$, so for large $n$ the integer $q$ is the integer $q^{*}$ of section 3 of Theorem 159 (there is at most one integer with $|q/\mu_q-1|<\frac1{10}$), and $q\in[K_*,B]$ (Theorem 159, proof of part 3). Let $W_{\rm box}$ be the number of configurations with all three sizes in $[K_*,B]$ whose event $H_\omega$ holds (section 2 of Theorem 159). As $q<t_0$ and $t_0+A\sqrt q\le1.1L+A\sqrt L<3L\le B$, the configurations counted by $W_{q,A}$ are among those counted by $W_{\rm box}$, so $W_{q,A}\le W_{\rm box}$.

**The termwise bound** (from section 2 of Theorem 159). For each triple of sizes, the expected number of configurations of the box with these sizes is at most $(1+o(1))$ times the summand
$$
\mu_{q'}\,p_{u_r}(q')\,p_{\mu_{q'}}(r)\,p_{\mu_{q'}}(t)\,e^{-u_t}\qquad(u_k=n2^{-k},\ \mu_{q'}=n2^{-q'-1}),
$$
with an $o(1)$ that does not depend on the triple (Theorem 159 derives the bound term by term, using $\frac{n(n-1)!}{(n-1-s)!}\le n^{s+1}$, $(1-x)^{m}\le e^{-mx}$ and $q'2^{-r},(r+t)2^{-q'}\le2B\tau_M/n$, then the thinning identity).

**Claim 3.** (i) $E[W_{q,A}]\to\lambda_A(a):=\varphi(a)^{2}\big(\Phi(a)-\Phi(a-A)\big)$.
(ii) If $A\ge|a|+2$: $\limsup E[W_{\rm box}-W_{q,A}]\le\dfrac1{2\pi(A-a)^{2}}$.

*Proof.* (i) The lower bound $\liminf E[W_{q,A}]\ge\lambda_A(a)$ is step 1 of Corollary 160; its proof uses only $(q-\mu)/\sqrt\mu\to-a$ (local limit theorem for $\mu p_\mu(q)p_\mu(q+1)\to\varphi(a)^{2}$), $t_0-q=o(\sqrt q)$ and the central limit theorem for $P(Y\in I_A)$, $Y$ Poisson with mean $\mu$, and so holds along our sequence. For the upper bound, by the termwise bound with $q'=q$, $r=q+1$ (so $u_r=\mu$) and $e^{-u_t}\le1$,
$$
E[W_{q,A}]\le(1+o(1))\,\mu\,p_\mu(q)\,p_\mu(q+1)\,P(Y\in I_A)\to\varphi(a)^{2}\big(\Phi(a)-\Phi(a-A)\big),
$$
by the same two limit theorems.

(ii) $E[W_{\rm box}-W_{q,A}]$ is the expected number of box configurations that are not of the window. By the termwise bound it is at most $(1+o(1))$ times the sum of the summands over the triples $(q',r,t)\in[K_*,B]^{3}$ outside $\{q\}\times\{q+1\}\times I_A$. The triples with $(q',r)\ne(q,q+1)$ give $o(1)$: section 3 of Theorem 159 shows that $\sum_{(q',r)\ne(q^{*},q^{*}+1)}T(q',r)=o(1)$, where $T(q',r)\ge$ the sum of the summands over $t$. For $(q',r)=(q,q+1)$ the summand is $\mu p_\mu(q)p_\mu(q+1)\,p_\mu(t)e^{-u_t}$, and $\mu p_\mu(q)p_\mu(q+1)\le\frac1{2\pi}$ by (5) of Theorem 159. The $t\notin I_A$ fall in three ranges:

- $t\le q$: $u_t=2\mu2^{q-t}\ge2\mu$, so these $t$ give at most $B\,e^{-2\mu}=o(1)$;
- $q<t<t_0$: by $k!\ge\sqrt{2\pi k}(k/e)^{k}$, $p_\mu(t)\le(2\pi t)^{-1/2}e^{-\mu h(t/\mu)}\le(2\pi q)^{-1/2}$ ($h\ge0$ as in (3) of Theorem 159); there are fewer than $\log_2q+\log_2\log_2q+2$ such $t$, so they give $O(\log q/\sqrt q)=o(1)$;
- $t>t_0+\lfloor A\sqrt q\rfloor$: then $t>q+A\sqrt q$, and by Chebyshev's inequality $\sum_tp_\mu(t)\le P\big(Y-\mu\ge(A-a_n')\sqrt q\big)\le\dfrac{\mu}{(A-a_n')^{2}q}\to\dfrac1{(A-a)^{2}}$ (note $A-a_n'\ge1$ for large $n$).

Together $\limsup E[W_{\rm box}-W_{q,A}]\le\frac1{2\pi}\cdot\frac1{(A-a)^{2}}$. **Q.E.D.**

### 4. From the configurations to the partitions: part 1

Let $\mathcal K$ be the event that $\mathcal G_n$ has an $\mathcal F$-partition of kind (A), (B) or (C) of section 1 of Theorem 159, and $E_*$ the event of Theorem 93 (every point has at least $5L$ successors in $\mathrm{Pre}(v)$ and in $\mathrm{Zv}(v)$, for every $v$). Theorem 159, section 1, gives $P(\mathcal K)=o(1)$ (the bounds there do not depend on the position of $n$), and $P(\neg E_*)\to0$.

**Claim 4.** On $E_*\cap\neg\mathcal K$, $W_{q,A}\le X_n\le W_{\rm box}$.

*Proof.* *Upper.* On $\neg\mathcal K$ every partition is of kind (D): $|P_y|=1$, say $P_y=\{v\}$, and $K_*\le|P_r|,|P_{q'}|,|P_t|\le B$. By section 2 of Theorem 159 (Lemma 38), $\omega=(v,P_r,P_{q'},P_t)$ is a configuration of the box with $H_\omega$. Different partitions give different $\omega$: given $\omega$, Lemma 38 for $y$ gives $Z(\{v\})=\bigcup_{c\in N_y}P_c$, and $N_y$ consists of $h$ and some of $r,q',t,y$ (Theorem 93), so $P_h=Z(\{v\})\setminus(\mathcal U\cup\{v\})$, and the central cluster is what is left. So $X_n\le W_{\rm box}$.

*Lower.* On $E_*$ every configuration $\omega$ counted by $W_{q,A}$ gives a partition with $P_y=\{v\}$, $P_r=R$, $P_{q'}=Q$, $P_t=T$ (Theorem 93, *A configuration gives a partition*; it needs $|\mathcal U|<5L$, true in the window), and different $\omega$ give different partitions. So $X_n\ge W_{q,A}$. **Q.E.D.**

Hence, using $P(W_{\rm box}\ne W_{q,A})\le E[W_{\rm box}-W_{q,A}]$ (as $W_{q,A}\le W_{\rm box}$),

$$
P(X_n\ne W_{q,A})\le P(\neg E_*)+P(\mathcal K)+E[W_{\rm box}-W_{q,A}] .
$$

Let $Z_\nu$ denote a Poisson variable with mean $\nu$, and $d_{TV}$ the supremum over sets of the difference of the probabilities. Using $d_{TV}(Z_\nu,Z_{\nu'})\le|\nu-\nu'|$ (couple $Z_{\max}=Z_{\min}+Z_{|\nu-\nu'|}$),

$$
d_{TV}\big(X_n,Z_{\lambda(a)}\big)\le P(X_n\ne W_{q,A})+d_{TV}\big(W_{q,A},Z_{E[W_{q,A}]}\big)+\big|E[W_{q,A}]-\lambda_A(a)\big|+\big(\lambda(a)-\lambda_A(a)\big).
$$

By Claims 2, 3 and 4, for every $A\ge|a|+2$ the upper limit of the right side is at most

$$
\frac1{2\pi(A-a)^{2}}+\varphi(a)^{2}\,\Phi(a-A)\le\frac1{2\pi(A-a)^{2}}+\frac{\Phi(a-A)}{2\pi}.
$$

The left side does not depend on $A$; letting $A\to\infty$, $d_{TV}(X_n,Z_{\lambda(a)})\to0$. In particular $P(X_n>0)\to1-e^{-\lambda(a)}$. For $n_q=\lceil2^{q+1}(q+a\sqrt q)\rceil$ take $k_n=q$: $(n_q2^{-q-1}-q)/\sqrt q=a+O(2^{-q})$. This proves part 1.

### 5. Parts 2, 3 and 4

**Part 2.** If $|a_n|=d(n)\to\infty$ along a sequence, the probability tends to $0$ by part 3 of Theorem 159. Suppose the inequality failed: there are $\varepsilon>0$ and infinitely many $n$ with $P(X_n>0)>1-e^{-\lambda(a_n)}+\varepsilon$. Choose a subsequence along which $a_n\to a\in[-\infty,\infty]$. If $a=\pm\infty$, $P(X_n>0)\to0$, which contradicts $P(X_n>0)>\varepsilon$. If $a\in\mathbb R$, part 1 with the integers $k_n$ gives $P(X_n>0)\to1-e^{-\lambda(a)}$, while $1-e^{-\lambda(a_n)}\to1-e^{-\lambda(a)}$ by continuity: again a contradiction.

**Part 3.** By part 2 and $\lambda(a_n)\le\lambda^{*}$, $\limsup P\le1-e^{-\lambda^{*}}$. Conversely, $\lambda$ is continuous on $\mathbb R$, tends to $0$ at $\pm\infty$ and has maximum $\lambda^{*}$; so for every $c\in(0,1-e^{-\lambda^{*}}]$ there is an $a$ with $1-e^{-\lambda(a)}=c$, and part 1 at the sizes $n_q$ gives a sequence along which the probability tends to $c$. The value $0$ is a limit point by Corollary 94 (or by part 2 with $n=2^{q+1}(q+q^{3/4})$). The set of limit points is closed, so it is $[0,1-e^{-\lambda^{*}}]$. Numerically $a^{*}=0.306713$, $\lambda^{*}=0.0898845$, $1-e^{-\lambda^{*}}=0.085963$.

**Part 4.** Claims 1 and 2 use only (P1) to (P3) (Theorem 93 and Corollary 160 are stated for these frames; the bound $E[W_{q,A}]\le\frac1{2\pi}+o(1)$ is a computation with the formula for $\pi_t$, the same for all of them). By Theorem 93, $P(\text{partition})\ge P(W_{q,A}>0)-P(\neg E_*)$; by Claim 2, $P(W_{q,A}>0)=1-e^{-E[W_{q,A}]}+o(1)$; and $\liminf E[W_{q,A}]\ge\lambda_A(a)$ by step 1 of Corollary 160 (only this lower bound is needed, as $1-e^{-x}$ increases). So the lower limit is at least $1-e^{-\lambda_A(a)}$ for every $A$; let $A\to\infty$. **Q.E.D.**

## Remarks

- **What is taken from where.** From [Theorem 93](093-mutual-pair-with-anchor.md): the configurations, $H_\omega$, the formula for $\pi_t$ (a product over arrows sorted by where they end), "$v$ and $R$ determine the configuration", the passage to a partition on $E_*$, and the bounds of step 2 for the classes of pairs ($R'=R$; near; swapped; far with $a\ge1$; far with $a=0$, $v'=v$), with [Lemma 80](080-coinciding-arrows-mutual-pair.md) and [Theorem 79](079-mutual-pair-frames-present.md) behind them. From [Corollary 160](160-upper-limit-lower-bound.md): the window $I_A$, step 1 to the constant, and the list of changes in step 2 for the wider window. From [Theorem 159](159-upper-limit-below-one.md): the kinds (A) to (D) with (A) to (C) $o(1)$, the inclusion of kind (D) in $\bigcup_\omega H_\omega$, the termwise bound with the thinning identity, the reduction to $(q^{*},q^{*}+1)$, the bound (5), and part 3 for $|a_n|\to\infty$. External: the Chen–Stein theorem of Arratia, Goldstein and Gordon (1989), Theorem 1. **New:** Claim 1 (independence for disjoint point sets, so $b_3=0$); the bounds for $b_1$ and $b_2$, including the direct bound for the pairs with $\mathcal U\cap\mathcal U'=\emptyset$ that share $v$ with $\mathcal U'$ or $v'$ with $\mathcal U$; the check that Corollary 160 holds for any real $a$ (the facts of its *Sizes* list for $|\mu-q|\le A_0\sqrt q$); Claim 3 (ii) (the box outside the window); Claim 4 and the passage from $W_{q,A}$ to the number of partitions; parts 2 to 4.
- **Why Chen–Stein and not factorial moments.** Both would work once Claim 1 is known; the factorial moments would need the pair analysis of Theorem 93 for $k$-tuples (a configuration overlapping two others), which Chen–Stein avoids: with a dependency graph only pairs are needed. A self-contained lower bound for all factorial moments is also easy (for tuples with pairwise disjoint $S_\omega$ the events are independent by Claim 1, and the other tuples are a fraction $O(k^{2}M^{2}/n)$), but the upper bound is what Chen–Stein supplies.
- **The parameter.** Part 1 needs only $(n2^{-k_n-1}-k_n)/\sqrt{k_n}\to a$; Corollary 160's restriction $a\in[0,1]$ was inessential (the only place that might depend on the sign of $a$ is $\varsigma\ge2q$, see Claim 2). With $a<0$ the window starts above $\mu$ ($t_0>q>\mu$), and $\lambda_A(a)=\varphi(a)^{2}(\Phi(a)-\Phi(a-A))$ is still the right limit, since $P(Y\in I_A)\to P(-a\le N\le A-a)$.
- **The number of partitions.** Part 1 is a statement about $X_n$, the number of labelled partitions, not only about $P(X_n>0)$: with probability $1-o(1)$ every partition is of kind (D), and with probability $1-o(1)$ the partitions are exactly those given by the configurations of the window (Claim 4 gives an injection of the partitions into the configurations of the box, and of the configurations of the window into the partitions on $E_*$). The mean $\lambda(a)$ is less than $0.09$, so $P(X_n\ge2)\to1-e^{-\lambda}(1+\lambda)\le0.0039$: partitions, when they exist, are almost always unique.
- **Numbers** (`scripts/thm161_poisson_limit.py`). $a^{*}=0.306713$, $\lambda^{*}=0.0898845$, $1-e^{-\lambda^{*}}=0.085963$, against the earlier bounds $0.082472$ and $0.089885$. At $n_q=\lceil2^{q+1}(q+a^{*}\sqrt q)\rceil$, $A=5$:

  | $q$ | 20 | 80 | 320 | 1280 | 5120 | 40960 | $2^{20}$ | $2^{24}$ | limit |
  |---|---|---|---|---|---|---|---|---|---|
  | $E[W_{q,5}]$ | 0.0140 | 0.0333 | 0.0513 | 0.0674 | 0.0772 | 0.0847 | 0.0886 | 0.0895 | $\lambda_5(a^{*})=0.08988$ |
  | $G(n)$ (all sizes, Theorem 159) | 0.0269 | 0.0421 | 0.0590 | 0.0714 | 0.0792 | 0.0854 | 0.0888 | 0.0896 | $\lambda^{*}=0.08988$ |
  | $1-e^{-E[W_{q,5}]}$ | 0.0139 | 0.0328 | 0.0500 | 0.0652 | 0.0743 | 0.0812 | 0.0848 | 0.0856 | $0.08596$ |
  | $b_1$ bound $(3M+1)^{2}E[W]^{2}/n$ | $10^{-7}$ | $10^{-24}$ | $10^{-96}$ | $10^{-384}$ | | | | | $0$ |

  $\lambda_A(a^{*})$ is $0.0545$, $0.0833$, $0.0894$, $0.08988$ for $A=1,2,3,5$, and the bound $1/(2\pi(A-a^{*})^{2})$ of Claim 3 (ii) is $0.33$, $0.056$, $0.022$, $0.0072$. The bound for $b_2$ is not numerical (it comes from the estimates of Theorem 93, with unspecified constants); at the sizes where $G(n)$ is close to its limit ($q$ in the thousands) its explicit parts $L^{4}/n$ and $M/n$ are negligible, but the far pairs with $a\ge1$ are controlled only by $(M^{2}2^{2A\sqrt L}n^{-1/4})^{a}$, which is small only once $2A\sqrt L\ll L/4$, that is $L\gg64A^{2}$. The convergence in part 1 is slow, like $\log q/\sqrt q$, as for Theorem 159.
- **Which frames.** The predicate is `CentralFrames.limsupBelowOne` (Theorem 159), which a test checks. It accepts no class at four or five points and exactly the six classes above at six points, all with status OSCILLATING (Corollary 94); `predicate-run.txt`. The theorem does not change any status: it sharpens the description of an oscillating class. Part 4 applies to the sixteen classes of `CentralFrames.anchoredMutualPair`.
- **What a referee should check hardest.** (1) Claim 1: that no requirement of $H_\omega$ concerns an arrow that ends outside $S_\omega$ (in particular (a), which also includes the loop at $v$). (2) That the classes of pairs of Theorem 93 cover every ordered pair with $S_\omega\cap S_{\omega'}\ne\emptyset$, and that the bound of Theorem 93 for each class other than "$a=0$, $v'\ne v$" is $o(1)$ when $E[W]$ is bounded (it is: $o(1)E[W]$, $O(L^{4}/n)E[W]$, $o(E[W]^{2})$, $O(E[W]^{2}/n)$). (3) The extension of Corollary 160 to $a<0$ and to $\mu=q+a_n'\sqrt q$ with $a_n'\to a$. (4) That Claim 3 (ii) is consistent with Theorem 159's section 3, where the $t$-sum was bounded by $\Psi_q\le1$ before the reduction to one pair $(q^{*},q^{*}+1)$.
- **Precisions from the check.** In section 2 the letter $a$ also denotes the sum of the nine cells, and $\lambda$ also Theorem 93's count of anchor arrows and the Chen–Stein mean; $A$ is the window width, and the sets in the Chen–Stein bound are written $A'$. In Claim 2, the lower end of $\varsigma$ is also used in Theorem 93's step 1 ($\rho-q\ge\log_2q$), which is replaced here by Claim 3. The direct bound for the pairs with $a=0$, $v'\ne v$ that share a point repeats (3) of Theorem 93 with $\Lambda=\lambda=0$; the new content is the count $6M/n$. In the table, the column for Theorem 159 sums $q'$ within $\pm6$ of $q$ (and $r$ within $\pm6$ of $q'+1$), and $E[W_{q,5}]$ is the thinned approximation, which agrees with the exact sum to about four digits at $q=20$. The bounds of Claim 2 are only needed along sequences of sizes, not uniformly. Arratia, Goldstein and Gordon's Theorem 1 gives $b_1+b_2+b_3$ for $\sup_{A'}$; the factor $2$ used here is safe.
- Checked by a second AI session, not reviewed by a person. It found no error: it went through every requirement of $H_\omega$ and confirmed that each concerns arrows ending in $R\cup Q\cup T\cup\{v\}$ (so $b_3=0$), that the classes of pairs of Theorem 93 cover every ordered pair sharing a point with an $o(1)$ bound, the comparison of $X_n$ with the configuration counts, the extension of Corollary 160 to every real $a$, Claim 3, and parts 2 to 4 (part 4 needs only (P1) to (P3)); it recomputed $a^*$, $\lambda^*$, $1-e^{-\lambda^*}=0.085963$, and an exact $E[W_{q,5}]=0.013956$ at $q=20$.
- *Added in December 2026:* [Corollary 160](160-upper-limit-lower-bound.md) has been rewritten as a self-contained proof, stated for every real $a$, with step 2 proved class by class and uniformly for $0.95q\le\mu\le1.05q$. Claim 2 and the remarks above, which describe 160 as a list of changes to Theorem 93 for $a\in[0,1]$, remain valid; the constants of the rewritten 160 ($4M^2$ in place of $32M^2$, $1/n$ in place of $2/n$, $C_4=54$, near and swapped sums $32L^4E[W]/n$ and $23L^4E[W]/n$) are at most those cited here, and the bound for the pairs with $\sigma=0$, $v'\ne v$ that share a point is Lemma B of 160 with $\Lambda=\ell=0$.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct, all four parts. Claim 1: $H_\omega$ is measurable with respect to the arrows ending in $S_\omega$, so "shares a point" is the right neighbourhood, the family outside it is jointly independent of $H_\omega$, and $b_3=0$ exactly. $b_1$, $b_2$ (the classes cover every ordered pair with intersecting point sets), Claims 3 and 4 (none of the six frames has a non-trivial automorphism, so labelled partitions are not counted twice), the chain in total variation and the limit $A\to\infty$, and parts 2 to 4 check. (Claim 2 still describes Corollary 160 as it was before its rewriting; the note above covers this.)
- *Lean: verified in part (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.s161_dep`, `s161_indep`, `s161_indep_out` (`Maths/Statements/S161.lean`): Claim 1 only. **Not verified:** the Poisson limit (Chen–Stein is not in Mathlib), so 0.0860 is not verified. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified for the probability of a partition (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S161B_part1_seq`, `S161B_part2`, `S161B_part3_limsup`, `S161B_part3_limit_points`, `S161B_part4_liminf`, `S161B_six` (`Maths/Statements/S161B.lean`, `Maths/Random/S161B*.lean`), with Chen–Stein for $P(W=0)$ proved from scratch (`Maths/Random/ChenStein.lean`, `chenStein_zero`). Verified at p = 1/2: the limit $1-e^{-\lambda(a)}$ of part 1, part 2, part 3 ($\limsup=1-e^{-\lambda^{*}}$ exactly, $\liminf=0$, the interval of limit points) and part 4. **Not verified:** the convergence of $X_n$ in total variation (only the event $X_n>0$ is treated). Numerically $0.0858\le1-e^{-\lambda^{*}}\le0.0869$ only. The proof is shorter than the one above in two places: $b_2-b_1=E[W^2]-E[W]-E[W]^2$ under the dependency graph, so the second moment of Corollary 160 bounds $b_2$ without the class-by-class analysis of Claim 2; and the upper side uses the bound of Theorem 159 with $P(W>0)-E[W]$ kept, without Claims 3(ii) and 4. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
