# Theorem 119: Frame 46973 with a point that only $r$ misses (class 20446973)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 20446973 has the absent arrows 12, 24, 45, 53, 54; all loops are present. With $r=y_5$, $q'=y_4$, $t=y_2$, $w=y_1$ and $u=y_3$: there are no arrows between $r$ and $q'$, none from $t$ to $q'$, none from $w$ to $t$ (this is frame 46973, the case $Y=\{w\}$ of [Theorem 118](118-mutual-pair-and-typed-points.md)), and in addition none from $r$ to $u$. So

$$
N_r=\{q'\},\qquad N_{q'}=\{r,t\},\qquad N_t=\{w\},\qquad N_u=\{r\},\qquad N_w=\emptyset,
$$

and by [Lemma 38](038-set-equations.md) a partition is a cover with

$$
Z(R)=Q,\qquad Z(Q)=R\cup T,\qquad Z(T)=P_w,\qquad Z(P_u)=R,\qquad Z(P_w)=Z(A)=\emptyset .
$$

The new cluster $P_u$ must consist of points that receive no arrow from $R$, and every point outside $R$ must send an arrow into it, so it needs more than $L$ points. A set $R$ with $n2^{-|R|}=\rho$ has about $\rho$ such points. In Theorems 79 and 118 $\rho$ lies between $L/\sqrt2$ and $\sqrt2L$, which is too few at some sizes. Here the sizes are chosen with $\rho>1.05L$.

**Theorem 119.** For $p=\tfrac12$, class 20446973 is present.

The proof is that of Theorem 118 with other sizes and one more stage. Notation as there: $L=\log_2n$, $M=L+1$, and $q$ denotes the size of $Q$.

### Sizes and configurations

Let $r$ be the smallest integer with $\rho:=n2^{-r}\le2.1L$, $q=r-1$, $\varsigma:=n2^{-q}=2\rho$, and $t=\lfloor0.9L\rfloor$. So

$$
1.05L<\rho\le2.1L,\qquad2.1L<\varsigma\le4.2L,\qquad r,q<L,\qquad2^{-r},2^{-q}\le5L/n .
$$

Configurations $\omega=(R,Q,T)$, the event $G_\omega$ ((f), (d1), (d2)), $\pi$, $F$, $N$ and $W''$ are defined as in Theorem 118, and $R$ determines the configuration.

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{0.15L}$ for large $n$.

As there,

$$
E[W'']\ge C_0\cdot\frac{\rho^{q}e^{-\rho}}{q!}\cdot\frac{\varsigma^{r+t}e^{-\varsigma}}{(r+t)!}\cdot\binom{r+t}r ,
$$

where now $(1-x)^{n}\ge\frac12e^{-nx}$ is used for $x\le5L/n$.

- With $\rho=\rho'L$, $\rho'\in(1.05,2.1]$: the first factor is at least $L^{-C_1}\exp\big(L(1-\rho'+\ln\rho')\big)$, and $1-\rho'+\ln\rho'$ decreases from $-0.001$ to $-0.358$ on the interval.
- $r+t$ differs from $1.9L$ by at most $\log_2L+3$. With $\varsigma=\zeta L$, $\zeta=2\rho'\in(2.1,4.2]$, the second factor is at least $L^{-C_1}\exp\big(L\,h(\zeta)\big)$, $h(\zeta)=1.9-\zeta+1.9\ln\frac\zeta{1.9}$, which decreases from $-0.010$ to $-0.793$.
- $\binom{r+t}r\ge L^{-C_1}\exp\big(L\,(1.9\ln1.9-0.9\ln0.9)\big)=L^{-C_1}e^{1.314L}$.

The exponents add up to at least $1.314-0.358-0.793=0.163$ (attained at $\rho=2.1L$).

### Step 2: the second moment of $W''$

This is step 2 of Theorem 118, that is, step 2 of the proof of [Theorem 79](079-mutual-pair-frames-present.md) for triples. The sizes enter it through the following bounds, which change:

- $2^{-r},2^{-q}\le5L/n$ in place of $3L/n$. This changes the constant $C_4$ in (1) of Theorem 79 and the bound $1-5L/n$ for a dropped requirement in the device (2); nothing else. The sizes $r,q$ are now at least $L-\log_2L-3$, which is still enough for "a large overlap has more than $L/3$ points"; of $t$, Lemma 80 and the counting need only $t\le M$.
- *Near pairs.* $t\varsigma+\varsigma^{2}\le0.9\cdot4.2L^{2}+17.64L^{2}\le22L^{2}$ in place of $13L^{2}$, and $2\rho^{2}\le9L^{2}$; so the near pairs with a given $\omega$ and $m$ have total probability at most $2\pi(22L^{3}/n)^{m}$ (the sum over $j$ is at most $\exp(9L^{3}4^{m}/n)=1+o(1)$ as before), and they contribute at most $45L^{3}n^{-1}E[W'']$.
- *Swapped pairs.* $n4^{-q}=\varsigma^{2}/n\le18L^{2}/n$ in place of $8L^{2}/n$; and in the sum over $J'$, $t\,2^{-(r-m')}+q\,4^{-(r-m')}+n4^{-r}\le(0.9\cdot2.1+2.3)L^{2}2^{m'}/n\le5L^{2}2^{m'}/n$ in place of $3L^{2}2^{m'}/n$ (using $n4^{-r}=\rho^{2}/n\le4.41L^{2}/n\le2.205L^{2}2^{m'}/n$ for $m'\ge1$; the term $q\,4^{-(r-m')}$ is of smaller order and is absorbed in the rounding to $2.3$). So the swapped pairs with a given $\omega$ and $m'$ have total probability at most $2\pi(18L^{3}/n)^{m'}$, and they contribute at most $37L^{3}n^{-1}E[W'']$.

The sizes $r,q,t$ are at most $M$, $q=r-1$, and $m<r-\frac34M<L/4$, $m'<L/4$ as before. So $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Step 3: given a good triple, the rest works with probability near 1

Fix $\omega=(R,Q,T)$ and condition on $G_\omega$; this involves only arrows that end in $R$ or $Q$. Let $O$ be the set of points outside $\mathcal U=R\cup Q\cup T$.

**Stage 0.** Every point of $\mathcal U$ sends an arrow into $T$, except with probability $3M2^{-t}\le6Mn^{-0.9}$.

**Stage 1 (the cluster of $u$).** Look at the arrows from $R$ to $O$, and let $P_u$ be the set of points of $O$ that receive none. $|P_u|$ is binomial with $n-s$ trials and success probability $2^{-r}$, so its mean is at least $1.04L$, and by Chernoff's bound

$$
1.02L\le|P_u|\le5L
$$

outside an event of probability $e^{-(0.02L)^{2}/(2\cdot1.04L)}+e^{-L}\le n^{-0.0002}$. Look at the arrows from $P_u$ to $T$: every point of $P_u$ sends one, except with probability $5L\,2^{-t}$.

A point of $O\setminus P_u$ is now known to receive an arrow from $R$. Given this, the arrows from a fixed point of $R$ to different points of $O\setminus P_u$ are independent, and each is absent with probability at most $\frac12$ (as in stage 1 of [Theorem 112](112-seed-class-and-typed-points.md)).

**Stage 2.** Look at the arrows from $O\setminus P_u$ to $T$. Let $P_w$ be the set of points of $O\setminus P_u$ that send none, and $A$ the set of the others. $|P_w|$ is binomial with mean at least $\frac12n2^{-t}\ge\frac12n^{0.1}$, so $|P_w|\ge n^{0.09}$ and $|A|\ge n/2$ outside an event of probability $e^{-n^{0.05}}$.

**The arrows that must be present.** Outside an event of probability $2n^{-0.02}$:

- *Into $P_u$, from a point outside $R$.* $P_u$ was chosen by the arrows from $R$ to it and from it to $T$. The arrows into it from $O\cup Q\cup T$ (loops included) have not been looked at. A given point sends none with probability at most $2^{-1.02L}=n^{-1.02}$.
- *Into $P_w$ and into $A$.* The points of these sets were selected by their own arrows to $T$ and by the arrows they receive from $R$. The arrows into them from $O\cup Q\cup T$ have not been looked at, and for those from $R$ the remark in stage 1 applies. So every point sends an arrow into $P_w$ and into $A$, except with probability $2n\,2^{-n^{0.09}}$.
- *Into $R$, $Q$ and $T$.* By $G_\omega$, every point outside $Q$ sends an arrow into $R$ and every point outside $R\cup T$ sends one into $Q$. The points of $\mathcal U$ and of $P_u$ send arrows into $T$ (stages 0 and 1); a point of $O\setminus P_u$ does exactly if it is in $A$.

**It is a partition.** The sets $R,Q,T,P_u,P_w,A$ are disjoint, non-empty and cover all points. By Lemma 38: $Z(R)=Q$ and $Z(Q)=R\cup T$ by $G_\omega$; $Z(T)=P_w$ by stages 0 to 2; $Z(P_u)=R$, because the points of $R$ send no arrow into $P_u$ and every other point sends one; and $Z(P_w)=Z(A)=\emptyset$.

So with $W$ the number of configurations for which $G_\omega$ holds and stages 0 to 2 succeed, $E[W]\ge(1-\varepsilon_n)E[W'']$; since $E[W'']\to\infty$, $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$ and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** Steps 1 and 3 in full; step 2 as the list of the bounds that change in step 2 of Theorem 79 for triples (Theorem 118).
- **Slow convergence.** Two things are slow. The event that $P_u$ has at least $1.02L$ points fails, at the sizes where $\rho$ is just above $1.05L$, with probability about $0.36$ at $L=200$, $0.18$ at $L=1000$ and $0.05$ at $L=3000$ (a Poisson variable with mean $1.05L$ being at most $1.02L$; the bound $n^{-0.0002}$ in the proof is weaker still). So the proof's bound takes effect only for $L$ in the thousands. And the exact expected number $\ln E[W'']=\ln(N\pi)$, over the sizes with $L_0\le L<L_0+10$, has the smallest value $-19.5$, $-18.4$, $-14.6$, $-4.5$, $18.6$, $67.9$ for $L_0=20,40,80,160,320,640$ (the largest: $25.6$, $50.3$, $101.0$, $203.7$, $410.6$, $825.9$; the referee's computation on a fine grid, the smallest value being just before a change of $r$): at the worst positions of $n$ it exceeds $1$ only from about $L=191$. The theorem is about the limit.
- **Why $t=0.9L$ and $\rho\le2.1L$.** A larger $\rho$ makes the pair $R,Q$ less likely; a larger $T$ gives a larger binomial factor, and here no pool for a point of type B is needed, so $T$ may have nearly $L$ points. With $t=0.9L$ the cluster $P_w=Z(T)$ still has about $n^{0.1}$ points.
- **The classifier.** `CentralFrames.mutualPairMissed` recognises the class (status MOMENT).
- *Added 11 December 2026:* the class also satisfies [Theorem 191](191-determined-schemes-with-a-pair-root.md) (determined schemes with a pair root; the classifier predicate `DeterminedSchemes.theorem191` accepts it), a computer-checked criterion with an independent proof. The rule of this theorem comes first, so the class keeps its status by it.
- Checked by a second AI session, not reviewed by a person. It went through step 2 of Theorem 79 for triples with the new sizes and found the list of changed bounds complete and each constant right; it checked the conditioning and every cluster in step 3, and that no absence rule of the classifier holds for the class. No error; it corrected the smallest values of the expected number (my grid was too coarse) and supplied the true size of the failure probability in stage 1.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct and complete, though the convergence is very slow, as the remark says: the changed constants ($22L^2$, $9L^2$, $5L^22^{m'}/n$) and the conditioning of step 3 check. (In stage 1 the Chernoff bound is applied at mean exactly $1.04L$; it decreases as the mean grows.) The exponent $0.163$ is attained.
