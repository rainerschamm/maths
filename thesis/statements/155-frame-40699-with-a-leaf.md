# Theorem 155: Frame 40699 with a leaf below its last cluster (class 20904703) is present

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 20904703 has the absent arrows 24, 31, 42, 53, 54 and all loops. Write $r=y_2$, $q'=y_4$, $t=y_5$, $w=y_3$, $u=y_1$. Then $r$ and $q'$ have no arrows between them, $t$ has no arrow to $q'$ and none to $w$, $w$ has no arrow to $u$, and every other arrow among the non-central points is present. So

$$
N_r=\{q'\},\qquad N_{q'}=\{r,t\},\qquad N_t=\emptyset,\qquad N_w=\{t\},\qquad N_u=\{w\},
$$

and by [Lemma 38](038-set-equations.md), with $R,Q,T,V,X$ the clusters of $r,q',t,w,u$ and $A$ the central cluster, a partition is a cover with

$$
Z(R)=Q,\qquad Z(Q)=R\cup T,\qquad Z(T)=\emptyset,\qquad Z(V)=T,\qquad Z(X)=V,\qquad Z(A)=\emptyset .
$$

Without $u$ this is frame 40699 of [Theorem 79](079-mutual-pair-frames-present.md) (type B, with $w$ the fourth point); the class adds a leaf $X$ below $V$. The proof below does not use Theorem 79; it follows the same plan.

**Theorem 155.** For $p=\tfrac12$, class 20904703 is present.

**The idea.** The set $R$ determines $Q=Z(R)$ and then $T=Z(Q)\setminus R$. But $V$ is not determined: $Z(V)=T$ says only that $V$ lies in the region $NR(T)$ of the points that receive no arrow from $T$ and that every point outside $T$ sends an arrow into $V$. In Theorem 79 $V$ is the whole region; here that is impossible, because $V$ must have a leaf: about $L$ points that receive no arrow from $V$, which needs $|V|\approx L-\log_2L$, and then the requirement that nobody misses $V$ costs a large deviation (Lemma 154). A fixed choice of $V$ inside the region (the region itself, or its first $v$ points) has a falling count (remark below); what makes the count grow is the number of subsets of a region of about $1.4L$ points. So the proof has two stages:

1. **Cores.** $\kappa=(R,Q,T,D)$ with $D$ the whole region (minus $R\cup Q\cup T$), of a prescribed size $m=\lceil1.42L\rceil$, and without the requirement that everybody reaches $D$. $R$ determines the core, and a second moment shows: with probability $\to1$ there are at least half as many good cores as expected, and the expected number is at least $e^{0.1L}$.
2. **A subset of the region.** Given a good core, the arrows into $D$ and into the outside points have not been looked at (except those from $T$). [Lemma 154](154-subset-of-a-region-with-a-leaf.md) shows that then, with probability $1-\varepsilon_n$, some $v$-subset $V\subseteq D$ is reached by everybody outside $T$ and has a whole leaf $X$ of prescribed size.

The two stages are joined by Markov's inequality: the expected number of good cores for which stage 2 fails is at most $\varepsilon_n$ times the expected number of good cores, so it is unlikely that *all* of at least half the expected number fail. Neither stage has to deal with the pairs (core, $V$) that share a core, which is where a one-stage second moment would be hard (remark below).

In the second moment of stage 1, two cores $\kappa,\kappa'$ interfere in three ways, which are treated separately:

- *far*: $R'$ shares at most three quarters of its points with $R$ and at most three quarters with $Q$. Then the forbidden arrows of the two cores coincide so rarely that the two events are nearly independent (the lemma on coinciding forbidden arrows below);
- *near*: $R'$ is almost $R$. Then $Q'$ has to be almost $Q$, and each point of $R'$ outside $R$ has to be cut off from almost all of $Q$ in both directions;
- *swapped*: $R'$ is almost $Q$. Then $Q'$ has to lie almost inside $R$, and each point of $R'$ outside $Q$ has to be cut off from it.

Throughout $L=\log_2n$, $M=L+1$, "for large $n$" is understood, and $C_0,C_1,\dots$ are absolute constants. The letter $q$ denotes the size of $Q$ (and $p=\frac12$).

### Sizes

Let $r$ be the smallest integer with $\rho:=n2^{-r}\le\sqrt2L$, and put $q=r-1$, $\varsigma:=n2^{-q}=2\rho$. Let $m:=\lceil1.42L\rceil$, and let $t$ be the smallest integer with $\tau:=n2^{-t}\le m/\sqrt2$. Let $x:=\lceil L+2\log_2L\rceil$ and let $v$ be the smallest integer with $\nu:=n2^{-v}\le x/\sqrt2$. So

$$
\frac L{\sqrt2}<\rho\le\sqrt2L,\qquad\sqrt2L<\varsigma\le2\sqrt2L,\qquad\frac m{2\sqrt2}<\tau\le\frac m{\sqrt2},\qquad\frac x{2\sqrt2}<\nu\le\frac x{\sqrt2}.
$$

Write $\lambda_0:=L-\log_2L$. Then $r=L-\log_2\rho$ is the integer in $[\lambda_0-\frac12,\lambda_0+\frac12)$, and since $\log_2(m/\sqrt2)=\log_2L+0.0059+o(1)$, $t=L-\log_2\tau$ is the integer in $[\lambda_0-0.006-o(1),\lambda_0+0.994-o(1))$. Hence, for large $n$:

- $t-r\in\{0,1\}$, so $|r-t|\le1$; $r,q,t<L$, and $r,q,t\ge L-\log_2L-2$;
- $r+t\le2L$ and $r+t\ge2L-2\log_2L-1$;
- $\tau\in(0.50L,1.1L]$; each of $2^{-r},2^{-q},2^{-t}$ is at most $3L/n$ (they are $\rho/n$, $\varsigma/n$, $\tau/n$), and $n2^{-r}\le\sqrt2L$, $n2^{-q}\le2\sqrt2L$, $n2^{-t}\le1.1L$;
- $r,q,t\le M$, and $D$ will have $m\le1.42L+1\le1.5M$ points.

### Stage 1: the cores

A **core** is a tuple $\kappa=(R,Q,T,D)$ of disjoint sets of sizes $r,q,t,m$; $\mathcal U$ is their union, $s=r+q+t+m\le4.5M$, and $O$ the set of the other $n-s$ points. Its **forbidden pairs** are

$$
R\to Q,\qquad Q\to R,\qquad T\to Q,\qquad T\to D,
$$

and its *forbidden arrows* are the arrows $u\to w$ with $u\in X$, $w\in Y$ for a forbidden pair $X\to Y$; there are $F=2rq+tq+tm$ of them, all between points of $\mathcal U$. Let $G_\kappa$ be the event that

- (f) no forbidden arrow is present: there is no arrow from $R$ to $Q$, from $Q$ to $R$, from $T$ to $Q$, or from $T$ to $D$;
- (d1) every point outside $Q$ sends an arrow into $R$;
- (d2) every point outside $R\cup T$ sends an arrow into $Q$;
- (d3) every point sends an arrow into $T$;
- (d5) every point of $O$ receives an arrow from $T$.

(The labels follow Theorem 79, type B, whose requirement (d4), "every point outside $T$ sends an arrow into the fourth set", is not made here.) Call (d1), (d2), (d3), (d5) the *requirements of the points*: a point $y$ has at most four, each about the arrows between $y$ and one set of $\kappa$.

**The probability of one core.** Sort the arrows by the set in which they end. The arrows that end in $R$ are subject to (f) for those that begin in $Q$ and to (d1) for the others; those that end in $Q$ to (f) for those that begin in $R\cup T$ and to (d2) for the others; those that end in $T$ to (d3); those that end in $D$ to (f), for those that begin in $T$, and to nothing else; those that end in $O$ to (d5), for those that begin in $T$, and to nothing else. So the requirements concern disjoint sets of arrows, the requirements of different points concern different arrows, and

$$
\pi_1:=P(G_\kappa)=2^{-F}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}(1-2^{-t})^{n}(1-2^{-t})^{n-s}.
$$

Let $W_1$ be the number of good cores (those for which $G_\kappa$ holds); $E[W_1]=N_1\pi_1$ with $N_1=\dfrac{n!}{r!\,q!\,t!\,m!\,(n-s)!}$.

**$R$ determines the core.** If $G_\kappa$ holds, then $Q=Z(R)$: the points of $Q$ send no arrow into $R$ by (f), all others send one by (d1). Next $Z(Q)=R\cup T$ by (f) and (d2), so $T=Z(Q)\setminus R$. Finally $D$ is the set of the points outside $R\cup Q\cup T$ that receive no arrow from $T$: the points of $D$ receive none by (f), the points of $O$ receive one by (d5). So for each set $R$ at most one core with first set $R$ is good.

**Claim 1.** $E[W_1]\ge e^{0.1L}$ for large $n$.

*Proof.* $N_1\ge\frac12n^{s}/(r!q!t!m!)$, since $n!/(n-s)!\ge n^{s}(1-s/n)^{s}\ge n^{s}(1-s^{2}/n)$. For $0\le z\le3L/n$, $\ln(1-z)\ge-z-z^{2}$ gives $(1-z)^{n}\ge e^{-nz}(1-nz^{2})\ge\frac12e^{-nz}$; so $(1-2^{-r})^{n-q}\ge\frac12e^{-\rho}$, $(1-2^{-q})^{n-r-t}\ge\frac12e^{-\varsigma}$ and $(1-2^{-t})^{2n-s}\ge(1-2^{-t})^{2n}\ge\frac14e^{-2\tau}$. Since $n^{q}2^{-rq}=\rho^{q}$, $n^{r}2^{-rq}=\varsigma^{r}$, $n^{t}2^{-tq}=\varsigma^{t}$ and $n^{m}2^{-tm}=\tau^{m}$, we have $n^{s}2^{-F}=\rho^{q}\varsigma^{r+t}\tau^{m}$, and with $\frac1{r!\,t!}=\binom{r+t}r\frac1{(r+t)!}$:

$$
E[W_1]\ge C_0\cdot\frac{\rho^{q}e^{-\rho}}{q!}\cdot\frac{\varsigma^{r+t}e^{-\varsigma}}{(r+t)!}\binom{r+t}r\cdot\frac{\tau^{m}e^{-2\tau}}{m!}.
$$

Write $\rho=\rho'L$, $\varsigma=\zeta L$, and use $k!\le e\sqrt k\,(k/e)^{k}$:

- $\dfrac{\rho^{q}e^{-\rho}}{q!}\ge\dfrac{(e\rho/q)^{q}e^{-\rho}}{e\sqrt q}\ge\dfrac{(e\rho')^{q}e^{-\rho}}{e\sqrt L}$ (as $q\le L$). Here $e\rho'\in(1.92,3.85]$ exceeds $1$ and $q\ge L-\log_2L-2$, so $(e\rho')^{q}\ge(e\rho')^{L}\,3.85^{-\log_2L-2}\ge L^{-C_1}(e\rho')^{L}$. So the factor is at least $L^{-C_1}\exp\big(L(1-\rho'+\ln\rho')\big)$, and $1-\rho'+\ln\rho'\ge-0.068$ on $(\frac1{\sqrt2},\sqrt2]$ (the function is concave; its values at the ends are $-0.0537$ and $-0.0676$).
- With $k=r+t\le2L$: $\dfrac{\varsigma^{k}e^{-\varsigma}}{k!}\ge\dfrac{(e\zeta L/k)^{k}e^{-\varsigma}}{e\sqrt k}\ge\dfrac{(e\zeta/2)^{k}e^{-\varsigma}}{e\sqrt{2L}}$. Here $e\zeta/2\in(1.92,3.85]$ and $k\ge2L-2\log_2L-1$, so $(e\zeta/2)^{k}\ge L^{-C_1}(e\zeta/2)^{2L}$, and the factor is at least $L^{-C_1}\exp\big(L(2-\zeta+2\ln\frac\zeta2)\big)$; $2-\zeta+2\ln\frac\zeta2\ge-0.136$ on $(\sqrt2,2\sqrt2]$ (concave; values $-0.1074$ and $-0.1353$ at the ends).
- $\dbinom{r+t}r=\dbinom{k}{\lfloor k/2\rfloor}\ge\dfrac{2^{k}}{k+1}\ge L^{-C_1}4^{L}$, because $|r-t|\le1$ and $k\ge2L-2\log_2L-1$.
- With $\theta:=\tau/m\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$: $\dfrac{\tau^{m}e^{-2\tau}}{m!}\ge\dfrac{(e\theta)^{m}e^{-2\theta m}}{e\sqrt m}=\dfrac1{e\sqrt m}\exp\big(m\,\Phi(\theta)\big)$ with $\Phi(\theta)=1+\ln\theta-2\theta$. $\Phi$ is concave, $\Phi(\frac1{2\sqrt2})=-0.74683$ and $\Phi(\frac1{\sqrt2})=-0.76079$, so $\Phi(\theta)\ge-0.76079$, and since $m\le1.42L+1$ the factor is at least $L^{-C_1}e^{-0.76079\cdot1.42L}=L^{-C_1}e^{-1.08032L}$. ($\Phi$ is the function of Lemma 154.)

The exponents add up to at least $2\ln2-0.068-0.136-1.08032=0.10197$, so $E[W_1]\ge L^{-C_1}e^{0.1019L}\ge e^{0.1L}$. **Q.E.D.**

**Claim 2.** $E[W_1^{2}]\le(1+o(1))E[W_1]^{2}+(1+o(1))E[W_1]$; hence $P\big(W_1\le\frac12E[W_1]\big)\to0$.

The proof takes the rest of stage 1.

#### The reduction

$E[W_1^{2}]=\sum_{\kappa,\kappa'}P(G_\kappa\wedge G_{\kappa'})$. The pairs with $\kappa'=\kappa$ contribute $E[W_1]$. A pair with $\kappa'\ne\kappa$ and $R'=R$ has $P(G_\kappa\wedge G_{\kappa'})=0$, because $R$ determines the core. So only pairs with $R'\ne R$ remain.

The same fact is used once more. For a fixed set $R'$ the events $G_{\kappa'}$, over the cores $\kappa'$ with first set $R'$, exclude each other, and on $G_{\kappa'}$ there are no arrows between $R'$ and $Q'$ in either direction (by (f) for $\kappa'$). So for any event $H$ and any $R'$,

$$
\sum_{\kappa'\text{ with first set }R'}P(H\wedge G_{\kappa'})\le\sum_{Q'}P\big(H\wedge\text{no arrow between }R'\text{ and }Q'\big), \tag{R}
$$

the sum over the $q$-sets $Q'$: the cores $\kappa'$ with first two sets $R',Q'$ have disjoint events, all contained in the event on the right. So for the near and the swapped pairs it is enough to sum over the sets $R'$ and $Q'$, and $T'$, $D'$ need not be mentioned.

For two cores write $x_{XY'}=|X\cap Y'|$ ($X\in\{R,Q,T,D\}$, $Y'\in\{R',Q',T',D'\}$) for the $16$ *cells*, $a$ for their sum, and $\Lambda$ for the number of arrows that are forbidden for both. Call a pair with $R'\ne R$

- **near** if $x_{RR'}>\frac34M$;
- **swapped** if $x_{QR'}>\frac34M$;
- **far** otherwise.

(Near and swapped exclude each other, since $x_{RR'}+x_{QR'}\le|R'|=r<M$.) We show that the far pairs contribute at most $(1+o(1))E[W_1]^{2}$, the near pairs at most $27L^{3}n^{-1}E[W_1]$ and the swapped pairs at most $17L^{3}n^{-1}E[W_1]$.

#### A lemma on coinciding forbidden arrows

This is [Lemma 80](080-coinciding-arrows-mutual-pair.md), type B, with the fourth sets $D,D'$ (in the place of $V,V'$) of any size; it is proved here in full.

**Lemma.** Let $\kappa=(R,Q,T,D)$ and $\kappa'=(R',Q',T',D')$ be two tuples of disjoint sets, with the forbidden pairs above, such that $R,Q,T,R',Q',T'$ have at most $M$ points each ($D$, $D'$ may have any size). If $x_{RR'}\le\frac34M$ and $x_{QR'}\le\frac34M$, then

$$
\Lambda\le\tfrac34\,M\,a\qquad\text{or}\qquad\Lambda\le M\,a-\tfrac18M^{2}.
$$

*Proof.* An arrow $u\to w$ is forbidden for both if $u\in X\cap X'$ and $w\in Y\cap Y'$ for a forbidden pair $X\to Y$ of $\kappa$ and a forbidden pair $X'\to Y'$ of $\kappa'$. Two different forbidden pairs of $\kappa$ have different first or second sets, which are disjoint, so they give disjoint sets of arrows; the same holds for $\kappa'$. So $\Lambda$ is the sum of the products $x_{XX'}\,x_{YY'}$ over the $16$ combinations of a forbidden pair of $\kappa$ and one of $\kappa'$. Abbreviate

$$
\alpha=x_{RR'},\ \ \xi=x_{QQ'},\ \ a_1=x_{RQ'},\ \ b_1=x_{QR'},\ \ c=x_{RT'},\ \ d=x_{QT'},\ \ e=x_{TR'},\ \ f=x_{TQ'},\ \ \eta=x_{TT'},\ \ \zeta=x_{DD'} .
$$

The $16$ combinations give:

| forbidden pair of $\kappa$ | with $R'\to Q'$ | with $Q'\to R'$ | with $T'\to Q'$ | with $T'\to D'$ |
|---|---|---|---|---|
| $R\to Q$ | $\alpha\xi$ | $a_1b_1$ | $c\,\xi$ | $c\,x_{QD'}$ |
| $Q\to R$ | $b_1a_1$ | $\xi\alpha$ | $d\,a_1$ | $d\,x_{RD'}$ |
| $T\to Q$ | $e\,\xi$ | $f\,b_1$ | $\eta\,\xi$ | $\eta\,x_{QD'}$ |
| $T\to D$ | $e\,x_{DQ'}$ | $f\,x_{DR'}$ | $\eta\,x_{DQ'}$ | $\eta\,\zeta$ |

So

$$
\Lambda=2\alpha\xi+2a_1b_1+\xi\,(c+e+\eta)+d\,a_1+f\,b_1+d\,x_{RD'}+(c+\eta)\,x_{QD'}+f\,x_{DR'}+(e+\eta)\,x_{DQ'}+\eta\,\zeta .
$$

Subtracting from $M$ times the sum of the cells, cell by cell (each of the $16$ cells occurs exactly once in front of a bracket; $x_{TD'}$ and $x_{DT'}$ occur in no product):

$$
\begin{aligned}
Ma-\Lambda={}&\alpha\,(M-\xi)+\xi\,(M-\alpha)+a_1(M-b_1)+b_1(M-a_1)+(c+e+\eta)(M-\xi)+d\,(M-a_1)+f\,(M-b_1)\\
&+x_{RD'}(M-d)+x_{QD'}(M-c-\eta)+x_{DR'}(M-f)+x_{DQ'}(M-e-\eta)+\zeta\,(M-\eta)+M\,(x_{TD'}+x_{DT'}).
\end{aligned}
$$

The brackets are $M$ minus one of the cells $\alpha,\xi,a_1,b_1,d,f,\eta$, or $M-c-\eta$, $M-e-\eta$, or $M$. None of them subtracts a cell in the row of $D$ or the column of $D'$. Every bracket is non-negative: each of $\alpha,\xi,a_1,b_1,d,f,\eta$ is at most the size of one of $R,Q,T,R',Q',T'$, so at most $M$; and $c+\eta\le|T'|\le M$, $e+\eta\le|T|\le M$. This is the only place where sizes enter, so $|D|$ and $|D'|$ do not matter.

*Case 1: $\xi,a_1,d,f\le\frac12M$ and $c,e,\eta\le\frac14M$.* Then every bracket is at least $\frac14M$: $M-\alpha$ and $M-b_1$ by the hypothesis, $M-\xi$, $M-a_1$, $M-d$, $M-f$, $M-c-\eta$, $M-e-\eta$ are at least $\frac12M$, and $M-\eta\ge\frac34M$. Every cell occurs once in front of a bracket. So $Ma-\Lambda\ge\frac14Ma$.

*Case 2: otherwise.* Since all terms are non-negative, it suffices that one term alone is at least $\frac18M^{2}$:

- if $\xi>\frac12M$: $\xi\,(M-\alpha)\ge\frac12M\cdot\frac14M$;
- if $a_1>\frac12M$: $a_1(M-b_1)\ge\frac12M\cdot\frac14M$;
- if $f>\frac12M$: $f\,(M-b_1)\ge\frac18M^{2}$;
- if $d>\frac12M$ and $a_1\le\frac12M$: $d\,(M-a_1)\ge\frac14M^{2}$;
- if one of $c,e,\eta$ exceeds $\frac14M$ and $\xi\le\frac12M$: $(c+e+\eta)(M-\xi)\ge\frac18M^{2}$.

These five cases cover the negation of case 1. **Q.E.D.**

#### The far pairs

*One pair.* Let $\kappa,\kappa'$ be a far pair. Keep of $G_\kappa\wedge G_{\kappa'}$ only

- that no forbidden arrow of $\kappa$ or of $\kappa'$ is present: these are $2F-\Lambda$ arrows, all between points of $\mathcal U\cup\mathcal U'$;
- for every point $y\notin\mathcal U\cup\mathcal U'$, its requirements for $\kappa$ (event $E_y$: an arrow from $y$ into each of $R$, $Q$, $T$, and an arrow from $T$ to $y$) and for $\kappa'$ (event $E'_y$, likewise).

These concern disjoint sets of arrows (the second kind join $y$ with $\mathcal U\cup\mathcal U'$, different for different $y$), so they are independent. Let $e_0:=P(E_y)=P(E'_y)=(1-2^{-r})(1-2^{-q})(1-2^{-t})^{2}$; then $e_0\ge1-12L/n\ge\frac12$, and the formula for $\pi_1$ shows $\pi_1\ge2^{-F}e_0^{\,n}$. By inclusion and exclusion, $P(E_y\wedge E'_y)=1-P(\neg E_y)-P(\neg E'_y)+P(\neg E_y\wedge\neg E'_y)=e_0^{2}-(1-e_0)^{2}+P(\neg E_y\wedge\neg E'_y)$, so

$$
P(E_y\wedge E'_y)\le e_0^{2}\big(1+4P(\neg E_y\wedge\neg E'_y)\big).
$$

The event $\neg E_y\wedge\neg E'_y$ means that one of the four requirements for $\kappa$ fails and one of the four for $\kappa'$. If both say "no arrow from $y$ into $X$" and "no arrow from $y$ into $X'$" ($X\in\{R,Q,T\}$, $X'\in\{R',Q',T'\}$), this has probability $2^{-|X\cup X'|}$; if both say "no arrow from $T$ to $y$", "no arrow from $T'$ to $y$", probability $2^{-|T\cup T'|}$. In the six mixed cases the two failures concern arrows in opposite directions and have probability at most $(3L/n)^{2}$. So

$$
P(\neg E_y\wedge\neg E'_y)\le\sum_{(X,X')}2^{-|X\cup X'|}+\frac{54L^{2}}{n^{2}},
$$

with ten terms: the nine pairs $(X,X')\in\{R,Q,T\}\times\{R',Q',T'\}$ for the outgoing arrows, and the pair $(T,T')$ once more for the incoming ones. Each term is $2^{-|X|}2^{-(|X'|-|X\cap X'|)}\le\frac{3L}n2^{-(|X'|-|X\cap X'|)}$. Say that the pair of cores has a *large overlap* if $|X\cap X'|>|X'|-2\log_2L$ for some $X\in\{R,Q,T\}$ and $X'\in\{R',Q',T'\}$. Without a large overlap each term is at most $\frac{3L}nL^{-2}=\frac3{nL}$, and always at most $\frac{3L}n$. With $\prod_y(1+4P_y)\le\exp(4\sum_yP_y)$ over at most $n$ points $y$:

$$
\prod_{y\notin\mathcal U\cup\mathcal U'}P(E_y\wedge E'_y)\le e_0^{\,2(n-|\mathcal U\cup\mathcal U'|)}\,\Delta,\qquad\Delta\le\begin{cases}e^{121/L}&\text{without a large overlap,}\\ e^{121L}&\text{always.}\end{cases}
$$

Since $|\mathcal U\cup\mathcal U'|\le2s\le9M$, $e_0^{-2|\mathcal U\cup\mathcal U'|}\le(1-12L/n)^{-18M}=1+o(1)$. Hence

$$
P(G_\kappa\wedge G_{\kappa'})\le2^{-(2F-\Lambda)}e_0^{\,2(n-|\mathcal U\cup\mathcal U'|)}\Delta\le(1+o(1))\,\pi_1^{2}\,2^{\Lambda}\,\Delta . \tag{1}
$$

The forbidden arrows from $T$ to $D$ are forbidden arrows like any other and enter only through $\Lambda$; the set $D$ enters no requirement of an outside point.

*Counting.* Fix $\kappa$ and the $16$ cells, of sum $a$. Every set of $\kappa$ or $\kappa'$ has at most $2M$ points ($D$ and $D'$ have $m\le1.5M$). For each $Y'$ the points of $Y'\cap X$ form an $x_{XY'}$-subset of $X$; all of them can be chosen in at most $\prod|X|^{x_{XY'}}\le(2M)^{a}$ ways. For each $Y'$ the $|Y'|-a_{Y'}$ points of $Y'$ outside $\mathcal U$ (where $a_{Y'}$ is the sum of the cells in the column of $Y'$) can be chosen in at most $n^{|Y'|-a_{Y'}}/(|Y'|-a_{Y'})!$ ways, and $|Y'|!/(|Y'|-a_{Y'})!\le(2M)^{a_{Y'}}$. So the number of such $\kappa'$ is at most

$$
(2M)^{a}\,\frac{n^{s-a}(2M)^{a}}{r!\,q!\,t!\,m!}\le(1+o(1))\,N_1\Big(\frac{4M^{2}}n\Big)^{a},
$$

using $n^{s}/(r!q!t!m!)\le(1+o(1))N_1$ (as $n!/(n-s)!\ge n^{s}(1-s^{2}/n)$); for $a=0$ it is at most $N_1$. Also $a\le|\mathcal U'|=s\le5M$.

*Summing.* Let a far pair have cells of sum $a$.

- If $a=0$ then $\Lambda=0$ and there is no large overlap (a large overlap has more than $|X'|-2\log_2L>0$ points). By (1) these pairs contribute at most $(1+o(1))N_1^{2}\pi_1^{2}=(1+o(1))E[W_1]^{2}$.
- If $a\ge1$ and the first alternative of the lemma holds, $\Lambda\le\frac34Ma$, and $2^{M}=2n$ gives $2^{\Lambda}\le(2n)^{3a/4}$. The far pairs with this pattern of cells contribute at most
  $$
  N_1\cdot(1+o(1))N_1\Big(\frac{4M^{2}}n\Big)^{a}\cdot(1+o(1))\pi_1^{2}(2n)^{3a/4}\Delta\le2\,E[W_1]^{2}\,\big(8M^{2}n^{-1/4}\big)^{a}\,\Delta .
  $$
  Without a large overlap this is at most $3E[W_1]^{2}(8M^{2}n^{-1/4})^{a}$. A large overlap has more than $|X'|-2\log_2L\ge L-3\log_2L-2>L/3$ points, all counted in $a$; then $e^{121L}(8M^{2}n^{-1/4})^{a}\le e^{121L}(8M^{2})^{L/3}2^{-L^{2}/12}\le n^{-L/20}$.
- If the second alternative holds, $\Lambda\le Ma-\frac18M^{2}$, so $2^{\Lambda}\le(2n)^{a}2^{-M^{2}/8}$ and, since $a\le5M$ and $2^{-M^{2}/8}\le n^{-L/8}$, the far pairs with this pattern contribute at most
  $$
  2\,E[W_1]^{2}\,(8M^{2})^{5M}\,2^{-M^{2}/8}\,e^{121L}\le E[W_1]^{2}\,n^{-L/9}.
  $$

There are at most $(a+1)^{16}$ patterns of cells with a given $a$ and at most $(5M+1)^{16}$ in all. So the far pairs with $a\ge1$ contribute at most

$$
E[W_1]^{2}\Big(3\sum_{a\ge1}(a+1)^{16}\big(8M^{2}n^{-1/4}\big)^{a}+3\,(5M+1)^{16}\,n^{-L/20}\Big)=o\big(E[W_1]^{2}\big).
$$

#### A device for the near and the swapped pairs

Fix $\kappa$ and a set $U$ of at most $5M$ points. Let $G^{-U}_\kappa$ be the event defined like $G_\kappa$, but without the requirements (d1), (d2), (d3), (d5) of the points of $U$ (that is, without asking these points to send arrows into $R$, $Q$, $T$ or, in (d5), to receive one from $T$). The requirements of the points concern disjoint sets of arrows, disjoint from the forbidden ones, so $\pi_1=P(G^{-U}_\kappa)\cdot\prod P(\text{dropped requirement})$. Each dropped requirement has probability $1-2^{-r}$, $1-2^{-q}$ or $1-2^{-t}$, at least $1-3L/n$, and there are at most $4|U|\le20M$ of them, so

$$
P(G^{-U}_\kappa)\le(1-3L/n)^{-20M}\pi_1=(1+o(1))\,\pi_1 . \tag{2}
$$

The event $G^{-U}_\kappa$ is determined by the forbidden arrows of $\kappa$ and by the requirements of the points outside $U$. A requirement (d1), (d2), (d3) of $y\notin U$ concerns arrows that begin at $y$, and (d5) for $y\notin U$ concerns arrows that end at $y$. So $G^{-U}_\kappa$ says nothing about an arrow that begins and ends in $U$, unless it is a forbidden arrow of $\kappa$; and any event about such arrows, none of them forbidden for $\kappa$, is independent of $G^{-U}_\kappa$.

#### The near pairs

Let $R'\ne R$ with $x_{RR'}>\frac34M$. Put $R_1=R\setminus R'$, $N'=R'\setminus R$ (the *new* points of $R'$) and $k=|R_1|=|N'|$; then $1\le k<r-\frac34M<L/4$. For a $q$-set $Q'$ put $K=Q\cap Q'$, $J'=Q'\setminus Q$ and $j=|J'|$, so $|K|=q-j$. If there are no arrows between $R'$ and $Q'$, then in particular:

- (N1) there are no arrows between $K$ and $N'$, in either direction;
- (N2) there are no arrows between $J'$ and $R\cap R'$, in either direction, and none between $J'\cap O$ and $N'$.

These arrows are all different ($K$, $J'$ are disjoint, and $N'$, $R\cap R'$ are disjoint, and $J'\subseteq Q'$ is disjoint from $N'\subseteq R'$), none is a loop, and all of them join points of $U:=R\cup Q\cup N'\cup J'$, a set of at most $4M$ points. Which of them are forbidden for $\kappa$?

- An arrow from $K\subseteq Q$ to $z\in N'$ is forbidden only if $z\in R$ (pair $Q\to R$), which is not the case.
- An arrow from $z\in N'$ to $K\subseteq Q$ is forbidden only if $z\in R$ or $z\in T$ (pairs $R\to Q$, $T\to Q$); so exactly if $z\in T$. For $z\in N'\cap T$ only the arrows from $K$ to $z$ are used.
- Arrows between $J'$ and $R\cap R'\subseteq R$ are forbidden only if their other end is in $Q$ (pairs $R\to Q$, $Q\to R$; no forbidden pair ends or begins in $R$ otherwise), and $J'\cap Q=\emptyset$.
- Arrows at points of $O$ are never forbidden.

(Arrows between $Q$ and $D$, and between $R$ and $D$ or $T$ in either direction, are not forbidden, so points of $N'$ or $J'$ in $D$ or $T$ cause no further exception. One arrow of (N2) is constrained by $G_\kappa$ in a way that is not a forbidden arrow: an arrow from $z\in N'\cap T$ to $y\in J'\cap O$ enters (d5) for $y$. It is harmless, since $y\in U$ and (d5) for $y$ is dropped in $G^{-U}_\kappa$.) So, by the device, $P(G_\kappa\wedge\text{no arrow between }R'\text{ and }Q')\le P(G^{-U}_\kappa)\,P(\text{N1}\wedge\text{N2})$, and

$$
P(\text{N1}\wedge\text{N2})\le\prod_{z\in N'}\gamma_z\cdot\prod_{y\in J'}\gamma'_y,\qquad\gamma_z=\begin{cases}2^{-(q-j)}&z\in T\\4^{-(q-j)}&z\notin T,\end{cases}\qquad\gamma'_y=\begin{cases}4^{-r}&y\in O\\4^{-(r-k)}&y\notin O.\end{cases}
$$

(For $y\in J'\cap O$ the arrows to and from $R\cap R'$ and $N'$ are $2r$ arrows; for $y\notin O$ only those to and from $R\cap R'$, $2(r-k)$ arrows, are used.)

Now use (R) and sum over the possible sets $R'$, that is over $R_1$ and $N'$, and over the possible sets $Q'$, that is over $j$, $K$ and $J'$:

- $R_1$: at most $\binom rk\le L^{k}$ choices;
- $N'$: the sum of $\prod_{z}\gamma_z$ over all $k$-sets is at most $\frac1{k!}\big(\sum_z\gamma_z\big)^{k}\le\frac1{k!}\big(t\,2^{-(q-j)}+n\,4^{-(q-j)}\big)^{k}\le\frac1{k!}\Big(\dfrac{4^{j}\cdot13L^{2}}n\Big)^{k}$, because $2^{-(q-j)}\le4^{j}\varsigma/n$, $4^{-(q-j)}=4^{j}\varsigma^{2}/n^{2}$, and $t\varsigma+\varsigma^{2}\le2\sqrt2L^{2}+8L^{2}\le13L^{2}$ (as $t\le L$);
- $K$: $\binom qj\le L^{j}$ choices;
- $J'$: the points outside $O$ lie in $\mathcal U$, at most $5M$ of them; so the sum of $\prod_y\gamma'_y$ over all $j$-sets is at most $\frac1{j!}\big(n4^{-r}+5M\cdot4^{-(r-k)}\big)^{j}=\frac1{j!}\Big(\dfrac{\rho^{2}}n\big(1+5M\cdot4^{k}/n\big)\Big)^{j}\le\frac1{j!}\Big(\dfrac{2\rho^{2}}n\Big)^{j}$, because $5M\cdot4^{k}\le5M\sqrt n\le n$ for $k<L/4$.

With (2), the near pairs with a given $\kappa$ and a given $k$ have total probability at most

$$
(1+o(1))\,\pi_1\,\frac{L^{k}}{k!}\Big(\frac{13L^{2}}n\Big)^{k}\sum_{j\ge0}\frac1{j!}\Big(\frac{L\cdot2\rho^{2}\cdot4^{k}}n\Big)^{j}\le2\pi_1\Big(\frac{13L^{3}}n\Big)^{k},
$$

because $4^{k}<\sqrt n$ and $\rho^{2}\le2L^{2}$, so the sum over $j$ is at most $\exp(4L^{3}/\sqrt n)=1+o(1)$. Summing over $k\ge1$ and then over $\kappa$: the near pairs contribute at most $27L^{3}n^{-1}E[W_1]$.

#### The swapped pairs

Let $x_{QR'}>\frac34M$. Put $Q_0=Q\cap R'$, $N'=R'\setminus Q$ and $k=|N'|=r-|Q_0|$. Since $|R'|=r>q=|Q|$, $k\ge1$; and $k<r-\frac34M<L/4$. For a $q$-set $Q'$ disjoint from $R'$ put $K=Q'\cap R$, $J'=Q'\setminus R$ and $j=|J'|$, so $|K|=q-j$; note that $Q'$ is disjoint from $Q_0\subseteq R'$, so $J'$ lies in $(Q\setminus Q_0)\cup T\cup D\cup O$. If there are no arrows between $R'$ and $Q'$, then in particular: (As in the near pairs, an arrow from $N'\cap T$ to $J'\cap O$ enters (d5) for a point $y\in\mathcal U$, whose requirement is dropped.)

- (W1) there are no arrows between $K$ and $N'$, in either direction;
- (W2) every point of $J'\cap T$ receives no arrow from $Q_0$; there are no arrows between $J'\cap(Q\cup D)$ and $Q_0$, in either direction; and none between $J'\cap O$ and $R'$, in either direction.

These arrows are all different ($K\subseteq R$ and $J'$ are disjoint, and the three parts of $J'$ are disjoint), and all join points of $U:=R\cup Q\cup N'\cup J'$, at most $4M$ points. None of them is forbidden for $\kappa$: an arrow between $K\subseteq R$ and $z\in N'$ would need $z\in Q$ (pairs $R\to Q$, $Q\to R$), but $N'\cap Q=\emptyset$; arrows from $Q$ to $T$, inside $Q$, and between $Q$ and $D$ in either direction are not forbidden (the arrows from $J'\cap T$ to $Q_0$, which are forbidden by $T\to Q$, are not used); and arrows at points of $O$ never are. So, given $G^{-U}_\kappa$, the probability of (W1) and (W2) is at most $4^{-k(q-j)}\prod_{y\in J'}\gamma''_y$ with

$$
\gamma''_y=2^{-(r-k)}\ (y\in T),\qquad4^{-(r-k)}\ (y\in Q\cup D),\qquad4^{-r}\ (y\in O).
$$

Use (R) and sum over the possible sets $R'$ ($Q_0$ and $N'$) and $Q'$ ($j$, $K$ and $J'$):

- $Q_0$: a subset of $Q$ with $r-k=q-(k-1)$ points: at most $\binom q{k-1}\le L^{k-1}$ choices;
- $N'$: at most $n^{k}/k!$ choices;
- $K$: a subset of $R$ with $q-j=r-(j+1)$ points: at most $\binom r{j+1}\le L^{j+1}$ choices;
- $J'$: the sum of $\prod\gamma''_y$ over all $j$-sets is at most $\frac1{j!}\big(t\,2^{-(r-k)}+|Q\cup D|\,4^{-(r-k)}+n4^{-r}\big)^{j}\le\frac1{j!}\Big(\dfrac{3L^{2}2^{k}}n\Big)^{j}$, because $t\,2^{-(r-k)}=t\rho2^{k}/n\le1.42L^{2}2^{k}/n$, $n4^{-r}=\rho^{2}/n\le2L^{2}/n\le L^{2}2^{k}/n$, and $|Q\cup D|\,4^{-(r-k)}\le2.5M\cdot2L^{2}4^{k}/n^{2}$ is of smaller order ($4^{k}<\sqrt n$).

So the swapped pairs with a given $\kappa$ and a given $k$ have total probability at most

$$
(1+o(1))\,\pi_1\,L^{k}\frac{(n4^{-q})^{k}}{k!}\sum_{j\ge0}\frac1{j!}\Big(\frac{L\cdot3L^{2}\cdot8^{k}}n\Big)^{j}\le2\pi_1\Big(\frac{8L^{3}}n\Big)^{k},
$$

where $n^{k}4^{-k(q-j)}=(n4^{-q})^{k}4^{kj}$ was used, and $n4^{-q}=\varsigma^{2}/n\le8L^{2}/n$ and $8^{k}<n^{3/4}$ (so the sum over $j$ is at most $\exp(3L^{3}n^{-1/4})=1+o(1)$). Summing over $k\ge1$ and over $\kappa$: the swapped pairs contribute at most $17L^{3}n^{-1}E[W_1]$.

#### Conclusion of Claim 2

Altogether $E[W_1^{2}]\le E[W_1]+(1+o(1))E[W_1]^{2}+44L^{3}n^{-1}E[W_1]$. With Claim 1 ($E[W_1]\to\infty$) and Chebyshev's inequality,

$$
P\big(W_1\le\tfrac12E[W_1]\big)\le4\Big(\frac{E[W_1^{2}]}{E[W_1]^{2}}-1\Big)\le4\Big(o(1)+\frac{1+o(1)}{E[W_1]}\Big)\to0 .
$$

**Q.E.D.**

### Stage 2: a subset of the region

Fix a core $\kappa$ and condition on $G_\kappa$. The event $G_\kappa$ is determined by the arrows that end in $R\cup Q\cup T$, the arrows from $T$ to $D$ (all absent), and the arrows from $T$ to $O$, of which it says only (d5): every $o\in O$ receives at least one (see the sorting of the arrows in stage 1). Hence, given $G_\kappa$,

- (i) the arrows that end in $D\cup O$ and begin outside $T$ are still independent with probability $\frac12$ each;
- (ii) the arrows from $T$ to $O$ are independent of them; for different $o$ the families "arrows from $T$ to $o$" are independent, each uniform on the non-empty patterns, so that $P(\text{no arrow }t\to o)=\frac{2^{t-1}-1}{2^{t}-1}\le\frac12$.

Moreover $|D|=m\in[1.42L,2L]$, $|T|=t\le2L$, $|O|=n-s\ge n-6L$, and $x$, $v$ are those of Lemma 154. Let $N_\kappa$ be the number of $v$-sets $V\subseteq D$ for which (A), (B), (C) of [Lemma 154](154-subset-of-a-region-with-a-leaf.md) hold with these $D,T,O$ (so $X_V$ is the set of points of $O$ that receive no arrow from $V$). By the lemma,

$$
P(N_\kappa=0\mid G_\kappa)\le\varepsilon_n\qquad\text{for every core }\kappa,\quad\varepsilon_n\to0. \tag{3}
$$

### Step 3: a partition

Let $\mathcal E$ be the event that every point has more than $n/4$ successors; $P(\mathcal E)\to1$ by Chernoff's bound.

**A good core with $N_\kappa\ge1$ gives a partition on $\mathcal E$.** Let $G_\kappa$ hold and let $V\subseteq D$ satisfy (A), (B), (C), with $X=X_V$. Put $R,Q,T,V,X$ as the clusters of $r,q',t,w,u$ and $A$ = all other points (that is, $(D\setminus V)\cup(O\setminus X)$). These sets are disjoint and non-empty ($V\subseteq D$, $X\subseteq O$, $|X|=x$). The equations of Lemma 38:

- $Z(A)=\emptyset$: on $\mathcal E$, since the other five sets have at most $6L<n/4$ points;
- $Z(R)=Q$: no arrow from $Q$ to $R$ by (f), and every point outside $Q$ sends one into $R$ by (d1);
- $Z(Q)=R\cup T$: no arrow from $R\cup T$ to $Q$ by (f), and (d2);
- $Z(T)=\emptyset$: (d3);
- $Z(V)=T$: $V\subseteq D$ and there is no arrow from $T$ to $D$ by (f); every point outside $T$ sends an arrow into $V$ by (A);
- $Z(X)=V$: no point of $V$ sends an arrow into $X=X_V$ by definition; every point outside $V$ sends one into $X$ by (C).

So the cover is a partition.

**The probability.** Let $F$ be the number of good cores $\kappa$ with $N_\kappa=0$. By (3),

$$
E[F]=\sum_\kappa P(G_\kappa)\,P(N_\kappa=0\mid G_\kappa)\le\varepsilon_n\,E[W_1].
$$

If there is no partition and $\mathcal E$ holds, then every good core has $N_\kappa=0$, so $F=W_1$; hence either $W_1\le\frac12E[W_1]$ or $F>\frac12E[W_1]$. By Claim 2 and Markov's inequality,

$$
P(\text{no partition})\le P(\neg\mathcal E)+P\big(W_1\le\tfrac12E[W_1]\big)+\frac{E[F]}{\frac12E[W_1]}\le o(1)+2\varepsilon_n\to0 .
$$

**Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full. The only things used from elsewhere are Lemma 38 (with the definition of a partition), [Lemma 154](154-subset-of-a-region-with-a-leaf.md) (stage 2; itself written out in full), Chebyshev's and Markov's inequalities, Chernoff's bound for the event $\mathcal E$, and Stirling's bound $k!\le e\sqrt k(k/e)^{k}$. Nothing is taken from Theorems 79 or 115 or from Lemma 80: the lemma on coinciding forbidden arrows is Lemma 80, type B, for a fourth set of any size, proved here.
- **Rewritten in December 2026 as a self-contained proof; the stage-1 argument previously given as changes to Theorems 79 and 115.** The earlier version wrote stage 1 as a list of changes: to Theorem 79, type B (the fourth set $V$ renamed $D$, of $m$ points instead of $v$, and the requirement (d4) removed), and to [Theorem 115](115-mutual-pair-doubled.md) (a fourth set larger than $M$: sets of up to $2M$ points in the counting, $(4M^{2}/n)^{a}$, $a\le5M$, $|\mathcal U|\le5M$ in the near pairs, up to $3M$ points of $Q\cup D$ in the swapped pairs). The mathematical claims are unchanged; the constants that were left as $C_4$ there are made explicit here ($\Delta\le e^{121/L}$, resp. $e^{121L}$). The rewrite has not yet been checked by a second session.
- **Why a fixed choice of $V$ fails.** Count the cores with a region of $sL$ points: to first order in $L$ the exponent of their expected number is at most $2\ln2+s\max_\theta\Phi(\theta)=(2-s)\ln2$, with equality only near the positions of $n$ where $\rho'\approx1$ (where $1-\rho'+\ln\rho'$ and $2-\zeta+2\ln(\zeta/2)$ both vanish) and $\theta\approx\frac12$; elsewhere the parts $R,Q$ and $T$ cost up to $0.068+0.136$ and $|\Phi(\theta)+\ln2|$ per unit. A fixed $v$-subset of the region (for example its first $v$ points, as in Theorems 130 and 153) satisfies (A) and (B) with probability about $e^{x\Phi(\nu/x)}\le2^{-x}$. So the count of the cores for which one fixed subset works has first-order exponent at most $(1-s)\ln2$. Since $s\ge v/L=1-O(\log L/L)$, this count never grows exponentially, and it falls exponentially at all positions of $n$ outside windows of width $O(L^{-1/2})$ around the best ones. At the best positions the first-order exponent is $0$ and the terms of order $\log L$ decide. Numerically (the count "Vfull" of `scripts/class20904703_capped.py`: $V$ the whole region, $s\approx1$, with the leaf relaxed, so an overestimate) the largest value of its logarithm per period is about $-6.1$ to $-6.3$ for $L_0=64,128,256$: below $1$ everywhere, but not falling at the best positions. This is evidence, not a bound. The factor $\binom{sL}{v}\approx e^{h(s)L}$, the number of subsets, is what makes the count grow. (Corrected in December 2026: an earlier sentence said the exponent is negative "because of the $-0.204$ from the part $R,Q$"; that is only the worst case over the positions of $n$.)
- **Why two stages, and not one second moment.** The pairs (core, $V$) have expected number $\sum_s e^{(\mathrm{core}(s)+h(s)-c_V)L}$ with $\mathrm{core}(s)\approx\mathrm{RQ}+s\Phi$ and $c_V\approx0.69$ to $0.76$; its maximum lies near $s=2$ (where $\frac d{ds}(h(s)-s\ln2)=0$), but the expected number of cores with a region of $2L$ points is at most $e^{(2-s)L\ln2+o(L)}=e^{o(L)}$, and falls exponentially except at the best positions of $n$ (by the bound $2\ln2+s\max\Phi$ of the previous remark). A second moment over the pairs would then be dominated by many subsets $V$ of a few large regions, and would need a cap on the region and a treatment of the pairs with the same core and overlapping subsets, besides the near and swapped pairs with a different $V'$. The two stages avoid all this: stage 1 counts objects that $R$ determines, stage 2 is a second moment over subsets of one fixed region, and Markov's inequality joins them without any rate.
- **Why $m=\lceil1.42L\rceil$.** Stage 1 needs $2\ln2-0.204-0.76079\,m/L>0$, i.e. $m<1.55L$; stage 2 needs $h(m/L)>0.76079$, i.e. $m>1.34L$ (at the worst positions of $n$). $1.42$ makes both exponents about $0.10$. At a given $n$ a better $m$ can be chosen; this is not used.
- **Why the large set $D$ does no harm in the second moment.** $D$ enters no requirement of a point (there is no (d4)), so it does not appear in $E_y$ or in the device; it enters only through the forbidden arrows $T\to D$. In the lemma on coinciding forbidden arrows no bracket subtracts a cell of $D$ or $D'$, so its size does not matter there; in the counting it costs only $2M$ in place of $M$ per point of overlap, which $n^{-1/4}$ absorbs. Arrow-by-arrow test of the lemma: `scripts/thm155_lemma80_check.py`, about 59,000 far pairs with $|D|,|D'|$ up to $\frac32M$, no failure.
- **The exact expected numbers.** `scripts/thm155_two_stage.py first` evaluates $\ln E[W_1]=\ln(N_1\pi_1)$ exactly and the lower bound (1) of Lemma 154 for $\ln E[N_\kappa]$, with the sizes above, at 16 positions per period $L_0\le L<L_0+1$; smallest and largest values (`two-stage-first.txt`):

| $L_0$ | 64 | 128 | 256 | 512 | 1024 | 2048 | 4096 |
|---|---|---|---|---|---|---|---|
| $\ln E[W_1]$ | −15.6, 4.1 | −6.5, 23.7 | 15.3, 65.2 | 62.9, 150.5 | 161.2, 323.9 | 361.4, 673.2 | 764.7, 1374.1 |
| $\ln E[N_\kappa]$ | −4.1, 1.1 | 1.5, 11.2 | 13.7, 31.2 | 37.9, 74.2 | 88.6, 159.7 | 191.1, 331.8 | 398.7, 676.8 |

  The minima of $\ln E[N_\kappa]$ in the table, taken at 16 positions per period, miss the dips at the jumps of $\lceil1.42L\rceil$ and $\lceil L+2\log_2L\rceil$; at both sides of every step of the sizes they are $-4.08,1.52,13.7,37.9,88.6,191.1,398.7$ at $L_0=64,128,\dots,4096$. Evaluated at both sides of every step of the sizes ($40\le L<4097$), the last $L$ with $E[W_1]\le1$ is $167.89$ (a window of width about $0.0003$ before the step of $r$ at $L\approx167.8914$) and the last with $E[N_\kappa]\le1$ is $114.51$ (width about $0.0001$, before the step of $v$ at $L\approx114.5112$); a grid of $0.01$ gives $159.82$ and $112.48$. The smallest values per $L$ at $L_0=4096$ are $0.187$ and $0.097$; the bounds of Claim 1 and Lemma 154 are $0.1019$ and $0.1014$ (for $W_1$ the worst positions of the four factors do not coincide). The bounds for the pairs in Claim 2 take effect later, as in Theorem 79 (for frame 40699 itself, $E[W]>1$ from about $L=68.6$). Nothing was simulated.
- **Comparison with the capped first moment.** `class20904703_capped.py` (in `thesis/scripts/`) gives an upper bound for the probability of a partition with five small clusters that grows from about $L=32$; it allows every subset of $NR(T)$ as $V$ and every region size. The two stages here use one region size and one leaf size, so they need larger $n$; the rates (about $0.29L$ to $0.46L$ for the capped sum, $0.10L$ to $0.19L$ here) are consistent with that.
- **Points that receive no arrow from $V$ but are not in $X$.** Points of $D\setminus V$ (and of $R\cup Q\cup T$) may receive no arrow from $V$; they stay in their clusters or in $A$, which is allowed, since Lemma 38 only asks $X\subseteq NR(V)$, not equality. Only inside $O$ is $X$ the whole set of such points, which is what makes $X$ determined by $V$ in Lemma 154.
- **The predicate.** The classifier rule `CentralFrames.pairRegionLeaf` accepts a frame if its non-central points can be labelled $r,q',t,w,u$ with all loops and exactly the absent arrows $r\to q'$, $q'\to r$, $t\to q'$, $t\to w$, $w\to u$. Among all classes with four, five and six points it accepts exactly class 20904703 (status OPEN); see `predicate-run.txt`.
- **Relation to class 16121695.** The other open class has the same obstacle (a cluster that is a free subset of a region, with a leaf). Lemma 154 and the Markov step of step 3 are written so that they can be reused, provided the first stage there counts objects that one set determines and leaves the arrows into the region and into the outside points unexamined (except from a small set, with the per-point structure (ii)).
- **What a referee should look at hardest.** (i) The conditioning in stage 2: that $G_\kappa$ involves no arrow ending in $D\cup O$ except those from $T$, and only through (d5) for those into $O$. (ii) The near and swapped pairs: the list of which arrows are forbidden for $\kappa$ (in particular the arrows from $N'\cap T$ to $K$, and the arrows from $N'\cap T$ to $J'\cap O$, which enter (d5)), and the independence from $G^{-U}_\kappa$. (iii) The lemma on coinciding forbidden arrows with $|D|\approx1.42L>M$, and the far-pair counting with sets of up to $2M$ points. (iv) The bound on the leaf part in step 2 of Lemma 154 (the multinomial ratio).
- Checked by a second AI session, not reviewed by a person (the earlier version, with stage 1 as changes to Theorems 79 and 115). It found no error or gap: it checked the class and every Lemma 38 equation (with the central cluster $(D\setminus V)\cup(O\setminus X)$), that $R$ determines the core without (d4), the exponent $0.1020$ of stage 1, Lemma 80 of type B for $D$ of any size (the brackets subtract no cell of $D$; about 39,000 far pairs tested), each change to the far, near and swapped pairs of Theorems 79 and 115 (the list is complete), the conditioning in stage 2, the Markov step, and the numbers. No absence rule of the classifier holds for 20904703.
- The self-contained rewrite was checked by a further AI session (not reviewed by a person). It found no error or gap in stage 1: it checked the sizes, $\pi_1$ and that $R$ determines the core, Claim 1 (the value $\Phi(1/\sqrt2)=-0.760787$, corrected above from $-0.76078$; the conclusion is unaffected), the reduction and the bound (R), the coinciding-arrows lemma (all 16 products and the identity by hand; about 233,000 far pairs tested, 172,642 of them adversarial, no failure, both alternatives needed), the far pairs, the device, and the near and swapped pairs (every arrow used checked against the forbidden ones, also by a brute-force test of 20,000 instances). It also corrected the remark on a fixed choice of $V$.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct, and the two-stage logic was checked from first principles. $G_\kappa$ is a product event over the arrows ending in $R,Q,T$, the arrows $T\to D$, and, for each $o\in O$ separately, "at least one arrow from $T$ to $o$"; so given $G_\kappa$ the arrows ending in $D\cup O$ from outside $T$ are untouched, and the families $T\to o$ are independent, each uniform on the non-empty patterns; this conditional law is used in one place only, an upper bound in requirement (C), the direction that helps. $\varepsilon_n$ is uniform over the cores. The Markov step is airtight: $E[F]$ is a sum over fixed cores (no conditioning on a random core), and on "no partition and $\mathcal E$" every good core fails, so $F=W_1$ exactly. Stage 1: the lemma on coinciding arrows (16 products, by hand), the far pairs, and every arrow of (N1), (N2), (W1), (W2) against the forbidden pairs and the requirements. Precisions: in the bound (R) and in the near pairs the sum is over the $q$-sets $Q'$ **disjoint from $R'$** (the swapped pairs say so; the near pairs use it implicitly); the letter $F$ is both the number of forbidden arrows and, in step 3, the number of good cores for which stage 2 fails; $s\le4.5M$ and $s\le5M$ are both used.
- *Lean: verified (24 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S155`, `S155_chi` (`Maths/Statements/S155.lean`, `Maths/Random/S155*.lean`, with Lemma 154 from `Maths/Statements/S154.lean`): class 20904703 is present at p = 1/2 (limit only), so its χ is not in ML^as. The two stages are joined in one second moment, with Harris applied once instead of conditioning on the cores, so Lemma 154 is needed only under the uniform measure; the far pairs by Lemma 80 with a fourth set; with m ≈ 1.5L the first-moment margin is about 0.0385L instead of 0.1L; the remarks not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
