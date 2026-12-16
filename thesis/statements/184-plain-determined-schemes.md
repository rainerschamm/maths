# Theorem 184: Plain determined schemes (a general presence criterion)

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. From the search for a general presence criterion; it generalises the proofs of [Theorem 45](045-frame-215-present.md) (frame 215) and [Theorem 62](062-frames-30639-16239-present.md) (frames 30639, 16239), with [Lemmas 46](046-frame-215-first-moment.md) to [49](049-frame-215-many-common.md) and [63](063-determined-few-common.md). Computer-assisted: the hypotheses are finite conditions checked by `scripts/thm184_check.py`. [Index and notation](README.md).*

Throughout $q=\tfrac12$ and $L=\log_2n$. $\mathcal F$ has a central point $x$ and non-central points $V$; $N_t$ is the set of non-central points with no arrow to $t$; $Z(X)$ is the set of points that send no arrow into the set $X$, and $D(X)$ the set of points that receive no arrow from $X$.

## Definitions

**Plain determined scheme.** A tuple $(K,s,\rho)$ with $K\subseteq V$ (the *small* points), $s\in K$ (the *seed*) and a map $\rho$ from $K\setminus\{s\}$ to $\{Z,D\}\times K$ (the *source* of each other small point), such that:

- **(S1)** Every arrow between two points of $G\cup\{x\}$, $G=V\setminus K$ (the *large* points), is present, loops included, and every arrow between a point of $G$ and a point of $K$, in both directions.
- **(S2)** $s$ has no loop; every other point of $K$ has a loop.
- **(S3)** If $\rho(t)=(Z,Y)$ then $t\not\to Y$; if $\rho(t)=(D,Y)$ then $Y\not\to t$. Following $\rho$ from any point of $K$ leads to $s$. For each $Y$ there is at most one $t$ with $\rho(t)=(Z,Y)$ (the *Z-child* of $Y$) and at most one with $\rho(t)=(D,Y)$ (the *D-child*).
- **(S4)** Every absent arrow $a\not\to b$ with $a,b\in K$ is either the loop of $s$ or the *own pair* of a derived point: $\rho(b)=(D,a)$ or $\rho(a)=(Z,b)$.

The *critical* points are $s$ and the points with a child; the others are *leaves*. Every source is critical. By (S4) and (S1), for $t\in K$

$$
N_t\subseteq\{s:t=s\}\cup\{Y:\rho(t)=(D,Y)\}\cup\{\text{Z-child of }t\},\qquad\{c\in K:Y\not\to c\}\subseteq\{s:Y=s\}\cup\{Y':\rho(Y)=(Z,Y')\}\cup\{\text{D-child of }Y\}, \tag{1}
$$

and the D-child and Z-child do belong to these sets.

**Exponent.** For $\beta=(\beta_t)_{t\text{ critical}}$, $\beta_t>0$, let

$$
\Phi(\beta)=\big(1+\ln\beta_s\big)+\sum_{t\text{ derived critical}}\big(1+\ln\beta_{Y_t}-\beta_{Y_t}\big)+\sum_{t\text{ leaf}}\ell(\beta_{Y_t})-\sum_{t\text{ critical without Z-child}}\beta_t ,
$$

where $Y_t$ is the source point of $t$, $\ell(\beta)=1+\ln\beta-\beta$ for $\beta<1$ and $\ell(\beta)=0$ for $\beta\ge1$.

**Windows and sizes.** Fix *window starts* $a_t\in\mathbb R$ for the critical points. For each $n$ let $k_t$ be the smallest integer with $n2^{-k_t}\le2^{a_t+1}L$ and $\beta_t(n)=n2^{-k_t}/L\in(2^{a_t},2^{a_t+1}]$. For a leaf $t$ with source $Y$ let $k_t=\lceil L\rceil$ if $\beta_Y(n)<1$ and $k_t=\lfloor\beta_Y(n)L\rfloor$ otherwise. The *worst exponent* is $\Phi_{\min}=\inf_n\Phi(\beta(n))$; it depends only on the fractional part of $\log_2(n/L)$, the *position* of $n$.

**Overlap bound.** Put $\kappa_t=1$ for critical $t$ and $\kappa_t=\max(1,2^{a_{Y_t}+1})$ for a leaf $t$. Let $\hat F$ be the set of pairs $(a,b)\in K\times K$ with $a\not\to b$ (it contains $(s,s)$). For a matrix $x=(x_{XX'})_{X,X'\in K}$ of non-negative numbers with $x_{ss}=0$, row sums $\sum_{X'}x_{XX'}\le\kappa_X$ and column sums $\sum_Xx_{XX'}\le\kappa_{X'}$, let

$$
\Lambda_0(x)=\sum x_{aa'}\,x_{bb'},
$$

summed over the pairs $\big((a,b),(a',b')\big)\in\hat F\times\hat F$ with $(a,a')\ne(s,s)$ and $(b,b')\ne(s,s)$. The scheme has *overlap constant* $\tau$ if $\Lambda_0(x)\le\tau\sum_{X,X'}x_{XX'}$ for all such $x$.

## Statement

**Theorem 184.** Let $p=\tfrac12$. Suppose $\mathcal F$ has a plain determined scheme and window starts with $\Phi_{\min}>0$ and overlap constant $\tau<1$. Then the probability that a random frame has an $\mathcal F$-partition tends to $1$.

## Proof

Constants $C,C_0,C_1,\dots$ depend only on $\mathcal F$, the scheme and the windows; "for large $n$" is understood.

### 1. Sizes

For critical $t$, $k_t=L-\log_2L-\log_2\beta_t(n)$, so $L-\log_2L-C\le k_t\le L$ for large $n$ (as $\beta_t>2^{a_t}$). A leaf has $L-1\le k_t\le\kappa_tL+1$. Every point $t\in K$ has $n2^{-k_t}\le C_0L$, and a leaf has $n2^{-k_t}\le2$ (for $k_t=\lceil L\rceil$ clearly; for $k_t=\lfloor\beta_YL\rfloor$ with $\beta_Y\ge1$, $n2^{-k_t}\le2n^{1-\beta_Y}\le2$). Write $k=k_s$ and $U=n2^{-k}=\beta_s(n)L$.

### 2. Configurations and good seeds

A *configuration* is a family $\omega=(P_t)_{t\in K}$ of disjoint sets with $|P_t|=k_t$; $\mathcal U=\bigcup_tP_t$ and $O$ is the set of the other $n_O$ points. Let $F_*=\hat F\setminus\{(s,s)\}$, the own pairs. $G_\omega$ is the event:

- **(R1)** for every $(a,b)\in F_*$ no point of $P_a$ sends an arrow into $P_b$;
- **(R2)** for every $t\in K$, every point outside $\bigcup_{c\in N_t}P_c$ sends an arrow into $P_t$;
- **(R3)** for every $Y\in K$ with a D-child, every point outside $\bigcup_{c\in K,\,Y\not\to c}P_c$ receives an arrow from $P_Y$.

A $k$-set $S$ is *good* if it is independent and $G_\omega$ holds for some $\omega$ with $P_s=S$. Let $W$ be the number of good sets.

**Lemma A.** (a) If $S$ is good, the configuration $\omega$ with $P_s=S$ and $G_\omega$ is unique. (b) If $S$ is good and every point has at least $n/(4(|G|+2))$ successors in each of the blocks fixed below, then $\mathcal G$ has an $\mathcal F$-partition.

*Proof.* (a) By (R1), (R2) and the independence of $S$: $Z(P_t)=\bigcup_{c\in N_t}P_c$ for every $t\in K$ (a point of $P_c$, $c\in N_t$, sends nothing into $P_t$: if $(c,t)=(s,s)$ because $S$ is independent, otherwise by (R1) since $(c,t)\in F_*$). By (R1), (R3): $D(P_Y)=\bigcup_{c:\,Y\not\to c}P_c$ for every $Y$ with a D-child. Order $K$ by the depth in the tree of sources. The Z-child $u$ of $Y$ satisfies $P_u=Z(P_Y)\setminus\bigcup_{c\in N_Y\setminus\{u\}}P_c$, and by (1) the other points of $N_Y$ are $s$ (if $Y=s$) or the source of $Y$, both of smaller depth than $u$. Likewise the D-child $u$ of $Y$ satisfies $P_u=D(P_Y)\setminus\bigcup P_c$ over the other $c$ with $Y\not\to c$, which by (1) are of smaller depth. By induction all $P_t$ are determined by $S$.

(b) Fix in advance, by the indices of the points, a division of all points into blocks $B_x,B_g$ ($g\in G$) of nearly equal size. Put $P_x=B_x\cap O$ and $P_g=B_g\cap O$. By Lemma 38 it suffices that $Z(P_t)=\bigcup_{c\in N_t}P_c$ for every point $t$ of $\mathcal F$. For $t\in K$ this was shown in (a). For $t\in G\cup\{x\}$, $N_t=\emptyset$ by (S1), and every point has a successor in $B_t\cap O$, because it has at least $|B_t|/4$ successors in $B_t$ and $|\mathcal U|=O(L)$. **Q.E.D.**

With probability tending to $1$ every point has at least $|B_t|/4$ successors in every block (Chernoff and a union bound). So it suffices to show $P(W=0)\to0$.

### 3. The probability of one configuration

All configurations with $P_s=S$ have the same probability, given that $S$ is independent; call it $\pi$. Let $N_\omega=\binom{n-k}{(k_t)_{t\ne s},\,n_O}$ be their number, so $\sigma:=P(S\text{ good}\mid S\text{ independent})=N_\omega\pi$ by Lemma A(a), and $E[W]=A_k\sigma$ with $A_k=\binom nk2^{-k^{2}}$.

The arrows that (R1) requires absent are those of $P_a\times P_b$, $(a,b)\in F_*$: $\sum_{F_*}k_ak_b$ arrows, none inside $S$. A point $v\in O$ has the requirements of (R2) for every $t\in K$ and of (R3) for every $Y$ with a D-child; they concern arrows between $v$ and $\mathcal U$ and hold with probability

$$
e_0=\prod_{t\in K}(1-2^{-k_t})\prod_{Y\text{ with a D-child}}(1-2^{-k_Y}),
$$

independently for different $v$. The requirements of the points of $\mathcal U$ concern arrows with both ends in $\mathcal U$ that are not required absent by (R1) and do not lie inside $S$ (a requirement "$u\in P_a$ sends an arrow into $P_t$" occurs only if $a\notin N_t$, i.e. $(a,t)\notin\hat F$; "$u\in P_c$ receives an arrow from $P_Y$" only if $(Y,c)\notin\hat F$). Each fails with probability at most $C_0L/n$, and there are $O(L)$ of them. Hence

$$
\pi=2^{-\sum_{F_*}k_ak_b}\,e_0^{\,n_O}\,\iota,\qquad1-C_1L^{2}/n\le\iota\le1 . \tag{2}
$$

### 4. The first moment

**Lemma B.** $E[W]\ge L^{-C}e^{L\Phi_{\min}}$ for large $n$; in particular $E[W]\to\infty$ and $\sigma\ge n^{-C}$.

*Proof.* By (S4) $F_*$ consists of the own pairs, one for each derived point $t$, and its factor $2^{-k_tk_{Y_t}}$ combines with the factor $n^{k_t}/k_t!$ of $N_\omega$ to $(\beta_{Y_t}L)^{k_t}/k_t!$ (with $\beta_{Y_t}=\beta_{Y_t}(n)$). With $A_k\ge(1-o(1))U^{k}/k!$, $N_\omega\ge(1-o(1))\prod_{t\ne s}n^{k_t}/k_t!$ and $e_0^{n_O}\ge(1-o(1))\exp\big(-n\sum_t2^{-k_t}-n\sum_Y2^{-k_Y}\big)$:

$$
E[W]\ge c\,\frac{U^{k}}{k!}\prod_{t\ne s}\frac{(\beta_{Y_t}L)^{k_t}}{k_t!}\;\exp\Big(-L\sum_{t\in K}\beta_t-L\sum_{Y\text{ with a D-child}}\beta_Y\Big),
$$

where $\beta_t=n2^{-k_t}/L\le2/L$ for a leaf. Each critical $Y$ contributes $e^{-\beta_YL}$ through (R2) and, if it has a D-child, once more through (R3). Pair the first with its Z-child, if any, and the second with its D-child: each derived $t$ then carries the Poisson probability $\mathrm P(k_t;\beta_{Y_t}L)$, $\mathrm P(r;u)=u^{r}e^{-u}/r!$, and a factor $e^{-\beta_tL}$ remains for each critical $t$ without a Z-child, and $e^{-2}$ at worst for each leaf. Now:

- $U^{k}/k!\ge(eU/k)^{k}/(e\sqrt k)\ge(e\beta_s)^{k}/(e\sqrt k)\ge L^{-C}e^{L(1+\ln\beta_s)}$, using $k\le L$, and $k\ge L-C\log L$ when $1+\ln\beta_s\ge0$.
- For derived critical $t$, in the same way $\mathrm P(k_t;\beta_YL)\ge L^{-C}e^{L(1+\ln\beta_Y-\beta_Y)}$.
- For a leaf with $\beta_Y<1$ and $k_t=\lceil L\rceil$: $\mathrm P(k_t;\beta_YL)\ge L^{-C}e^{L(1+\ln\beta_Y-\beta_Y)}$, since $\beta_Y\ge2^{a_Y}$ is bounded below. For a leaf with $\beta_Y\ge1$: $\mathrm P(\lfloor u\rfloor;u)\ge1/(e\sqrt u)$.

Multiplying, $E[W]\ge L^{-C}e^{L\Phi(\beta(n))}\ge L^{-C}e^{L\Phi_{\min}}$. Finally $A_k\le U^{k}/k!\le e^{U}\le n^{C}$, so $\sigma=E[W]/A_k\ge n^{-C}$. **Q.E.D.**

### 5. Two good sets that share few points

**Lemma C.** Let $\varepsilon=(1-\tau)/10$. For independent $k$-sets $S,S'$ with $|S\cap S'|=i\le\varepsilon L$, the probability that both are good is at most $(1+o(1))\sigma^{2}$.

*Proof.* As in [Lemma 48](048-frame-215-few-common.md), sum $P(G_\omega\wedge G_{\omega'})$ over the configurations $\omega,\omega'$ with first sets $S,S'$, keeping only (R1) for both and the requirements of the points outside $\mathcal U\cup\mathcal U'$.

*Absent arrows.* Let $\mathcal A(\omega)=\bigcup_{(a,b)\in F_*}P_a\times P_b$, a disjoint union. Given that $S$ and $S'$ are independent, (R1) for both has probability $2^{-|\mathcal A(\omega)\cup\mathcal A(\omega')\setminus(S^{2}\cup S'^{2})|}$, and $|\mathcal A(\omega)\cup\mathcal A(\omega')\setminus(S^{2}\cup S'^{2})|\ge|\mathcal A(\omega)|+|\mathcal A(\omega')|-\Lambda$ with

$$
\Lambda=|\mathcal A(\omega)\cap\mathcal A(\omega')|+|\mathcal A(\omega)\cap S'^{2}|+|\mathcal A(\omega')\cap S^{2}|=\sum x_{aa'}x_{bb'},
$$

summed over $\big((a,b),(a',b')\big)\in\hat F\times\hat F$ other than $\big((s,s),(s,s)\big)$, where $x_{XX'}=|P_X\cap P'_{X'}|$ ($\mathcal A(\omega)\cap S^{2}=\emptyset$, since only $P_s$ lies in $S$). The products with exactly one factor $x_{ss}=i$ add up to at most $2i\,\Sigma_x$, where $\Sigma_x=\sum_{(X,X')\ne(s,s)}x_{XX'}$: for a given first cell $(s,s)$ each second cell occurs at most once, and vice versa. The others form $\Lambda_0$ evaluated at the matrix $x$, whose row and column sums are at most $k_X\le\kappa_X(L+C)$. By homogeneity and the overlap constant,

$$
\Lambda\le2i\Sigma_x+\tau(L+C)\,\Sigma_x\le(\tau+2\varepsilon+o(1))\,L\,\Sigma_x .
$$

*Outside points* are handled exactly as in Lemma 48: each has at most $r=2|K|$ requirements for each configuration, each failing with probability at most $C_0L/n$; joint failures in the same direction for sets $X,X'$ have probability $2^{-|X\cup X'|}$, mixed ones at most $(C_0L/n)^{2}$. So the outside points contribute $e_0^{2|V_{\rm out}|}\Delta$ with $\Delta\le e^{C/L}$ unless some $|P_X\cap P'_{X'}|>|P'_{X'}|-2\log_2L$ for $(X,X')\ne(s,s)$ (a *large overlap*), and $\Delta\le e^{CL}$ always. With (2): $P(G_\omega\wedge G_{\omega'})\le(1+o(1))\pi^{2}2^{\Lambda}\Delta$.

*Counting.* Forcing a point of $P_X$ into $S'$, or a point of $P'_{X'}$ into a given set of at most $|\mathcal U|\le C_2L$ points, changes the number of choices by a factor of at most $C_2L\cdot\max_Xk_X/(n-C_2L)\le C_3L^{2}/n$. So at most $(1+o(1))N_\omega^{2}(C_3L^{2}/n)^{\Sigma_x}$ pairs have given overlaps.

So the pairs with given overlaps contribute at most $(1+o(1))\sigma^{2}\big(C_3L^{2}n^{-(1-\tau-2\varepsilon-o(1))}\big)^{\Sigma_x}\Delta\le(1+o(1))\sigma^{2}(C_3L^{2}n^{-\delta})^{\Sigma_x}\Delta$ with $\delta=(1-\tau)/2$. The pairs with $\Sigma_x=0$ have no large overlap ($i\le\varepsilon L$) and give $(1+o(1))\sigma^{2}$. A large overlap forces $\Sigma_x\ge L/2$, and then $(C_3L^{2}n^{-\delta})^{\Sigma_x}e^{CL}\le n^{-\delta L/4}$. Summing over the at most $(\Sigma_x+1)^{|K|^{2}}$ overlap patterns with a given $\Sigma_x\ge1$ gives $o(\sigma^{2})$. **Q.E.D.**

### 6. Two good sets that share many points

**Lemma D.** For independent $k$-sets $S,S'$ with $|S\setminus S'|=m$, $1\le m\le\varepsilon L$,

$$
P(S\text{ good}\mid S,S'\text{ independent})\le C(C_4m)^{m}\,2^{m^{2}}\sigma .
$$

*Proof.* As in [Lemma 49](049-frame-215-many-common.md). For a configuration $\omega$ with $P_s=S$, the additional conditioning helps (R1) only through arrows of $\mathcal A(\omega)$ that lie inside $S'$. A point of $P_a\cap S'$ with $a\ne s$ lies in $S'\setminus S$; let $y_a=|P_a\cap S'|$, so $\sum y_a\le m$. Arrows of $\mathcal A(\omega)$ inside $S'$ between two clusters other than $P_s$ number at most $m^{2}$; those with one end in $P_s$ at most $k\sum_ay_a$. Dropping the requirements of the points of $S'$ costs a factor $1+o(1)$. So $P(G_\omega\mid S,S'\text{ indep.})\le(1+o(1))\,\pi\,2^{k\sum y_a+m^{2}}$, and $2^{k}=n/U$. The number of $\omega$ with given $y_a$ is at most $(1+o(1))N_\omega\prod_a(mk_a/n)^{y_a}$. Hence the probability is at most $(1+o(1))\sigma2^{m^{2}}\sum_y\prod_a(mk_a/U)^{y_a}\le C(C_4m)^{m}2^{m^{2}}\sigma$, as $k_a/U$ is bounded. **Q.E.D.**

### 7. The second moment

Let $h_i$ be the proportion of $k$-sets meeting a given $k$-set in $i$ points, and $B_i$ the probability that $S$ and $S'$ are both good given that both are independent, when $|S\cap S'|=i$. As in Theorem 45,

$$
\frac{E[W^{2}]}{E[W]^{2}}=\sum_{i=0}^{k}h_i\,2^{i^{2}}\frac{B_i}{\sigma^{2}} .
$$

[Lemma 47](047-pairs-of-independent-sets.md) holds here (its proof uses only $k\le L$ and $kU^{2}\le C L^{3}$): (a) $h_i2^{i^{2}}\le(2L^{2}/\sqrt n)^{i}$ for $1\le i\le L/2$; (b) $A_kh_i2^{i^{2}}\le(CL^{3}2^{m}/n)^{m}$ for $m=k-i$, $1\le m<L/2$.

- *$i\le\varepsilon L$.* By Lemma C and (a), these terms add up to $1+o(1)$.
- *$\varepsilon L<i\le L/2$.* With $B_i\le1$, (a) and $\sigma\ge n^{-C}$, each term is at most $(2L^{2}/\sqrt n)^{\varepsilon L}n^{2C}$.
- *$i>L/2$, $m=k-i\ge\varepsilon L$.* With $B_i\le1$ and (b), using $2^{m}\le\sqrt n$: each term is at most $(CL^{3}n^{-1/2})^{m}/(E[W]\,\sigma)\le(CL^{3}n^{-1/2})^{\varepsilon L}n^{C}$.
- *$1\le m<\varepsilon L$.* By Lemma D, (b) and $2^{m^{2}}\le n^{\varepsilon m}$, $2^{m}\le n^{\varepsilon}$: each term is at most $(C'L^{4}n^{2\varepsilon-1})^{m}/E[W]$.
- *$i=k$.* The term is $1/E[W]$.

All but the first range tend to $0$ (there are at most $L+1$ terms in each). So $E[W^{2}]/E[W]^{2}\to1$, $P(W=0)\to0$ by Chebyshev's inequality, and Lemma A(b) gives the theorem. **Q.E.D.**

## Remarks

- **What it contains.** Frames 215, 30639 and 16239 have plain determined schemes satisfying the theorem (seed $y_3$, resp. $y_4$; windows as in Lemma 46 up to the choice of the starts; worst exponents $0.504$, $0.451$, $0.504$; overlap constant $\frac23$ in each, the constant of Lemma 63). So the theorem contains Theorems 45 and 62.
- **The seven-point classes it settles.** 51 of the 4,923 open seven-point classes (the count when the theorem was added; [seven-point-unsettled.txt](../seven-point-unsettled.txt), which now lists 3,412 open classes, since these and later rules settled more) satisfy the theorem; `scripts/thm184_check.py seven` lists them with their worst exponent (smallest $0.3069$) and overlap constant (largest $\frac{10}{11}$). By presence code: 17044600823 17045512175 17045512187 17045519351 17045519355 17045519867 17045519869 17045520125 17170423799 17170423803 17170430967 17170430971 17170430973 17170431423 17170431483 17170431485 17170431741 17171406839 17171406845 17171414463 17171414523 17171414525 17171439611 17171439613 17171447487 17171447549 33687600119 33687600123 33687600125 33687600635 33687600637 33688575991 33688575995 33688575997 33688583615 33688583675 33688583677 33688583871 33688583933 33688608763 33688616701 33817616375 33817616379 33817623999 33817624059 33817624061 33817624317 33818632187 33818632189 33818640063 33818640125. They are typically frame 215 or 30639 with further derived points or with a further branch on the seed.
- **How the hypotheses are checked.** The script searches all plain determined schemes. For the window starts (multiples of $\frac18$) it evaluates $\Phi$ at its exact minimum over the positions: between consecutive breakpoints (positions where some $\beta_t(n)$ jumps from one end of its window to the other) every term is a concave function of $\log\beta_t$, and all $\log\beta_t$ move together with the position, so the minimum on each piece is at an end; the script evaluates at distance $10^{-9}$ inside each end, which is harmless given the margins (at least $0.3$). Window starts are searched on a grid of $\frac18$ in $[-4,3)$, and leaf sizes $\kappa$ are rounded up to multiples of $\frac1{64}$, which only weakens the certificate. The overlap constant is certified by a weighting: each product $x_Ax_B$ of $\Lambda_0$ is split into parts bounded by $x_A$ times a row or column sum containing $B$, or by $x_B$ times a row or column sum containing $A$ (at most $\kappa$ of the corresponding point); an exact linear program (rational arithmetic) chooses the weights, and the script checks the resulting certificate independently of the solver. For frames 215, 30639 and 16239 the certificate gives exactly $\frac23$, the true maximum. In general the certified constants are upper bounds, not the true values (for 33687600637 the certificate is $\frac{10}{11}$, a numerical maximum $0.80$).
- **What it does not cover.** Schemes in which two points share a source (except leaves: [Theorem 185](185-determined-schemes-with-leaf-groups.md) allows several leaves on one source, which are twins, and settles 21 more classes), or a point is a chosen subset of its source (as in [Theorem 77](077-frame-30191-present.md); [Theorem 186](186-determined-schemes-with-one-choice.md) covers one such choice with only leaves below it), or with two seeds, or with a seed that has a loop. In the exploration behind this theorem (December 2026, see HISTORY step 113) these extensions give positive first-moment exponents for about 140 further open seven-point classes, but their second moment needs a further range (pairs with the same seed), as in Theorem 77.
- **Consistency.** No class with at most six points that the classifier settles as absent or oscillating has a plain determined scheme satisfying the hypotheses (`scripts/thm184_check.py classes`, on the output of `CentralFrames m all`, $m\le6$). The theorem applies to 4, 12 and 33 classes with four, five and six points, all already known to be present (by six classifier statuses: ANCHOR, SEED, MOMENT, ANCHORED, CHAIN, SOURCE): 49 classes that were proved by several different theorems follow from this one.
- **Classifier rule.** Theorems 184 to 187 are the rule `DeterminedSchemes.present` of `CentralFrames` (status MOMENT, placed last of all rules, so that it changes only frames that would otherwise be OPEN), a port of the checkers with the same search and exact certificates; it gives exactly the same 132 seven-point classes as the scripts (100 by Theorems 184 to 186, 32 by Theorem 187), and no class with at most six points changes status. [seven-point-classes.tsv](../seven-point-classes.tsv) and [seven-point-unsettled.txt](../seven-point-unsettled.txt) are updated.
- Checked by a second AI session, not reviewed by a person. Correct: every step was checked (the structure (1), Lemma A, formula (2), the regrouping of Lemma B, which reproduces $\Phi_1+\Phi_2$ of Lemma 46 for frame 215, the formula for $\Lambda$ and the bounds of Lemma C, Lemma D and the five ranges), and the checker was read line by line (the schemes, the breakpoint minimum, the soundness and independent verification of the certificate). Independently: its own enumerator found the same single scheme for each of the 51 classes and for 215, 30639, 16239; dense sampling of the exponent agreed with the exact minimum to $10^{-5}$; $\ln E[W]/L$ computed directly from (2) with log-gamma approaches $\Phi_{\min}$ (for 17045512175: $0.278$, $0.3067$, $0.3079$ at $L\approx10^{3},10^{5},10^{7}$, against $0.30685$); numerical maximisation of $\Lambda_0$ stayed below every certificate (largest $0.883$); the formula for $\Lambda$ was confirmed by brute force on 9,000 pairs of configurations; and the consistency counts (4, 12, 33, none absent or oscillating) were reproduced. Its corrections (notation, the wording of the remarks and of the counting step) are made.
- *Lean: verified without large points (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S184` (`Maths/Statements/S184.lean`, `Maths/Random/S184*.lean`), at p = 1/2, the limit only, for schemes with G = ∅ (all 51 seven-point classes are such); frames 215, 30639, 16239 re-derived, and four seven-point classes present (integer window starts, certificates by `decide`). **Not verified:** large points, the other 47 classes (non-integer windows). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean (16 December 2026)*: all 51 seven-point classes are now present in Lean (`Modal.Random.S184B_classes`, `Maths/Statements/S184B.lean`), with window starts in multiples of 1/8 and Φ bounded below at the breakpoints. No error found. Only the standard axioms; the Lean statement is still to be read by the author.
