# Theorem 191: Determined schemes whose root is a mutual pair

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. A variant of [Theorems 184](184-plain-determined-schemes.md) and [185](185-determined-schemes-with-leaf-groups.md) in which the root of the scheme is not a seed without a loop but two points with loops that miss each other; it contains [Theorem 79](079-mutual-pair-frames-present.md) for the frames 40699 and 46973. Computer-assisted: the hypotheses are checked by `scripts/thm191_check.py`. [Index and notation](README.md).*

Notation as in Theorem 184: $q=\tfrac12$, $L=\log_2n$; $\mathcal F$ has a central point $x$ and non-central points $V$; $N_t$ is the set of non-central points with no arrow to $t$; $Z(X)$ is the set of points that send no arrow into $X$, $D(X)$ the set of points that receive no arrow from $X$.

## Definitions

**Scheme with a pair root.** A tuple $(K,s_1,s_2,\rho)$ with $K\subseteq V$ (the *small* points), two different points $s_1,s_2\in K$ (the *roots*) and a map $\rho$ from $K\setminus\{s_1,s_2\}$ to $\{Z,D\}\times K$ (the *source* of each other small point), such that:

- **(S1)** Every arrow between two points of $G\cup\{x\}$, $G=V\setminus K$, is present, loops included, and every arrow between a point of $G$ and a point of $K$, in both directions.
- **(S2)** Every point of $K$ has a loop; $s_1\not\to s_2$ and $s_2\not\to s_1$.
- **(S3)** If $\rho(t)=(Z,Y)$ then $t\not\to Y$; if $\rho(t)=(D,Y)$ then $Y\not\to t$. Following $\rho$ from any point of $K$ leads to $s_1$ or $s_2$. If two or more points have the same source and kind, they are all leaves (a *leaf group*, as in Theorem 185).
- **(S4)** Every absent arrow $a\not\to b$ with $a,b\in K$ is one of the two arrows between the roots or the *own pair* of a derived point: $\rho(b)=(D,a)$ or $\rho(a)=(Z,b)$.

The *critical* points are $s_1,s_2$ and the points with a child; the others are *leaves*. As in Theorem 185 the leaves of a group are twins, and a group is treated as one cluster. By (S4) and (S1), for $t\in K$, with $\bar s_1=s_2$ and $\bar s_2=s_1$,

$$
N_t\subseteq\{\bar s_i:t=s_i\}\cup\{Y:\rho(t)=(D,Y)\}\cup\{\text{Z-children of }t\},\qquad\{c\in K:Y\not\to c\}\subseteq\{\bar s_i:Y=s_i\}\cup\{Y':\rho(Y)=(Z,Y')\}\cup\{\text{D-children of }Y\}, \tag{1}
$$

and the children do belong to these sets.

**Exponent.** For $\beta=(\beta_t)_{t\text{ critical}}$ let

$$
\Phi(\beta)=\big(1+\ln\beta_{s_1}\big)+\big(1+\ln\beta_{s_2}\big)+\sum_{t\text{ derived critical}}\big(1+\ln\beta_{Y_t}-\beta_{Y_t}\big)+\sum_{\text{leaf groups}}\ell_r(\beta_{Y})-\sum_{t\text{ critical without Z-child}}\beta_t ,
$$

with $Y_t$ the source point of $t$, and $\ell_r$ as in Theorem 185 ($r$ the number of leaves of the group, $Y$ its source point). The roots count among the critical points in the last sum.

**Windows and sizes** are as in Theorems 184 and 185: window starts $a_t$ for the critical points, $k_t$ the smallest integer with $n2^{-k_t}\le2^{a_t+1}L$, $\beta_t(n)=n2^{-k_t}/L$; a leaf group gets $\lceil rL\rceil$ points if $\beta_Y(n)<r$ and $\lfloor\beta_Y(n)L\rfloor$ otherwise. $\Phi_{\min}=\inf_n\Phi(\beta(n))$.

**Overlap bound.** $\kappa_X=1$ for critical $X$ and $\kappa_X=\max(r,2^{a_Y+1})$ for a group. $\hat F$ is the set of pairs $(a,b)$ of clusters with $a\not\to b$ (it contains $(s_1,s_2)$ and $(s_2,s_1)$). A *root cell* is a pair $(X,X')$ with $X,X'\in\{s_1,s_2\}$. For a matrix $x=(x_{XX'})$ of non-negative numbers that is $0$ on the four root cells, with row sums at most $\kappa_X$ and column sums at most $\kappa_{X'}$, let

$$
\Lambda_0(x)=\sum x_{aa'}\,x_{bb'},
$$

summed over the pairs $\big((a,b),(a',b')\big)\in\hat F\times\hat F$ for which neither $(a,a')$ nor $(b,b')$ is a root cell. The scheme has *overlap constant* $\tau$ if $\Lambda_0(x)\le\tau\sum x_{XX'}$ for all such $x$.

## Statement

**Theorem 191.** Let $p=\tfrac12$. Suppose $\mathcal F$ has a scheme with a pair root and window starts with $\Phi_{\min}>0$ and overlap constant $\tau<1$. Then the probability that a random frame has an $\mathcal F$-partition tends to $1$.

## Proof

The proof follows that of Theorem 184 (with the changes of Theorem 185 for leaf groups, which are not repeated). What changes is the root: an independent set is replaced by a pair of sets with no arrows between them, and the overlap of two roots is described by four numbers instead of one. Sections 2 to 4 and Lemmas C and D are adapted; Lemma 47 is replaced by Lemma P. Constants depend on $\mathcal F$, the scheme and the windows; "for large $n$" is understood.

### 1. Sizes

As in Theorem 184: $L-\log_2L-C\le k_t\le L$ for critical $t$; every cluster has $n2^{-k_t}\le C_0L$. Write $k_i=k_{s_i}$, $\beta_i=\beta_{s_i}(n)$ and $k_{\min}=\min(k_1,k_2)$.

### 2. Roots, configurations, good roots

A *root* is an ordered pair $R=(S_1,S_2)$ of disjoint sets with $|S_i|=k_i$. Its *arrows* are $\mathrm{Ar}(R)=S_1\times S_2\cup S_2\times S_1$, $2k_1k_2$ of them; $R$ is *closed* if none of them is present. A *configuration* is a family $\omega=(P_t)_{t\in K}$ of disjoint sets with $|P_t|=k_t$ (one set for each leaf group); its root is $(P_{s_1},P_{s_2})$; $\mathcal U=\bigcup P_t$, and $O$ is the set of the other points. Let $F_*=\hat F\setminus\{(s_1,s_2),(s_2,s_1)\}$, the own pairs. $G_\omega$ is the event (R1), (R2), (R3) of Theorem 184 (with (R2) for the parts of a group, as in Theorem 185):

- **(R1)** for every $(a,b)\in F_*$ no point of $P_a$ sends an arrow into $P_b$;
- **(R2)** for every $t\in K$, every point outside $\bigcup_{c\in N_t}P_c$ sends an arrow into $P_t$;
- **(R3)** for every $Y\in K$ with a D-child, every point outside $\bigcup_{c\in K,\,Y\not\to c}P_c$ receives an arrow from $P_Y$.

A root is *good* if it is closed and $G_\omega$ holds for some $\omega$ with this root. $W$ is the number of good roots.

**Lemma A.** (a) If $R$ is good, the configuration $\omega$ with root $R$ and $G_\omega$ is unique. (b) If $R$ is good and every point has at least a quarter of each of the blocks of Theorem 184 among its successors, then $\mathcal G$ has an $\mathcal F$-partition.

*Proof.* (a) By (R1), (R2) and closedness, $Z(P_t)=\bigcup_{c\in N_t}P_c$ for every $t\in K$: a point of $P_c$, $c\in N_t$, sends nothing into $P_t$, by closedness if $(c,t)$ is $(s_1,s_2)$ or $(s_2,s_1)$ and by (R1) otherwise. By (R1), (R3), $D(P_Y)=\bigcup_{c:Y\not\to c}P_c$ for every $Y$ with a D-child. Give the roots depth $0$. The Z-child (or the group of Z-children) $u$ of $Y$ satisfies $P_u=Z(P_Y)\setminus\bigcup_{c\in N_Y\setminus\{u\}}P_c$, and by (1) the other points of $N_Y$ are the other root (if $Y$ is a root) or the source of $Y$, of smaller depth than $u$; likewise for D-children. By induction all $P_t$ are determined by $R$. (b) As in Theorem 184: for $t\in K$, Lemma 38 holds by (a) (every point of $K$ has a loop, and the points of $P_t$, the root sets included, send arrows into $P_t$ by (R2), since $t\notin N_t$; these requirements are among those of the points of $\mathcal U$ in section 3); for the large points and $x$ by the blocks. **Q.E.D.**

### 3. The probability of one configuration

Let $\pi=P(G_\omega\mid\text{its root is closed})$, the same for all $\omega$, and $N_\omega$ the number of configurations with a given root (the number of ways to choose the other clusters among the $n-k_1-k_2$ remaining points), so that $\sigma:=P(R\text{ good}\mid R\text{ closed})=N_\omega\pi$ and $E[W]=A\sigma$ with $A=\binom n{k_1}\binom{n-k_1}{k_2}2^{-2k_1k_2}$.

The arrows that (R1) requires absent lie in $P_a\times P_b$ with $(a,b)\in F_*$; one of $a,b$ is a derived point, so none of them is in $\mathrm{Ar}(R)$. The requirements of the points of $O$ are as in Theorem 184, with probability $e_0$ each. The requirements of the points of $\mathcal U$ concern arrows inside $\mathcal U$ that are neither required absent by (R1) nor in $\mathrm{Ar}(R)$ ("a point of $P_a$ sends an arrow into $P_t$" occurs only if $(a,t)\notin\hat F$). So, as in (2) of Theorem 184,

$$
\pi=2^{-\sum_{F_*}k_ak_b}\,e_0^{\,n_O}\,\iota,\qquad1-C_1L^{2}/n\le\iota\le1 . \tag{2}
$$

### 4. The first moment

**Lemma B.** $E[W]\ge L^{-C}e^{L\Phi_{\min}}$; in particular $E[W]\to\infty$. Moreover $A\le n^{C}$ and $\sigma\ge n^{-C}$.

*Proof.* $A\ge(1-o(1))\dfrac{n^{k_1}n^{k_2}}{k_1!\,k_2!}2^{-2k_1k_2}=(1-o(1))\dfrac{(\beta_2L)^{k_1}}{k_1!}\cdot\dfrac{(\beta_1L)^{k_2}}{k_2!}$, because $n2^{-k_2}=\beta_2L$ and $n2^{-k_1}=\beta_1L$. As in Lemma B of Theorem 184, $(\beta_2L)^{k_1}/k_1!\ge L^{-C}e^{L(1+\ln\beta_2)}$ and $(\beta_1L)^{k_2}/k_2!\ge L^{-C}e^{L(1+\ln\beta_1)}$ (using $L-C\log L\le k_i\le L$). The factors of $N_\omega\pi$ are those of Theorem 184 for the derived points: each derived critical $t$ carries $\mathrm P(k_t;\beta_{Y_t}L)$, each group its Poisson probability, and a factor $e^{-\beta_tL}$ remains for each critical $t$ without a Z-child, the roots included (for a root $s_i$ without a Z-child, (R2) asks every point outside $P_{\bar s_i}$ to send an arrow into $P_{s_i}$). Multiplying gives $E[W]\ge L^{-C}e^{L\Phi(\beta(n))}$. Finally $A\le\frac{(\beta_2L)^{k_1}}{k_1!}\frac{(\beta_1L)^{k_2}}{k_2!}\le e^{(\beta_1+\beta_2)L}\le n^{C}$, and $\sigma=E[W]/A$. **Q.E.D.**

### 5. Pairs of roots

For roots $R=(S_1,S_2)$, $R'=(S'_1,S'_2)$ let $I=(i_{ab})$, $i_{ab}=|S_a\cap S'_b|$, and $|I|=\sum i_{ab}$. Then $|\mathrm{Ar}(R)\cap\mathrm{Ar}(R')|=e(I):=2(i_{11}i_{22}+i_{12}i_{21})$, so both are closed with probability $2^{-4k_1k_2+e(I)}$. Let $h_I$ be the proportion of roots $R'$ with matrix $I$, for a given $R$, and $B_I$ the probability that $R$ and $R'$ are both good, given that both are closed. Then

$$
\frac{E[W^{2}]}{E[W]^{2}}=\sum_Ih_I\,2^{e(I)}\,\frac{B_I}{\sigma^{2}} . \tag{3}
$$

Fix $\varepsilon=(1-\tau)/40$. Call $I$ *small* if all $i_{ab}\le\varepsilon L$; *near the identity* if $m_1:=k_1-i_{11}\le\varepsilon L$ and $m_2:=k_2-i_{22}\le\varepsilon L$; *near the swap* if $m'_1:=k_1-i_{21}\le2\varepsilon L$ and $m'_2:=k_2-i_{12}\le2\varepsilon L$. The three kinds exclude one another: a small matrix has $i_{11},i_{21}\le\varepsilon L<k_1-2\varepsilon L$, and near the identity and near the swap together would give $i_{11}+i_{21}\ge2k_1-3\varepsilon L>k_1$, while $i_{11}+i_{21}\le|S'_1|=k_1$.

**Lemma P.** (a) $h_I\le(2L^{2}/n)^{|I|}$, and $e(I)=|I|L-\Delta_I$ with $\Delta_I=i_{11}(L-i_{22})+i_{22}(L-i_{11})+i_{12}(L-i_{21})+i_{21}(L-i_{12})\ge0$. So $h_I2^{e(I)}\le(2L^{2})^{|I|}n^{-\Delta_I/L}$.

(b) If $I$ is not small, not near the identity and not near the swap, then $\Delta_I\ge\varepsilon^{2}L^{2}$.

(c) If $I$ is near the identity, with $m=m_1+m_2$, then for a given closed $R$ the sum of $P(R'\text{ closed}\mid R\text{ closed})$ over the roots $R'$ with matrix $I$ is at most $(CL^{3}2^{m}/n)^{m}$. If $I$ is near the swap, with $m=m'_1+m'_2$, it is at most $e^{C\log^{2}L}(CL^{3}2^{m}/n)^{m}$.

*Proof.* (a) Choose which $|I|$ points of $R$ are common (at most $k_{\max}^{|I|}$ ways, $k_{\max}=\max(k_1,k_2)$); the probability that given points lie in prescribed sets of a random root $R'$ is at most $(k_{\max}/(n-2L))^{|I|}$. So $h_I\le\big(k_{\max}^{2}/(n-2L)\big)^{|I|}\le(2L^{2}/n)^{|I|}$. The identity for $e(I)$ is a rearrangement, and $\Delta_I\ge0$ because $i_{ab}\le L$. $2^{L}=n$ gives the last bound.

(b) Suppose $i_{11}>\varepsilon L$. If $i_{22}\le k_2-\varepsilon L$, then $\Delta_I\ge i_{11}(L-i_{22})\ge\varepsilon^{2}L^{2}$. Otherwise $i_{22}>k_2-\varepsilon L\ge L/2$, and as $I$ is not near the identity, $i_{11}<k_1-\varepsilon L$, so $\Delta_I\ge i_{22}(L-i_{11})\ge\varepsilon L^{2}/2$. The case $i_{22}>\varepsilon L$ is symmetric. Suppose $i_{12}>\varepsilon L$. If $i_{21}<k_1-2\varepsilon L$, then $\Delta_I\ge i_{12}(L-i_{21})\ge2\varepsilon^{2}L^{2}$. Otherwise $i_{21}\ge k_1-2\varepsilon L\ge L/2$, and as $I$ is not near the swap, $i_{12}<k_2-2\varepsilon L$, so $\Delta_I\ge i_{21}(L-i_{12})\ge\varepsilon L^{2}$. The case $i_{21}>\varepsilon L$ is symmetric.

(c) Near the identity: $R'$ is obtained from $R$ by removing $m_1$ points of $S_1$ and $m_2$ of $S_2$ and adding $m$ points, so there are at most $\binom{k_1}{m_1}\binom{k_2}{m_2}n^{m}\le(Ln)^{m}$ such $R'$. The points of $S_1\cap S'_2$ lie in $S_1\setminus S'_1$ and in $S'_2\setminus S_2$, so $i_{12}\le\min(m_1,m_2)$, and likewise $i_{21}$. Hence $2k_1k_2-e(I)=2k_1k_2-2(k_1-m_1)(k_2-m_2)-2i_{12}i_{21}\ge2k_{\min}m-4m_1m_2\ge2k_{\min}m-m^{2}$, and the sum is at most $(Ln2^{-2k_{\min}})^{m}2^{m^{2}}\le(CL^{3}2^{m}/n)^{m}$, as $n2^{-k_{\min}}\le C_0L$. Near the swap: $S'_1$ contains $i_{21}=k_1-m'_1$ points of $S_2$ and $S'_2$ contains $k_2-m'_2$ points of $S_1$; these can be chosen in at most $\binom{k_2}{k_1-m'_1}\binom{k_1}{k_2-m'_2}\le L^{m+2|k_1-k_2|}\le e^{C\log^{2}L}L^{m}$ ways ($|k_1-k_2|\le C\log L$), and the other $m$ points in at most $n^{m}$ ways. As before $i_{11}\le m'_1$ and $i_{22}\le m'_2$, so $2k_1k_2-e(I)=2k_1k_2-2(k_1-m'_1)(k_2-m'_2)-2i_{11}i_{22}\ge2k_{\min}m-m^{2}$. **Q.E.D.**

### 6. Two good roots with small overlaps

**Lemma C.** If $I$ is small, then $B_I\le(1+o(1))\sigma^{2}$.

*Proof.* As Lemma C of Theorem 184. Sum $P(G_\omega\wedge G_{\omega'}\mid R,R'\text{ closed})$ over the configurations with roots $R,R'$, keeping (R1) for both and the requirements of the points outside $\mathcal U\cup\mathcal U'$. Let $\mathcal A(\omega)=\bigcup_{(a,b)\in F_*}P_a\times P_b$. Given that both roots are closed, (R1) for both has probability $2^{-|\mathcal A(\omega)\cup\mathcal A(\omega')\setminus(\mathrm{Ar}(R)\cup\mathrm{Ar}(R'))|}$, and the exponent is at least $|\mathcal A(\omega)|+|\mathcal A(\omega')|-\Lambda$ with

$$
\Lambda=|\mathcal A(\omega)\cap\mathcal A(\omega')|+|\mathcal A(\omega)\cap\mathrm{Ar}(R')|+|\mathcal A(\omega')\cap\mathrm{Ar}(R)|=\sum x_{aa'}x_{bb'},
$$

summed over the pairs $\big((a,b),(a',b')\big)\in\hat F\times\hat F$ in which not both $(a,b)$ and $(a',b')$ are pairs of roots; here $x_{XX'}=|P_X\cap P'_{X'}|$ ($\mathcal A(\omega)\cap\mathrm{Ar}(R)=\emptyset$). Let $\Sigma_x$ be the sum of $x_{XX'}$ over the cells that are not root cells. Split the products by their factors:

- *No factor is a root cell.* These products form $\Lambda_0$ of the matrix $x$ with its root cells set to $0$; its row and column sums are at most $\kappa_X(L+C)$, so by the overlap constant they add up to at most $\tau(L+C)\Sigma_x$.
- *A factor is a root cell.* Let the first factor be the root cell $(s_i,s_j)$, so $a=s_i$, $a'=s_j$. If the second cell $(b,b')$ were a root cell too, then $b=\bar s_i$ and $b'=\bar s_j$ (the only roots that $s_i$, $s_j$ miss), and both pairs would be pairs of roots, which is excluded. So the second cell is not a root cell; different second cells give different products; and $x_{s_is_j}=i_{ij}\le\varepsilon L$. With the same for the second factor and the four root cells, these products add up to at most $8\varepsilon L\,\Sigma_x$.

So $\Lambda\le(\tau+8\varepsilon+o(1))L\,\Sigma_x$. The outside points are handled as in Lemma 48 and Lemma C of Theorem 184: they contribute $e_0^{2|V_{\rm out}|}\Delta$ with $\Delta\le e^{C/L}$ unless there is a large overlap between requirement sets, and $\Delta\le e^{CL}$ always; a large overlap between two root sets is impossible here ($i_{ab}\le\varepsilon L$), and any other forces $\Sigma_x\ge L/2$. The number of pairs $(\omega,\omega')$ with given overlaps outside the root cells is at most $(1+o(1))N_\omega^{2}(C_3L^{2}/n)^{\Sigma_x}$ (the roots are fixed). With (2), the pairs with given overlaps contribute at most $(1+o(1))\sigma^{2}\big(C_3L^{2}n^{-(1-\tau-8\varepsilon-o(1))}\big)^{\Sigma_x}\Delta$, and $1-\tau-8\varepsilon\ge(1-\tau)/2$. Summing as in Theorem 184 gives $(1+o(1))\sigma^{2}$. **Q.E.D.**

### 7. Two good roots that nearly coincide

**Lemma D.** Let $R,R'$ be closed roots whose matrix is near the identity or near the swap, with $m\ge1$ as in Lemma P(c). Then $P(R\text{ good}\mid R,R'\text{ closed})\le C(C_4m)^{m}2^{m^{2}}\sigma$.

*Proof.* As Lemma D of Theorem 184. In both cases at most $m$ points of $S'_1\cup S'_2$ lie outside $S_1\cup S_2$. For a configuration $\omega$ with root $R$, the conditioning on $R'$ being closed helps (R1) only through arrows of $\mathcal A(\omega)$ that lie in $\mathrm{Ar}(R')$. A point of a derived cluster $P_a$ that lies in $S'_1\cup S'_2$ is one of those $m$ points; let $y_a=|P_a\cap(S'_1\cup S'_2)|$, $\sum_ay_a\le m$. Arrows of $\mathcal A(\omega)\cap\mathrm{Ar}(R')$ between two derived clusters number at most $m^{2}$. Those with an end in a root set of $\omega$ belong to the own pair of a derived point $a$ whose source is a root, and number at most $k_{\max}\,y_a$ for each $a$, where $k_{\max}=\max(k_1,k_2)$. Dropping the requirements of the points of $S'_1\cup S'_2$ costs a factor $1+o(1)$. So $P(G_\omega\mid R,R'\text{ closed})\le(1+o(1))\,\pi\,2^{k_{\max}\sum y_a+m^{2}}$, and $2^{k_{\max}}\le n/(\beta_{\min}L)$, where $\beta_{\min}>0$ is a lower bound for $\beta_{s_1},\beta_{s_2}$ from the windows. The number of $\omega$ with given $(y_a)$ is at most $(1+o(1))N_\omega\prod_a(mk_a/n)^{y_a}$. Hence the probability is at most $(1+o(1))\sigma2^{m^{2}}\sum_y\prod_a\big(mk_a/(\beta_{\min}L)\big)^{y_a}\le C(C_4m)^{m}2^{m^{2}}\sigma$, as $k_a/L$ is bounded. **Q.E.D.**

### 8. The second moment

Split the sum (3).

- *$I$ small.* By Lemma C and Lemma P(a), with $e(I)\le2\varepsilon L|I|$: the terms add up to at most $(1+o(1))\sum_I(2L^{2}n^{2\varepsilon-1})^{|I|}=1+o(1)$ (there are at most $(j+1)^{4}$ matrices with $|I|=j$, and the term $I=0$ is at most $1+o(1)$).
- *$I$ not small, not near the identity, not near the swap.* With $B_I\le1$, $\sigma\ge n^{-C}$ and Lemma P(a), (b): each term is at most $(2L^{2})^{2L}n^{-\varepsilon^{2}L}n^{2C}$, and there are at most $(L+1)^{4}$ of them. They tend to $0$.
- *$I$ near the identity or near the swap, $m\ge1$.* Write the terms with matrix $I$ as $\frac1{A\sigma^{2}}\sum_{R'}P(R'\text{ closed}\mid R\text{ closed})\,B_I$. By Lemma D ($B_I\le P(R\text{ good}\mid R,R'\text{ closed})$) and Lemma P(c) they are at most

$$
\frac{e^{C\log^{2}L}}{A\sigma}\,(CL^{3}2^{m}/n)^{m}\,C(C_4m)^{m}2^{m^{2}}\le\frac{e^{C\log^{2}L}}{E[W]}\,\big(C'L^{4}n^{8\varepsilon-1}\big)^{m},
$$

because $m\le4\varepsilon L$ gives $2^{m}\cdot2^{m}\le n^{8\varepsilon}$, and $m\le L$. Summed over $m\ge1$ and the at most $(m+1)^{4}$ matrices for each $m$, they tend to $0$, because $8\varepsilon<1$, so $e^{C\log^{2}L}L^{4}n^{8\varepsilon-1}\to0$, and $E[W]\ge1$.
- *$m=0$.* Then $R'=R$, or $k_1=k_2$ and $R'=(S_2,S_1)$. In both cases $R'$ is closed exactly when $R$ is, so the term is at most $\frac1{A\sigma^{2}}\cdot\sigma=1/E[W]$.

So $E[W^{2}]/E[W]^{2}\to1$, $P(W=0)\to0$, and Lemma A(b) gives the theorem. **Q.E.D.**

## Remarks

- **What it contains.** The frames 40699 (missing arrows 13 31 42 43) and 46973 (12 24 34 43) of Theorem 79 satisfy the hypotheses: worst exponents $0.4505$ and $1.1973$, overlap constants $\frac23$ and $\frac{99}{163}$ (`scripts/thm191_check.py`). A pair alone (the frame $K_9$, absent by Theorem 7) has exponent at most $0$ and $\Phi_{\min}=-0.12$, so the theorem does not apply to it, as it must not.
- **The seven-point classes it settles.** 37 open seven-point classes satisfy the theorem (`scripts/thm191_check.py seven`, which lists them with worst exponent and overlap constant; smallest exponent $0.3069$, largest constant $\frac9{10}$).
- **How the hypotheses are checked.** As for Theorem 184: all schemes with a pair root are searched; the exponent is evaluated at its exact minimum over the positions (every term is concave in $\log\beta_t$ between breakpoints); the overlap constant is certified by the same exact linear program, with the four root cells left out.
- **Consistency.** No class with at most six points that the classifier settles as absent or oscillating satisfies the hypotheses. The theorem applies to 1, 7 and 30 classes with four, five and six points, all already present (statuses ANCHOR, ANCHORED, MOMENT, SOURCE). None of the 308 oscillating or almost absent seven-point classes satisfies it.
- **Where it came from.** For half of the open seven-point classes the first-moment criterion of Theorems 88 and 90 fails at one division only. In an example of this kind (missing arrows 16 34 42 43 54 65 66) the expected number of configurations, with the rare inflated terms cut off, grows; its root is a mutual pair. An exploratory engine with pair roots and tiny hosted points (HISTORY) rates 73 open classes with a pair root positive; the 37 here are those without a choice and without a tiny point.
- Checked by a second AI session, not reviewed by a person. Correct: the definitions and (1), Lemma A, formula (2), Lemma B, Lemma P (every case; the three kinds of matrices are exhaustive with (b) and exclude one another), Lemma C (which products occur, none with two root-cell factors), Lemma D and the ranges of section 8; the checker was read line by line. Independently: $\ln E[W]/L$ computed from (2) with log-gamma agrees with $\Phi(\beta(n))$ for the two frames of Theorem 79 and all 37 classes (for 40699: $0.4570$ against $0.4571$ at $L\approx10^{6}$); its own enumerator found the same scheme, exactly one, for each of these 39 frames; a numerical search for the maximum of $\Lambda_0$ never exceeded a certificate (several are attained, among them $\frac9{10}$); the formulas for $e(I)$ and $\Lambda$ were confirmed by brute force; planted configurations gave partitions; and the consistency counts were reproduced. Its corrections (wording of section 8 and of Lemma P, the script's default mode) are made. It noted that $|k_1-k_2|$ is bounded by a constant, so the factor $e^{C\log^{2}L}$ in Lemma P(c) could be $L^{C}$.
- **What it does not cover.** A tiny hosted point next to a pair root (as in [Theorem 187](187-tiny-hosted-points.md)), a cluster chosen inside its source (as in [Theorem 186](186-determined-schemes-with-one-choice.md)), or roots without loops.
- *Lean: verified conditionally (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S191_reduction`, `s191_unique`, `s191_partition`, `s191_lemmaPb`, `S191_classes` (`Maths/Statements/S191.lean`, `Maths/Random/S191*.lean`): Lemma A (A(b) needs no (S4)), Lemma P(b), the reduction; 29 of the 37 classes have valid schemes. **Not verified:** Lemma B, the overlap certificates, Lemmas P(c), C, D; leaf groups. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified (16 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S191B`, `S191B_groups`, `S191B_present_classes` (`Maths/Statements/S191B.lean`, `Maths/Random/S191B*.lean`), at p = 1/2, the limit only, without large points (leaf groups with 2^{a_Y} > r); 33 of the 37 classes present. **Not verified:** the classes 38117832639, 38117832701, 38117833663, 38117833725 (the Poisson regime for a group of two D-children). The factor e^{C log²L} in Lemma P(c) is not needed. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the Poisson regime (22 December 2026, update)*, `Modal.Random.S191P`, `S191P_all_classes` (`Maths/Statements/S191P.lean`, `Maths/Random/S191P*.lean`): groups in the Poisson regime, at p = 1/2, limit only; the four classes 38117832639, 38117832701, 38117833663, 38117833725, so **all 37 classes** are present in Lean. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
