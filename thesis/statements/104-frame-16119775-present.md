# Theorem 104: Frame 16119775 is present

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for [six-point-frames.md](../six-point-frames.md). [Index and notation](README.md).*

Frame 16119775 has six points; the absent arrows among its non-central points are 21, 32, 43, 45, 55. Write $s=y_5$, $c=y_4$, $t=y_3$, $u=y_2$, $v=y_1$. Then $s$ has no loop and

$$
N_s=\{s,c\},\quad N_c=\emptyset,\quad N_t=\{c\},\quad N_u=\{t\},\quad N_v=\{u\}.
$$

Without $v$ this is frame 30191 of [Theorem 77](077-frame-30191-present.md); $v$ is a source that only $u$ misses ([Lemma 103](103-adding-a-source.md)), but Lemma 103 does not apply because the cluster of $u$ in Theorem 77 is too large. By [Lemma 38](038-set-equations.md) a partition is a cover $S,C,P,D,E,A$ (the clusters of $s,c,t,u,v,x$) with

$$
S\text{ independent},\quad Z(S)=S\cup C,\quad Z(C)=\emptyset,\quad Z(P)=C,\quad Z(D)=P,\quad Z(E)=D,\quad Z(A)=\emptyset .
$$

**Theorem 104.** Let $p=\tfrac12$. The probability that a random frame of size $n$ has a 16119775-partition tends to $1$.

The proof follows [Theorem 77](077-frame-30191-present.md). The new feature is a second *choice*: $P$ is chosen inside the set $B$ of points that receive no arrow from $C$, and $D$ inside the set $R$ of points that receive no arrow from $P$. Both $B$ and $R$ get a prescribed size. Two things are added to the proof of Theorem 77: the same-seed estimate (its step 3) is carried out on two levels, and the range of seeds that share all but a few points is handled by the Cauchy–Schwarz inequality and that estimate, instead of the crude bound used there, which would fail here.

Throughout, $q=\tfrac12$, $L=\log_2n$, and "for large $n$" is understood where needed; $C_0,C_1,\dots$ are absolute constants.

### Sizes and configurations

Let $k,c,p,d$ be the smallest integers with

$$
U:=n2^{-k}\le2\sqrt2\,L,\qquad\mu:=n2^{-c}\le L,\qquad\lambda:=n2^{-p}\le0.8\,L,\qquad\lambda_2:=n2^{-d}\le L/\sqrt2,
$$

and let $b=\lceil1.5L\rceil$, $r=\lceil1.3L\rceil$, $e=\lceil L\rceil$, $\nu=n2^{-e}\le1$. So $U/L\in(\sqrt2,2\sqrt2]$, $\mu/L\in(\frac12,1]$, $\lambda/L\in(0.4,0.8]$, $\lambda_2/L\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$, and $L-\log_2L-2<k,c,p,d\le L\le e\le L+1$. Put $M=L+1$. Every class below has at most $1.5M$ points, and each of $2^{-k},2^{-c},2^{-p},2^{-d},2^{-e}$ is at most $3L/n$.

A **configuration** is a tuple $\omega=(S,C,P,Q,D,T,E)$ of disjoint sets with sizes $k,c,p,b-p,d,r-d,e$. Write $B=P\cup Q$, $R=D\cup T$, $\mathcal U=S\cup C\cup B\cup R\cup E$, $Y=V\setminus(S\cup C\cup B)$ and $O=Y\setminus(R\cup E)$, with $n_O=|O|$. Let $G_\omega$ be the event that

- (g1) no point of $C$ sends an arrow into $S$, and every point of $B\cup Y$ sends one;
- (g2) every point sends an arrow into $C$;
- (g3) no point of $C$ sends an arrow into $B$, and every point of $Y$ receives an arrow from $C$;
- (g4) every point outside $C$ sends an arrow into $P$;
- (g5) no point of $P$ sends an arrow into $R$, and every point of $Q\cup(Y\setminus R)$ receives an arrow from $P$;
- (g6) every point outside $P$ sends an arrow into $D$;
- (g7) no point of $D$ sends an arrow into $E$, and every point of $O$ receives an arrow from $D$;
- (g8) every point outside $D$ sends an arrow into $E$.

For a $k$-set $S$ let $W_S$ be the number of configurations with first set $S$ for which $G_\omega$ holds, and $W=\sum_SW_S\mathbf 1[S\text{ independent}]$.

**What $S$ determines.** If $S$ is independent and $G_\omega$ holds, then $C=Z(S)\setminus S$ (g1); $B$ is the set of points outside $S\cup C$ that receive no arrow from $C$ (g3); given $P\subseteq B$, $R$ is the set of points outside $S\cup C\cup P$ that receive no arrow from $P$ (g5), and it lies in $Y$; given $D\subseteq R$, $E$ is the set of points of $Y\setminus R$ that receive no arrow from $D$ (g7). So a configuration with $G_\omega$ is determined by $(S,P,D)$, and

$$
W_S\le\binom bp\binom rd\quad\text{always.} \tag{1}
$$

**A good configuration gives a partition.** Let $S$ be independent and $G_\omega$ hold, and put $A=Q\cup T\cup O$. With probability tending to $1$ every point has more than $n/4$ successors; then every point sends an arrow into $A$, since $|\mathcal U|\le8L$. By (g1) $Z(S)=S\cup C$; by (g2) $Z(C)=\emptyset$; by (g3), (g4) $Z(P)=C$; by (g5), (g6) $Z(D)=P$; by (g7), (g8) $Z(E)=D$. So $S,C,P,D,E,A$ is a 16119775-partition. It remains to show $P(W=0)\to0$.

**The probability of one configuration.** A point of $O$ has eight requirements: it sends arrows into $S,C,P,D,E$ and receives arrows from $C,P,D$. They concern different arrows, and

$$
e_0:=(1-2^{-k})(1-2^{-c})^{2}(1-2^{-p})^{2}(1-2^{-d})^{2}(1-2^{-e})\ \ge\ 1-\frac{24L}n .
$$

The arrows that $G_\omega$ and "$S$ independent" require to be absent are those of $S\times S$, $C\times(S\cup B)$, $P\times R$ and $D\times E$. Put $\pi_0=2^{-c(k+b)-pr-de}e_0^{\,n_O}$. The remaining requirements, those of the points of $\mathcal U$, number at most $40L$ and each fails with probability at most $3L/n$. As in (2) of Theorem 77, with $N_\omega$ the number of configurations with a given first set,

$$
P(G_\omega\mid S\text{ independent})=(1+o(1))\,\pi_0,\qquad\sigma:=E[W_S\mid S\text{ independent}]=(1+o(1))\,N_\omega\pi_0. \tag{2}
$$

Let $a_k=\binom nk2^{-k^{2}}$. Then $E[W]=a_k\sigma$.

### Step 1: the expected numbers

Since $N_\omega=\binom{n-k}c\binom{n-k-c}b\binom bp\binom{n-k-c-b}r\binom rd\binom{n-k-c-b-r}e$, $n^{c}2^{-ck}=U^{c}$, $n^{b}2^{-cb}=\mu^{b}$, $n^{r}2^{-pr}=\lambda^{r}$, $n^{e}2^{-de}=\lambda_2^{e}$ and $e_0^{\,n}\ge\frac12e^{-U-2\mu-2\lambda-2\lambda_2-\nu}$,

$$
E[W]\ge C_0\,\underbrace{\frac{U^{k}}{k!}\frac{U^{c}}{c!}e^{-U}e^{-\mu}\cdot\frac{\mu^{b}}{b!}e^{-\mu}}_{\text{eligible triples}}\cdot\underbrace{\binom bp\frac{\lambda^{r}}{r!}e^{-2\lambda}}_{\text{level }P}\cdot\underbrace{\binom rd\frac{\lambda_2^{e}}{e!}e^{-2\lambda_2}e^{-\nu}}_{\text{level }D}.
$$

Call $S$ **eligible** for $(C,B)$ if it is independent, $C=Z(S)\setminus S$, every point sends an arrow into $C$, and $B$ is exactly the set of points outside $S\cup C$ that receive no arrow from $C$; let $\mathcal E$ be the expected number of eligible triples $(S,C,B)$. For a fixed triple and $P\subseteq B$ with $|P|=p$, let $R(P)$ be the set of points of $Y$ that receive no arrow from $P$, and

$$
\vartheta_P:=P(\text{every point of }Y\text{ sends an arrow into }P)\cdot P(|R(P)|=r).
$$

For $D\subseteq R(P)$ with $|D|=d$, let $E(D)$ be the set of points of $Y\setminus R(P)$ that receive no arrow from $D$, and $\vartheta_D:=P(\text{every point of }Y\text{ sends an arrow into }D)\cdot P(|E(D)|=e)$. Let $\mathcal E_2=\mathcal E\binom bp\vartheta_P$, the expected number of eligible triples together with a set $P$ that passes its two tests. With $\tau$ the fractional part of $L-\log_2L$, the four ratios $\gamma=U/L$, $\beta=\mu/L$, $\ell=\lambda/L$, $\ell_2=\lambda_2/L$ are functions of $\tau$, and by Stirling's formula, uniformly in $\tau$,

$$
\tfrac1L\ln E[W]\ \ge\ F_1(\tau)-o(1),\qquad\tfrac1L\ln\mathcal E,\ \tfrac1L\ln\mathcal E_2,\ \tfrac1L\ln\Big(\mathcal E\binom rd\vartheta_D\Big)\ \ge\ F_2(\tau),F_3(\tau),F_4(\tau)-o(1), \tag{3}
$$

where, with $\Phi_1(\gamma)=2+2\ln\gamma-\gamma$, $g(x,y)=x\big(1+\ln\frac yx\big)-2y$ and $H$ the entropy function,

$$
F_2=\Phi_1(\gamma)+g(1.5,\beta),\quad F_3=F_2+1.5H(\tfrac1{1.5})+g(1.3,\ell),\quad F_1=F_3+1.3H(\tfrac1{1.3})+g(1,\ell_2),\quad F_4=F_1-F_3+F_2 .
$$

`scripts/frame16119775_proof_checks.py margins` evaluates these on $20000$ positions $\tau$: $\min F_1=0.199$, $\min F_2=0.209$, $\min F_3=0.220$, $\min F_4=0.150$. The functions are Lipschitz in $\tau$ on each of the finitely many intervals on which the windows do not jump (with constant below $10$), so the grid determines the minima to within $10^{-3}$. Hence, for large $n$,

$$
E[W]\ge e^{0.19L},\qquad\mathcal E\ge e^{0.2L},\qquad\mathcal E_2\ge e^{0.2L},\qquad\mathcal E\binom rd\vartheta_D\ge e^{0.14L},\qquad\sigma\ge n^{-5}. \tag{4}
$$

(The last as in Theorem 77: $a_k\le e^{U}\le n^{4.1}$ and $E[W]\ge1$.) The same script gives the exact values for finite $L$ (256 positions per unit of $L$): all six quantities are positive in the exponent from about $L=180$ on (exactly: for $L>179.99$; the last to become positive is $\mathcal E\binom rd\vartheta_D$).

Also, as in (7) of Theorem 77: given that $S$ is eligible for $(C,B)$, that $P$ passes its two tests and $D$ its two, the remaining requirements of $G_\omega$ are (g8) for the points of $Y$, which concerns arrows inside $Y$ not looked at before and has probability at least $e^{-2\nu}\ge e^{-2}$, and requirements of points of $\mathcal U$, which fail with probability $O(L^{2}/n)$ (the only ones that share arrows with the conditions are requests for arrows to be present, which are made more likely by the conditions). Hence

$$
E[W]\ge\tfrac1{16}\,\mathcal E\binom bp\vartheta_P\binom rd\vartheta_D . \tag{5}
$$

### Step 2: the second moment, by the overlap of the seeds

As in Theorem 77, with $h_i$ from [Lemma 47](047-pairs-of-independent-sets.md) and $B_i=E[W_SW_{S'}\mid S,S'\text{ independent}]$ for $|S\cap S'|=i$,

$$
\frac{E[W^{2}]}{E[W]^{2}}=\sum_{i=0}^{k}h_i\,2^{i^{2}}\,\frac{B_i}{\sigma^{2}},\qquad m:=k-i,\qquad\varepsilon=\tfrac1{100}.
$$

**Range 1: $i\le\varepsilon L$.** Claim: $B_i\le(1+o(1))\sigma^{2}$. The proof is that of range 1 of Theorem 77, with these changes. A configuration has seven classes, so there are $48$ cells other than $S\cap S'$; a point outside has eight requirements, so in the single-pair bound there are $25$ pairs of the kind "no arrow from $v$ into $X$ and into $X'$", $9$ of the kind "no arrow from $X$ and from $X'$ to $v$", and the mixed pairs; (5) of Theorem 77 holds with other constants. Forcing a point of a class of $\omega'$ into a given class of $\omega$ costs at most $3M^{2}/n$. The exponent is bounded by the lemma below: $\Lambda-i^{2}\le ia+0.912\,Ma\le0.93\,La$. So pairs with a given pattern and $a\ge1$ contribute at most $2\sigma^{2}(3L^{2}n^{-0.07})^{a}\Delta$, and the rest of the argument is unchanged ($a\le|\mathcal U|\le8L$, at most $(9L)^{48}$ patterns).

**Lemma (coinciding forbidden arrows).** For a configuration $\omega$ call the arrows of $S\times S$, $C\times S$, $C\times P$, $C\times Q$, $P\times D$, $P\times T$, $D\times E$ *forbidden*. For two configurations $\omega,\omega'$ with classes of sizes $|S|,|C|,|P|,|D|,|E|\le M$, $|Q|\le0.51M$, $|T|\le0.31M$, let $i=|S\cap S'|$, $a$ the sum of the sizes of the other $48$ cells $X\cap Y'$, and $\Lambda$ the number of arrows forbidden for both. Then $\Lambda\le i^{2}+ia+0.912\,Ma$.

*Proof.* As for [Lemma 78](078-coinciding-arrows-chain.md). $\Lambda$ is the sum of the products $x_{XX'}x_{YY'}$ over pairs of forbidden pairs $X\to Y$, $X'\to Y'$. The products with the factor $i$ are $i^{2}$ and $i(x_{CC'}+x_{CS'}+x_{SC'})\le ia$. The others are grouped by the source cell $X\cap X'$; the source classes are $S,C,P,D$, with targets $\{S\}$, $\{S,P,Q\}$, $\{D,T\}$, $\{E\}$. For each source cell the targets together have at most $\min\big(\sum_{Y\to}|Y|,\sum_{Y'\to}|Y'|\big)$ points ($2.51M$ for $C\cap C'$, $1.31M$ for $C\cap P'$, $P\cap C'$, $P\cap P'$, and $M$ otherwise). Charge each row with weight $w$ to its source cell (at most $w$ times that bound) and with weight $1-w$ to its target cells; a target cell $Y\cap Y'$ is then charged at most $\max(1-w)$ times the total size of its sources, which is at most $\min\big(\sum_{X\to Y}|X|,\sum_{X'\to Y'}|X'|\big)$. With the weights

| source cell | $S\cap C'$ | $S\cap P'$ | $S\cap D'$ | $C\cap S'$ | $C\cap C'$ | $C\cap P'$ | $C\cap D'$ | $P\cap S'$ | $P\cap C'$ | $P\cap P'$ | $P\cap D'$ | $D\cap S'$ | $D\cap C'$ | $D\cap P'$ | $D\cap D'$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $w$ | .55 | .25 | .10 | .60 | .35 | .60 | .60 | .25 | .60 | .20 | .30 | .10 | .25 | .45 | .10 |

every cell is charged at most $0.912M$ (the largest charges are $0.912M$ for $P\cap P'$ and $0.90M$ for $S\cap P'$, $P\cap S'$, $D\cap D'$, $S\cap E'$, $E\cap S'$, $E\cap E'$; computed by `scripts/frame16119775_proof_checks.py lemma`). **Q.E.D.** (The random arrow-by-arrow test in that script is weak: it found at most $0.26$, while the pattern $C=C'$, $P=P'$, $Q=Q'$, $D=D'$, $T=T'$, $E=E'$, $S\cap S'=\emptyset$ gives $0.79$, and an independent search found nothing larger.)

**Range 2: $\varepsilon L<i\le L/2$.** By (1), $B_i\le\binom bp^{2}\binom rd^{2}\le2^{2(b+r)}\le n^{5.7}$. With Lemma 47 (a) and $\sigma\ge n^{-5}$ each term is at most $(2L^{2}/\sqrt n)^{L/100}n^{16}$.

**Range 3: $i>L/2$ and $m>L/4$.** Again $B_i\le n^{5.7}$, and by Lemma 47 (b) the term is at most $(9L^{3}/\sqrt n)^{L/4}n^{5.7}/(\sigma E[W])\le(9L^{3}/\sqrt n)^{L/4}n^{11}$.

**Range 4: $1\le m\le L/4$.** By the Cauchy–Schwarz inequality and symmetry,

$$
B_i\le E\big[W_S^{2}\mid S,S'\text{ independent}\big]=E[W_S\mid S,S']+E[W_S(W_S-1)\mid S,S'],
$$

writing $S,S'$ for the condition that both are independent.

*Claim.* $E[W_S\mid S,S']\le5\sigma$, and $a_k\,E[W_S(W_S-1)\mid S,S']\le K\,\mathcal R$ with an absolute constant $K$, where $\mathcal R$ is the right-hand side of the inequality for $\sum_{(S,C,B)}a_kE[W_S(W_S-1);E_0]$ obtained in step 3 (so that $\mathcal R/E[W]^{2}$ is bounded as in (8)).

*Proof.* The first part is range 4 of Theorem 77 word for word (for a single configuration the requirements of the points of $S'$ can be dropped at a cost $1+o(1)$ because (2) gives $P(G_\omega\mid S)$ explicitly). For the second part we repeat step 3 under the additional condition. Let $X=S'\setminus S$ ($m$ points) and let $A_X$ be the event that all arrows inside $S'$ with an end in $X$ are absent; given that $S$ is independent, "$S'$ independent" is $A_X$, and $P(A_X)=2^{-(m^{2}+2mi)}$. So

$$
E[W_S(W_S-1)\mid S,S']=E\big[W_S(W_S-1)\mathbf 1_{A_X}\mid S\big]\big/P(A_X).
$$

Bound $W_S(W_S-1)\mathbf 1_{A_X}$ as in step 3, but drop *all* requirements of the points of $X$ (that they send arrows into $S$, $C$, $P$, $D$, $E$, that the points of $X\cap Y$ receive an arrow from $C$, and (r1), (r3) for them), and also the requirement that the points of $S\cap S'$ send an arrow into $C$; this only increases probabilities. The last two kinds are part of $E_0$; each is an independent factor of probability at least $1-3L/n$ in $P(E_0)$, so dropping them changes the comparison with $\mathcal R$ by a factor $(1-2^{-c})^{-(i+2m)}=1+o(1)$. What is left are: the parts of $E_0$ that do not concern arrows from $X$; levels $P$ and $D$ for the other points; and $A_X$. Split according to which points of $X$ lie in $C$ and in $B$ ($x_C$ and $x_B$ of them; $C,B$ are common to both configurations), and, for the points of $X\cap Y$, in which of $R(P),R(P^{*}),E(D),E(D^{*})$ they lie.

- *$E_0$ and $A_X$.* A point of $X\cap C$ must send no arrow into $S$; given $A_X$ only the $m$ arrows into $S\setminus S'$ are left, so its probability rises from $2^{-k}$ to $2^{-m}$, a factor $2^{i}$. A point of $X\cap B$ must receive no arrow from $C$; given $A_X$ the arrows from $C\cap X$ are absent, a factor at most $2^{x_C}\le2^{m}$. After these requirements are dropped, the other arrows of $A_X$ ($X\to X$ and between $X$ and $S\cap S'$) are not used by the remaining requirements, so they contribute exactly $P(A_X)$, which cancels. The number of triples $(C,B)$ that contain given points of $X$ is a fraction at most $(2L/n)$ per point. So the sum over $(C,B)$ is multiplied by at most $\sum_{x_C,x_B}\binom m{x_C}\binom m{x_B}\big(\frac{2L}n2^{i}\big)^{x_C}\big(\frac{2L}n2^{m}\big)^{x_B}\le e^{\sqrt2\,m2^{-m}}\,(1+o(1))\le e$, using $2^{i}=n/(U2^{m})$ and $U>\sqrt2L$.
- *Levels $P$ and $D$ given $A_X$.* The only arrows of $A_X$ that these levels use are those from $X\cap B$ to $X\cap Y$ and from $X\cap Y$ to $X\cap Y$. They change the probability that a point of $X\cap Y$ lies in $R(P)$ (or $R(P^{*})$) from $2^{-p}$ to at most $2^{m-p}\le3L2^{m}/n$, and that it lies in $E(D)$ (or $E(D^{*})$) from $2^{-d}$ to at most $2^{m-d}$. If $j$ of the points of $X\cap Y$ are put into $R(P)$, the condition $|R(P)|=r$ becomes a condition $|R(P)\setminus X|=r-j$ on the other points, whose probability is at most $(r/\lambda)^{j}(1+o(1))\le3.3^{j}$ times $P(|R(P)|=r)$; the same for $E(D)$ with $e/\lambda_2\le3$. So each point of $X\cap Y$ that lies in one of the four sets costs at least a factor $3L2^{m}n^{-1}\cdot3.3\cdot4\le n^{-1/2}$, and the points that lie in none leave the level-$P$ and level-$D$ probabilities unchanged up to $1+o(1)$. With these factors the computations (9), (10) and the summing of step 3 go through unchanged, and the sum over the placements of the points of $X\cap Y$ is at most $(1+4n^{-1/2})^{m}\le2$.

Together, $a_kE[W_S(W_S-1)\mid S,S']\le2e\,(1+o(1))\,\mathcal R$. **Q.E.D.**

With Lemma 47 (b), $a_kh_i2^{i^{2}}\le(9L^{3}2^{m}/n)^{m}$, so the term for $m$ is at most

$$
\Big(\frac{9L^{3}2^{m}}n\Big)^{m}\frac{5\sigma+E[W_S(W_S-1)\mid S,S']}{\sigma\,E[W]}\le\Big(\frac{9L^{3}2^{m}}n\Big)^{m}\Big(\frac5{E[W]}+\frac{K\mathcal R}{E[W]^{2}}\Big),
$$

and by the claim and (8) below the bracket is bounded. Summed over $m\ge1$ this is $O(L^{3}/n)$.

**Range 5: $i=k$.** $B_k=\sigma+E[W_S(W_S-1)\mid S]$; the first part gives $1/E[W]$, and by step 3

$$
\frac{a_k\,E[W_S(W_S-1)\mid S\text{ independent}]}{E[W]^{2}}\le C_3\Big(\frac1{\mathcal E}+\frac1{\mathcal E_2}+\frac1{\mathcal E\binom rd\vartheta_D}\Big)\to0 \tag{8}
$$

by (4).

**Conclusion of step 2.** All ranges except the first tend to $0$, so $E[W^{2}]/E[W]^{2}\to1$, and $P(W=0)\to0$ by Chebyshev's inequality. With the paragraph "A good configuration gives a partition" this proves the theorem, given (8).

### Step 3: two configurations with the same seed

Fix disjoint sets $S,C,B$ of sizes $k,c,b$ and let $E_0$ be the event that $S$ is eligible for $(C,B)$; it concerns arrows that end in $S$ or $C$ or begin in $C$. Let $Y$ be the other points. Drop all requirements of points of $S\cup C\cup B$ except those in $E_0$ (this only increases probabilities). What remains of $G_\omega$, for a configuration with these $S,C,B$, is:

- *level $P$:* (r1) every point of $Y$ sends an arrow into $P$; (r2) $|R(P)|=r$. These concern arrows between $Y$ and $B$.
- *level $D$:* (r3) every point of $Y$ sends an arrow into $D$; (r4) $|E(D)|=e$. These concern arrows inside $Y$ (into $D$, and from $D$ to $Y\setminus R(P)$).
- *level $E$:* every point of $Y$ outside $D$ sends an arrow into $E$; arrows inside $Y$.

The three groups of arrows (between $Y$ and $B$; inside $Y$; and those of $E_0$) are disjoint, so $P(\text{levels }P,D\text{ hold})\le\vartheta_P\vartheta_D$ for one configuration, and for two configurations the probability that both pass level $P$ is a function of the arrows between $Y$ and $B$, which also determines $R=R(P)$ and $R^{*}=R(P^{*})$; given these, level $D$ for both is a function of arrows inside $Y$.

**Level $D$, for given $R,R^{*}$.** Let $D\subseteq R$, $D^{*}\subseteq R^{*}$ be $d$-sets with $|D\setminus D^{*}|=m''\ge1$. The computation of step 3 of Theorem 77 for (r1), (r2) applies word for word to (r3), (r4), with $\rho=2^{-d}$, $\Lambda_Y\le\lambda_2$ and $e$ in place of $2^{-p}$, $\lambda$ and $d$ (a point of $R\setminus R^{*}$ or $R^{*}\setminus R$ can be counted in only one of $E(D)$, $E(D^{*})$, which only lowers the probability). One difference: when $R\ne R^{*}$, the arrows from $D$ into $D^{*}\setminus R$ occur both in (r3) for $D^{*}$ and in (r4) for $D$, and symmetrically. So first drop (r3) for the points of $D\cup D^{*}$; this changes $\vartheta_D$ by a factor $1+O(L^{2}/n)$, and afterwards (r3) and (r4) concern disjoint arrows, as in Theorem 77. The constants change: with $e/\lambda_2<2\sqrt2$ the factor $e^{10\lambda2^{-m'}}$ of Theorem 77 becomes $e^{10\lambda_22^{-m''}}$, and the bound below is $e^{11\lambda_22^{-m''}}$: the probability that both pass level $D$ is at most

$$
(1+o(1))\,\vartheta_D^{2}\min\Big(e^{11\lambda_22^{-m''}},\ \frac{e^{\lambda_22^{-m''}}}{P(|E(D)|=e)}\Big).
$$

As there, the sets $D^{*}$ with $m''>3\log_2L$ contribute at most $2\binom rd\vartheta_D^{2}$, and those with $1\le m''\le3\log_2L$ at most

$$
\vartheta_D^{2}\exp\Big(\tfrac{\lambda_2}2-\ln P(|E(D)|=e)+C_6\log^{2}L\Big)\le\binom rd\vartheta_D^{2}e^{-0.1L}, \tag{9}
$$

because $\ln\binom rd-\big(\frac{\lambda_2}2-\ln P(|E(D)|=e)\big)\ge(0.132-o(1))L$ (the script, "step 3, level D"). The set $D^{*}=D$ (possible only if $D\subseteq R\cap R^{*}$) contributes at most $\vartheta_D$. So for every $D$,

$$
\sum_{D^{*}}P(D,D^{*}\text{ both pass level }D)\le3\binom rd\vartheta_D^{2}+\vartheta_D\,\mathbf 1[D\subseteq R^{*}]. \tag{10}
$$

**Level $P$.** For $P\ne P^{*}$ step 3 of Theorem 77 applies with $r$ in place of $d$ and $\lambda=n2^{-p}$ (with $r/\lambda<3.25$ the constant $11$ there becomes $13$, which changes nothing): the sum over $P^{*}\ne P$ of the probability that both pass level $P$ is at most $3\binom bp\vartheta_P^{2}$, because $\ln\binom bp-\big(\frac\lambda2-\ln P(|R(P)|=r)\big)\ge(0.122-o(1))L$ (the script, "step 3, level P").

**Summing.** The pairs of configurations with the same $(S,C,B)$ are pairs $(P,D)\ne(P^{*},D^{*})$.

- $P=P^{*}$, $D\ne D^{*}$: then $R=R^{*}$, and by (10) the sum is at most $\binom bp\vartheta_P\cdot\binom rd\cdot3\binom rd\vartheta_D^{2}$.
- $P\ne P^{*}$: by (10), for given $R,R^{*}$ the sum over $D,D^{*}$ is at most $3\binom rd^{2}\vartheta_D^{2}+\binom rd\vartheta_D$; summing over $P^{*}$ and $P$ gives at most $3\binom bp^{2}\vartheta_P^{2}\big(3\binom rd^{2}\vartheta_D^{2}+\binom rd\vartheta_D\big)$.

Hence

$$
E[W_S(W_S-1);E_0]\le P(E_0)\Big(3\tbinom bp\vartheta_P\tbinom rd^{2}\vartheta_D^{2}+9\tbinom bp^{2}\vartheta_P^{2}\tbinom rd^{2}\vartheta_D^{2}+3\tbinom bp^{2}\vartheta_P^{2}\tbinom rd\vartheta_D\Big).
$$

Summing over $(S,C,B)$, multiplying by $a_k$ (so that $\sum P(E_0)$ becomes $\mathcal E$) and dividing by $E[W]^{2}\ge2^{-8}\mathcal E^{2}\binom bp^{2}\vartheta_P^{2}\binom rd^{2}\vartheta_D^{2}$ from (5) gives (8) with $C_3=2^{8}\cdot9$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** Steps 1 and 3 and ranges 2 to 5 are written out, given the cited computations of Theorem 77 (its step 3 for one level, its range 4 for a single configuration) and Lemmas 47 and 49. The second part of the claim in range 4 is argued in less detail than the rest (the per-point factors for the conditioning on $S'$). In range 1 the single-pair bound and the counting are taken from Theorem 77 and [Lemma 48](048-frame-215-few-common.md) with other constants; what is specific here is the coinciding-arrows lemma, whose proof is complete given the weight table (checked by the script).
- **The margins** (limits, in units of $L$, at the worst position of $n$): $0.199$ for $E[W]$; $0.209$ and $0.220$ for the eligible triples and the eligible triples with a set $P$; $0.150$ for the third term of (8); $0.122$ and $0.132$ in step 3; $1-0.93=0.07$ per overlapping point in range 1.
- **Why the sizes.** The sizes $b=1.5L$ and $r=1.3L$ and the windows for $\lambda$, $\lambda_2$ were chosen by a search that maximised the smallest of these margins. Three of them pull against each other: the eligible triples with a set $P$ must be many ($\mathcal E_2\to\infty$), else pairs with the same $P$ dominate the second moment; near-identical sets $P$ must not cost more than the choice of $P$ gains (step 3); and $E[W]$ must grow.
- **Range 4 by Cauchy–Schwarz.** Theorem 77 bounded $W_{S'}$ by the number of choices, which needed $E[W]/\binom bp\ge n^{-1+\delta}$. With two choices the corresponding quantity is about $n^{-2}$ (between $n^{-2.10}$ and $n^{-1.93}$ over all positions), so that route is closed; reducing range 4 to the same-seed estimate works for any number of levels.
- *Checked by a second AI session, not reviewed by a person.* The second check confirmed the fixes, after one further repair (the requirements "send an arrow into $C$" that use arrows of $A_X$ are dropped as well). The first check found a gap in range 4 (requirements of the points of $S'$ cannot be dropped pair by pair; now the claim is proved by repeating step 3 under the condition), an overlap of arrows at level $D$ when $R\ne R^{*}$ (now removed by dropping (r3) for $D\cup D^{*}$), and a bug in the finite-$L$ part of the script; all fixed.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the structure, the first moment at every position (minima $0.1992$, $0.2087$, $0.2196$, $0.1502$ on 200,000 positions and both sides of every jump), the coinciding-arrows lemma (every charge recomputed; maximum $0.912$), the five ranges (every $i$ covered once) and step 3. Corrections, none affecting the result: (1) the remark after the lemma ("0.79 … nothing larger") is inaccurate: the pattern with $C=C'$, $P=P'$, $D=D'$, $T=T'$, $E=E'$ and $Q\subset S'$, $Q'\subset S$ gives $0.812$, still below $0.912$; (2) in step 3, level $D$, for the points of $R\triangle R^*$ the factor for "neither" is $1-\rho$, which raises the bound by $(1-\rho)^{-O(L)}=1+O(L^2/n)$; (3) in range 4, a point of $X\cap Y$ can lie in two of the four sets, so there are up to 15 placements with Poisson ratio up to $3.3^2$ (still at most $n^{-1/2}$); with $j$ points forced, $\Lambda^{d-j-z}/(d-j-z)!\le(\Lambda^{d-z}/(d-z)!)(d/\Lambda)^j$; "costs at least a factor" should read "at most"; the dropped requirements are of three kinds, $(1-3L/n)^{-(i+3m)}$; (4) the requirements of the points of $\mathcal U$ number about $47L$, not $40L$.
- *Corrected 12 December 2026, from the referee of appendix A1 of the monograph (an AI session):* in the remark on range 4, the quantity is about $n^{-2}$, not $n^{-2.8}$ (which was the crude bound $2^{b+r}$); it is still far below $n^{-1}$, so the conclusion stands.
- *Lean: not yet verified (24 December 2026)*: an AI session found no scheme of Theorems 184 or 186 for this frame, and the proof here, a second moment over two chosen sets (P ⊆ B and D ⊆ R, with the estimate for the same seed), needs a Lean engine that does not exist yet. Not reviewed by a person.
- *Lean: first part (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Random/S104Defs.lean`, `S104Good.lean`, `S104Eng.lean`): the configurations, the partition, the bound C(b,p)·C(r,d) on configurations per seed, and a second-moment bound in which four exclusion events take the place of the same-seed estimate and the Cauchy–Schwarz step. The theorem itself is not yet verified. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: second part (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Random/S104Lam.lean`, `S104Pr.lean`, `S104First.lean`): the lemma on coinciding forbidden arrows (with |T| ≤ 0.34M the largest charge is 0.918M, stated as 0.92M; the book has 0.912M), the probability of one configuration and the first-moment lower bound with the exclusion events. The theorem itself is not yet verified. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: third part (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Random/S104Gen.lean`, `S104Num`, `S104Size`, `S104Low`, `S104Elow`): the sizes (in windows of the form (2^a L, 2^{a+1} L], with r = ⌈4L/3⌉ in place of ⌈1.3L⌉), the exponent bounds 𝓔 ≥ e^{0.1L} and 𝓔₂ ≥ e^{0.0465L}, and a first moment of at least about e^{0.034L} (the margin here is 0.199L with the coupled windows; the Lean bound takes each window at its worst end). The theorem itself is not yet verified. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: verified (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S104.lean`, theorems `S104` and `S104_chi`; `Maths/Random/S104*.lean`): frame 16119775 is present at p = 1/2. The proof deviates from the one here: four exclusion events in the counted event make the near and same-seed pairs impossible or small (in place of the two-level same-seed estimate and Cauchy–Schwarz), the same-seed sum is bounded directly, and the sizes lie in dyadic windows (r = ⌈4L/3⌉), so the coinciding lemma charges at most 0.918M and the first-moment margin is 0.034L instead of 0.199L. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
