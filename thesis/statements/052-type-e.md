# Theorem 52: Frames of type E: an exponent decides

*Formerly Theorem E of second-moment-theorem.md. Range of $p$: every p (the conclusion depends on p). First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

Let $L=\log_{1/q}n$. For an integer $i$ the number $nq^{i}$ is the expected number of points that send no arrow into a given set of $i$ points. Measured in units of $L$, these numbers form a lattice

$$
\Lambda_n=\Big\{\frac{n\,q^{i}}{L}:i\in\mathbb Z\Big\}=\big\{q^{\,i-\theta_n}:i\in\mathbb Z\big\},\qquad\theta_n=\text{the fractional part of }\log_{1/q}(n/L).
$$

Call $\theta_n$ the **position** of $n$. Neighbouring points of $\Lambda_n$ differ by the factor $q$. As $n$ grows, $\log_{1/q}(n/L)$ tends to infinity in steps that tend to $0$, so every interval of positions contains $\theta_n$ for infinitely many $n$.

Put

$$
\Phi_1(\gamma)=2+2\ln\gamma-\gamma,\qquad\Phi_2(\beta)=1+\ln\beta-2\beta,\qquad G(\beta)=\begin{cases}\Phi_2(\beta)&\beta\le1\\-\beta&\beta\ge1,\end{cases}
$$

$$
\Psi(n)=\max_{\gamma\in\Lambda_n}\Phi_1(\gamma)+\max_{\beta\in\Lambda_n}G(\beta),\qquad\Psi^{-}(n)=\max_{\gamma\in\Lambda_n}\Phi_1(\gamma)+\max_{\beta\in\Lambda_n,\ \beta\le1}\Phi_2(\beta).
$$

So $\Psi^{-}\le\Psi$, and both depend on $n$ only through the position $\theta_n$. The largest possible values are $\Phi_1(2)=2\ln2$ and $\Phi_2(\tfrac12)=-\ln2$.

**Where the terms come from.** Take an independent set $S$ of $k$ points with $nq^{k}=\gamma L$, and ask that $C$ has $c$ points with $nq^{c}=\beta L$ and $P$ about $L$ points.

- There are about $e^{L(1+\ln\gamma)}$ independent sets of this size.
- $|C|=c\approx L$, where about $\gamma L$ are expected: probability about $e^{L(1+\ln\gamma-\gamma)}$.
- Every point sends an arrow into $C$: probability about $e^{-\beta L}$.
- $|P|\approx L$, where about $\beta L$ are expected: probability about $e^{L(1+\ln\beta-\beta)}$.

The product is $e^{L(\Phi_1(\gamma)+\Phi_2(\beta))}$. An independent seed with its class is worth at most $e^{2\ln2\cdot L}$, and the link from $C$ to $P$ costs at least $e^{-\ln2\cdot L}$. What is left is at most $e^{\ln 2\cdot L}$, and only if $\gamma=2$ and $\beta=\tfrac12$ can both be taken. But $\gamma$ and $\beta$ have to be points of the lattice $\Lambda_n$. For $q$ close to $1$ the lattice is fine and nothing is lost. For small $q$ it is coarse, and at some positions every choice is bad.

### The statement

Frames of type E, suitable sets and their number $Y_n$ are defined in [Lemma 51](051-type-e-suitable.md).

**Theorem 52.** Let $\mathcal F$ be a frame of type E, let $0<q<1$ and $\delta>0$, and let $(n_i)$ be an increasing sequence of sizes.

- **(a)** If $\Psi^{-}(n_i)\ge\delta$ for all $i$, then the probability that a random frame of size $n_i$ has an $\mathcal F$-partition tends to $1$.
- **(b)** If $\Psi(n_i)\le-\delta$ for all $i$, then that probability tends to $0$. More precisely, $P(\text{partition})\le E[Y_n]\le\exp\big(L\,\Psi(n)+O(\log^{2}L)\big)$ for all $n$.

The smallest and largest value of $\Psi$ over all positions, computed by `scripts/frame215_exponent.py`:

| $q$ | $p$ | smallest $\Psi$ | largest $\Psi$ |
|---|---|---|---|
| $0.9$ | $0.1$ | $0.690$ | $0.693$ |
| $0.7$ | $0.3$ | $0.652$ | $0.693$ |
| $0.5$ | $0.5$ | $0.514$ | $0.693$ |
| $0.3$ | $0.7$ | $0.239$ | $0.682$ |
| $0.26$ | $0.74$ | $0.049$ | $0.693$ |
| $0.25$ | $0.75$ | $-0.009$ | $0.693$ |
| $0.2$ | $0.8$ | $-0.066$ | $0.677$ |
| $0.1$ | $0.9$ | $-0.545$ | $0.446$ |
| $0.05$ | $0.95$ | $-1.408$ | $0.014$ |
| $0.03$ | $0.97$ | $-2.236$ | $0$ |

In every row $\Psi^{-}$ has the same smallest and largest value as $\Psi$. The smallest value passes through $0$ at $q^{*}=0.2514976$ (corrected in December 2026 from $0.25146$) and the largest at $q_0=0.0490381$, the root of $(1+2q)^3=27q$ (see [Corollary 54](054-type-e-oscillating.md)).

### Proof of (b): the first moment

By [Lemma 51](051-type-e-suitable.md), $P(\text{partition})\le E[Y_n]$. Write $U_k=nq^{k}$, $\mu_c=nq^{c}$, $\nu_j=nq^{j}$ and $\ell=\ln\frac1q$. By [Proposition 30](030-frame-215-expectation.md),

$$
E[Y_n]=\sum_{k}a_k\sum_{c}b_{k,c}\,D_{k,c},\qquad a_k=\binom nkq^{k^{2}},\qquad b_{k,c}=\binom{n-k}{c}q^{ck}(1-q^{k})^{n-k-c},
$$

$$
D_{k,c}=(1-q^{c})^{n}\sum_{j}\binom{n-k-c}{j}q^{cj}(1-q^{c})^{n-k-c-j}\,(1-q^{j})^{n-c}.
$$

For fixed $k$ the $b_{k,c}$ are binomial probabilities, so $\sum_cb_{k,c}\le1$. Likewise $D_{k,c}\le(1-q^{c})^{n}\le e^{-\mu_c}$. Let $h(r;M)=r\,(1+\ln\frac Mr)$. As a function of $r$ it increases up to $r=M$, where it equals $M$, and decreases afterwards; and $M^{r}/r!\le e^{h(r;M)}$. Let $\lambda=3\log_{1/q}L$. "Negligible" means at most $e^{-\frac14L\ln L}$ in total, for large $n$.

**Step 0: $c>n/2$ is negligible.** Then $\mu_c\le nq^{n/2}$ and $D_{k,c}\le\sum_{j\ge1}\mu_c^{\,j}\le2nq^{n/2}$. Since $a_k\le n^{L}$ for $k\le L$ and $\sum_cb_{k,c}\le1$, these terms are negligible ($k>L$ is step 1). From now on $c\le n/2$.

**Step 1: $k>L$ is negligible.** Then $U_k<1$ and $a_k\le U_k^{k}/k!\le1/k!$. The sum over $k>L$ is at most $2/\lfloor L\rfloor!$.

**Step 2: $U_k>L^{3}$ is negligible.** Here $k\le L$ and $a_k\le U_k^{k}\le e^{L\ln U_k}$, also $a_k\le n^{L}=e^{\ell L^{2}}$.

- The $c<U_k/2$ together: $\sum b_{k,c}$ is the probability that a binomial variable with mean $(n-k)q^{k}$ is below about half its mean, at most $e^{-U_k/9}$ by Chernoff's bound. Since $L\ln U\le U/18$ for $U\ge L^{3}$, this part is at most $e^{-U_k/18}\le e^{-L^{3}/18}$.
- $c\ge U_k/2\ge L^{3}/2$: then $\mu_c\le q^{L^{3}/2-L}$. In $D_{k,c}$ the terms with $j\le L/2$ are at most $(1-q^{j})^{n-c}\le e^{-\sqrt n/2}$ together, and the others at most $\sum_{j>L/2}\mu_c^{\,j}\le2\mu_c^{L/2}\le e^{-\ell L^{4}/5}$. This beats $a_k\le e^{\ell L^{2}}$.

So from now on $L-\lambda\le k\le L$, that is $1\le U_k\le L^{3}$. Write $U_k=\gamma L$, so $\frac1L\le\gamma\le L^{2}$. For such $k$,

$$
h(k;U_k)=k(1+\ln\gamma)+k\ln\tfrac Lk\le L(1+\ln\gamma)+\lambda(2+2\ln L), \tag{3}
$$

because $k\ln\frac Lk\le L-k\le\lambda$, $k(1+\ln\gamma)\le L(1+\ln\gamma)+\lambda\,|1+\ln\gamma|$ and $|1+\ln\gamma|\le1+2\ln L$. In particular $a_k\le e^{4L\ln L}$.

**Step 3: $\mu_c>L^{3}$ is negligible.** Then $D_{k,c}\le e^{-L^{3}}$, against $a_k\le e^{4L\ln L}$ and $\sum_cb_{k,c}\le1$.

**Step 4: $c>L+1$ is negligible.** Then $\mu_c<q$. As in step 2, $D_{k,c}\le e^{-\sqrt n/2}+\sum_{j>L/2}\mu_c^{\,j}/j!\le e^{-\frac13L\ln L}$, and for $c>6L$ even $D_{k,c}\le e^{-2\ell L^{2}}$, which beats $a_k$. For $L+1<c\le6L$ use $b_{k,c}\le2\,e^{h(c;U_k)-U_k}$. If $\gamma\le6$ then $h(c;U_k)\le U_k$ and $a_kb_{k,c}\le2e^{h(k;U_k)}\le e^{3L}$ by (3). If $\gamma>6$ then $h(c;U_k)\le h(6L;U_k)$, and $a_kb_{k,c}\le\exp\big(L\,(7+7\ln\gamma-6\ln6-\gamma)+o(L)\big)\le e^{3L}$. Either way the product with $D_{k,c}$ is negligible.

**Step 5: the main range.** There remain $L-\lambda\le k\le L$ and $L-\lambda\le c\le L+1$; write $\mu_c=\beta L$, so $\frac qL\le\beta\le L^{2}$.

*The factor $a_kb_{k,c}$.* As in (3), $h(c;U_k)\le L(1+\ln\gamma)+\lambda(2+2\ln L)+1+2\ln L$ (for $L<c\le L+1$ the term $c\ln\frac Lc$ is negative). Since $(1-q^{k})^{n-k-c}\le2e^{-U_k}$,

$$
a_kb_{k,c}\le2\exp\big(h(k;U_k)+h(c;U_k)-U_k\big)\le\exp\big(L\,\Phi_1(\gamma)+O(\log^{2}L)\big).
$$

*The factor $D_{k,c}$.* The terms with $j\le L/2$ are at most $e^{-\sqrt n/2}$ and those with $j>L^{4}$ at most $(e\mu_c/j)^{j}\le e^{-L^{4}}$. For $L/2<j\le L^{4}$ the term is at most $2\exp\big(h(j;\mu_c)-2\mu_c-\nu_j\big)$, and we claim

$$
h(j;\mu_c)-2\mu_c-\nu_j\le L\,G(\beta)+O(\log L\cdot\log\log L).
$$

- If $\beta\ge1$: $h(j;\mu_c)\le\mu_c$, so the left side is at most $-\mu_c=L\,G(\beta)$.
- If $\beta<1$ and $j\ge L$: $h(\cdot\,;\mu_c)$ decreases beyond $\mu_c<L$, so $h(j;\mu_c)\le h(L;\mu_c)=L(1+\ln\beta)$, and the left side is at most $L\,\Phi_2(\beta)$.
- If $\beta<1$ and $j=L-x<L$: the derivative of $h(r;\mu_c)$ is $\ln\frac{\mu_c}r$, at most $\ln\frac Lq$ in absolute value for $\frac L2\le r\le L$. So $h(j;\mu_c)\le h(L;\mu_c)+x\ln\frac Lq$, while $\nu_j=e^{\ell x}$. And $x\ln\frac Lq-e^{\ell x}=O(\log L\cdot\log\log L)$ for all $x\ge0$.

*Together.* There are at most $L^{6}$ terms in the main range, $\gamma=U_k/L$ and $\beta=\mu_c/L$ are points of $\Lambda_n$, and so

$$
E[Y_n]\le e^{-\frac14L\ln L}+\exp\big(L\,\Psi(n)+O(\log^{2}L)\big).
$$

Since $\Lambda_n$ has a point in $[1,\frac1q)$, $\Psi(n)$ is bounded below by a constant that depends only on $q$, and the first term can be absorbed. This is (b). **Q.E.D.**

### Proof of (a): the second moment

This is the proof of [Theorem 45](045-frame-215-present.md) with other sizes and with constants that depend on $q$ and $\delta$. We list the changes; everything not mentioned is as there.

**Sizes.** Let $\gamma^{*}$ be a point of $\Lambda_n$ where $\Phi_1$ is largest and $\beta^{*}\le1$ a point of $\Lambda_n$ where $\Phi_2$ is largest among the points $\le1$. Let $k$ and $c$ be the integers with $U=nq^{k}=\gamma^{*}L$ and $\mu=nq^{c}=\beta^{*}L$, and $j=\lceil L\rceil$, $\nu=nq^{j}\in(q,1]$. From $\Psi^{-}(n)\ge\delta$ and $\Phi_2\le-\ln2$, $\Phi_1\le2\ln2$:

$$
\Phi_1(\gamma^{*})\ge\ln2,\ \text{ so }\ \tfrac34\le\gamma^{*}\le4.2;\qquad\Phi_2(\beta^{*})\ge\delta-2\ln2,\ \text{ so }\ \beta_\delta\le\beta^{*}\le1
$$

for a constant $\beta_\delta>0$. Hence $U\le4.2L$, $1\le\mu\le L$, and $L-\log_{1/q}(4.2L)\le k\le L$, $c\le L$, $j\le L+1$: all three sizes are between $L/2$ and $2L$ for large $n$, and $q^{k},q^{c},q^{j}\le4.2L/n$. Moreover $k<c$, that is $\beta^{*}<\gamma^{*}$: if $\gamma^{*}\le\beta^{*}\le1$, then $\Phi_1(\gamma^{*})\le\Phi_1(\beta^{*})$, as $\Phi_1$ increases on $(0,2]$, and $\Phi_1(\beta^{*})+\Phi_2(\beta^{*})=3(1+\ln\beta^{*}-\beta^{*})\le0$, against $\Psi^{-}(n)\ge\delta>0$. So the class is larger than the seed, as in Theorem 45, where the proof uses it (*added 22 December 2026, from the Lean proof, which needs $k\le c$; the text did not say it*).

**The count.** $W$, the events $G_{S,C,P}$ with (g1)–(g5), $\pi_0$, $\iota$, $N_\omega$ and $\sigma$ are defined as before. The points $b_1,\dots,b_r$ play no role in $W$.

**[Lemma 46](046-frame-215-first-moment.md)** becomes: $E[W]\ge L^{-C}e^{\delta L}$ and $\sigma\ge n^{-C}$, with $C$ depending on $q$. The lower bounds for the binomial probabilities hold as stated ($q^{k}\le\frac12$ for large $n$). Then

$$
E[W]\ge\frac{c_0}{L^{3/2}}\Big(\frac{eU}{k}\Big)^{k}\Big(\frac{eU}{c}\Big)^{c}\Big(\frac{e\mu}{j}\Big)^{j}e^{-U-2\mu}.
$$

Since $k\le L$, $(eU/k)^{k}\ge(e\gamma^{*})^{k}$, and $e\gamma^{*}>1$ with $k\ge L-\log_{1/q}(4.2L)$ gives $(e\gamma^{*})^{k}\ge L^{-C}(e\gamma^{*})^{L}$; the same for $c$. And $(e\mu/j)^{j}\ge(e\beta^{*})^{j}(L/j)^{j}\ge c_1(e\beta^{*})^{L}$, where $c_1$ depends on $\beta_\delta$. So $E[W]\ge L^{-C}e^{L(\Phi_1(\gamma^{*})+\Phi_2(\beta^{*}))}=L^{-C}e^{L\Psi^{-}(n)}$. The bound for $\sigma$ follows from $\binom nkq^{k^{2}}\le e^{U}\le n^{4.2/\ell}$.

**[Lemma 47](047-pairs-of-independent-sets.md)** holds for every $q$: in (a), $q^{-i^{2}}=(q^{-i})^{i}\le(\sqrt n)^{i}$ for $i\le L/2$; in (b), $kU^{2}\le18L^{3}$.

**[Lemma 48](048-frame-215-few-common.md)** holds with the following replacements. A requirement of a point fails with probability at most $4.2L/n$ (instead of $3L/n$). A large overlap is defined with $2\log_{1/q}L$, so that $q^{|X'|-|X\cap X'|}\le L^{-2}$ without one; then $\Delta\le\exp(C/L+o(1))$ without a large overlap and $\Delta\le e^{CL}$ always. Steps 2 and 3 are unchanged. In step 4 the three cases use only $q^{-L}=n$, $i\le L/3$, $c\le L$ and $\mu\ge1$, and give the same bounds with $e^{121L}$ replaced by $e^{CL}$.

**[Lemma 49](049-frame-215-many-common.md)** becomes $P(S\text{ good}\mid S,S'\text{ independent})\le3\,(3m)^{m}\sigma$, because $mc/U\le m/\gamma^{*}\le\frac43m$.

**The proof of the theorem** is unchanged except for constants: $n^{10}$ becomes $n^{2C}$, and $E[W]\to\infty$ along the sequence $(n_i)$ by the new [Lemma 46](046-frame-215-first-moment.md).

**The central cluster and the points $b_i$.** Before looking at any arrow, divide the $n$ points into $r+1$ blocks $W_0,\dots,W_r$ of nearly equal size. With probability tending to $1$ every point has at least $\frac{pn}{2(r+1)}$ successors in every block. Given a good set $S$ with its $C$ and $P$, put $P_s=S$, $P_c=C$, $P_t=P$, $A=W_0\setminus(S\cup C\cup P)$ and $P_{b_i}=W_i\setminus(S\cup C\cup P)$. Since $|S\cup C\cup P|\le4L$, every point sends an arrow into $A$ and into every $P_{b_i}$. The points of $A$ and of the $P_{b_i}$ lie outside $S\cup C\cup P$, so by (g2), (g3) and (g5) each sends an arrow into $S$, into $C$ and into $P$. With [Lemma 38](038-set-equations.md) this is an $\mathcal F$-partition: $Z(S)=C\cup S$ by (g1) and (g2); $Z(C)=\emptyset$ by (g3); $Z(P)=C$ by (g1) and (g5); $Z(A)=Z(P_{b_i})=\emptyset$. **Q.E.D.**

**How carefully this was checked.** Part (b) is written out in full above. Part (a) for $q=\tfrac12$ is the proof in [Theorem 45](045-frame-215-present.md), written out in full there. For other $q$ the list above was made by going through that proof line by line and noting where a number depends on $q$; it has not been written out a second time.

## Remarks and checks

*An example that can be checked by hand: $q=0.1$ ($p=0.9$).*

- If $\Lambda_n$ contains $5.117$, its points are $\dots,51.17,\ 5.117,\ 0.5117,\ 0.0512,\dots$. The largest value of $\Phi_1$ is $0.148$, taken at $5.117$ and at $0.5117$ alike; the largest value of $G$ is $G(0.5117)=-0.693$. So $\Psi=-0.545$, and $E[Y_n]\approx n^{-0.24}$.
- If $\Lambda_n$ contains $2.5$, then $\Phi_1(2.5)=1.333$ and $\Phi_2(0.25)=-0.886$, so $\Psi^{-}=0.446$.

The two kinds of sizes alternate: $\log_{10}(n/L)$ has fractional part near $0.71$ in the first case and near $0.40$ in the second.

**The third range.** For $q<0.0490$, $\Psi\le0$ at every position, so by (b) the probability of a partition tends to $0$ along every sequence of sizes that stays away from the one position where $\Psi=0$. That position is $\theta=0$: the lattice contains $1$, and $\gamma=\beta=1$ gives $\Phi_1(1)+G(1)=1-1=0$. There the bound of (b) says nothing. The exact sum does: for $q=0.03$ its largest value over a period is $e^{-6.1}$, $e^{-6.6}$, $e^{-7.3}$ at $L\approx30,60,120$, falling roughly like $1/L$. So these frames are very probably absent for $p>0.951$, but this last step is computed, not proved.

### Numerical check

The exact sum of [Proposition 30](030-frame-215-expectation.md), evaluated at $40$ sizes per period of $L$ (`scripts/frame215_exponent.py`):

| $q$ | $L$ | largest $\ln E[Y_n]$ in the period | smallest |
|---|---|---|---|
| $0.5$ | $40$, $80$, $160$ | $12.5$, $37.8$, $90.9$ | $8.7$, $27.5$, $67.0$ |
| $0.2$ | $60$, $120$, $240$ | $28.2$, $67.1$, $147.0$ | $-11.4$, $-16.2$, $-23.2$ |
| $0.1$ | $30$, $60$, $120$ | $2.9$, $14.4$, $39.7$ | $-23.9$, $-41.3$, $-69.6$ |
| $0.03$ | $30$, $60$, $120$ | $-6.1$, $-6.6$, $-7.3$ | $-74.0$, $-140.1$, $-273.4$ |

This shows the three ranges directly. For $q=0.1$ and $n=10^{60.475}$ the probability of a partition is at most $e^{-41}$, while at $n=10^{60.175}$ the expected number of suitable sets is $e^{14}$. The slopes agree with the exponents: for $q=0.1$ the smallest value falls by about $0.47$ per unit of $L$ against a predicted $0.545$, the difference being the $O(\log^{2}L)$ term.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Part (b) is correct, and part (a) is correct with a complete list of changes to Theorem 45 (every use of $q=\frac12$ there is covered). The threshold and four entries of the table were corrected above: the scan of `scripts/frame215_exponent.py` uses a grid of positions, but the minimum over the position sits at a downward kink (a tie $\Phi_1(\gamma)=\Phi_1(\gamma/q)$), which a grid overestimates; on each piece between kinks $\Psi^-$ is concave, so the minimum is attained at a kink ($\gamma_t=2\ell q/(1-q)$, $\beta_t=\ell q/(2(1-q))$ with $\ell=\ln(1/q)$, the tie $\Phi_2(\beta)=-\beta/q$, and the end of the period), and evaluating there gives $q^*=0.2514976$. So frame 215 is proved present for $p<0.7485024$; at $q=0.2515$ the margin is $1.4\cdot10^{-5}$. `CentralFrames.secondMoment` tests exactly the definition of type E.
- *Lean: verified for (a) at p = 1/2 (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S052.S052_present_half`, and for every p `present_of_ratio` (conditional on the second-moment ratio) (`Maths/Statements/S052.lean`); r = 0 and r = 1 are frames 215 and 30207 (checked). **Not verified:** (a) for p ≠ 1/2; (b). Only the standard axioms; the Lean statement was read by the author.
- *Lean: (b) in window form only (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S054.S052b_window`, `s054_pi_le` (`Maths/Random/S054Window.lean`): the probability tends to 0 along the sizes with a lattice point in $[c_1,c_2]$ under explicit exponent conditions (more than $\Psi<0$). The form $\exp(L\Psi(n)+O(\log^2L))$ for all $n$ and (a) for $p\ne\frac12$ are not verified. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: verified for (a), every $p$ (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S052B.S052a`, `S052a_seq`, `S052a_window` (`Maths/Statements/S052B.lean`, `Maths/Random/S052B*.lean`): for every $0<p<1$ and every frame of type E the probability tends to $1$ along the sizes with $\Psi^{-}(n)\ge\delta$, written as the existence of lattice points $\gamma$ and $\beta\le1$ with $\Phi_1(\gamma)+\Phi_2(\beta)\ge\delta$. Limit only, no rate. The analysis needs $k\le c$, which follows from $\Phi_1(\gamma)+\Phi_2(\beta)>0$ and $\beta\le1$; the bounds $\frac34\le\gamma^{*}\le4.2$ are not needed. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: (a) in the book's form (26 December 2026)* (`Maths/Statements/S052Psi.lean`; theorems `s052_psiSet_iff`, `S052a_book`): Ψ and Ψ⁻ on the lattice, and (a) along {n : Ψ⁻(n) ≥ δ}. Not verified: (b) in the book's form (only in window form). By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: (b) in the book's form (26 December 2026)* (`Maths/Random/S052bTerms.lean`, `S052bbMoment.lean`, `Maths/Statements/S052bBook.lean`; theorems `S052b_book`, `S052b_book_bound`): along the sizes with Ψ(n) ≤ −δ the probability of a partition tends to 0, for every 0 < p < 1 and r, at every position of the lattice, with π_n ≤ exp(LΨ(n) + K log² L). With (a) in the book's form, Theorem 52 is verified as stated. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
