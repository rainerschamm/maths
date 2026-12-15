# Theorem 75: An isolated pair with an independent exception

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

[Theorem 69](069-isolated-pair.md) treats two clusters without arrows between them whose common set of exceptions is cut off from them twice; each point of that set then costs a power of $n$. Here the set of exceptions is cut off only once, so it can have about $\log_{1/q}L$ points. But it has to be independent and to receive an arrow from every point of the pair, and that costs a power of $L$, which is enough because the pair alone already has probability $O(1/L)$ ([Theorem 7](007-k9-absent.md)).

**Theorem 75.** Let $\mathcal F$ have distinct non-central points $r,q',t$ such that

- there are no arrows between $r$ and $q'$, in either direction;
- $N_r\subseteq\{q',t\}$ and $N_{q'}\subseteq\{r,t\}$;
- $t$ has no loop and no arrow to $q'$;
- $r$ and $q'$ have arrows to $t$.

Then for every fixed $0<p<1$ the probability of an $\mathcal F$-partition is $O(L^{-1-\eta})$ for a constant $\eta=\eta(q)>0$.

**Frame 15799** has the absent arrows 14, 23, 32, 43, 44. With $r=y_2$, $q'=y_3$, $t=y_4$: there are no arrows between $y_2$ and $y_3$; $N_{y_2}=\{y_3\}$ and $N_{y_3}=\{y_2,y_4\}$; $y_4$ has no loop and no arrow to $y_3$; and $y_2\to y_4$, $y_3\to y_4$ are present.

### Proof

We use the notation and the two facts of [Theorem 7](007-k9-absent.md): $\pi(k;u)=u^{k}e^{-u}/k!$, $u_k=nq^{k}$, $\varphi(r)=r-1-\ln r$, and

$$
\pi(k;rk)\le\frac{e^{-k\varphi(r)}}{\sqrt{2\pi k}}\le\frac1{\sqrt{2\pi k}}\qquad(k\ge1,\ r>0). \tag{1}
$$

**What a partition needs.** Let $R,Q,T$ be the clusters of $r,q',t$, with $k_1,k_2,j\ge1$ points, and let $a=n-k_1-k_2-j$ be the number of the other points. In a partition:

- (i) there are no arrows between $R$ and $Q$;
- (ii) $T$ is independent and no point of $T$ sends an arrow into $Q$;
- (iii) each of the $a$ other points sends an arrow into $R$ and into $Q$ (their images are not in $N_r\cup N_{q'}$);
- (iv) every point of $R\cup Q$ sends an arrow into $T$.

These concern disjoint sets of arrows. So the expected number of such triples is $\sum M\Phi$ with

$$
M=\frac{n!}{a!\,k_1!\,k_2!\,j!},\qquad\Phi=q^{2k_1k_2}\cdot q^{j^{2}+jk_2}\cdot(1-q^{k_1})^{a}(1-q^{k_2})^{a}\cdot(1-q^{j})^{k_1+k_2}.
$$

**Large $T$.** The expected number of independent sets with more than $2L$ points is at most $\sum_{j>2L}\binom njq^{j^{2}}\le\sum_{j>2L}(nq^{j})^{j}\le2n^{-2L}$. So the probability of a partition in which $T$ has more than $2L$ points is at most $2n^{-2L}$, and the probability of one with $|T|\le2L$ is at most the sum of $M\Phi$ over the triples of sizes with $j\le2L$. From here on $j\le2L$; there are at most $n^{2L+1}$ such sets $T$ (of all sizes together).

**Cases A, B, C: the pair is not of the typical size.** In these cases bound the factors of (ii) and (iv) by $1$. What remains is the expression for $K_9$ in the proof of [Theorem 7](007-k9-absent.md), on the $n-j$ points outside $T$, and the estimates there apply with the following changes. Throughout, $n$ is so large that $18L\le\frac12\sqrt n$.

- *B: $\min(k_1,k_2)\le L/2$.* As there, for fixed $T$ the sum is at most $L\,n^{L/2}e^{-\frac p2\sqrt n}$ (now $N=n-k_1-j\ge n/2$). With the choices of $T$: at most $L\,n^{3L}e^{-\frac p2\sqrt n}$.
- *A: both larger than $L/2$, and $\max(k_1,k_2)>n/4$.* Then $q^{2k_1k_2}\le n^{-n/4}$, and there are at most $4^{n}$ triples of sets: at most $4^{n}n^{-n/4}$.
- *C: both in $(L/2,n/4]$, and $\max(k_1,k_2)>8L$.* Let $s$ be the smaller and $t'$ the larger of $k_1,k_2$; $a\ge n/3$. If $s\le3L/4$, the term for the pair is at most $n^{3L/4}e^{-n^{1/4}/3}$. If $s>3L/4$, it is at most $q^{2st'-L(s+t')}\le q^{(12-\frac{35}4)L^{2}}=n^{-13L/4}$. With at most $n^{2}$ pairs of sizes and the choices of $T$: at most $n^{2L+3}\big(n^{3L/4}e^{-n^{1/4}/3}+n^{-13L/4}\big)$.

All three tend to $0$ faster than any power of $1/n$.

**Case D: both $k_1,k_2$ in $(L/2,8L]$, and $j\le2L$.** Here $a\ge n-18L$ and $q^{k_i}<n^{-1/2}$, so $a\,q^{k_i}\ge u_{k_i}-\frac12$. With $M\le n^{k_1+k_2+j}/(k_1!k_2!j!)$, $n^{k_1+k_2}q^{2k_1k_2}=u_{k_1}^{k_2}u_{k_2}^{k_1}$ and $n^{j}q^{jk_2}=u_{k_2}^{\,j}$,

$$
M\Phi\le e\cdot\frac{u_{k_1}^{k_2}e^{-u_{k_1}}}{k_2!}\cdot\frac{u_{k_2}^{k_1+j}e^{-u_{k_2}}}{k_1!\,j!}\cdot q^{j^{2}}(1-q^{j})^{k_1+k_2}=e\cdot\pi(k_2;u_{k_1})\cdot\pi(k_1+j;u_{k_2})\cdot W_j, \tag{2}
$$

$$
W_j=\binom{k_1+j}{j}\,q^{j^{2}}\,(1-q^{j})^{k_1+k_2}.
$$

So the set $T$ changes the term for $K_9$ in two ways: the second Poisson probability is taken at $k_1+j$ instead of $k_1$ (the points that send no arrow into $Q$ are those of $R$ and of $T$), and there is the weight $W_j$.

*The weight.* Put $J_1=\frac12\log_{1/q}L$ and $J_2=\varepsilon L$ with $\varepsilon=\min\big(\frac1{100},\frac1{20}\ln\frac1q\big)$; let $n$ be so large that $J_1<J_2$ (for $q$ close to $1$ this needs a very large $n$).

- For $j\le J_2$: let $y=(k_1+k_2)\,q^{j}$ and $\rho=\frac{k_1+j}{k_1+k_2}$. Since $k_1\le8L$, $k_2>L/2$ and $j\le L/100$, $\rho\le0.95$. With $\binom{k_1+j}j\le\big(\frac{e(k_1+j)}j\big)^{j}$ and $(1-q^{j})^{k_1+k_2}\le e^{-y}$,
  $$
  W_j\le\Big(\frac{\rho\,e\,y}{j}\Big)^{j}e^{-y}\le\rho^{\,j}\le0.95^{\,j},
  $$
  because $y^{j}e^{-y}\le(j/e)^{j}$ for all $y>0$.
- For $j\le J_1$ more is true: then $y\ge L\,q^{J_1}=\sqrt L\ge j$, and $y^{j}e^{-y}$ decreases for $y\ge j$, so $W_j\le(e\sqrt L)^{j}e^{-\sqrt L}\le e^{-\sqrt L/2}$ for large $n$.
- For $J_2<j\le2L$: $W_j\le2^{10L}q^{\varepsilon^{2}L^{2}}$.

Hence, for all $k_1,k_2$ of case D,

$$
\sum_{j=1}^{2L}W_j\le J_1e^{-\sqrt L/2}+20\cdot0.95^{\,J_1}+2L\,2^{10L}q^{\varepsilon^{2}L^{2}}\le21\,L^{-2\eta}=:\varepsilon_n,\qquad\eta=\frac{\ln(1/0.95)}{4\ln(1/q)},
$$

for large $n$.

*The diagonal $k_1=k_2=k$.* As in Fact 1 of Theorem 7, at most two values of $k>L/2$ have $u_k/k$ in $(q,1/q)$. For those, (1) gives $\pi(k;u_k)\le1/\sqrt{\pi L}$ and $\pi(k+j;u_k)\le1/\sqrt{\pi L}$. For all other $k$, $\pi(k;u_k)\le e^{-\delta L/2}$ with $\delta=\min(\varphi(q),\varphi(1/q))$, and $\pi(k+j;u_k)\le1$. So by (2) the diagonal contributes at most

$$
e\,\Big(\frac2{\pi L}+8L\,e^{-\delta L/2}\Big)\,\varepsilon_n .
$$

*Off the diagonal, $k_1\ne k_2$, and $j\le J_2$.* Write $u_{k_1}=r'k_2$ and $u_{k_2}=r''(k_1+j)$. As in Fact 2 of Theorem 7 (with $L\ge4/\ln\frac1q$, so that $q^{-1}e^{-2/L}\ge q^{-1/2}$):

- if $k_1<k_2$ and $d=k_2-k_1$, then $\dfrac{r'}{r''}=q^{-d}\,\dfrac{k_1+j}{k_2}\ge\dfrac{q^{-d}}{1+d/k_1}\ge\big(q^{-1}e^{-2/L}\big)^{d}\ge q^{-1/2}$;
- if $k_1>k_2$ and $d=k_1-k_2$, then $\dfrac{r''}{r'}=\dfrac{q^{-d}}{1+(d+j)/k_2}\ge\big(q^{-1}e^{-2/L}\big)^{d}e^{-2j/L}\ge q^{-1/2}\,q^{1/10}=q^{-2/5}$, because $2j/L\le2\varepsilon\le\frac1{10}\ln\frac1q$.

In both cases $r'$ and $r''$ cannot both lie in $(q^{1/5},q^{-1/5})$. With $\delta''=\min(\varphi(q^{1/5}),\varphi(q^{-1/5}))>0$, one of the two Poisson probabilities in (2) is at most $e^{-\delta''L/2}$ by (1), and the other and $W_j$ are at most $1$. There are at most $64L^{2}J_2$ such terms. The terms with $j>J_2$ are at most $e\cdot2^{10L}q^{\varepsilon^{2}L^{2}}$ each.

**Conclusion.** The diagonal of case D dominates, and the probability of a partition is at most

$$
\frac{2e}{\pi L}\,\varepsilon_n\,(1+o(1))=O\big(L^{-1-2\eta}\big).
$$

**Q.E.D.**

## Remarks and checks

- **The exact count.** For $p=\tfrac12$ the exact expected number of triples is about $0.1/L^{2}$ at its largest (`scripts/frame15799_expected.py`; the table is in [five-point-frames.md](../five-point-frames.md)). The bound of the theorem is $O(L^{-1.04})$: the estimate $W_j\le0.95^{\,j}$ is crude, since for typical sizes $\rho\approx\frac12$ and then $\sum_jW_j$ is about $(\log L)/L$.
- **Which frames.** `CentralFrames.cutOff` returns 6 for this theorem. Among the frames with at most five points it applies to 15799 and to two frames that are absent already by the sparse-frame theorem (6121 and 15783); it applies to no frame that is proved present (a unit test).
- **Compared with Theorem 69.** There both $r$ and $q'$ must be without a host, because the proof needs the clusters to be large. Here nothing of the kind is assumed: the sum is over all sizes.
- **Why the exception set must be independent.** If $t$ had a loop, the factor $q^{j^{2}}$ would be missing, $T$ could have about $L$ points, and the weight would be exponentially large. That is the situation of frames 40699 and 46973, which are present ([Theorem 79](079-mutual-pair-frames-present.md)).

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for every $p$, at every $n$; the proof gives $O(L^{-1-2\eta})$, slightly more than stated.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S075`, `S075_chi`, `S075_frames` (`Maths/Statements/S075.lean`, `Maths/Random/S075*.lean`), for every 0 < p < 1, the limit only, by a route other than cases A–D (a large-T step and a trace-style sum); no central point needed; frames 15799, 6121, 15783. **Not verified:** the rate, cases A–D themselves. No error found. Only the standard axioms; the Lean statement was read by the author.
