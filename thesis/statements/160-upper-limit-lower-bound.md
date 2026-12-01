# Corollary 160: The six frames of Corollary 94: the upper limit is at least 0.0825

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

[Theorem 93](093-mutual-pair-with-anchor.md) gives a lower bound $c_*>0$ for the upper limit, with a constant that is not computed. Its second moment is already sharp: $E[W^{2}]\le E[W]+(1+o(1))E[W]^{2}+o(1)E[W]$. What is lost is in step 1, which uses crude local limit bounds and a window of only $\sqrt q$ sizes for $T$. With the window widened and step 1 done to the constant, the lower bound becomes $\lambda^{*}/(1+\lambda^{*})$, close to the upper bound $\lambda^{*}$ of [Theorem 159](159-upper-limit-below-one.md).

## Statement

Notation of Theorem 159: $p_\mu(k)=e^{-\mu}\mu^{k}/k!$, $\lambda(a)=\varphi(a)^{2}\Phi(a)$, $\lambda^{*}=\max_a\lambda(a)=0.08989$ at $a^{*}=0.3067$.

**Corollary 160.** Let $p=\tfrac12$ and let $\mathcal F$ satisfy (P1) to (P3) of Theorem 93. Fix $a\in[0,1]$ and let $n_q=\lceil2^{q+1}(q+a\sqrt q)\rceil$. Then

$$
\liminf_{q\to\infty}P(\mathcal G_{n_q}\text{ has an }\mathcal F\text{-partition})\ \ge\ \frac{\lambda(a)}{1+\lambda(a)} .
$$

With $a=a^{*}$: $\limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})\ge\lambda^{*}/(1+\lambda^{*})=0.0825$. For the six classes of [Corollary 94](094-no-limit-below-one.md), with Theorem 159,

$$
0.0825\ \le\ \limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})\ \le\ 0.0899 ,
$$

and more precisely, at the sizes $n_q$ with parameter $a\in[0,1]$, the probability has its limit points in $\big[\lambda(a)/(1+\lambda(a)),\ \lambda(a)\big]$.

(For the sixteen classes of Theorem 93 the corollary is a lower bound only; for the five of them that are open it says that they are not absent, which Theorem 93 already says.)

## Proof

Let $A\ge1$ be fixed. We follow the proof of Theorem 93 at $n=n_q$, with these changes.

**Sizes.** Put $\mu=n2^{-q-1}$ (this is $\rho$ of Theorem 93), so $\mu=q+a\sqrt q+O(2^{-q})$ and $\varsigma=2\mu\in[2q,2.1q]$ for large $q$; $r=q+1$; and replace $t_0$ and $I$ by

$$
t_0=q+\lceil\log_2q\rceil+\lceil\log_2\log_2q\rceil,\qquad I_A=\{t_0,\dots,t_0+\lfloor A\sqrt q\rfloor\},\qquad M=t_0+\lfloor A\sqrt q\rfloor .
$$

Then, as in Theorem 93: $L=q+\log_2\varsigma$; all of $q$, $r$, $t\in I_A$ lie between $L-\log_2L-2$ and $M\le L+2A\sqrt L$; $n2^{-q},n2^{-r},n2^{-t}\le3L$; $t\le1.1L$; and $\nu_t=n2^{-t}\le\varsigma2^{-\log_2q-\log_2\log_2q}\le2.1/\log_2q\to0$ for $t\in I_A$.

**Step 1, to the constant.** The configurations and $H_\omega$ are those of Theorem 93 with $|T|\in I_A$. Now $n\frac{(n-1)!}{(n-1-s)!}\ge n^{s+1}(1-s^{2}/n)$, and $(1-x)^{m}\ge e^{-mx-mx^{2}}$ for $0\le x\le\frac12$ with $mx^{2}\le n(3L/n)^{2}\to0$ here, and $(1-2^{-r})^{n-q}\ge(1-2^{-r})^{n}$, $(1-2^{-q})^{n-r-t}\ge(1-2^{-q})^{n}$. So the formula for $\pi_t$ and the computation of step 1 there give, with the thinning identity of Theorem 159 ($r=q+1$, so $u_r=\mu$),

$$
N_t\pi_t\ \ge\ (1-o(1))\,\mu\,p_\mu(q)\,p_\mu(q+1)\,p_\mu(t)\,e^{-\nu_t},\qquad
E[W]\ \ge\ (1-o(1))\,\mu\,p_\mu(q)\,p_\mu(q+1)\,P(Y\in I_A),
$$

$Y$ Poisson with mean $\mu$. By the local limit theorem for the Poisson distribution ($\sqrt\mu\,p_\mu(k)-\varphi((k-\mu)/\sqrt\mu)\to0$ uniformly in $k$; it follows from Stirling's formula with remainder), $\mu p_\mu(q)p_\mu(q+1)\to\varphi(a)^{2}$. By the central limit theorem, and because $t_0-q=o(\sqrt q)$, $P(Y\in I_A)\to P(-a\le Z\le A-a)=\Phi(a)-\Phi(a-A)$. So

$$
\liminf_{q\to\infty}E[W]\ \ge\ \lambda_A(a):=\varphi(a)^{2}\big(\Phi(a)-\Phi(a-A)\big).
$$

Also $E[W]\le\frac1{2\pi}+o(1)$ by (5) of Theorem 159 (the sum over $t$ is at most $1$), so $E[W]$ is bounded.

**Step 2.** The inequality (1) of Theorem 93, $E[W^{2}]\le E[W]+(1+o(1))E[W]^{2}+o(1)E[W]$, holds with the same proof. The window enters that proof only through the facts listed under *Sizes* and through $M$; the places where $M$ is used change as follows.

- *Far pairs, first alternative of [Lemma 80](080-coinciding-arrows-mutual-pair.md).* $2^{\frac34M}\le n^{3/4}2^{\frac32A\sqrt L}$ instead of $8n^{3/4}2^{\frac34\sqrt L}$; the factor per cell becomes $32M^{2}2^{2A\sqrt L}n^{-1/4}=n^{-1/4+o(1)}$, and with a large overlap ($a>L/3$) still $e^{C_4L}(n^{-1/4+o(1)})^{a}\le n^{-L/20}$.
- *Far pairs, second alternative.* $2^{M}/n\le2^{2A\sqrt L}$; then $(4M^{2}2^{2A\sqrt L})^{3M}2^{-M^{2}/8}e^{C_4L}=2^{-M^{2}/8+O(L^{3/2})}\le n^{-L/9}$.
- *Bound (3) for one far pair* (from Theorem 79): it uses only $n2^{-|X|}\le3L$ for all sets and the at most $6M+2$ points of $\mathcal U\cup\mathcal U'\cup\{v,v'\}$; unchanged.
- *Near pairs.* $1\le m<r-\frac34M=\frac q4-\frac34(\log_2q+\log_2\log_2q+A\sqrt q)+O(1)<L/4$; $(t+1)\varsigma+\varsigma^{2}\le13L^{2}$ as $t\le1.1L$; $8^{m}<n^{3/4}$ and $3M4^{m}\le n$ as $m<L/4$. Unchanged otherwise.
- *Swapped pairs.* $|R'|=r>q$ and $m'<r-\frac34M<L/4$; unchanged otherwise.
- *The sum over $v'$ and the passage to a partition:* $|\mathcal U|\le3M<5L$, $(5M+2)$ points, $n2^{-(r+q)}=o(1)$; unchanged.

**Conclusion.** As in Theorem 93, $P(\text{partition})\ge P(W>0)-P(\neg E_*)\ge\frac{E[W]^{2}}{E[W^{2}]}-o(1)$, and by (1) this is at least $\frac{E[W]}{1+E[W]}-o(1)$. As $x/(1+x)$ increases, the lower limit at the sizes $n_q$ is at least $\lambda_A(a)/(1+\lambda_A(a))$, for every $A$. Letting $A\to\infty$, $\lambda_A(a)\to\lambda(a)$. The upper bound $\lambda(a)$ at these sizes is part 3 of Theorem 159 (the six classes). **Q.E.D.**

## Remarks

- **How fully this is written out.** Step 1 is written out; step 2 is Theorem 93's step 2 with the window $\sqrt q$ replaced by $A\sqrt q$, and the list above names every place where the window or $M$ enters. A referee should carry the near and swapped pairs through with $M\le L+2A\sqrt L$; the claim is that every bound there uses $M$ only through $M-L=O(\sqrt L)$, that is, through factors $2^{O(\sqrt L)}=n^{o(1)}$, or through $m<L/4$.
- **The gap** (closed since by [Theorem 161](161-poisson-limit.md): the upper limit is $1-e^{-\lambda^*}=0.0860$, and for all sixteen classes with (P1) to (P3) the lower bound improves to $1-e^{-\lambda(a)}$). Lower $\lambda^{*}/(1+\lambda^{*})=0.0825$, upper $\lambda^{*}=0.0899$; the Poisson value $1-e^{-\lambda^{*}}=0.0860$ lies between (remark in Theorem 159). Closing the gap needs the factorial moments $E[(W)_k]\to\lambda^{k}$ for all $k$, that is, the far/near/swapped analysis of Theorem 93 for $k$-tuples; Bonferroni with $k=2,3$ would already narrow it.
- **Not numerically tested** beyond the expected numbers of Theorem 159; at the sizes in question ($L$ in the hundreds before the asymptotics take hold) no simulation is possible.
- **Precisions from the check.** Lemma 80 has no lower bound on the sizes as a hypothesis, and the large-overlap argument of Theorem 93 uses only the unchanged lower bound $L-\log_2L-2$ on the sizes; this is why the wider window leaves step 2 valid. Raising $t_0$ by $\lceil\log_2\log_2q\rceil$ is not needed for the limit but harmless. The boundedness of $E[W]$ is not needed in the conclusion: Paley–Zygmund gives $E[W]^2/E[W^2]\ge(1-o(1))E[W]/(1+E[W])$ in any case.
- Checked by a second AI session, not reviewed by a person. It redid step 1 to the constant and went through every place of Theorem 93's step 2 (and of what it inherits from Theorem 79 and Lemma 80) where $M$ or the window enters: Lemma 80, the factors $2^{3M/4}/n$ and $2^M/n$, the bounds on $a$, $m$, $m'$, $t$, $|\mathcal U|$, the dropped requirements, the far pairs and the large overlap, and the step with $R'=R$; the list in the proof is complete, and no weaker fallback is needed.
