# The domination number of the random graph

A *dominating set* is a set $A$ of vertices such that every vertex outside $A$ has a neighbour in $A$; $\gamma(G)$ is the least size of one; $X_r$ is the number of dominating sets of size $r$.

## Sources

- B. Wieland, A. P. Godbole, *On the domination number of a random graph*, Electronic Journal of Combinatorics 8 (2001), R37. Free: [combinatorics.org](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v8i1r37). *Not read*; main result from the abstract and from the citing papers below: two-point concentration of $\gamma(G_{n,p})$ for constant $p$ (and $p\ge10\sqrt{\ln\ln n/\ln n}$), by the second moment method; also a three-point concentration for $G(\mathbb Z^+,p)$ with probability one.
- R. Glebov, A. Liebenau, T. Szabó, *On the concentration of the domination number of the random graph*, SIAM J. Discrete Math. 29 (2015). Free: [arXiv 1209.3115](https://arxiv.org/pdf/1209.3115). Read in December 2026 from the ar5iv HTML, sections 1 to 5 verbatim; the end of section 5 and section 6 only in a summary (not relied on).
- T. Bohman, L. Warnke, E. Zhu, *Two-point concentration of the domination number of random graphs*, 2024. Free: [arXiv 2401.10486](https://arxiv.org/html/2401.10486v2); [talk slides](https://mathweb.ucsd.edu/~lwarnke/DominationNumberTwoPointConcentrationTalk.pdf). Read in full in December 2026 from the arXiv HTML (v2).

## Results and techniques

**The first moment.** $E X_r=\binom nr(1-(1-p)^r)^{n-r}$: the $n-r$ vertices outside a fixed $r$-set are each undominated with probability $(1-p)^r$, independently.

**Glebov–Liebenau–Szabó.**

- Theorem 1.1: for $\ln^2n/\sqrt n\ll p<1$ there is $\hat r(n,p)$ with $\gamma\in\{\lfloor\hat r\rfloor+1,\lfloor\hat r\rfloor+2\}$ a.a.s. The constant-$p$ case is taken from Wieland–Godbole.
- In the sparse case, $\hat r=\min\{r:E X_r\ge1/d\}-1$ with $d=np$, and $\hat r=\log_q\big((d/\ln^2d)(1+o(1))\big)$ with $q=1/(1-p)$ (Lemma 2.4). In the dense case, $\hat r=\log_q(n\ln q/\ln^2n)$.
- Lemma 2.2: one more vertex multiplies the expectation by about $\exp(\ln^2d)$, $E X_{r+\alpha}/E X_r=\exp((1+o(1))\alpha\ln^2d)$. The upper bound is therefore proved two steps above $\hat r$, where $E X_r$ is already very large, and the level $\hat r+1$ is not decided.
- Second moment (Section 3): $E(I_AI_B)\le(1-2(1-p)^r+(1-p)^{2r-s})^{n-2r+s}$ for $|A\cap B|=s$, summed over $s$ with $\binom rs\binom{n-r}{r-s}$. The $s=0$ term is $(1+o(1))(EX_r)^2$, and $\sum_{s\ge1}f(s)\le3f(1)$ with $f(1)/(EX_r)^2\to0$ (eqs. (3) to (5)). Ranges of $s$ (small, middle, up to $0.9r$, and the rest) are handled by concavity arguments (eq. (11)). The method breaks down near $p=n^{-1/2}\mathrm{polylog}\,n$.
- Section 4: Talagrand's inequality for $n-\gamma$, so $\gamma$ is concentrated on an interval of length $O(\sqrt n)$ for all $p$.
- Theorem 1.4: non-concentration for sparse $p$, by perturbing $p$ ("convex properties preserved under small edge perturbations") and a "crucial edge" argument.

**Bohman–Warnke–Zhu.**

- Theorem 1: two-point concentration $\gamma\in\{\hat r,\hat r+1\}$ for $(\log n)^3n^{-2/3}\le p\le1$, with $\hat r=\min\{r:EX_r\ge1/(np)\}$ (eq. (25)). The proof covers $(\log n)^3n^{-2/3}\le p\le(\log n)^{-2}$, and larger $p$ comes from the earlier papers. This refutes a conjecture of Glebov–Liebenau–Szabó.
- *Why the plain second moment fails for sparse $p$* (Section 1.2). The usual bound (eq. (32)) uses only that both sets dominate the vertices outside $A\cup B$. The exact form (eq. (33)) is $\rho(s)=P(\text{both dominate }[n]\setminus(A\cup B))\cdot P(A,B\text{ dominate each other})$. The dropped factor is about $e^{-2(r-s)(1-p)^r}$, which is not $1+o(1)$ when $p$ is small.
- The fix (eq. (35)) is $\rho(s)\le(1+o(1))(1-2(1-p)^r+(1-p)^{2r-s})^{n-r}$: exponent $n-r$ instead of $n-2r+s$.
- *A Janson-type inequality* (Theorem 2, Section 2). For the number $X$ of isolated vertices in $G_{N,N,p}$, with $\mu=2N(1-p)^N$ and $\Delta=2N^2(1-p)^{2N-1}$:
  $$e^{-\mu+\mu^2/(2N)}\le P(X=0)\le e^{-\mu+\Delta p\log(1+\mu/(\Delta p))}.$$
  The proof writes $X=I_v+X_v-Y_v$ with $X_v$ ignoring the edges at $v$ (eq. (12)), and uses FKG and a differential inequality for the Laplace transform (eqs. (13) to (21)). It is applied to "$A$ and $B$ dominate each other" with $V_1=A\setminus B$ and $V_2=B\setminus A$ (eqs. (43) to (46)), giving Lemma 3: $P(A,B\text{ dominate each other})\le(1+o(1))(1-2(1-p)^r)^{r-s}$.
- Variance split (eqs. (29) to (31)) at $r_0=\lfloor r^2\log(np)/n\rfloor$. Below $r_0$, asymptotic independence (Lemma 4, eq. (47)): $\rho(s)/\tau^2\le(1+o(1))\exp\{(1+o(1))n[(1-p)^{2r-s}-(1-p)^{2r}]\}$. Above $r_0$, a counting bound (Lemma 5, eq. (49)): $\binom nr\binom rs\binom{n-r}{r-s}/\binom nr^2\le(e^2r^2/(sn))^s$, in three ranges of $s$.
- *Non-concentration by a discrete derivative* (Lemma 6, Section 4). Suppose that for every $q$ in a grid in $[p,2p]$ with spacing $\Delta=2.2\varepsilon\sqrt p/n$ the domination number lay in an interval of length $\ell$ with probability $1-\varepsilon$. A coupling of $G_{n,p}$ and $G_{n,q}$ with $P(G_{n,p}=G_{n,q})\ge1-n|p-q|/\sqrt{4q(1-q)}$ (Lemma 8, by Pinsker) chains these intervals across $[p,2p]$, while $\gamma$ changes by $(1+o(1))\log(np)/(2p)$ over the range (Lemma 7), a contradiction. Open questions in Section 5.

## What transfers (our reading)

- **At $p=\frac12$ the plain second moment is enough.** The correction factor $e^{2(r-s)(1-p)^r}$ is $1+o(1)$ when $p$ is constant and $r\approx\log n$. That is why the bounds of [Theorems 207](../thesis/statements/207-the-type-t-in-random-frames.md) and [222](../thesis/statements/222-the-smallest-open-type-is-realised.md), which drop the conditions at the points of $S\cup S'$, cost nothing. The Janson refinement is not needed for our second moments at $p=\frac12$. It would be needed for other $p$ near $0$.
- **Neighbouring scales.** For our 3-types the e0 points are the points that miss the set $W$ of colour 1, and in the open types they number about $\theta\log n$. So $|W|\approx\log n-\log\log n-\log\theta$. The domination number sits at $\log n-2\log\log n$, where no vertex is left undominated; that corresponds to types with no e0 point at all.
- **The overlap ranges.** The split of the variance by $s=|A\cap B|$ into small, middle and large overlaps, with the large ones controlled by the first moment, is the structure of our second moments ($i\le i_0$ and $i>i_0$).
- **Non-convergence.** Lemma 6 shows non-concentration by coupling nearby values of $p$. Our oscillation results (Theorems 213 and 214, Corollary 74) vary $n$ at $p=\frac12$ instead. An analogue in $n$ (coupling $\mathcal G_n$ with $\mathcal G_{n+1}$ by deleting a point) might give non-convergence for whole families of 3-types without explicit second moments along chosen sizes. Not tried.
