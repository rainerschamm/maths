# Lemma 162: No set of points is missed by many more points than expected

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for frames with seven and more points (Corollary 165). [Index and notation](README.md).*

The presence proofs from Theorem 104 on give lower bounds for the sizes of their clusters, because that is what a partition needs. [Lemma 81](081-adding-complete-points.md) needs upper bounds. Most of the clusters whose size is not chosen are sets of the form "the points that send no arrow into $X$" or "the points that receive no arrow from $X$", or parts of such sets, where $X$ is another cluster. This lemma bounds all such sets at once, so that no conditioning on the configuration is needed.

## Statement

For a set $X$ of points of the random frame $\mathcal G$ let $Z(X)$ be the set of points that send no arrow into $X$ (as in [Lemma 38](038-set-equations.md)) and $Z^{\leftarrow}(X)$ the set of points that receive no arrow from $X$. $q=1-p$, $L=\log_{1/q}n$.

**Lemma 162.** With probability tending to $1$, for every non-empty set $X$ of points, with $j=\min(|X|,\lceil L\rceil)$:

$$
|Z(X)|\le2nq^{j}+L^{3}\qquad\text{and}\qquad|Z^{\leftarrow}(X)|\le2nq^{j}+L^{3}.
$$

In particular, if $|X|\ge j_n$ with $j_n\to\infty$, then $|Z(X)|$ and $|Z^{\leftarrow}(X)|$ are at most $2nq^{\min(j_n,L)}+L^{3}=o(n)$, uniformly in $X$.

## Proof

Let $1\le j\le\lceil L\rceil$ and fix a set $X$ of $j$ points. A point $u$ (in $X$ or not) sends no arrow into $X$ with probability $q^{j}$, and for different $u$ these events concern different arrows. So $|Z(X)|$ is binomial with $n$ trials and mean $\mu=nq^{j}$. By Bernstein's form of Chernoff's bound, $P(B\ge\mu+t)\le\exp\big(-t^{2}/(2\mu+\tfrac23t)\big)$ for a binomial variable $B$ with mean $\mu$. With $t=\mu+L^{3}$ we have $2\mu+\frac23t\le\frac83t$, so

$$
P\big(|Z(X)|\ge2nq^{j}+L^{3}\big)\le e^{-3t/8}\le e^{-3L^{3}/8}.
$$

There are at most $n^{j}\le n^{L+1}=e^{L(L+1)\ln(1/q)}$ sets of $j$ points and at most $L+1$ values of $j$. So the probability that some set of at most $\lceil L\rceil$ points violates the bound is at most $(L+1)\exp\big(L(L+1)\ln(1/q)-\tfrac38L^{3}\big)\to0$.

A set $X$ of more than $\lceil L\rceil$ points contains a set $X'$ of exactly $\lceil L\rceil$ points, and $Z(X)\subseteq Z(X')$; so the bound for $X'$ gives the bound for $X$, with $j=\lceil L\rceil$.

For $Z^{\leftarrow}$ the same proof applies: a point $u$ receives no arrow from $X$ with probability $q^{j}$, and for different $u$ these are different arrows. **Q.E.D.**

## Remarks and checks

- **How it is used.** In Corollary 165 a cluster $P$ of a constructed partition is said to be *controlled by* a set $X$ if $P\subseteq Z(X)$ or $P\subseteq Z^{\leftarrow}(X)$. Then $|P|\le2nq^{\min(|X|,L)}+L^{3}$ on the event of the lemma, whatever the configuration is.
- **The constant $2$ and the term $L^{3}$** are not sharp; any bound that is $o(n)$ for $|X|\to\infty$ would do. For $p=\frac12$ and $|X|=\lfloor\theta L\rfloor$ with $0<\theta\le1$ the bound is $4n^{1-\theta}+L^{3}$; for $|X|=y$ with $2^{-y}\le L^{-2}$ it is $2n/L^{2}+L^{3}$.
- **Theorem 143 has its own version** of this bound, (E2) of its event $\mathcal E$: $|Z(Y')|\le2nq^{r}$ for all sets $Y'$ of $r$ points.
- Not reviewed by a person. Written by an AI session in December 2026; to be checked by a separate session before it is numbered.

- Checked by a second AI session, not reviewed by a person. Correct: $|Z(X)|$ is exactly binomial, the Bernstein step and the union bound hold, and monotonicity handles larger sets.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S162` (`Maths/Statements/S162.lean`), for every 0 < p < 1. No error found. Only the standard axioms; the Lean statement was read by the author.
