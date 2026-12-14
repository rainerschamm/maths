# Lemma 87: Clusters on a cycle of absent arrows

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Write $\omega=\ln(1/q)$. Let $r\ge1$ and $c_0>0$ be fixed. Let

$$
K=\big\lfloor L-\log_{1/q}L\big\rfloor ,
$$

and let $A$ be an integer with $0\le A\le c_0\log_{1/q}L$. Let $\rho_1,\dots,\rho_r\in(0,1]$ be fixed *weights* (in the basic case all are $1$). For integers $k_1,\dots,k_r\ge1$ put $k_{r+1}=k_1$ and

$$
T(k_1,\dots,k_r)=\prod_{i=1}^{r}\frac{n^{k_i}}{k_i!}\,e^{-\rho_inq^{k_i}}\cdot q^{\,k_1k_2+k_2k_3+\dots+k_rk_{r+1}} .
$$

(For $r=1$ the last factor is $q^{k_1^{2}}$, and for $r=2$ it is $q^{2k_1k_2}$.)

**Lemma 87.** Let $a_0=\lceil 2+4/\omega\rceil$, let $s$ be the least integer with $q^{s}\le\min_i\rho_i$, and $a_1=a_0+s$. There is $n_0=n_0(q,r,c_0,\rho)$ such that for $n\ge n_0$

$$
\sum_{k_1,\dots,k_r\ge K-A}T(k_1,\dots,k_r)\ \le\ \Big(\big(a_1(2/q)^{a_1}+2\big)\,L^{2c_0a_1}\Big)^{r}\ \prod_{i=1}^{r}\rho_i^{-K}.
$$

For weights $1$ the last product is $1$. In general $\rho_i^{-K}\le n^{\log_{1/q}(1/\rho_i)}$.

*What it says.* Up to a bounded factor for the sizes that matter, $T$ bounds the expected number of families of disjoint sets $P_1,\dots,P_r$ of sizes $k_1,\dots,k_r$ such that every point outside sends an arrow into each $P_i$, and no arrow goes from $P_i$ to $P_{i+1}$ (for $r=1$: no arrow inside $P_1$; for $r=2$: no arrow between $P_1$ and $P_2$ in either direction). Each set can be chosen in about $n^{k}/k!\approx q^{-k^{2}}$ ways when $k\approx L$, and the absent arrows cost $q^{k_ik_{i+1}}\approx q^{k^{2}}$ per set. The two cancel to leading order, and the lemma says that what is left is at most a power of $\log n$, with no restriction on the sizes from above. A weight $\rho_i<1$ means that only a part of that forcing is available (the rest is used up in [Theorem 90](090-criterion-with-leaves.md) by a cluster that hangs on $P_i$); it costs the factor $\rho_i^{-K}$, a power of $n$.

*Proof.* Let $n$ be large; in particular $K-A\ge1$ and $K\ge L/2$.

*The quantities $\Lambda$ and $\mu$.* Put $\Lambda=nq^{K}$ and $\mu=\Lambda/K$. From $L-\log_{1/q}L-1<K\le L-\log_{1/q}L$ we get $L\le\Lambda<L/q$. As $L/2\le K\le L$,

$$
1\le\mu\le 2/q .
$$

*One factor.* Write $k=K+a$ with an integer $a\ge-A$. Then $k!\ge K!\,K^{a}$: for $a\ge0$ because $k!=K!\prod_{j=1}^{a}(K+j)$, and for $a<0$ because $K!=k!\prod_{j=0}^{|a|-1}(K-j)\le k!\,K^{|a|}$. So

$$
\frac{n^{k}}{k!}\le\frac{n^{K}}{K!}\Big(\frac nK\Big)^{a},\qquad e^{-\rho nq^{k}}=e^{-\rho\Lambda q^{a}} .
$$

*The product.* With $k_i=K+a_i$,

$$
\sum_{i=1}^{r}k_ik_{i+1}=rK^{2}+2K\sum_ia_i+\sum_ia_ia_{i+1} .
$$

Hence

$$
T\le\Big(\frac{n^{K}q^{K^{2}}}{K!}\Big)^{r}\ \prod_{i=1}^{r}\Big(\frac{nq^{2K}}{K}\Big)^{a_i}e^{-\rho_i\Lambda q^{a_i}}\ \cdot q^{\sum_ia_ia_{i+1}} .
$$

Now $n^{K}q^{K^{2}}=\Lambda^{K}$ and $K!\ge(K/e)^{K}$, so the first factor is at most $e^{rK(1+\ln\mu)}$. And $nq^{2K}/K=\mu q^{K}$. So the logarithm of the bound, without the last factor, is the sum over $i$ of

$$
K(1+\ln\mu)+a_i\ln\mu-a_iK\omega-K\rho_i\mu q^{a_i} .
$$

Put $x_i=\rho_i\mu q^{a_i}$, so that $\ln x_i=\ln\rho_i+\ln\mu-a_i\omega$ and $-a_iK\omega=K(\ln x_i-\ln\mu-\ln\rho_i)$. The expression becomes

$$
K\,(1+\ln x_i-x_i)-K\ln\rho_i+a_i\ln\mu=-K\chi(x_i)+K\ln(1/\rho_i)+a_i\ln\mu,\qquad \chi(x)=x-1-\ln x\ \ge0 .
$$

*The last factor.* We claim $-a_ia_{i+1}\le A\,(|a_i|+|a_{i+1}|)$. If $a_i$ and $a_{i+1}$ have the same sign or one is $0$, the left side is at most $0$. Otherwise one of them is negative, so its absolute value is at most $A$, and $-a_ia_{i+1}=|a_i||a_{i+1}|\le A\max(|a_i|,|a_{i+1}|)$. Each index occurs in two of the $r$ products (for $r=1$ in the one product $a_1^{2}$, which is not negative), so

$$
q^{\sum_ia_ia_{i+1}}=e^{-\omega\sum_ia_ia_{i+1}}\le e^{2\omega A\sum_i|a_i|} .
$$

*Together.* As $\ln\mu\ge0$,

$$
T\le\prod_{i=1}^{r}\rho_i^{-K}g_i(a_i),\qquad g_i(a)=\exp\!\Big(-K\chi(\rho_i\mu q^{a})+(\ln\mu+2\omega A)\,|a|\Big).
$$

So the sum of the lemma is at most $\prod_i\rho_i^{-K}\sum_{a\ge-A}g_i(a)$. Fix $i$ and write $\rho=\rho_i$, $g=g_i$.

*The function $\chi$ away from $a\in[-s,a_0)$.* $\chi$ decreases on $(0,1]$ and increases on $[1,\infty)$. Recall $q^{s}\le\rho\le1$ ($s$ was chosen for the least weight, so this holds for every $i$).

- For $a\le-s-1$: $\rho\mu q^{a}\ge q^{-(|a|-s)}=e^{(|a|-s)\omega}>1$, so $\chi(\rho\mu q^{a})\ge e^{(|a|-s)\omega}-1-(|a|-s)\omega\ge\tfrac12((|a|-s)\omega)^{2}\ge\tfrac12\omega^{2}(|a|-s)\ge\tfrac12\omega^{2}|a|/(s+1)$.
- For $a\ge a_0$: $\rho\mu q^{a}\le2q^{a-1}<1$, so $\chi(\rho\mu q^{a})\ge-1-\ln(2q^{a-1})=(a-1)\omega-1-\ln2\ge\tfrac12\omega a$, because $a\ge2+4/\omega$ gives $\tfrac12\omega a\ge\omega+2>\omega+1+\ln2$.

Let $c=\min(\tfrac12\omega^{2}/(s+1),\tfrac12\omega)$. For $n$ large, $cK\ge\ln(2/q)+2\omega A+1$, because $K\ge L/2$ and $A\le c_0\log_{1/q}L$. Then $g(a)\le e^{-|a|}$ for every $a\ge-A$ outside $[-s,a_0)$, and these terms add up to less than $2$.

*The terms with $-s\le a<a_0$.* Here $|a|\le a_1$ and $g(a)\le\exp((\ln(2/q)+2\omega A)a_1)=(2/q)^{a_1}q^{-2Aa_1}\le(2/q)^{a_1}L^{2c_0a_1}$. There are $a_1$ such terms.

So $\sum_{a\ge-A}g(a)\le\big(a_1(2/q)^{a_1}+2\big)L^{2c_0a_1}$. **Q.E.D.**

**Remarks.**

- *Where the sizes are.* For weights $1$ the proof shows that the sum is carried by $a_i\in[0,a_0)$, that is, by sizes within a constant of $L-\log_{1/q}L$. For those, $nq^{k}$ is of the order of $L$: such a set is missed by about $L$ points. This is the lattice of the earlier statements (written $\Lambda_n$ there; the $\Lambda$ of this proof is the number $nq^{K}$); the lemma does not need to know where $n$ lies relative to it, because it only gives an upper bound.
- *One point without a loop* is $r=1$; this is the count of independent sets that every point outside sends an arrow into, as in [Theorem 52](052-type-e.md). *Two clusters without arrows between them* is $r=2$, the isolated pair of [Theorem 69](069-isolated-pair.md). A chain $t_1\to t_2\to t_3$ with all loops and no arrows back is $r=3$.
- *The bound is a power of $\log n$, not $O(1)$*, because $A$ may be of the order of $\log L$ and the cross terms $a_ia_{i+1}$ are bounded crudely. Numerically the sum is bounded: for $q=\tfrac12$ and $n$ between $2^{12}$ and $2^{40}$ it is at most $0.17$ ($r=1$), $0.04$ ($r=2$) and $0.008$ ($r=3$). The crude bound is enough for [Theorem 88](088-first-moment-criterion.md), where a factor $1/n$ is available.
- *Checked by a second AI session, not reviewed by a person.* It recomputed every line of the version with weights $1$ and evaluated the sum numerically (the values just given). The weights were added afterwards and checked in a further session, which found the sum divided by $\prod\rho_i^{-K}$ to stay below $0.2$ for weights between $\tfrac14$ and $1$.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: every step was recomputed. It holds for each fixed $q\in(0,1)$ (not uniformly in $p$) and does not depend on the position of $n$. Precisions: $n_0$ is uniform over all integers $A\in[0,c_0\log L]$ (the proof gives this, and Theorem 88 uses it with $A$ depending on $j$) and does not depend on $r$; $T$ bounds the expected number only after the factor $2$ of (3) of Theorem 88. A 2-cycle needs both arrows absent: with one, the sum would diverge like $n^K$.
- *Lean: verified, with the constant (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S087`, `S087_cycle` (`Maths/Random/S088Cycle.lean`), for any permutation of a finite index set (not only one cycle) with weights in [q^s, 1]. No error found. Only the standard axioms; the Lean statement was read by the author.
