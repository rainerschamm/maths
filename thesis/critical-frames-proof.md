# Critical cycles: frames 311 and 371

*Written in November 2026 as a follow-up to `sparse-frames-proof.md` and `host-frames-proof.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

Frames 311 and 371 are the two 4-point frames in which all three non-central points have loops and every pair of them is joined in exactly one direction:

- **Frame 311**: $y_1\to y_2$, $y_1\to y_3$, $y_2\to y_3$ (a transitive tournament with loops);
- **Frame 371**: $y_1\to y_2\to y_3\to y_1$ (a directed 3-cycle with loops).

Both have exactly three absent arrows among their three non-central points, one too few for the sparse-frame theorem. This note proves that both are absent, with probability $O((\log n)^{-3/2})$.

The proof combines two earlier ideas. Neither frame has a host, so no cluster can be small (Lemma A of `sparse-frames-proof.md`). And once all clusters have about $\log_{1/q}n$ points, the count factorises into three Poisson probabilities arranged in a cycle, as the count for $K_9$ factorised into two (`pattern-9-frame-proof.md`).

## Setting

Random frames $\mathcal G$ have $n$ points and each of the $n^{2}$ arrows independently with probability $p$; $q=1-p$, $L=\log_{1/q}n$, $u_k=n\,q^{k}$, $\pi(k;u)=u^{k}e^{-u}/k!$ and $\varphi(r)=r-1-\ln r$. $\mathcal F$ is a frame with central point $x$ and $m$ non-central points.

Recall from `sparse-frames-proof.md`: a non-central point $c$ is a *host for* the non-central point $z$ if $c\ne z$, the arrow $c\to z$ is absent, and all other arrows between $c$ and the non-central points are present. With $\lambda=\frac{2m+1}{2m+2}$ and $k_0=\lceil\lambda L\rceil$, that note defines an event $E_A$ with

$$
P(E_A)\le n^{k_0+m}\exp\!\Big(-\tfrac12\,p^{2m}\,n^{\frac1{2m+2}}\Big).
$$

**Lemma A (per point).** Let $\mathcal G\notin E_A$ and let $(A,P_1,\dots,P_m)$ be an $\mathcal F$-partition of $\mathcal G$. If the non-central point $y_j$ has no host, then $|P_j|\ge k_0$.

*Proof.* The proof of Lemma A in `sparse-frames-proof.md` assumes $|P_j|<k_0$ and produces a host for $y_j$. It uses no other hypothesis on $\mathcal F$. **Q.E.D.**

## The theorem

**Theorem 1.** Let $\mathcal F$ be a frame with a central point, and let $z_1,\dots,z_\ell$ be $\ell\ge3$ distinct non-central points such that, with indices taken modulo $\ell$:

- **(C1)** no $z_i$ has a host;
- **(C2)** every point of $\mathcal F$ other than $z_1,\dots,z_\ell$ has an arrow to every $z_i$;
- **(C3)** for every $i$, at least one of the arrows $z_i\to z_{i+1}$ and $z_{i+1}\to z_i$ is absent.

Then for every fixed $0<p<1$,

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le P(E_A)+\frac{2\,e^{\ell/2}}{(\pi L)^{\ell/2}}\,(1+o(1))=O\!\big((\log n)^{-\ell/2}\big).
$$

Loops play no role in the hypotheses, except through (C1).

### Reduction to tuples of sets

Fix for every $i$ one absent arrow between $z_i$ and $z_{i+1}$ and call it the *forbidden direction* of the pair. Because $\ell\ge3$, the $\ell$ pairs $\{z_i,z_{i+1}\}$ are different.

Let $N_n$ be the number of $\ell$-tuples $(Q_1,\dots,Q_\ell)$ of disjoint sets of points of $\mathcal G$, **each with at least $k_0$ points**, such that

- (T1) there is no arrow between $Q_i$ and $Q_{i+1}$ in the forbidden direction, for every $i$;
- (T2) every point outside $Q_1\cup\dots\cup Q_\ell$ has a successor in every $Q_i$.

Suppose $\mathcal G\notin E_A$ has an $\mathcal F$-partition, and let $Q_i$ be the cluster of $z_i$. By (C1) and Lemma A, $|Q_i|\ge k_0$. (T1) holds because an absent arrow of $\mathcal F$ forbids all arrows between the two clusters in that direction. (T2) holds by (C2): a point outside the $Q_i$ lies in the cluster of a point of $\mathcal F$ that has an arrow to $z_i$. Hence

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le P(E_A)+E[N_n]. \tag{1}
$$

For fixed sets with sizes $k_1,\dots,k_\ell$ and $s=\sum_ik_i$, (T1) and (T2) concern disjoint sets of arrows. So

$$
E[N_n]=\sum_{k_1,\dots,k_\ell\ge k_0}X(k),\qquad X(k)=\frac{n!}{(n-s)!\,\prod_ik_i!}\;q^{\sum_ik_ik_{i+1}}\;\prod_i(1-q^{k_i})^{n-s}.
$$

### Two facts about Poisson probabilities

As in the earlier notes, for $k\ge1$ and $r>0$,

$$
\pi(k;rk)\le\frac{e^{-k\varphi(r)}}{\sqrt{2\pi k}}\le1. \tag{2}
$$

Let $\delta=\min(\varphi(q),\varphi(1/q))$ and $\delta'=\min(\varphi(q^{1/4}),\varphi(q^{-1/4}))$.

**Fact 1 (diagonal).**

$$
\sum_{k>L/2}\pi(k;u_k)^{\ell}\le\frac{2}{(\pi L)^{\ell/2}}+\frac{e^{-\ell\delta L/2}}{1-e^{-\ell\delta}}.
$$

*Proof.* Put $r_k=u_k/k$. Since $r_{k+1}/r_k<q$, at most two $k$ have $r_k\in(q,1/q)$, and for them $\pi(k;u_k)^{\ell}\le(2\pi k)^{-\ell/2}\le(\pi L)^{-\ell/2}$ by (2). For all others $\pi(k;u_k)^{\ell}\le e^{-\ell\delta k}$. **Q.E.D.**

**Fact 2 (off the diagonal).** Let $L\ge L_0$, where $L_0$ depends only on $q$. Let $k_1,\dots,k_\ell\in(L/2,2L]$, not all equal. Then

$$
\prod_{i=1}^{\ell}\pi\big(k_i;u_{k_{i+1}}\big)\le e^{-\delta'L/2}.
$$

*Proof.* Write $u_{k_{i+1}}=r_ik_i$. By (2) each factor is at most $1$, and a factor with $r_i\notin(q^{1/4},q^{-1/4})$ is at most $e^{-\delta'k_i}\le e^{-\delta'L/2}$. So it is enough to show: *if all $r_i$ lie in $(q^{1/4},q^{-1/4})$, then all $k_i$ are equal.*

Assume all $r_i$ lie in that interval. Then every $u_{k_j}$ lies between $q^{1/4}L/2$ and $2Lq^{-1/4}$, so for all $i,j$

$$
q^{\,k_i-k_j}=\frac{u_{k_i}}{u_{k_j}}\le4\,q^{-1/2},\qquad\text{hence}\qquad|k_i-k_j|\le c_0:=\tfrac12+\log_{1/q}4 .
$$

Since all $k_i>L/2$, this gives $k_i/k_j\le1+2c_0/L\le q^{-1/4}$ for $L\ge L_0$. Now

$$
\frac{r_i}{r_{i+1}}=\frac{u_{k_{i+1}}}{u_{k_{i+2}}}\cdot\frac{k_{i+1}}{k_i}=q^{\,k_{i+1}-k_{i+2}}\cdot\frac{k_{i+1}}{k_i}.
$$

If $k_{i+1}>k_{i+2}$ the right-hand side is at most $q\cdot q^{-1/4}=q^{3/4}$; if $k_{i+1}<k_{i+2}$ it is at least $q^{-3/4}$. But two numbers in $(q^{1/4},q^{-1/4})$ have a ratio strictly between $q^{1/2}$ and $q^{-1/2}$. So $k_{i+1}=k_{i+2}$ for every $i$. **Q.E.D.**

### Proof of Theorem 1

By (1) it remains to bound $E[N_n]$. Put $\varepsilon=1-\lambda=\frac1{2m+2}$. Since $m\ge\ell\ge3$, $\varepsilon\le\frac18$ and $\ell\varepsilon<\frac12$. Assume $n$ is large enough that $L\ge L_0$ and $2\ell L\,n^{-1/2}\le\frac12$.

**Range I: some $k_i$ is larger than $2L$.** Let $K=\max_ik_i>2L$. Use $n!/(n-s)!\le n^{s}$ and drop the other factors:

$$
X(k)\le n^{s}q^{\sum_ik_ik_{i+1}}=q^{\,E},\qquad E=\sum_ik_i\,(k_{i+1}-L).
$$

Write $d_i=k_i-L$, so $d_i\ge-\varepsilon L$, and let $D$ be the sum of the positive $d_i$. Then $E=L\sum_id_i+\sum_id_id_{i+1}$. Here $\sum_id_i\ge D-\ell\varepsilon L$. In $\sum_id_id_{i+1}$ a product of two numbers of the same sign is non-negative, and a product of a positive $d_i$ with a negative neighbour is at least $-\varepsilon L\,d_i$; each $d_i$ has two neighbours. So $\sum_id_id_{i+1}\ge-2\varepsilon L\,D$, and

$$
E\ge(1-2\varepsilon)\,LD-\ell\varepsilon L^{2}\ge\tfrac34LD-\tfrac12L^{2}.
$$

Since $D\ge K-L>K/2$ and $L<K/2$, this gives $E\ge\frac38KL-\frac14KL=\frac18KL$, so $X(k)\le n^{-K/8}$. There are at most $\ell K^{\ell-1}$ size vectors with maximum $K$. Hence

$$
\sum_{\text{I}}X(k)\le\sum_{K>2L}\ell K^{\ell-1}n^{-K/8}\le n^{-L/8}
$$

for large $n$.

**Range II: all $k_i$ are in $[k_0,2L]$.** Then $s\le2\ell L$ and $q^{k_i}\le n^{-\lambda}\le n^{-1/2}$, so

$$
(n-s)\,q^{k_i}\ge u_{k_i}-2\ell L\,n^{-1/2}\ge u_{k_i}-\tfrac12 .
$$

With $n!/(n-s)!\le n^{s}$ and $1-z\le e^{-z}$,

$$
X(k)\le e^{\ell/2}\prod_i\frac{n^{k_i}q^{k_ik_{i+1}}}{k_i!}\,e^{-u_{k_i}}.
$$

Now $n^{k_i}q^{k_ik_{i+1}}=(n\,q^{k_{i+1}})^{k_i}=u_{k_{i+1}}^{\,k_i}$, and in the product over the cycle every $e^{-u_{k_j}}$ occurs exactly once. So the factors can be regrouped as

$$
X(k)\le e^{\ell/2}\prod_{i=1}^{\ell}\pi\big(k_i;u_{k_{i+1}}\big). \tag{3}
$$

Each Poisson probability pairs the size of one cluster with the parameter of the next one around the cycle. Since $k_0>L/2$, Facts 1 and 2 apply. The vectors with all $k_i$ equal contribute at most $e^{\ell/2}\sum_{k>L/2}\pi(k;u_k)^{\ell}$, and there are at most $(2L)^{\ell}$ other vectors. Hence

$$
\sum_{\text{II}}X(k)\le e^{\ell/2}\left(\frac{2}{(\pi L)^{\ell/2}}+\frac{e^{-\ell\delta L/2}}{1-e^{-\ell\delta}}+(2L)^{\ell}e^{-\delta'L/2}\right).
$$

**Conclusion.** The bound for range I and the last two terms for range II are $O(L^{\ell}n^{-c})$ for a constant $c>0$, because $e^{-L}=n^{-1/\ln(1/q)}$. The first term for range II dominates. **Q.E.D.**

## Frames 311 and 371

**Corollary 2.** Frames 311 and 371 are absent: for both,

$$
P(\mathcal G\text{ has a partition})\le P(E_A)+\frac{2e^{3/2}}{(\pi L)^{3/2}}(1+o(1)).
$$

They are minimal absent frames, so $\chi_{311}$ and $\chi_{371}$ are in $ML^{as}\setminus ML^{r}$ and neither follows from $ML^{r}$ together with the formulae of all frames that are not its images.

*Proof.* Take $z_i=y_i$, $\ell=m=3$.

- (C2) holds because the only other point is the central one.
- (C3): in both frames every pair $y_i,y_j$ is joined in exactly one direction, so each pair has an absent arrow. (In frame 311 the absent arrows are $y_2\to y_1$, $y_3\to y_1$, $y_3\to y_2$; in frame 371 they are $y_1\to y_3$, $y_2\to y_1$, $y_3\to y_2$.)
- (C1): a host has all its arrows *from* the non-central points. In frame 311, $y_1$ receives no arrow from $y_2$, $y_2$ none from $y_3$, and $y_3$ lacks two arrows going out. In frame 371 each $y_i$ receives no arrow from $y_{i+1}$. So neither frame has a host.

Minimality: neither frame has a kernel or maps onto $K_5$ or $K_9$ (both were open in `four-point-frames.md`), and the 3-point classification is complete. Apply Corollary 2 of `frame-20-proof.md`. **Q.E.D.**

Four points now give **22 independent axioms**: the 18 sparse frames, 93 and 107, and 311 and 371.

## What is left

`CentralFrames` applies Theorem 1 as a further rule (status CYCLE, method `criticalCycle`).

| | 4 points | 5 points |
|---|---|---|
| classes | 104 | 3044 |
| open before this note | 5 | 99 |
| open now | **3** | **89** |

The three open 4-point frames are 215, 221 and 319, the ones with a growing first-moment sum. Of the 89 open 5-point frames, 80 have a host and 9 do not.

**Why the method stops at frame 215.** Frame 215 has no host, and three absent arrows: $y_2\to y_1$, $y_2\to y_3$ and the loop at $y_3$. So all clusters are large and a product like (3) can be written down. But the absent arrows do not form a cycle through the three points. The exponent $k_1k_2+k_2k_3+k_3^{2}$ gives

$$
\frac{u_{k_2}^{\,k_1}}{k_1!}\cdot\frac{u_{k_3}^{\,k_2}}{k_2!}\cdot\frac{u_{k_3}^{\,k_3}}{k_3!}\cdot e^{-u_{k_1}-u_{k_2}-u_{k_3}} ,
$$

in which $u_{k_3}$ is used twice and $u_{k_1}$ not at all. The middle factor is not a Poisson probability, and summing it over $k_2$ gives about $e^{u_{k_3}}$. This is the polynomial growth seen in the numerics. Whether partitions of frame 215 exist cannot be decided by counting them; it needs either a different obstruction or a proof of existence.

## Remarks

**Numerical checks** ($p=\tfrac12$). "All triples" is the exact expected number of triples with (T1) and (T2) and sets of any size at least 1. The last three columns are the two parts of the right-hand side of (3), summed over $k_i\in(L/2,2L]$, and the closed form.

| $n$ | $\log_{10}$ all triples | $\log_{10}$ first-moment sum of 311 and 371 (`TruncatedSum`) | diagonal part of (3) | off-diagonal part of (3) | $\log_{10}\dfrac{2e^{3/2}}{(\pi L)^{3/2}}$ |
|---|---|---|---|---|---|
| $10^{3}$ | $-2.01$ | $-2.15$ | $-1.88$ | $-1.62$ | $-1.29$ |
| $10^{6}$ | $-2.98$ | $-2.98$ | $-2.38$ | $-3.23$ | $-1.74$ |
| $10^{12}$ | $-4.24$ | $-4.24$ | $-3.60$ | $-5.14$ | $-2.19$ |
| $10^{18}$ | $-3.83$ | $-3.83$ | $-3.17$ | $-6.89$ | $-2.46$ |
| $10^{30}$ | $-4.57$ | $-4.57$ | $-3.92$ | $-9.48$ | $-2.79$ |

The first two columns agree from $n=10^{6}$ on: the conditions of a partition that (T1) and (T2) leave out (each point of a cluster has successors in the required clusters) cost almost nothing once the clusters have about $L$ points. This is also why frames 311 and 371 had identical numerics: both lead to the same count of triples.

**Why Lemma A is needed.** The sum over triples of *all* sizes is small, as the table shows, but we did not find a direct bound for triples with a small set. If $Q_1$ is small, the other points split into those with a successor in $Q_1$ and those without, and the second kind can go to $Q_2$ or to $Q_3$; bounding each choice separately overcounts. Lemma A removes these cases before any counting is done.

**The bound is asymptotic in two ways.** $P(E_A)$ is below $1$ only for $n$ beyond about $10^{60}$ (for $m=3$, $p=\tfrac12$). And the sets counted by $N_n$ have at least $k_0=\lceil\frac78L\rceil$ points, while the typical size is about $L-\log_{1/q}L$, which exceeds $\frac78L$ only from about $n=10^{13}$ on. For smaller $n$ the restricted count is far below the true one; the theorem is still correct there, because $P(E_A)$ is not small.

**Other cycle lengths.** For $\ell=1$ the statement would be about kernels and for $\ell=2$ about the pairs of `pattern-9-frame-proof.md`; those cases are proved in `kernel-proof.md` and `pattern-9-frame-proof.md` without the help of Lemma A. Theorem 1 holds for every $\ell\ge3$, but at four points only $\ell=3$ occurs.

**Checks.**

- No frame with at most 5 points satisfies both Theorem 1 and the anchor construction (unit test).
- The exact count of triples was computed by direct summation and compared with the values that `TruncatedSum` gives for the full partition formula of frame 311.
- Fact 2 is the same argument as Fact 2 of `pattern-9-frame-proof.md`, extended from two factors to a cycle.

**What the proof rests on.** Lemma A of `sparse-frames-proof.md`, the Poisson bound (2), and independence of the arrows. Corollary 2 also uses Corollary 2 of `frame-20-proof.md`.
