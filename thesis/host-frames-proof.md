# Frames with a host: merging the host into the centre

*Written in November 2026 as a follow-up to `sparse-frames-proof.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

The sparse-frame theorem does not apply to a frame with a *host*: a non-central point that has every arrow to and from the non-central points except one arrow leading out of it. Frames 93 and 107 are the two 4-point frames that were left open for this reason. This note proves that both are absent.

The idea is simple. A host has almost all the arrows of the central point. So **merge the host's cluster into the central cluster** and keep only those conditions of the partition that survive. What survives is a statement about two sets of points, and its expected number of occurrences can be bounded.

- For frame 93 the surviving conditions are exactly the ones used in the proof for $K_5$, so that proof applies word for word.
- For frame 107 they describe a "kernel inside a kernel". Its expected number is of order $1/\sqrt{\log n}$, and the proof needs the Poisson estimate twice.

## Setting

Random frames $\mathcal G$ have $n$ points and each of the $n^{2}$ arrows independently with probability $p$; $q=1-p$, $L=\log_{1/q}n$, $u_k=n\,q^{k}$ and $\pi(k;u)=u^{k}e^{-u}/k!$. A set of points is *independent* if there are no arrows inside it, loops included.

$\mathcal F$ is a frame with central point $x$ and non-central points $y_1,\dots,y_m$. For an $\mathcal F$-partition $(A,P_1,\dots,P_m)$ of $\mathcal G$ and a set $S$ of points of $\mathcal F$, write $P_S$ for the union of the clusters of the points in $S$.

## Lemma 1: merging clusters

**Lemma 1.** Let $(A,P_1,\dots,P_m)$ be an $\mathcal F$-partition of $\mathcal G$, and let $S,T$ be sets of points of $\mathcal F$.

1. If $\mathcal F$ has no arrow from a point of $S$ to a point of $T$, then $\mathcal G$ has no arrow from $P_S$ to $P_T$.
2. If every point of $S$ has an arrow in $\mathcal F$ to some point of $T$, then every point of $P_S$ has a successor in $P_T$.

*Proof.* Both are immediate from the definition of an $\mathcal F$-partition: an absent arrow $s\not\to t$ forbids all arrows from the cluster of $s$ to the cluster of $t$, and a present arrow $s\to t$ gives every point of the cluster of $s$ a successor in the cluster of $t$. **Q.E.D.**

So unions of clusters inherit some conditions. If the conditions inherited by two unions $P_S$, $P_T$ almost surely cannot be met by any two sets of points, then $\mathcal F$ is absent. This is weaker than a p-morphism onto a smaller frame (`four-point-frames.md`, Lemma 1), because only some of the conditions have to carry over.

## Three statements about pairs of sets

**Proposition 2.** In a random frame the expected number of pairs $(S,T)$ of disjoint non-empty sets of points of each of the following three types tends to $0$. Hence almost surely there is no such pair.

- **Type 1.** $S$ is independent, there are no arrows between $S$ and $T$ in either direction, and every point outside $S\cup T$ has a successor in $S$. The expected number is $O((\log n)^{3}/n)$.
- **Type 2.** There are no arrows between $S$ and $T$ in either direction, and every point outside $S\cup T$ has a successor in $S$ and a successor in $T$. The expected number is $O(1/\log n)$.
- **Type 3 (nested kernel).** $S$ and $T$ are independent, there are no arrows from $T$ to $S$, every point of $S$ has a successor in $T$, and every point outside $S\cup T$ has a successor in $S$. The expected number is $O(1/\sqrt{\log n})$.

*Proof for types 1 and 2.* These are the proofs already written for $K_5$ and $K_9$.

For type 1, a fixed pair with $|S|=s$, $|T|=t$ has the three properties with probability $q^{s^{2}}\,q^{2st}\,(1-q^{s})^{n-s-t}$, so the expected number is

$$
\sum_{s\ge1}\binom ns q^{s^{2}}\sum_{t\ge1}\binom{n-s}{t}\left(q^{2s}\right)^{t}(1-q^{s})^{n-s-t}.
$$

This is the right-hand side of inequality (2) of `one-loop-frame-proof.md` (there the term $t=n-s$ is added in Step 1). Everything after (2) in that proof is a bound on this sum, and gives $O((\log n)^{3}/n)$.

For type 2, a fixed pair with sizes $k_1,k_2$ has the properties with probability $q^{2k_1k_2}(1-q^{k_1})^{a}(1-q^{k_2})^{a}$, where $a=n-k_1-k_2$. This is the middle expression of inequality (2) of `pattern-9-frame-proof.md`, and the number of pairs is the multinomial coefficient $M$ used there. The four cases of that proof bound the sum of $M$ times this probability by $\frac{2e}{\pi L}(1+o(1))$. (The proof there has $a\ge1$; the extra terms with $a=0$ fall under its cases A and B, whose bounds do not use $a\ge1$.)

Type 3 is Theorem 3 below. **Q.E.D.**

In the language of frames: type 1 is "what the $K_5$ proof really shows", type 2 is the same for $K_9$, and type 3 is new.

## Theorem 3: nested kernels

**Theorem 3.** Let $N_n$ be the number of pairs $(U,W)$ of disjoint non-empty sets of points of a random frame of size $n$ such that

- (i) $U$ is independent,
- (ii) $W$ is independent,
- (iii) there is no arrow from $W$ to $U$,
- (iv) every point of $U$ has a successor in $W$,
- (v) every point outside $U\cup W$ has a successor in $U$.

Let $\varphi(r)=r-1-\ln r$, $\delta=\min(\varphi(q),\varphi(1/q))$ and $C_1=2+\dfrac{1}{e^{\delta}-1}$. Then for every fixed $0<p<1$

$$
E[N_n]\le\frac{2\sqrt e\,(2C_1+1)}{\sqrt{\pi L}}\,(1+o(1))=O\!\left(\frac1{\sqrt{\log n}}\right).
$$

In words: $U$ is a kernel of the frame with $W$ removed, and $W$ is a kernel of the frame induced on $U\cup W$.

### The exact expectation

For fixed disjoint $U$, $W$ with $|U|=k$ and $|W|=w$, the five conditions concern disjoint sets of arrows: the $k^{2}$ arrows inside $U$, the $w^{2}$ inside $W$, the $wk$ from $W$ to $U$, the arrows from $U$ to $W$, and the arrows from the other $n-k-w$ points to $U$. So

$$
E[N_n]=\sum_{k,w\ge1}X(k,w),\qquad X(k,w)=\binom nk\binom{n-k}{w}\,q^{k^{2}+w^{2}+wk}\,(1-q^{w})^{k}\,(1-q^{k})^{n-k-w}.
$$

Without $W$ this is the kernel sum of `kernel-proof.md`. The new factors are $\binom{n-k}{w}q^{w^{2}+wk}(1-q^{w})^{k}$.

### A lemma on the inner sum

For $k\ge1$ and $u>0$ put

$$
a_w=a_w(k,u)=\frac{(u\,q^{w})^{w}\,e^{-k\,q^{w}}}{w!},\qquad D(k,u)=\pi(k;u)\sum_{w\ge1}a_w .
$$

**Lemma 4.** There is $k_*$, depending only on $q$, such that for all $k\ge k_*$ and $u>0$, with $\rho=u/k$:

- (a) if $\rho\le q$, then $D(k,u)\le C_1e^{-\delta k}$;
- (b) if $q<\rho<1/q$, then $D(k,u)\le\dfrac{2C_1+1}{\sqrt{2\pi k}}$;
- (c) if $\rho\ge1/q$, then $D(k,u)\le e^{-\delta k/2}$.

*Proof.* We use the bound from the earlier notes: for $w\ge1$ and $r>0$,

$$
\pi(w;rw)\le\frac{e^{-w\varphi(r)}}{\sqrt{2\pi w}}\le e^{-w\varphi(r)}\le1. \tag{1}
$$

**A basic sum.** Let $z>0$ and $z_w=z\,q^{w}$. Then

$$
\sum_{w\ge1}\pi(w;z_w)\le C_1. \tag{2}
$$

Indeed, put $r_w=z_w/w$. Since $r_{w+1}/r_w=q\,w/(w+1)<q$, at most two values of $w$ have $r_w$ in $(q,1/q)$; for them use $\pi\le1$. For all others $\varphi(r_w)\ge\delta$, so $\pi(w;z_w)\le e^{-\delta w}$ by (1), and $\sum_{w\ge1}e^{-\delta w}=1/(e^{\delta}-1)$.

**The case $u\le k$** (this covers (a) and part of (b)). Write $t_w=u\,q^{w}$. Then

$$
a_w=\pi(w;t_w)\,e^{(u-k)q^{w}}\le\pi(w;t_w),
$$

so $\sum_wa_w\le C_1$ by (2). Hence $D(k,u)\le C_1\pi(k;u)$. If $\rho\le q$, (1) gives $\pi(k;u)\le e^{-\delta k}$, which is (a). If $q<\rho\le1$, (1) gives $\pi(k;u)\le1/\sqrt{2\pi k}$, which is within (b).

**The case $k<u<k/q$** (the rest of (b)). Here $1<\rho<1/q$. Write $z_w=k\,q^{w}$, so that

$$
a_w=\rho^{w}\,\pi(w;z_w).
$$

Let $w_1=\lceil2\log_{1/q}k\rceil+1$.

- For $w\ge w_1$: $q^{w}\le q\,k^{-2}$, so $\rho\,z_w\le1/k$ and $a_w\le(\rho z_w)^{w}\le k^{-w}$. These terms add up to at most $1$.
- For $w<w_1$: $a_w\le\rho^{w_1}\pi(w;z_w)$, and by (2) these add up to at most $C_1\rho^{w_1}$.

So $\sum_wa_w\le C_1\rho^{w_1}+1$. For the Poisson factor we need a lower bound on $\varphi$. For $y\ge0$ one has $\ln(1+y)\le y-\frac{y^{2}}{2(1+y)}$ (both sides vanish at $0$ and the derivatives satisfy $\frac1{1+y}\le\frac{y^{2}+2y+2}{2(1+y)^{2}}$). With $y=\rho-1$ and $\rho\le1/q$ this gives $\varphi(\rho)\ge\frac q2(\rho-1)^{2}$. Also $\rho^{w_1}\le e^{w_1(\rho-1)}$. Therefore

$$
e^{-k\varphi(\rho)}\rho^{w_1}\le\exp\!\Big(-\frac{qk}2y^{2}+w_1y\Big)\le\exp\!\Big(\frac{w_1^{2}}{2qk}\Big)\le2
$$

as soon as $w_1^{2}\le2qk\ln2$, which holds for $k\ge k_*$ because $w_1=O(\log k)$. With (1),

$$
D(k,u)\le\frac{e^{-k\varphi(\rho)}}{\sqrt{2\pi k}}\big(C_1\rho^{w_1}+1\big)\le\frac{2C_1+1}{\sqrt{2\pi k}} .
$$

**The case $u\ge k/q$** (c). Drop $e^{-kq^{w}}$ and $w!$: $a_w\le u^{w}q^{w^{2}}=q^{w(w-\ell)}$ with $\ell=\log_{1/q}u>0$. Each term is at most $q^{-\ell^{2}/4}$, and for $w\ge\ell+1$ it is at most $q^{w}$. So

$$
\sum_{w\ge1}a_w\le(\ell+1)\,q^{-\ell^{2}/4}+\frac1p=:B(u),\qquad\ln B(u)\le c\,(1+\ln^{2}u)
$$

for a constant $c$ depending only on $q$. Now $\ln u=\ln\rho+\ln k$, so $1+\ln^{2}u\le(2+2\ln^{2}k)(1+\ln^{2}\rho)$. On the other hand $c'=\inf_{\rho\ge1/q}\varphi(\rho)/(1+\ln^{2}\rho)$ is positive, because the quotient is continuous, positive, and tends to infinity. So

$$
\ln B(u)\le c\,(2+2\ln^{2}k)\,(1+\ln^{2}\rho)\le\frac{c'k}{2}(1+\ln^{2}\rho)\le\frac{k\,\varphi(\rho)}2
$$

for $k\ge k_*$. With (1), $D(k,u)\le e^{-k\varphi(\rho)}B(u)\le e^{-k\varphi(\rho)/2}\le e^{-\delta k/2}$. **Q.E.D.**

### Proof of Theorem 3

We use, as in `kernel-proof.md`,

$$
\binom nk\le\frac{n^{k}}{k!}\le n^{k},\qquad n^{k}q^{k^{2}}=q^{k(k-L)}\le n^{L/4},\qquad1-z\le e^{-z}. \tag{3}
$$

Assume $n$ is large enough that $8L\le\sqrt n$ and $L/2\ge k_*$. Split the pairs $(k,w)$ into four ranges.

**Range A: $w>2L$.** By (3), $\binom nkq^{k^{2}}\le n^{L/4}$ and $\binom{n-k}{w}q^{w^{2}}\le(n\,q^{w})^{w}\le n^{-w}$. So $X(k,w)\le n^{L/4}n^{-w}$, and summing over at most $n$ values of $k$ and all $w>2L$,

$$
\sum_AX\le2\,n^{1+L/4-2L}.
$$

**Range B: $w\le2L$ and $k>2L$.** Now $\binom nkq^{k^{2}}\le q^{k(k-L)}\le n^{-k}$ and $\binom{n-k}wq^{w^{2}}\le n^{L/4}$, so

$$
\sum_BX\le2L\cdot n^{L/4}\cdot2\,n^{-2L}.
$$

**Range C: $w\le2L$ and $k\le L/2$.** Here $n-k-w\ge n/2$ and $q^{k}\ge n^{-1/2}$, so $(1-q^{k})^{n-k-w}\le e^{-\sqrt n/2}$. By (3) the other factors are at most $n^{L/4}\cdot n^{L/4}$. There are at most $L^{2}$ such pairs, so

$$
\sum_CX\le L^{2}\,n^{L/2}\,e^{-\sqrt n/2}.
$$

**Range D: $L/2<k\le2L$ and $1\le w\le2L$.** This is the range that matters. Here $q^{k}<n^{-1/2}$ and $k+w\le4L$, so $(n-k-w)\,q^{k}\ge u_k-4Ln^{-1/2}\ge u_k-\frac12$. By (3), and since $n^{k}q^{k^{2}}=u_k^{\,k}$ and $n^{w}q^{wk}=u_k^{\,w}$,

$$
X(k,w)\le\frac{u_k^{\,k}}{k!}e^{-u_k+\frac12}\cdot\frac{u_k^{\,w}q^{w^{2}}}{w!}\,(1-q^{w})^{k}\le\sqrt e\;\pi(k;u_k)\;a_w(k,u_k).
$$

Summing over $w$ gives $\sum_wX(k,w)\le\sqrt e\,D(k,u_k)$. Now sum over $k$ with Lemma 4. Put $\rho_k=u_k/k$. Since $\rho_{k+1}/\rho_k<q$, at most two values of $k$ have $\rho_k$ in $(q,1/q)$. For them, (b) and $k>L/2$ give $D\le(2C_1+1)/\sqrt{\pi L}$. For all other $k$, (a) and (c) give $D\le(C_1+1)e^{-\delta k/2}$. Hence

$$
\sum_DX\le\sqrt e\left(\frac{2(2C_1+1)}{\sqrt{\pi L}}+\frac{(C_1+1)\,e^{-\delta L/4}}{1-e^{-\delta/2}}\right).
$$

**Conclusion.** The bounds for A, B and C tend to $0$ faster than any power of $1/n$, and the second term for D is $O(n^{-c})$. The first term for D dominates. **Q.E.D.**

## Frames 93 and 107

**Theorem 5.** Let $\mathcal F$ be a frame with a central point, and suppose there are disjoint non-empty sets $S,T$ of non-central points such that, with $R$ the set of all other points of $\mathcal F$ (the central point included), one of the following holds in $\mathcal F$:

1. $S$ is independent, there are no arrows between $S$ and $T$, and every point of $R$ has an arrow into $S$;
2. there are no arrows between $S$ and $T$, and every point of $R$ has an arrow into $S$ and an arrow into $T$;
3. $S$ and $T$ are independent, there is no arrow from $T$ to $S$, every point of $S$ has an arrow into $T$, and every point of $R$ has an arrow into $S$.

Then $\mathcal F$-partitions almost surely do not exist, and $\chi_{\mathcal F}\in ML^{as}\setminus ML^{r}$.

*Proof.* Given an $\mathcal F$-partition of $\mathcal G$, Lemma 1 shows that $(P_S,P_T)$ is a pair of type 1, 2 or 3 in $\mathcal G$. The sets are disjoint and non-empty, and the points outside $P_S\cup P_T$ are exactly those of $P_R$. By Proposition 2 such pairs almost surely do not exist. **Q.E.D.**

**Frame 93** has the arrows $y_1\to y_1$, $y_1\to y_3$, $y_2\to y_1$, $y_2\to y_2$, $y_3\to y_1$ among the non-central points. Take $S=\{y_3\}$ and $T=\{y_2\}$, so $R=\{x,y_1\}$:

- $y_3$ has no loop;
- neither $y_2\to y_3$ nor $y_3\to y_2$ is present;
- $x\to y_3$ and $y_1\to y_3$.

This is case 1. The probability of a partition is $O((\log n)^{3}/n)$. The numerics in `four-point-frames.md` gave about $(\log n)^{2}/n$ for the expected number.

**Frame 107** has the arrows $y_1\to y_1$, $y_1\to y_2$, $y_2\to y_1$, $y_2\to y_3$, $y_3\to y_1$. Take $S=\{y_2\}$ and $T=\{y_3\}$, so $R=\{x,y_1\}$:

- $y_2$ and $y_3$ have no loops;
- $y_3\to y_2$ is absent;
- $y_2\to y_3$;
- $x\to y_2$ and $y_1\to y_2$.

This is case 3. The probability of a partition is $O(1/\sqrt{\log n})$.

In both frames $y_1$ is the host, and it ends up in $R$ with the central point: that is the merging. The cluster that the host has no arrow into ($y_2$ in frame 93, $y_3$ in frame 107) becomes $T$, the set on which no domination from outside is required.

**Corollary 6.** Frames 93 and 107 are minimal absent frames. So $\chi_{93}$ and $\chi_{107}$ are in $ML^{as}\setminus ML^{r}$, and neither follows from $ML^{r}$ together with the formulae of all frames that are not its images.

*Proof.* Neither frame has a kernel or maps onto $K_5$ or $K_9$ (they were open in `four-point-frames.md`), and the 3-point classification is complete. Apply Corollary 2 of `frame-20-proof.md`. **Q.E.D.**

With the 18 frames of `sparse-frames-proof.md`, four points now give **20 independent axioms**.

## What is left

`CentralFrames` applies Theorem 5 as a further rule (status MERGED, method `merged`).

| | 4 points | 5 points |
|---|---|---|
| classes | 104 | 3044 |
| open before this note | 7 | 138 |
| open now | **5** | **99** |

(Frames 311 and 371 have since been settled in `critical-frames-proof.md`, which leaves 3 and 89.) The five open 4-point frames at this stage are 215, 221, 311, 319 and 371. All of them have at most $m=3$ absent arrows among the non-central points, so they are not sparse. Of the 99 open 5-point frames, 42 have fewer than 5 absent arrows and 57 have a host that Theorem 5 does not deal with.

Theorem 5 also applies to many frames that were already settled: 58 of the 104 four-point classes satisfy one of its three cases. For example $K_4$ (pattern 2) is case 3 with $S=\{y_1\}$, $T=\{y_2\}$.

## Remarks

**The count of nested kernels is the first-moment sum of frame 107.** For $p=\tfrac12$:

| $n$ | $\log_{10}E[N_n]$ (exact sum) | $\log_{10}$ first-moment sum of frame 107 (`HybridSum`) | $\log_{10}$ of the range-D bound $\sqrt e\sum_kD(k,u_k)$ |
|---|---|---|---|
| $10^{2}$ | $-1.019$ | | $-0.645$ |
| $10^{4}$ | $-1.414$ | $-1.414$ | $-1.046$ |
| $10^{6}$ | $-1.636$ | $-1.636$ | $-1.282$ |
| $10^{8}$ | $-1.603$ | $-1.603$ | $-1.275$ |
| $10^{10}$ | $-1.865$ | $-1.865$ | $-1.555$ |
| $10^{12}$ | $-2.292$ | $-2.292$ | $-1.976$ |

The first two columns agree because, given $U$ and $W$, the rest of a 107-partition is forced: $P_1$ is the set of points with no arrow into $W$ and $A$ is the rest. So merging loses nothing here. The values oscillate like the kernel count, which is why no bound better than $1/\sqrt{\log n}$ along all $n$ can be expected.

**The closed form is asymptotic.** For $p=\tfrac12$, $\delta\approx0.193$ and $C_1\approx6.7$, so the constant $2\sqrt e(2C_1+1)/\sqrt\pi$ is about $27$, and the stated bound is below $1$ only for astronomically large $n$. The range-D bound before Lemma 4 is applied is below $1$ from $n=100$ on, as the table shows. In the same computation the inner sum $\sum_wa_w$ never exceeded $0.46$ for $u\le k<400$, against the bound $C_1$.

**Why frame 107 needs two Poisson estimates.** The outer factor $\pi(k;u_k)$ is the kernel term: $U$ has about $L$ points. Given $U$, every point of $W$ must send no arrow into $U$, which has probability $q^{k}$, so there are about $u_k=nq^{k}\approx k$ candidates for $W$. Among them $W$ has to be an independent set into which every point of $U$ sends an arrow. That is a kernel problem again, at size about $\log n$ instead of $n$, and its count is the inner sum.

**Checks.**

- No frame with at most 5 points satisfies both Theorem 5 and the anchor construction, which would give opposite conclusions (unit test).
- The exact expectation was computed by direct summation and compared with the frame-107 values from `HybridSum`, which were obtained from the full partition formula by different code.
- Lemma 4 (b) was checked numerically for $20\le k<400$ and $k<u<2k$ at $p=\tfrac12$: the largest value of $\sqrt k\,D(k,u)$ found was $0.16$.

**What the proofs rest on.** Lemma 1 and Theorem 3 are self-contained. Proposition 2 for types 1 and 2 relies on the computations in `one-loop-frame-proof.md` and `pattern-9-frame-proof.md`, read as bounds on the displayed sums. Corollary 6 uses Corollary 2 of `frame-20-proof.md`.
