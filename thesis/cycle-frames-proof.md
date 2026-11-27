# Cycle frames: infinitely many independent axioms

*Written in November 2026 as a follow-up to `frame-20-proof.md` and to the literature check described in the README. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

For $m\ge1$ let $C_m$ be the frame with points $x,y_1,\dots,y_m$ in which $x$ is central (a loop at $x$, and arrows to and from every $y_i$) and the only other arrows are

$$
y_1\to y_2\to\dots\to y_m\to y_1 .
$$

So the $y$'s form a directed cycle of length $m$. For $m\ge2$ no $y_i$ has a loop. For $m=1$ the "cycle" is a loop at $y_1$, and $C_1$ is the complete 2-point frame. $C_2$ is the frame $K_6$ of `pattern-6-frame-proof.md`, and $C_3$ is frame 98 of `four-point-frames.md`.

This note proves:

- **Theorem 1.** For every $m\ge3$, $C_m$-partitions almost surely do not exist. More generally this holds for every frame with a central point whose other points carry a loopless oriented graph on at least three points.
- **Theorem 2.** The p-morphic images of $C_m$ are exactly: the single reflexive point, $C_d$ for the divisors $d$ of $m$, and (only for even $m$) the kernel frame $K_2$.
- **Corollary 3.** The formulae $\chi_{C_p}$, for odd primes $p$, are almost surely valid, are not in $ML^{r}$, and none of them follows from $ML^{r}$ together with all the others.

Corollary 3 is the statement of Proposition 4.7 of Goranko (2020), for a different family of frames. The family used there does not seem to be independent (README, section 4).

Random frames are as in the thesis: $n$ points, each of the $n^{2}$ arrows present independently with probability $p$, $q=1-p$, and $L=\log_{1/q}n$, so that $q^{L}=1/n$.

## Theorem 1: absence

**Theorem 1.** Let $\mathcal F$ be a frame with a central point $x$ and $m\ge3$ other points $y_1,\dots,y_m$ such that

- no $y_i$ has a loop, and
- for all $i\ne j$, at most one of the arrows $y_i\to y_j$, $y_j\to y_i$ is present.

Then for every fixed $0<p<1$ and all sufficiently large $n$,

$$
E[X^{n}_{\mathcal F}]\le \tfrac52L\,(mn)^{\frac52L}\,e^{-n^{1/6}/2}+2\left(m\,n^{-1/4}\right)^{\frac52L}.
$$

Both terms tend to $0$ faster than any power of $n$. So $\mathcal F$-partitions almost surely do not exist, and $\chi_{\mathcal F}\in ML^{as}\setminus ML^{r}$. In particular this holds for $C_m$, $m\ge3$.

(This theorem is now a special case of the sparse-frame theorem in `sparse-frames-proof.md`, which has a different proof. The first-moment proof here is kept because it also bounds the expected number of partitions.)

*Proof.* Let the clusters be $A$ (sent to $x$, size $a$) and $P_1,\dots,P_m$ (sizes $k_1,\dots,k_m\ge1$). Put $s=k_1+\dots+k_m$, so $a=n-s\ge1$.

**Step 1: a bound on $\Phi$.** Every factor of $\Phi_{\mathcal F}$ (section 3.3.6 of the thesis) is at most $1$. Keep the following.

- $y_i$ has no loop, so there are no arrows inside $P_i$: factor $q^{k_i^{2}}$.
- For $i<j$, at least one direction between $y_i$ and $y_j$ is absent, so there are no arrows in that direction between $P_i$ and $P_j$: factor at most $q^{k_ik_j}$.
- $x\to y_i$, so every point of $A$ has a successor in $P_i$: factor $(1-q^{k_i})^{a}$.

Since $\sum_i k_i^{2}+\sum_{i<j}k_ik_j=\tfrac12\big(s^{2}+\sum_i k_i^{2}\big)\ge\tfrac12s^{2}$,

$$
\Phi\le q^{s^{2}/2}\,\prod_{i=1}^{m}(1-q^{k_i})^{a}. \tag{1}
$$

**Step 2: counting.** The number of ways to choose disjoint clusters $P_1,\dots,P_m$ with $s$ points in total is at most $\binom ns m^{s}$: choose the $s$ points, then give each a label in $\{1,\dots,m\}$. Let $k_{\min}$ be the smallest $k_i$. Then $k_{\min}\le s/m$, and by (1), keeping one factor of the product,

$$
E[X^{n}_{\mathcal F}]\le\sum_{s=m}^{n-1}T_s,\qquad T_s=\binom ns m^{s}\,q^{s^{2}/2}\,\big(1-q^{\lfloor s/m\rfloor}\big)^{n-s}. \tag{2}
$$

**Step 3: $s\le\frac52L$.** Because $m\ge3$, $\lfloor s/m\rfloor\le\frac56L$, so $q^{\lfloor s/m\rfloor}\ge n^{-5/6}$. For $n$ large enough that $\frac52L\le n/2$ we have $n-s\ge n/2$, hence

$$
\big(1-q^{\lfloor s/m\rfloor}\big)^{n-s}\le\exp\!\big(-\tfrac n2\,n^{-5/6}\big)=e^{-n^{1/6}/2}.
$$

With $\binom nsm^{s}\le(mn)^{s}\le(mn)^{\frac52L}$ and at most $\frac52L$ values of $s$, this range contributes at most the first term of the theorem.

**Step 4: $s>\frac52L$.** Drop the last factor of $T_s$ and use $\binom ns\le n^{s}=q^{-sL}$:

$$
T_s\le m^{s}\,q^{\,s(\frac s2-L)}\le\left(m\,q^{L/4}\right)^{s}=\left(m\,n^{-1/4}\right)^{s},
$$

since $\frac s2-L>\frac L4$. For $n\ge(2m)^{4}$ the ratio is at most $\frac12$, so the geometric tail is at most twice its first term. That is the second term. **Q.E.D.**

**Remarks.**

- *Where $m\ge3$ is used.* Only in Step 3: the smallest of $m$ clusters with at most $\frac52L$ points in total has fewer than $L$ points, so the central cluster cannot be expected to send arrows into it. For $m=2$ the two clusters can both have about $L$ points and this argument fails. Those frames (patterns 0, 2 and 4) have kernels and are covered by `kernel-proof.md`.
- *Which frames are new.* By Richardson's theorem a finite digraph without odd directed cycles has a kernel. So among the frames covered by Theorem 1, the ones that are not already absent by `kernel-proof.md` are those whose $y$-part contains an odd directed cycle. $C_m$ for odd $m$ is the simplest example. Among the 4-point frames the only one is frame 98.
- *The bound is crude.* For $p=\tfrac12$ the intermediate bound (2) is above the exact first-moment sum at every $n$ checked, and far from it:

  | | $n=20$ | $40$ | $80$ | $160$ |
  |---|---|---|---|---|
  | $C_3$: exact $\log_{10}$ of the sum | $-6.5$ | $-9.9$ | $-14.1$ | $-19.5$ |
  | $C_3$: $\log_{10}\sum_sT_s$ | $0.3$ | $-0.1$ | $-0.6$ | $-2.2$ |
  | $C_5$: exact | $-18.8$ | $-30.0$ | $-47.7$ | |
  | $C_5$: $\log_{10}\sum_sT_s$ | $-0.4$ | $-2.9$ | $-4.6$ | |

  The closed form of the theorem only drops below $1$ between $n=10^{20}$ and $10^{30}$. As in `frame-20-proof.md`, this does not affect the limit. The exact values are from `FullSum` in `../java`.

## Theorem 2: the images of $C_m$

**Theorem 2.** Let $m\ge1$ and let $h:C_m\to\mathcal F$ be an onto p-morphism. Then $\mathcal F$ is isomorphic to one of:

- (a) the single reflexive point;
- (b) $C_d$ for a divisor $d$ of $m$ (this includes $C_1$, the complete 2-point frame, and $C_m$ itself);
- (c) the frame $K_2=\langle\{x,y\},\{\langle x,x\rangle,\langle x,y\rangle,\langle y,x\rangle\}\rangle$, and this can happen only if $m$ is even.

Conversely each of these is an image of $C_m$.

*Proof.* Write $\mathcal F=\langle W,R'\rangle$, $c=h(x)$, and take indices of the $y_i$ modulo $m$. The successors of $y_i$ in $C_m$ are $x$ and $y_{i+1}$. The point $c$ is central in $\mathcal F$: $x$ has arrows to and from every point, so by the forth condition and surjectivity $c$ has arrows to and from every point of $W$.

**Case 1: $h(y_i)=c$ for some $i$.** Since $c$ has an arrow to every $w\in W$, the back condition at $y_i$ says that every $w\in W$ is the image of a successor of $y_i$. So $W\subseteq\{c,h(y_{i+1})\}$.

If $|W|=1$ we have (a). Otherwise $W=\{c,d\}$ with $d\ne c$. If $d$ has a loop, then all four arrows are present and $\mathcal F=C_1$, which is in (b). Suppose $d$ has no loop; then $\mathcal F=K_2$, and we show $m$ is even. Let $j$ be arbitrary.

- If $h(y_j)=d$, then $h(y_{j+1})\ne d$ by the forth condition, since $d$ has no loop. So $h(y_{j+1})=c$.
- If $h(y_j)=c$, then by the back condition some successor of $y_j$ is sent to $d$. It is not $x$, so $h(y_{j+1})=d$.

So the values $c$ and $d$ alternate around the cycle, which is only possible if $m$ is even. That is (c).

**Case 2: no $y_i$ is sent to $c$.** Put $W'=W\setminus\{c\}$, so $h$ maps $\{y_1,\dots,y_m\}$ onto $W'$. Let $w=h(y_i)$. By the forth condition $w$ has an arrow to $h(y_{i+1})\in W'$. By the back condition every successor of $w$ is the image of a successor of $y_i$, so it is $c$ or $h(y_{i+1})$. Hence $w$ has **exactly one** successor in $W'$. Call it $\sigma(w)$; it depends only on $w$, and $h(y_{i+1})=\sigma(h(y_i))$ for all $i$.

So $h(y_{1+t})=\sigma^{t}(w_1)$ with $w_1=h(y_1)$, and $\sigma^{m}(w_1)=w_1$. The sequence $w_1,\sigma(w_1),\sigma^{2}(w_1),\dots$ is therefore periodic from the start. Let $d$ be its period. Then $d$ divides $m$, the points $w_1,\dots,\sigma^{d-1}(w_1)$ are distinct, and they are all of $W'$ because $h$ is onto. The arrows inside $W'$ are exactly $w\to\sigma(w)$, a directed cycle of length $d$. Together with the central point $c$ this is $C_d$, which is (b).

**Converse.** Sending everything to one point gives (a). For $d\mid m$, the map $x\mapsto x$, $y_i\mapsto y_{i\bmod d}$ is an onto p-morphism $C_m\to C_d$. For even $m$, sending $x$ and the $y_i$ with odd $i$ to $x$ and the $y_i$ with even $i$ to $y$ is an onto p-morphism onto $K_2$: the even $y_i$ form a kernel (see `kernel-proof.md`). **Q.E.D.**

**Check.** The list agrees with a brute-force enumeration of all kernel partitions of $C_m$ for $m=3,4,5,6,7,9$ (`scripts/pmorphic_images.py`): for example the images of $C_9$ are the reflexive point, $C_1$, $C_3$ and $C_9$, and those of $C_6$ are the reflexive point, $K_2$, $C_1$, $C_2$, $C_3$ and $C_6$.

## Corollary 3: an infinite independent family

Recall that a frame with a central point is *absent* if its partitions almost surely do not exist, and *present* if they almost surely exist.

**Corollary 3.**

1. For every odd prime $p$, $C_p$ is a **minimal** absent frame: it is absent, and its only smaller p-morphic images, the reflexive point and $C_1$, are present.
2. Let $\Phi=\{\chi_{C_p}:p\text{ an odd prime}\}$. Then $\Phi\subseteq ML^{as}\setminus ML^{r}$, and for every odd prime $p$

$$
ML^{r}\cup\big(\Phi\setminus\{\chi_{C_p}\}\big)\not\models\chi_{C_p}.
$$

   The same holds with $\chi_{K_2}$, $\chi_{K_5}$, $\chi_{K_9}$ and $\chi_{20}$ added on the left.
3. For the other $m\ge2$ the formula $\chi_{C_m}$ is almost surely valid but redundant: for even $m$ it follows from $\chi_{K_2}$, and for odd composite $m$ it follows from $\chi_{C_p}$ for any prime $p$ dividing $m$.

*Proof.* (1) $C_p$ is absent by Theorem 1. By Theorem 2 its images are the reflexive point, $C_1$ and $C_p$. Both smaller ones are present. A frame maps onto the reflexive point exactly when every point has a successor, which fails with probability at most $nq^{n}$. For $C_1$, split the points into two halves; the halves form a $C_1$-partition when every point has a successor in each half, which fails with probability at most $2n\,q^{\lfloor n/2\rfloor}$. (This is Lemma 2 of `four-point-frames.md` with no anchors.)

(2) $\chi_{C_p}\in ML^{as}$ by Theorem 1 and Lemma 3.26 of the thesis, and $\chi_{C_p}\notin ML^{r}$ because $C_p$ has a central point (Theorem 3.30). For the independence, the frame $C_p$ is a counter-model, exactly as in Theorem 1 of `frame-20-proof.md`:

- $C_p\models ML^{r}$, since $C_p$ is a p-morphic image of $\mathcal F^{r}$.
- $C_p\models\chi_{C_{p'}}$ for every odd prime $p'\ne p$, since by Theorem 2 $C_{p'}$ is not an image of $C_p$. For the same reason $C_p$ validates $\chi_{K_2}$, $\chi_{K_5}$, $\chi_{K_9}$ and $\chi_{20}$.
- $C_p\not\models\chi_{C_p}$.

(3) By Theorem 2, $C_m$ maps onto $K_2$ for even $m$ and onto $C_p$ for $p\mid m$. Apply Theorem 3.34 of the thesis. **Q.E.D.**

## What this gives

- **A correct infinite independent family in $\Xi^{as}$.** In the notation of Goranko (2020), $\Phi$ is an infinite subset of $\Xi^{as}_U$ none of whose members follows from the others over $ML^{r}_U$, in the sense of $\models^{fr}_{fin}$. This is what Proposition 4.7 there asserts. It supports Conjecture 4.8 (that $ML^{as}$ is not finitely axiomatisable over $ML^{r}$) to the same extent that Proposition 4.7 was meant to; it does not prove the conjecture, because a finite axiomatisation need not consist of formulae of the form $\chi_{\mathcal F}$.
- **A second proved axiom from four points.** $C_3$ is frame 98 of `four-point-frames.md`, so that frame is now proved absent and, being minimal, gives an independent axiom next to frame 20.
- **The minimal absent frames are not bounded in size.** There is one with $p+1$ points for every odd prime $p$.

**What the proofs rest on.** Theorem 1 is self-contained apart from the formula for $\Phi_{\mathcal F}$. Theorem 2 is elementary. Corollary 3 uses the thesis's Theorem 3.30, Lemma 3.26 and Theorem 3.34 (Proposition 3.5, Lemma 2.3 and Proposition 4.4 in Goranko 2020). Richardson's theorem is used only in a remark.
