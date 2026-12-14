# Theorem 14: Cycle frames are absent

*Formerly Theorem 1 of cycle-frames-proof.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

For $m\ge1$ let $C_m$ be the frame with points $x,y_1,\dots,y_m$ in which $x$ is central (a loop at $x$, and arrows to and from every $y_i$) and the only other arrows are

$$
y_1\to y_2\to\dots\to y_m\to y_1 .
$$

So the $y$'s form a directed cycle of length $m$. For $m\ge2$ no $y_i$ has a loop. For $m=1$ the "cycle" is a loop at $y_1$, and $C_1$ is the complete 2-point frame. $C_2$ is the frame $K_6$ of [Theorem 6](006-pattern-6-absent.md), and $C_3$ is frame 98 of `four-point-frames.md`.

What is proved about these frames:

- **Theorem 14.** For every $m\ge3$, $C_m$-partitions almost surely do not exist. More generally this holds for every frame with a central point whose other points carry a loopless oriented graph on at least three points.
- **[Theorem 15](015-cycle-frame-images.md).** The p-morphic images of $C_m$ are exactly: the single reflexive point, $C_d$ for the divisors $d$ of $m$, and (only for even $m$) the kernel frame $K_2$.
- **[Corollary 16](016-cycle-axioms.md).** The formulae $\chi_{C_p}$, for odd primes $p$, are almost surely valid, are not in $ML^{r}$, and none of them follows from $ML^{r}$ together with all the others.

[Corollary 16](016-cycle-axioms.md) is the statement of Proposition 4.7 of Goranko (2020), for a different family of frames. The family used there does not seem to be independent (README, section 5).

Random frames are as in the thesis: $n$ points, each of the $n^{2}$ arrows present independently with probability $p$, $q=1-p$, and $L=\log_{1/q}n$, so that $q^{L}=1/n$.

**Theorem 14.** Let $\mathcal F$ be a frame with a central point $x$ and $m\ge3$ other points $y_1,\dots,y_m$ such that

- no $y_i$ has a loop, and
- for all $i\ne j$, at most one of the arrows $y_i\to y_j$, $y_j\to y_i$ is present.

Then for every fixed $0<p<1$ and all sufficiently large $n$,

$$
E[X^{n}_{\mathcal F}]\le \tfrac52L\,(mn)^{\frac52L}\,e^{-n^{1/6}/2}+2\left(m\,n^{-1/4}\right)^{\frac52L}.
$$

Both terms tend to $0$ faster than any power of $n$. So $\mathcal F$-partitions almost surely do not exist, and $\chi_{\mathcal F}\in ML^{as}\setminus ML^{r}$. In particular this holds for $C_m$, $m\ge3$.

(This theorem is now a special case of the sparse-frame theorem in [Theorem 17](017-sparse-frames.md), which has a different proof. The first-moment proof here is kept because it also bounds the expected number of partitions.)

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

## Remarks and checks

- *Where $m\ge3$ is used.* Only in Step 3: the smallest of $m$ clusters with at most $\frac52L$ points in total has fewer than $L$ points, so the central cluster cannot be expected to send arrows into it. For $m=2$ the two clusters can both have about $L$ points and this argument fails. Those frames (patterns 0, 2 and 4) have kernels and are covered by [Theorem 3](003-frames-with-kernel.md).
- *Which frames are new.* By Richardson's theorem a finite digraph without odd directed cycles has a kernel. So among the frames covered by Theorem 14, the ones that are not already absent by [Theorem 3](003-frames-with-kernel.md) are among those whose $y$-part contains an odd directed cycle. $C_m$ for odd $m$ is the simplest example. Among the 4-point frames the only one is frame 98.
- *The bound is crude.* For $p=\tfrac12$ the intermediate bound (2) is above the exact first-moment sum at every $n$ checked, and far from it:

  | | $n=20$ | $40$ | $80$ | $160$ |
  |---|---|---|---|---|
  | $C_3$: exact $\log_{10}$ of the sum | $-6.5$ | $-9.9$ | $-14.1$ | $-19.5$ |
  | $C_3$: $\log_{10}\sum_sT_s$ | $0.3$ | $-0.1$ | $-0.6$ | $-2.2$ |
  | $C_5$: exact | $-18.8$ | $-30.0$ | $-47.7$ | |
  | $C_5$: $\log_{10}\sum_sT_s$ | $-0.4$ | $-2.9$ | $-4.6$ | |

  The closed form of the theorem only drops below $1$ between $n=10^{20}$ and $10^{30}$. As in [Theorem 13](013-frame-20-absent.md), this does not affect the limit. The exact values are from `FullSum` in `java/`.

- Checked by a second AI session in December 2026 (the last statements without a recorded check), not reviewed by a person. Correct for every $p$, with no lattice effect; the table was reproduced. One remark was false as worded and is corrected above: a frame whose $y$-part contains an odd directed cycle can still have a kernel (a 3-cycle whose three points all point to a sink), so the frames not covered by Theorem 3 are *among* those with an odd directed cycle. The claim for four points (only frame 98) is right.
- *Lean: verified, limit only (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S014` (`Maths/Statements/S014.lean`, analysis in `Maths/Random/CycleFrameSum.lean`): the general theorem (a central point, no loops elsewhere, at most one direction between two points, at least four points) for 0 < p < 1. **Not verified:** the explicit bound. Only the standard axioms; the Lean statement was read by the author. No error found.
