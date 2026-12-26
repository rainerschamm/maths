# Theorem 13: Frame 20 is absent

*Formerly Theorem 3 of frame-20-proof.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

### The frame

Frame 20 has points $x,y_1,y_2,y_3$, with $x$ central (loop, and arrows to and from every $y_i$). Among the $y$'s there are only two arrows: $y_1\to y_3$ and the loop at $y_2$.

So $y_1$ and $y_3$ have no loops, $y_2$ is not connected to $y_1$ or $y_3$ in either direction, and $y_3$ has no arrow to $y_1$. Frame 20 has no kernel and no smaller absent image (its only proper image is the one-point reflexive frame) (checked by `CentralFrames`), so by [Corollary 12](012-minimal-absent-frames.md) its formula is irredundant once it is shown to be absent.

**Theorem 13.** For every fixed $0<p<1$, with $q=1-p$ and $L=\log_{1/q}n$, and all sufficiently large $n$,

$$
E[X^n_{20}]\le \tfrac32 L\,(2n)^{\frac32 L+1}e^{-p\,n^{1/4}}+2^{1+\frac32 L}\,n^{\,1-\frac{3}{16}L}.
$$

Both terms tend to $0$ faster than any power of $n$ (the second is $e^{-c(\log n)^2}$). So frame 20 is absent, and by [Corollary 12](012-minimal-absent-frames.md)

$$
\chi_{20}\in ML^{as}\setminus ML^{r},\qquad\text{and }\chi_{20}\text{ is not implied by }ML^{r}\cup\{\chi_{\mathcal F_1}:\mathcal F_1\text{ not a p-morphic image of frame }20\}.
$$

### Proof

**Setup.** Let the clusters be $A$ (sent to $x$, size $a$) and $P_1,P_2,P_3$ (sizes $k_1,k_2,k_3$), all non-empty, with $a+k_1+k_2+k_3=n$. Put $s=k_1+k_3$.

**Step 1: keep six kinds of factor of $\Phi$.** Every factor of $\Phi$ (section 3.3.6) is at most $1$. Keep only:

- the forbidden arrows inside $P_1$ and inside $P_3$, and from $P_3$ to $P_1$: $q^{k_1^2}q^{k_3^2}q^{k_1k_3}$;
- the forbidden arrows between $P_2$ and $P_1\cup P_3$ in both directions: $q^{2k_2 s}$;
- the required arrows from $A$ into $P_1$ and into $P_3$: $(1-q^{k_1})^{a}(1-q^{k_3})^{a}$.

Since $k_1^2+k_3^2+k_1k_3=s^2-k_1k_3\ge\frac34 s^2$,

$$
\Phi\le q^{\frac34 s^2}\cdot (q^{2s})^{k_2}\cdot\big((1-q^{k_1})(1-q^{k_3})\big)^{a}. \tag{1}
$$

**Step 2: sum over $k_2$ with the binomial theorem.** Choose $P_1$ and $P_3$ first, then $P_2$ from the remaining $N=n-s$ points; $A$ is the rest, so $a=N-k_2$. Put $X=q^{2s}$ and $Y=(1-q^{k_1})(1-q^{k_3})$. As in [Theorem 5](005-k5-absent.md), adding the term $k_2=N$ and using the mean value theorem,

$$
\sum_{k_2=1}^{N-1}\binom{N}{k_2}X^{k_2}Y^{N-k_2}\le (X+Y)^N-Y^N\le N X\,(X+Y)^{N-1}.
$$

Now $X+Y=1-q^{k_1}-q^{k_3}+q^{s}+q^{2s}\le 1-\big(q^{k_1}+q^{k_3}-2q^{s}\big)$. By the AM–GM inequality, $q^{k_1}+q^{k_3}\ge 2q^{s/2}$. With $1-z\le e^{-z}$,

$$
(X+Y)^{N-1}\le \exp\!\big(-2(N-1)\,q^{s/2}(1-q^{s/2})\big).
$$

**Step 3: sum over the split of $s$.** For fixed $s$, the number of ways to choose $P_1,P_3$ is $\sum_{k_1+k_3=s}\frac{n!}{k_1!\,k_3!\,(n-s)!}\le\binom{n}{s}2^{s}$. With $N\le n$, this gives

$$
E[X^n_{20}]\le\sum_{s=2}^{n-2}T_s,\qquad T_s=\binom{n}{s}2^{s}\,q^{\frac34 s^2}\cdot n\,q^{2s}\cdot e^{-2(n-s-1)\,q^{s/2}(1-q^{s/2})}. \tag{2}
$$

**Step 4: $s\le\frac32 L$.** Here $q^{s/2}\ge q^{3L/4}=n^{-3/4}$, and $1-q^{s/2}\ge 1-q=p$ because $s\ge2$. For $n$ large enough that $\frac32L+1\le n/2$, we have $n-s-1\ge n/2$, so the exponent in $T_s$ is at least $p\,n^{1/4}$. With $\binom ns\le n^s$ and the other factors at most $1$, $T_s\le 2^sn^{s+1}e^{-pn^{1/4}}$. Summing over at most $\frac32L$ values of $s$ gives the first term of the theorem.

**Step 5: $s>\frac32 L$.** Drop the exponential and $q^{2s}$, and use $\binom ns\le n^s=q^{-sL}$:

$$
T_s\le n\,2^{s}\,q^{\,s(\frac34 s-L)}\le n\,2^{s}\,q^{\,sL/8}=n\,(2n^{-1/8})^{s},
$$

since $\frac34 s-L>\frac98L-L=\frac L8$. For $n\ge2^{16}$ the ratio $2n^{-1/8}$ is at most $\frac12$, so the geometric tail is at most twice its first term: $2n(2n^{-1/8})^{3L/2}=2^{1+\frac32L}n^{1-\frac3{16}L}$. That is the second term. **Q.E.D.**

## Remarks and checks

**Why frame 20 is "easy".** $P_1$ and $P_3$ both have to be dominated by $A$ (each is kernel-like), and they also have no arrows between them in one direction. That costs the factor $q^{k_1k_3}$, which is $q^{\Theta(L^2)}$ at the relevant sizes. This is the source of the $e^{-c(\log n)^2}$ decay. The proof uses only the cruder consequence $k_1^2+k_3^2+k_1k_3\ge\frac34s^2$. It never needs the Poisson estimates of the kernel and pattern-6 proofs, because the decay is so fast.

**How sharp the bound is.** For $p=\tfrac12$:

| $n$ | exact $\log_{10}E$ | $\log_{10}\sum_sT_s$ from (2) | closed form of Theorem 13 |
|---|---|---|---|
| 10 | $-4.2$ | $-0.3$ | – |
| 50 | $-13.1$ | $-4.4$ | – |
| 200 | $-26.3$ | $-10.2$ | – |
| $10^3$ | $-50.4$ | $-18.8$ | $+52.6$ |
| $10^6$ | $-272$ | $-85$ | $+189$ |
| $10^{12}$ | $-1369$ | – | $+533$ |
| $10^{16}$ | $-2609$ | – | $-119$ |
| $10^{30}$ | $-10200$ | – | $-485$ |

The intermediate bound (2) is already below $1$ at $n=10$. The closed form only becomes effective between $n=10^{12}$ and $10^{16}$, because Step 4 trades $e^{-pn^{1/4}}$ against $(2n)^{3L/2}$. As with the pattern-9 proof, this is harmless for a limit statement. The exact values come from `FullSum` ($n\le200$) and `TruncatedSum` (larger $n$) in `java/`.

- Checked by a second AI session in December 2026 (the last statements without a recorded check), not reviewed by a person. The bound and the absence are correct, for every $p$ and along all $n$; the table was reproduced. **The displayed consequence was false as written and is corrected above:** the one-point reflexive frame is a p-morphic image of frame 20 (its only proper image), so $\chi_{20}$ does follow from the formula of that frame; the correct statement excludes the p-morphic images of frame 20 (Theorem 11), or speaks of the formulae of absent frames only (Corollary 12).
- *Lean: verified with the bound as stated (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S013_bound`, `S013`, `S013_fast`, `S013_chi` (`Maths/Statements/S013.lean`, `Maths/Random/S013Sum.lean`), for every 0 < p < 1, under the conditions n ≥ 2^16 and 3L/2+1 ≤ n/2 given here; faster than any power. **Not verified:** that frame 20 is an axiom frame. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claim verified (26 December 2026)* (`Maths/Statements/S013Ax.lean`; theorems `S013_images`, `S013_axiom`, `S013_independent`): frame 20 has exactly one proper image, the one-point reflexive frame, so it is an axiom frame for every 0 < p < 1, with χ independent of the other absent frames. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
