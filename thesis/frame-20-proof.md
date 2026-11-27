# Frame 20: a provably independent axiom from four points

*Written in November 2026 as a follow-up to `four-point-frames.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

This note has two parts:

1. **Independence.** A general criterion for when $\chi_{\mathcal F}$ is redundant. It turns the TRANSFER/OPEN split of `four-point-frames.md` into an exact statement about axioms.
2. **Frame 20.** A first-moment proof that partitions of the 4-point frame 20 almost surely do not exist.

Together they give the first 4-point formula that is almost surely valid, not valid in $\mathcal F^r$, and provably not derivable from any of the other formulae $\chi_{\mathcal F_1}$.

## Part 1: when is $\chi_{\mathcal F}$ redundant?

**Prior work.** The content of this part is in Goranko (2020): Proposition 4.4 there states that $\mathcal G\twoheadrightarrow\mathcal F$ iff $\chi_{\mathcal F}\models^{fr}_{fin}\chi_{\mathcal G}$, and the remark after Proposition 4.6 reduces the search to minimal frames. It is kept here because the rest of the notes refer to it. One caution: the independent family of Proposition 4.7 of that paper does not seem to be independent, since its frames all have kernels (see the README, section 4).

Theorem 3.34 gives one direction: if $\mathcal F$ maps p-morphically onto $\mathcal F_1$, then $\chi_{\mathcal F_1}\models\chi_{\mathcal F}$. Here $\models$ is frame consequence, as in the thesis: every frame that validates the left side validates the right side. The converse also holds, in a strong form.

**Theorem 1.** Let $\mathcal F$ be a finite frame with a central point. Let $\Gamma$ consist of $ML^{r}$ together with the formulae $\chi_{\mathcal F_1}$ for **all** finite frames $\mathcal F_1$ that are not p-morphic images of $\mathcal F$. Then $\Gamma\not\models\chi_{\mathcal F}$.

*Proof.* The frame $\mathcal F$ itself is a counter-model.

- $\mathcal F\models ML^{r}$. By Theorem 3.30, $\mathcal F$ is a p-morphic image of $\mathcal F^{r}$. Validity of modal formulae, including those with the universal modality $\mathbf A$, is preserved under onto p-morphisms. So every formula valid in $\mathcal F^{r}$ is valid in $\mathcal F$.
- $\mathcal F\models\chi_{\mathcal F_1}$ for every $\mathcal F_1$ in $\Gamma$. $\mathcal F$ has diameter $2$, since every point reaches every other through the central point. So Lemma 3.26 applies: $\mathcal F\nvDash\chi_{\mathcal F_1}$ would mean $\mathcal F_1$ is a p-morphic image of $\mathcal F$, which is excluded.
- $\mathcal F\nvDash\chi_{\mathcal F}$. Again by Lemma 3.26, since the identity is an onto p-morphism. **Q.E.D.**

Two facts about p-morphic images of $\mathcal F$ are useful here.

- **They are smaller or isomorphic.** An onto p-morphism between frames of the same size is a bijection, and a bijective p-morphism is an isomorphism (the back condition gives $sRt$ whenever $f(s)Rf(t)$).
- **They have a central point.** This was shown in `four-point-frames.md`.

Now call a frame $\mathcal F$ with a central point **absent** if $\mathcal F$-partitions almost surely do not exist, so that $\chi_{\mathcal F}\in ML^{as}\setminus ML^{r}$.

**Corollary 2.** Let $\mathcal A$ be the set of formulae $\chi_{\mathcal F}$ with $\mathcal F$ absent. For an absent frame $\mathcal F$, the following are equivalent:

- (a) $\chi_{\mathcal F}$ follows from $ML^{r}$ together with the other members of $\mathcal A$;
- (b) $\mathcal F$ maps p-morphically onto a smaller absent frame.

*Proof.* (b)⇒(a) is Theorem 3.34. For (a)⇒(b), suppose $\mathcal F$ has no smaller absent image. Its only other images are isomorphic to $\mathcal F$, and they give the same formula up to renaming the variables. So no other member of $\mathcal A$ comes from an image of $\mathcal F$, and Theorem 1 shows that $\chi_{\mathcal F}$ does not follow from them. **Q.E.D.**

So the **irredundant candidate axioms** are exactly the absent frames with no smaller absent image. Moreover, each of them is independent of all the others *simultaneously*, not just of any finite subset.

| Points | Irredundant absent frames | Status |
|---|---|---|
| 2 | $F_2$ ($y$ without loop) | proved (`kernel-proof.md`) |
| 3 | pattern 1 ($K_5$), pattern 9 ($K_9$) | proved (`one-loop-frame-proof.md`, `pattern-9-frame-proof.md`) |
| 4 | the 18 fast decayers of `four-point-frames.md`, and frames 93, 107, 311 and 371; possibly also 215, 221, 319 | the 18 are proved in `sparse-frames-proof.md` (frame 20 also below), 93 and 107 in `host-frames-proof.md`, 311 and 371 in `critical-frames-proof.md`; the other three are open |
| $p+1$, $p$ an odd prime | the cycle frame $C_p$ | proved (`cycle-frames-proof.md`) |

The 3-point frames $K_3$, $K_4$ and $K_6$ (patterns 0, 2, 6) are redundant, since they all map onto $F_2$. The 23 TRANSFER frames at 4 points are redundant as well.

This also answers the question left open in `one-loop-frame-proof.md` and `pattern-9-frame-proof.md`: $\chi_{K_5}$ and $\chi_{K_9}$ do **not** follow from $\chi_{K_3}$, $\chi_{K_4}$, or any other $\chi_{\mathcal F_1}$ that is not an image.

## Part 2: frame 20

### The frame

Frame 20 has points $x,y_1,y_2,y_3$, with $x$ central (loop, and arrows to and from every $y_i$). Among the $y$'s there are only two arrows: $y_1\to y_3$ and the loop at $y_2$.

So $y_1$ and $y_3$ have no loops, $y_2$ is not connected to $y_1$ or $y_3$ in either direction, and $y_3$ has no arrow to $y_1$. Frame 20 has no kernel and no smaller central image (checked by `CentralFrames`), so by Corollary 2 its formula is irredundant once it is shown to be absent.

**Theorem 3.** For every fixed $0<p<1$, with $q=1-p$ and $L=\log_{1/q}n$, and all sufficiently large $n$,

$$
E[X^n_{20}]\le \tfrac32 L\,(2n)^{\frac32 L+1}e^{-p\,n^{1/4}}+2^{1+\frac32 L}\,n^{\,1-\frac{3}{16}L}.
$$

Both terms tend to $0$ faster than any power of $n$ (the second is $e^{-c(\log n)^2}$). So frame 20 is absent, and by Corollary 2

$$
\chi_{20}\in ML^{as}\setminus ML^{r},\qquad\text{and }\chi_{20}\text{ is not implied by }ML^{r}\cup\{\chi_{\mathcal F_1}:\mathcal F_1\not\cong\text{frame }20\}.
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

**Step 2: sum over $k_2$ with the binomial theorem.** Choose $P_1$ and $P_3$ first, then $P_2$ from the remaining $N=n-s$ points; $A$ is the rest, so $a=N-k_2$. Put $X=q^{2s}$ and $Y=(1-q^{k_1})(1-q^{k_3})$. As in `one-loop-frame-proof.md`, adding the term $k_2=N$ and using the mean value theorem,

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

### Remarks

**Why frame 20 is "easy".** $P_1$ and $P_3$ both have to be dominated by $A$ (each is kernel-like), and they also have no arrows between them in one direction. That costs the factor $q^{k_1k_3}$, which is $q^{\Theta(L^2)}$ at the relevant sizes. This is the source of the $e^{-c(\log n)^2}$ decay. The proof uses only the cruder consequence $k_1^2+k_3^2+k_1k_3\ge\frac34s^2$. It never needs the Poisson estimates of the kernel and pattern-6 proofs, because the decay is so fast.

**How sharp the bound is.** For $p=\tfrac12$:

| $n$ | exact $\log_{10}E$ | $\log_{10}\sum_sT_s$ from (2) | closed form of Theorem 3 |
|---|---|---|---|
| 10 | $-4.2$ | $-0.3$ | – |
| 50 | $-13.1$ | $-4.4$ | – |
| 200 | $-26.3$ | $-10.2$ | – |
| $10^3$ | $-50.4$ | $-18.8$ | $+52.6$ |
| $10^6$ | $-272$ | $-85$ | $+189$ |
| $10^{12}$ | $-1369$ | – | $+533$ |
| $10^{16}$ | $-2609$ | – | $-119$ |
| $10^{30}$ | $-10200$ | – | $-485$ |

The intermediate bound (2) is already below $1$ at $n=10$. The closed form only becomes effective between $n=10^{12}$ and $10^{16}$, because Step 4 trades $e^{-pn^{1/4}}$ against $(2n)^{3L/2}$. As with the pattern-9 proof, this is harmless for a limit statement. The exact values come from `FullSum` ($n\le200$) and `TruncatedSum` (larger $n$) in `../java`.

**What is still unproved.** Theorem 1 and Corollary 2 rest on the thesis's Theorem 3.30, Lemma 3.26 and Theorem 3.34, and on the standard fact that onto p-morphisms preserve validity in the language with $\mathbf A$. They do not depend on any of the new numerics. Theorem 3 is self-contained.
