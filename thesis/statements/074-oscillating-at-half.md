# Corollary 74: Four frames without a limiting probability at p = 1/2

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Corollary 74.** Let $p=\tfrac12$ and let $\mathcal F$ be one of the frames 13111, 14139, 15159, 30077. Then

$$
\liminf_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=0\qquad\text{and}\qquad\limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=1 .
$$

So $\chi_{\mathcal F}$ has no asymptotic probability on finite frames with the uniform distribution: it is valid in almost all frames of most sizes, and fails in almost all frames of infinitely many other sizes. These frames are *oscillating* in the sense of [classification.md](../classification.md).

*Proof.* The four frames satisfy the hypotheses of [Theorem 71](071-almost-absent.md) and of [Theorem 73](073-present-at-exceptional-sizes.md) (the same frames in two descriptions; in both, $s$ is the point without a loop, $c$ the point that every point has an arrow to, $y$ the third point that has no arrow to $s$, and the fourth point is the host of $y$).

*Sizes with probability near $0$.* By [Corollary 72](072-almost-absent-density.md) the probability tends to $0$ along every sequence of sizes for which no point of $\Lambda_n$ lies in $2(1\pm KL^{-1/2}\log L)$, and these are all sizes outside a set of density $0$.

*Sizes with probability near $1$.* For an integer $k\ge5$ let $\varphi(n)=n2^{-k}-2\log_2n$. For $n\ge2^{k+2}$ it increases with $n$, in steps of less than $2^{-k}$. And

$$
\varphi(2^{k+1}k)=-2-2\log_2k<0,\qquad\varphi(2^{k+2}k)=2k-4-2\log_2k>0 .
$$

So there is a size $n_k$ between $2^{k+1}k$ and $2^{k+2}k$ with $|\varphi(n_k)|<1$. The sequence $(n_k)$ satisfies the hypothesis of [Theorem 73](073-present-at-exceptional-sizes.md) with $K=1$, and the probability of an $\mathcal F$-partition tends to $1$ along it. **Q.E.D.**

**Remarks.**

- *How rare the exceptional sizes are.* For each $k$ the sizes with $|n2^{-k}-2L|\le K\sqrt L$ form an interval around $n_k\approx2^{k+1}k$ of relative width about $K/\sqrt k$. So among the sizes up to $N$ their proportion is of order $1/\sqrt{\log N}$: density $0$, but they are not sparse. Roughly one size in $\sqrt{\log_2n}$ is exceptional.
- *In terms of the formula.* $\chi_{\mathcal F}$ is valid in a frame exactly when the frame has no $\mathcal F$-partition. So $P(\chi_{\mathcal F}\text{ is valid})$ comes arbitrarily close to $1$ and to $0$.
- *Relation to earlier results.* Le Bars (2002) showed that the zero-one law fails for frame validity. Frames 215 and 221 have no limiting probability for some $p\ne\tfrac12$ (Corollaries [54](054-type-e-oscillating.md) and [56](056-frame-221-ranges.md)), for an arithmetic reason: the lattice $\Lambda_n$ is coarse when $q$ is small. Here the reason is different. The exponent of the expected number is at most $0$ and reaches $0$ at exactly one position of the lattice, so the frame is present only where the lattice hits that position. Only $p=\tfrac12$ is treated.
- *This rests on [Theorem 73](073-present-at-exceptional-sizes.md)*, which has not been reviewed by a person (it has two AI checks) and whose margin is small. The half of the statement with $\liminf=0$ rests on the first-moment bound of Theorem 71 only.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct: there are infinitely many exceptional sizes ($\varphi$ is increasing on the interval used and changes sign there for $k\ge5$), so $\liminf=0$ and $\limsup=1$. Between the two there is a zone of sizes that neither half covers ($KL^{-1/2}<|\gamma-2|<K'L^{-1/2}\log L$ for the lattice point $\gamma$ nearest to $2$); what is proved is $\liminf=0$, $\limsup=1$ and convergence to $0$ on a set of sizes of natural density $1$.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S074_uncond`, `S074_four_oscillating`, `S074_four_frequently` (`Maths/Statements/S073.lean`), with `S074_four_almostAbsent`, `S074_four_MLd`, `S074_sizes`: at p = 1/2 the frames 13111, 14139, 15159, 30077 oscillate (lim inf 0, lim sup 1), including the sizes n_k with |n_k 2^(-k) − 2 log₂ n_k| < 1. No error found. Only the standard axioms; the Lean statement was read by the author.
