# Theorem 92: Equality in the criterion: absent at almost all sizes

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p, with a hypothesis that depends on $p$; the classifier uses $p=\tfrac12$. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

In [Theorem 90](090-criterion-with-leaves.md) the costs must be less than the gains. If they are equal, and one of the costs is that of a chain or of a tied leaf, the bound still tends to $0$ for most sizes: the number of chains reaches its maximum $4^{K}$ only at special positions of $n$. The four five-point frames of [Theorem 71](071-almost-absent.md) are of this kind.

## Statement

Call a set $S$ *sharply bounded with equality* (for the given $p$) if it satisfies the definition of "sharply bounded with leaves" of Theorem 90 with the requirement (S) replaced by

$$
\sum_{t\in R_0}\delta_t=\sum_{u\text{ paid}}\gamma_u ,
$$

where for at least one core point $t$ the cost $\delta_t$ is taken from the third or fourth line of its definition (a capped or a tied leaf).

Let $K=\lfloor L-\log_{1/q}L\rfloor$ and, as in the addendum to [Lemma 89](089-capped-clusters-on-cycles.md) but with a constant $c_5>0$ that may depend on $\mathcal F$ as well as on $q$,

$$
g(n)=\min\Big(c_5,\ \min_{k\in\mathbb Z}\chi\Big(\frac{nq^{k}}{2K}\Big)\Big),\qquad\chi(t)=t-1-\ln t\ \ge0 .
$$

**Theorem 92.** Let $0<p<1$ and let $\mathcal F$ be a frame with a central point. Suppose that every $S\subsetneq V$ is excluded, crudely bounded, sharply bounded with leaves, or sharply bounded with equality. Then there is a constant $C$ with

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le(\log n)^{C}\,e^{-Kg(n)}
$$

for all large $n$. Hence the probability tends to $0$ along every sequence of sizes with $g(n)\ge2(C+1)\ln L/L$, and these are all sizes outside a set of density $0$.

`CentralFrames.criterionWithTies` checks the hypothesis for $p=\tfrac12$; the frames that satisfy it and are not settled otherwise have the classifier status ALMOST_ABSENT, together with those of Theorem 71.

## Proof

Everything is as in the proofs of Theorems 88 and 90, except for the sets $S$ that are sharply bounded with equality. For such a set, section 6 of the proof of Theorem 90 is used unchanged up to the application of Lemma 89. There, for the core point $t$ whose cost comes from a capped or tied leaf, we use the addendum to Lemma 89: the cycle of $t$ contributes the additional factor $e^{-Kg(n)}$. (The numbers $\theta$ of the tied indices are $q^{d+\sum m k_u}$, powers of $q$, as the addendum requires.) So the sum over the good configurations is at most

$$
L^{C}\,n^{\,\sum\delta_t-\sum\gamma_u}\,e^{-Kg(n)}=L^{C}e^{-Kg(n)} .
$$

All other contributions are at most $L^{C}n^{-\varepsilon}$, and $n^{-\varepsilon}\le e^{-Kg(n)}$ for large $n$ if $c_5$ is replaced by $\min(c_5,\varepsilon\omega)$. This proves the bound.

*The sizes.* If $g(n)\ge2(C+1)\ln L/L$, then $Kg(n)\ge(C+1)\ln L$ for large $n$ (as $K\ge L/2$) and the bound is at most $1/L$. Otherwise, for large $n$ (so that $\delta_L:=2(C+1)\ln L/L<c_5$), there is an integer $k$ with $\chi(nq^{k}/(2K))<\delta_L$. Outside $[\tfrac12,\tfrac32]$ we have $\chi\ge\chi(\tfrac32)>0.09>\delta_L$, so $|nq^{k}/(2K)-1|\le\tfrac12$; and $\chi(t)\ge\tfrac13(t-1)^{2}$ for $|t-1|\le\tfrac12$. So

$$
\Big|\frac{nq^{k}}{2K}-1\Big|\le\sqrt{3\delta_L} .
$$

For the sizes $n$ with a given value of $K$ and a given $k$ this is an interval around $2Kq^{-k}$ of relative length $2\sqrt{3\delta_L}$. A block of sizes $[N,N/q)$ meets at most four such intervals (two values of $k$, and at most two values of $K$, which changes at most once in the block for large $N$), so the proportion of exceptional sizes in the block is at most a constant times $\sqrt{\ln L/L}$, which tends to $0$. Hence the exceptional sizes have density $0$. **Q.E.D.**

## Remarks

- **The four frames of Theorem 71.** The five-point frames 13111, 14139, 15159, 30077 satisfy the hypothesis (this is checked in `CentralFramesTest`), and for them the exceptional position is the one found in Theorem 71: there it is $n2^{-k}=2L$, here $n2^{-k}=2K$, which differ by a relative $\log L/L$, far inside the window of width $\sqrt{\log L/L}$; the two bounds differ by a power of $L$ at most. (The hypotheses of Theorem 71 itself are more general: 163 six-point classes satisfy them and not those of this theorem, among them the sixteen oscillating ones.) They are oscillating ([Corollary 74](074-oscillating-at-half.md)): at the exceptional sizes a partition exists with probability tending to $1$. So the conclusion of this theorem cannot in general be improved to absence.
- **What it settles at six points.** The hypothesis holds for 20 classes that are not settled as absent by the theorems before Theorem 91 (and for 32 that are absent by a kernel or a smaller absent image). Fourteen of them are the chains with a hosted point, which are absent at all sizes by [Theorem 91](091-chain-with-hosted-point.md). The other six (16096495, 16103279, 16113007, 20315515, 20446587, 20446843) get the status ALMOST_ABSENT. (*Added 11 December 2026:* they are now OSCILLATING by [Corollary 94](094-no-limit-below-one.md).)
- **The six classes have the same numbers.** The numerical first-moment value over a period of sizes is the same for all six to the digits computed, so the remark below about class 16103279 very probably applies to all of them.
- **What happens at the exceptional sizes, numerically.** There are three behaviours among frames that satisfy this theorem, and the theorem does not distinguish them.
  - In Theorem 71 the expected number of configurations at the best sizes grows like $0.18\sqrt L$; the frames oscillate.
  - In Theorem 91 it falls like $L^{-3/2}$; the frames are absent.
  - For class 16103279 (absent arrows 15 23 32 35 43 45 55: two clusters without arrows between them, a forced cluster that hangs on one of them, and a hosted point tied to all three) the exact expected number at the best sizes is $0.049$, $0.039$, $0.046$, $0.054$, $0.061$, $0.067$ at $L\approx20,40,80,160,320,640$, and $0.072$, $0.076$, $0.080$, $0.082$, $0.084$, $0.085$ at $L\approx1280,\dots,40960$ (the last six from the second session, with factors $1+o(1)$ dropped). The increments shrink like $1/\sqrt L$, which fits a limit of about $0.09$. If so, this frame is not absent (unless the configurations are strongly clustered) and not present: the probability of a partition would have no limit, with upper limit strictly between $0$ and $1$. That would be a fourth kind of behaviour. Nothing of this is proved; in particular the number is for one set $S$ with a single-point cluster for the hosted point, and the other contributions are bounded only up to a power of $L$. (*Added 11 December 2026:* this is now proved. [Theorem 93](093-mutual-pair-with-anchor.md) and [Corollary 94](094-no-limit-below-one.md) show that the six classes have no limiting probability, and [Theorems 159](159-upper-limit-below-one.md) to [161](161-poisson-limit.md) that the upper limit is exactly $1-e^{-0.0899}=0.0860$.)
- **Ties that the theorem does not cover.** Six further six-point classes have equality in (S) without a capped or tied leaf (the cost comes from a weight $\rho<1$). The addendum has an analogue for weights (the exceptional position is then $1/\rho$), which is not written out. For all six the numerical first-moment value, maximised over a period of sizes at $n\approx2^{16},2^{24},2^{32},2^{40}$, falls like a power of $n$ (between $n^{-0.27}$ and faster than any power), so the criterion is simply not sharp for them and they are very probably absent. (*Added 11 December 2026:* they are absent, two by [Theorem 106](106-two-leaves-tie.md) and four by [Theorem 111](111-seed-on-forced-cycles.md).)
- *Checked by a second AI session, not reviewed by a person.* It found no error in the theorem or the addendum, corrected the claim that this theorem contains Theorem 71 (it covers its four five-point frames only), compared the two theorems on the exact first moment of frame 14139 (no contradiction), and reproduced and extended the numbers for class 16103279.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct; it claims no more than convergence to $0$ at almost all sizes. The addendum to Lemma 89, on which it rests, was checked in all four cases.
- *Lean: verified for every 0 < p < 1 (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S092`, `S092_sizes`, `S092_almostAbsent`, `S092_MLd`, `S092W` (`Maths/Statements/S092.lean`, `Maths/Random/S092*.lean`): the bound (log n)^C e^{−K g(n)} and the density 0 of the exceptional sizes; Lemma 89(b) replaced by its analogue for weight 1/2 (as the remarks say). **Not covered:** a capped leaf whose cost line ties with the Θ-line (q^d = 3/4; never at p = 1/2); the other sets only by Theorems 88 and 90, not 108–110; the rate. The six classes of Theorem 93 satisfy it (`S092_cor`, `decide`). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: with the book's hypothesis (26 December 2026)* (`Maths/Statements/S092Book.lean`; theorems `S092_book`, `S092_book_almostAbsent`): for every 0 < p < 1, including the case of a capped leaf whose cost line ties with the Θ-line, which was open in Lean. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
