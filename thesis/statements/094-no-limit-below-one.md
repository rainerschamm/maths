# Corollary 94: Six frames without a limiting probability, of a different kind

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

**Corollary 94.** Let $p=\tfrac12$ and let $\mathcal F$ satisfy the hypotheses of [Theorem 92](092-ties-almost-absent.md) and of [Theorem 93](093-mutual-pair-with-anchor.md). Then

$$
\liminf_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=0\qquad\text{and}\qquad\limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})\ge c_*>0 .
$$

So $\chi_{\mathcal F}$ has no asymptotic probability. This holds for the six-point classes 16096495, 16103279, 16113007, 20315515, 20446587 and 20446843.

*Proof.* By Theorem 92 the probability tends to $0$ along every sequence of sizes outside a set of density $0$. By Theorem 93 it is at least $c_*$ for all $n$ in the sets $\mathcal N_q$, $q\ge q_0$, which are not empty. That the six classes satisfy both sets of hypotheses is checked by `CentralFrames.criterionWithTies` and `CentralFrames.anchoredMutualPair`. **Q.E.D.**

**Remarks.**

- **Consistency of the two theorems.** They must not contradict each other: the sizes of $\mathcal N_q$ have to be exceptional in the sense of Theorem 92. They are. For $n\in\mathcal N_q$ and $k=q$, $n2^{-k}=\varsigma=2q+O(\sqrt q)$ and $K$ is $q$ or $q+1$, so $n2^{-k}/(2K)=1+O(q^{-1/2})$ and $\chi$ of it is $O(1/q)$, below the threshold $2(C+1)\ln L/L$ of Theorem 92.
- **How this differs from [Corollary 74](074-oscillating-at-half.md).** There the upper limit is $1$: at the exceptional sizes the expected number of configurations grows like $\sqrt L$ and a partition exists almost surely. Here the expected number at the best sizes stays bounded; numerically it approaches about $0.09$. If the number of configurations is asymptotically Poisson, as one would expect, the probability of a partition at the best sizes tends to about $1-e^{-0.09}\approx0.08$, and the upper limit is strictly between $0$ and $1$. Only the lower bound $c_*$ is proved here. *Added in December 2026:* [Theorem 159](159-upper-limit-below-one.md) proves the upper bound $\limsup\le0.0899$ by the first moment with its constant over all partitions, and [Corollary 160](160-upper-limit-lower-bound.md) shows that the upper limit is at least $\lambda^*/(1+\lambda^*)=0.08247\ldots$ (*corrected 22 December 2026: it said "gives $c_*=0.0825$"; the corollary bounds the upper limit, not the constant of the proof, and the value was rounded up*); [Theorem 161](161-poisson-limit.md) proves the Poisson limit: the upper limit is exactly $1-e^{-\lambda^*}=0.0860$.
- **In the classifier** these classes have the status OSCILLATING, which means "no limiting probability". The sixteen classes that have it by Theorems 71 and 73 have upper limit $1$. (*Added 11 December 2026:* in the classifier these sixteen are settled by [Theorem 83](083-anchor-families.md)(b), which extends Theorems 71 and 73; eight more six-point classes are oscillating by [Theorem 147](147-cut-off-cluster-reached-by-the-anchor.md), also with upper limit $1$.)
- **In terms of the formula.** $\chi_{\mathcal F}$ is valid in almost all frames of most sizes; at the sizes of $\mathcal N_q$ it fails in a positive proportion of the frames, at least $c_*$ and, numerically, about one in twelve.
- *Rests on Theorems 92 and 93, which have each been checked by two AI sessions, not by a person.*

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: both halves, and their consistency (the sizes $\mathcal N_q$ lie in the exceptional set of Theorem 92). For each of the six frames, built again from (P1) to (P3), $S_0$ is the only proper subset that is neither excluded nor crudely bounded.
- *Lean: verified (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S094`, `S094_six` (`Maths/Statements/S093.lean`), at p = 1/2, unconditionally for the six classes 16096495, 16103279, 16113007, 20315515, 20446587, 20446843 (with Theorem 92 in Lean): lim inf 0, lim sup at least c*, no limit. **Not verified:** that these are exactly the classes with the hypotheses. No error found. Only the standard axioms; the Lean statement was read by the author.
