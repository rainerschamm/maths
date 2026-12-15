# Theorem 71: Absent at almost all sizes

*Formerly Theorem O of remaining-frames.md. Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Theorem 71.** Let $p=\tfrac12$. Let $\mathcal F$ have non-central points $s,c,y$ such that

- $s$ has no loop and $N_s=\{s,c,y\}$;
- $N_c=\emptyset$;
- $c$ has no arrow to $y$.

Then

$$
P(\text{an }\mathcal F\text{-partition exists})\le\exp\Big(L\,\psi_O(n)+O(\log^{2}L)\Big)+o(1),\qquad\psi_O(n)=\max_{\gamma\in\Lambda_n}\big(1+\ln\gamma-\tfrac\gamma2\big)-\ln2\le0 .
$$

Here $\Lambda_n=\{n2^{-i}/L\}$ is the lattice of [Theorem 52](052-type-e.md), and $\psi_O(n)=0$ only if $2\in\Lambda_n$. Near that position $\psi_O\approx-\frac18(\gamma-2)^{2}$ for the lattice point $\gamma$ nearest to $2$.

*Proof.* Outside an event of probability $e^{-L^{2}/4}$, no set of fewer than $L-2\log_2L$ points receives an arrow from every point (the expected number of such sets with $j$ points is at most $n^{j}e^{-(n-j)2^{-j}}\le e^{(\ln2)L^{2}-(1-o(1))L^{2}}$). In a partition: $S$ is independent, $Z(S)\setminus S=C\cup Y$, $C$ receives an arrow from every point, no point of $C$ sends an arrow into $Y$, and either no point of $S$ sends an arrow into $Y$ or every one does. Count pairs $(S,Y)$ with $Y\subseteq Z'=Z(S)\setminus S$, $|Z'\setminus Y|\ge L-2\log_2L$. Given $S$ and $Z'$ with $|Z'|=z$, a set $Y$ of $y$ points qualifies with probability at most $2^{-y(z-y)}(1-2^{-y})^{k}$.

- *$y=1$.* The term is $z\,2^{-(z-1)}2^{-k}$, and $E[X2^{-X}]\le C(1+U_k)e^{-U_k/2}$. So this part is at most $\frac Cn\sum_ka_k(1+U_k)^{2}e^{-U_k/2}$. For $1\le U_k\le L^{3}$ the term is $\exp\big(L(1+\ln\gamma-\frac\gamma2-\ln2)+O(\log^{2}L)\big)$ with $\gamma=U_k/L\in\Lambda_n$; the other $k$ are negligible as in [Lemma 65](065-weighted-independent-sets.md).
- *$y=2$.* The term is at most $16z^{2}4^{-z}(\frac34)^{k}$, and $4^{-z}\le2^{-z}\,L^{2}/n$ because $z\ge L-2\log_2L$. By [Lemma 65](065-weighted-independent-sets.md) this part is $n^{-1-0.415+1+o(1)}$.
- *$y\ge3$.* As in [Theorem 66](066-cut-off-piece.md) the terms add up to at most $Cz^{3}8^{-z}\le Cz^{3}2^{-z}L^{4}/n^{2}$, and this part is $n^{-1+o(1)}$.

**Q.E.D.**

| Frame | absent arrows | $s$ | $c$ | $y$ |
|---|---|---|---|---|
| 14139 | 13 23 24 34 43 44 | $y_4$ | $y_2$ | $y_3$ |
| 13111 | 14 23 24 33 34 43 44 | $y_3$ | $y_2$ | $y_4$ |
| 15159 | 14 23 24 33 43 44 | $y_3$ | $y_2$ | $y_4$ |
| 30077 | 12 24 32 34 44 | $y_4$ | $y_3$ | $y_2$ |

## Remarks and checks

**What happens at the excluded sizes.** The exact expected number of configurations for frame 14139 (`scripts/critical_frames_expected.py`):

| $L\approx$ | 20 | 40 | 80 | 160 | 320 | 640 |
|---|---|---|---|---|---|---|
| largest over a period | $0.41$ | $0.72$ | $1.2$ | $2.0$ | $3.1$ | $4.7$ |
| smallest over a period | $0.11$ | $0.028$ | $1.2\times10^{-3}$ | $2\times10^{-6}$ | $3\times10^{-12}$ | $4\times10^{-24}$ |

The largest value grows like $c\sqrt L$ with $c$ rising slowly to $1/(2\sqrt{2\pi})\approx0.199$ (it is $0.18$ to $0.19$ in the range of the table). So at the sizes where the lattice contains a point very close to $2$, the first moment does not rule out a partition. [Theorem 73](073-present-at-exceptional-sizes.md) shows by a second moment that at those sizes a partition exists with probability tending to $1$. Hence these four frames have **no limiting probability at $p=\tfrac12$** ([Corollary 74](074-oscillating-at-half.md)): the formula $\chi_{\mathcal F}$ is valid in almost all frames of most sizes and fails in almost all frames of infinitely many others. Between the two there is a zone of sizes that neither half covers ($KL^{-1/2}<|\gamma-2|<K'L^{-1/2}\log L$ for the lattice point $\gamma$ nearest to $2$); what is proved is $\liminf=0$, $\limsup=1$ and convergence to $0$ on a set of sizes of natural density $1$. This is a failure of convergence in the uniform case; the earlier results showed it only for other $p$.

The four frames are therefore **not** absent. Before Theorem 73 they had the holding label *almost absent* (the hypotheses of this theorem are checked by `CentralFrames.almostAbsent`); now they have the status OSCILLATING (`CentralFrames.oscillating`, which checks the hypotheses of Theorem 73). The categories are defined in `classification.md`.

**Why.** $Y$ is a single point $v$ chosen among the roughly $L$ points of the class, cut off from $C$ and tied to $S$; that costs $n^{-2}$ and gains the factor $L$ from the choice. In [Theorem 70](070-cut-off-chain.md) the point was forced, not chosen, which is the difference between $1/\log n$ and $\sqrt{\log n}$.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for $p=\frac12$, with a bound uniform in $n$ (the $O(\cdot)$ and $o(1)$ are uniform, which Corollary 72 needs). Precisions: in the part $y\ge3$, "as in Theorem 66" needs $u=\min(y,z-y)\ge3$ and $z\ge L-2\log_2L+3$, both of which hold; the error term is in fact $O(\log L)$, not only $O(\log^2L)$, which would narrow the unsettled zone to $|\gamma-2|\ge K\sqrt{\log L/L}$. The table was reproduced. `CentralFrames.almostAbsent` tests exactly the hypotheses; every class with at most six points that satisfies them is absent or oscillating, none present.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S071`, `S071_term`, `s071AlmostAbsent`, `s071Oscillating` (`Maths/Statements/S071.lean`, `Maths/Random/S071*.lean`), at p = 1/2, with a per-k bound instead of the book's form and an exceptional window narrower than the book's (about √(108 ln L/L)). No error found. Only the standard axioms; the Lean statement was read by the author.
