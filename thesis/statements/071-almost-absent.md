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

The largest value grows like $0.18\sqrt L$. So at the sizes where the lattice contains a point very close to $2$, the first moment does not rule out a partition, and it does not show that one exists either. If the probability there stays away from $0$, these four frames have **no limiting probability at $p=\tfrac12$**: the formula $\chi_{\mathcal F}$ would be valid in almost all frames of most sizes, and fail in a positive fraction of the frames of the others. That would be a failure of convergence in the uniform case, which the results so far only showed for other $p$. It is not proved, and settling it needs a second-moment computation at a count that grows only like $\sqrt{\log n}$.

Because of this the four frames are **not** classified as absent. They have their own status, *almost absent* (`CentralFrames.almostAbsent`, status ALMOST_ABSENT), defined in `classification.md`: the probability tends to $0$ along a set of sizes of density $1$. If it also fails to tend to $0$ along the rest, they are *oscillating*.

**Why.** $Y$ is a single point $v$ chosen among the roughly $L$ points of the class, cut off from $C$ and tied to $S$; that costs $n^{-2}$ and gains the factor $L$ from the choice. In [Theorem 70](070-cut-off-chain.md) the point was forced, not chosen, which is the difference between $1/\log n$ and $\sqrt{\log n}$.
