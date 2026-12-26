# Theorem 146: Theorem 71 with a cluster that neither the seed nor the anchor reaches

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

[Theorem 71](071-almost-absent.md) shows that a frame with a seed $s$ whose class holds a cut-off point $y$ is absent at almost all sizes. At the exceptional sizes the expected number of configurations is of order $\sqrt L$, and for the frames of [Theorem 73](073-present-at-exceptional-sizes.md) a partition then exists. This theorem adds a cluster that must lie among the roughly $2L$ points that receive no arrow from the seed, and among those receive no arrow from the single point of $P_y$ either. That costs a power of $n$ at every size, and the frame is absent.

**Theorem 146.** Let $p=\tfrac12$. Let $\mathcal F$ have non-central points $s,c,y,b$ (distinct) such that

- $s$ has no loop and $N_s=\{s,c,y\}$; $N_c=\emptyset$; $c$ has no arrow to $y$ (the hypotheses of Theorem 71);
- $s$ and $y$ have no arrow to $b$, and $N_b\subseteq\{s,c,y\}$ (so $N_b$ is $\{s,y\}$ or $\{s,c,y\}$).

Then $P(\text{an }\mathcal F\text{-partition exists})\to0$ along all sizes. More precisely the part of the bound of Theorem 71 that can be close to $1$ (the term with $|P_y|=1$) is at most $\exp\big(L\ln\tfrac89+O(\log^{2}L)\big)=n^{-0.170+o(1)}$.

Among the six-point classes this applies to exactly the eight classes 3259631, 3276015, 3529975, 3538167, 3657071, 3800303, 8232315, 8363387, which had status ALMOST_ABSENT (Theorem 71 only). With the names of the theorem, their non-central points are $y,a,s,c,b$, where $a$ is a host for $y$, and the absent arrows are $a\to y$, $c\to s$, $c\to y$, $s\to s$, $s\to b$, $y\to s$, $y\to b$, and in addition:

| class | further absent arrows | $(s,c,y,a,b)$ as $y_i$ |
|---|---|---|
| 3259631 | $b\to y$, $s\to y$, loop at $y$ | 4, 2, 5, 1, 3 |
| 3276015 | $s\to y$, loop at $y$ | 4, 2, 5, 1, 3 |
| 3529975 | $b\to y$, $s\to y$ | 5, 2, 4, 1, 3 |
| 3538167 | $s\to y$ | 5, 2, 4, 1, 3 |
| 3657071 | $b\to y$, loop at $y$ | 3, 2, 5, 1, 4 |
| 3800303 | loop at $y$ | 4, 2, 5, 1, 3 |
| 8232315 | $b\to y$ | 5, 2, 3, 1, 4 |
| 8363387 | none | 5, 2, 3, 1, 4 |

So each of them is absent. None of their proper p-morphic images is known to be absent (otherwise the classifier would have given them the status TRANSFER), so they are new minimal absent frames, that is, new irredundant axioms.

*Proof.* We use the proof of Theorem 71 and change only its term with $|Y|=1$. Write $S=P_s$, $C=P_c$, $Y=P_y$, $k=|S|$, $U_k=n2^{-k}$, $a_k=\binom nk2^{-k^{2}}$, $\gamma=U_k/L$.

*What Theorem 71 already gives.* Its proof bounds the probability of a partition by the sum of: an event of probability $e^{-L^{2}/4}$; the parts with $|Y|=2$ and $|Y|\ge3$, which are $n^{-0.415+o(1)}$ and $n^{-1+o(1)}$; the part with $|Y|=1$ and $U_k\notin[1,L^{3}]$, which is $o(1)$ (as in [Lemma 65](065-weighted-independent-sets.md)); and, for each $k$ with $1\le U_k\le L^{3}$, the expected number $T_k$ of pairs $(S,v)$ with $|S|=k$, $v\notin S$, such that the event $E_1(S,v)$ holds:

> $S$ is independent; $v\in Z(S)$; no point of $Z(S)\setminus(S\cup\{v\})$ sends an arrow to $v$; the arrows from $S$ to $v$ are all present or all absent, as $\mathcal F$ prescribes for $s\to y$.

(If $\{v\}=P_y$ in a partition, $E_1(S,v)$ holds: $Z(S)\setminus S=C\cup\{v\}$ and $c\to y$ is absent.) Theorem 71 shows $T_k\le\frac Cn\,a_k(1+U_k)^{2}e^{-U_k/2}$, hence

$$
T_k\le\exp\big(L\,\psi_O(\gamma)+O(\log^{2}L)\big),\qquad \psi_O(\gamma)=1+\ln\gamma-\tfrac\gamma2-\ln2\le0, \tag{1}
$$

uniformly for $1\le U_k\le L^{3}$ (there $k=L-\log_2(\gamma L)=L-O(\log L)$, $a_k\le(eU_k/k)^{k}$ and $|\ln\gamma|\le3\ln L$). The only part that need not tend to $0$ is $\sum_kT_k$. We replace $E_1(S,v)$ by a smaller event that a partition with $P_y=\{v\}$ also satisfies.

*The pool.* For $S$ and $v$ let

$$
Q(S,v)=\{x\notin Z(S):\ S\text{ sends no arrow to }x,\ v\text{ sends no arrow to }x,\ \text{and }x\to v\text{ is present iff }b\to y\text{ is an arrow of }\mathcal F\}.
$$

($Z(S)\supseteq S\cup\{v\}$ on $E_1$.) Let $E_2(S,v)$ be the event that every point outside $Z(S)\cup Q(S,v)$ sends an arrow into $Q(S,v)$.

*A partition with $P_y=\{v\}$ satisfies $E_2(S,v)$, $S=P_s$.* Since $b\notin N_s$, no point of $P_b$ lies in $Z(S)$. Since $s,y\in N_b$, neither $S$ nor $v$ sends an arrow into $P_b$. Since $P_y=\{v\}$, $P_b\subseteq Z(\{v\})$ if $b\in N_y$ and $P_b\cap Z(\{v\})=\emptyset$ otherwise. So $P_b\subseteq Q(S,v)$. Every point outside $Z(S)=P_s\cup P_c\cup P_y$ lies in a cluster $P_t$ with $t\notin\{s,c,y\}\supseteq N_b$, so it is not in $Z(P_b)$ and sends an arrow into $P_b\subseteq Q(S,v)$.

*The conditional probability of $E_2$.* Let $\mathcal A$ be the set of arrows with at least one end in $S\cup\{v\}$. The event $E_1(S,v)$, the set $Z(S)$ (arrows into $S$) and the set $Q(S,v)$ (arrows $x\to S$, $S\to x$, $v\to x$, $x\to v$) are determined by the arrows of $\mathcal A$. $E_2$ asks, for each point $w\notin Z(S)\cup Q$, that one of the arrows $w\to x$, $x\in Q$, be present; neither end of such an arrow lies in $S\cup\{v\}$, and different $w$ use different arrows. So, conditionally on the arrows of $\mathcal A$,

$$
P(E_2\mid\mathcal A)=(1-2^{-q})^{\,n-|Z(S)|-q},\qquad q=|Q(S,v)| .
$$

Let $m=\lceil L-2\log_2L\rceil$. If $q<m$ and $|Z(S)|\le n/4$, this is at most $\exp(-\frac n22^{-m})\le e^{-L^{2}/4}$, since $2^{-m}\ge L^{2}/(2n)$. Hence

$$
P(E_1\wedge E_2)\le P\big(E_1\wedge|Z(S)|>n/4\big)+P\big(E_1\wedge|Z(S)|\le n/4\wedge q\ge m\big)+e^{-L^{2}/4}P(E_1). \tag{2}
$$

The first term: on $E_1$ with $|Z(S)\setminus S|=z$, the $z-1$ arrows from $Z(S)\setminus(S\cup\{v\})$ to $v$ are absent; in the computation of Theorem 71 this is the factor $2^{-(z-1)}$, and the pairs with $z>n/4$ contribute at most $a_k\,n\cdot n2^{-n/4+1}$ in all, which is negligible.

The second term. Condition on the arrows that determine $E_1(S,v)$ and $Z(S)$: the arrows into $S$, the arrows inside $S$, $S\to v$, and the arrows from $Z(S)\setminus(S\cup\{v\})$ to $v$. For a point $x\notin Z(S)$, $x\neq v$, the three conditions that put $x$ into $Q$ concern the arrows $S\to x$, $v\to x$ and $x\to v$; none of them is among the conditioning arrows ($x\to v$ starts outside $Z(S)$; $S\to x$ and $v\to x$ end outside $S\cup\{v\}$). So, given them, the points $x\notin Z(S)$ lie in $Q$ independently, each with probability $2^{-k}\cdot\frac12\cdot\frac12$, and $q$ is binomial with at most $n$ trials:

$$
P(q\ge m\mid E_1,Z(S))\le\beta_k:=P\big(\mathrm{Bin}(n,2^{-k-2})\ge m\big).
$$

With $\mu=n2^{-k-2}=\gamma L/4$, the Chernoff bound gives $\beta_k\le e^{-\mu}(e\mu/m)^{m}$ when $\mu<m$, and $\beta_k\le1$ always. For $1\le U_k\le L^{3}$ and $\mu<m$,

$$
\beta_k\le\exp\Big(L\big(1+\ln\tfrac\gamma4-\tfrac\gamma4\big)+O(\log^{2}L)\Big),
$$

because $m=L-O(\log L)$, $m\ln(L/m)=O(\log L)$ and $|\ln\gamma|\le3\ln L$.

*Summing.* By (1) and (2), the term with $|Y|=1$ and $1\le U_k\le L^{3}$ is at most

$$
\sum_k T_k\big(\beta_k+e^{-L^{2}/4}\big)+o(1)\le(3\log_2L+1)\,\exp\Big(L\max_{\gamma>0}h_n(\gamma)+O(\log^{2}L)\Big)+e^{O(\log^{2}L)-L^{2}/4}+o(1),
$$

where $h_n(\gamma)=\psi_O(\gamma)+1+\ln\frac\gamma4-\frac\gamma4$ if $\gamma<4m/L$ and $h_n(\gamma)=\psi_O(\gamma)$ otherwise. For $\gamma<4$:

$$
\psi_O(\gamma)+1+\ln\tfrac\gamma4-\tfrac\gamma4=2+2\ln\gamma-\tfrac34\gamma-3\ln2,
$$

a concave function with its maximum at $\gamma=\frac83$, where it equals $2\ln\frac83-3\ln2=\ln\frac89=-0.1178$. For $\gamma\ge4m/L=4-O(\log L/L)$, $\psi_O$ is decreasing (its maximum is at $\gamma=2$), so $h_n(\gamma)\le\psi_O(4)+o(1)=\ln2-1+o(1)=-0.307+o(1)$. So $\max_\gamma h_n(\gamma)\le\ln\frac89$ for large $n$, and the term is $\exp(-0.1178\,L+O(\log^{2}L))=n^{-0.170+o(1)}$. Together with the other parts of Theorem 71, the probability of a partition tends to $0$. **Q.E.D.**

## Remarks and checks

- **The six-point classes.** `CentralFrames.cutOffMissedByAnchor` checks the hypotheses. Over all classes with 4, 5 and 6 points it accepts 16 five-point classes (all absent: 12 TRANSFER, 4 SPARSE) and 982 six-point classes: 974 already absent (862 TRANSFER, 62 SPARSE, 50 KERNEL) and the eight ALMOST_ABSENT classes above. It accepts no class that is present, oscillating or open.
- **Why the eight others are not covered.** In the other eight ALMOST_ABSENT classes $y$ has an arrow to $b$. Then the pool loses only the factor $\frac12$ for the arrow $x\to v$, its expected size is $U_k/2$, and the exponent becomes $\psi_O(\gamma)+\min(0,1+\ln\frac\gamma2-\frac\gamma2)$, whose maximum is $0$, at $\gamma=2$: exactly the situation of Theorem 71. Those classes are oscillating (Theorem 147).
- **Exact expected numbers** (`scripts/thm146_147_expected.py`, the term with $|Y|=1$, sum over $k$ and the size $z$ of $Z(S)\setminus S$, times the factor $E[(1-2^{-J})^{n-k-1}]$ for the pool size $J$, Poisson approximation; smallest and largest over 20 positions of $n$ in a period). The column "Theorem 71" agrees with the table of Theorem 71.

  | $L\approx$ | 20 | 40 | 80 | 160 |
  |---|---|---|---|---|
  | Theorem 71, largest / smallest | 0.41 / 0.11 | 0.72 / 0.028 | 1.2 / $1.2\times10^{-3}$ | 2.0 / $1.7\times10^{-6}$ |
  | $y\to b$ present (Theorem 147), largest / smallest | 0.19 / 0.025 | 0.38 / $4.3\times10^{-3}$ | 0.69 / $8.6\times10^{-5}$ | 1.20 / $2.6\times10^{-8}$ |
  | $y\to b$ absent (this theorem), largest / smallest | $2.8\times10^{-3}$ / $3.8\times10^{-4}$ | $3.0\times10^{-4}$ / $3.5\times10^{-6}$ | $2.7\times10^{-6}$ / $2.4\times10^{-10}$ | $1.9\times10^{-10}$ / $1.1\times10^{-18}$ |

  With $y\to b$ absent even the largest value over a period falls, roughly like $e^{-0.12L}$ times a power of $L$, as the theorem says; with $y\to b$ present the largest value grows like that of Theorem 71, at about $0.6$ of it.

- **Margin.** The exponent $\ln\frac89$ is small: $n^{-0.17}$. The numbers fall correspondingly slowly. The bound uses the pool only through its size; nothing else about $P_b$ is used.
- **Precisions from the check.** (i) The third term of (2) is bounded by conditioning on the set $\mathcal A$ of all arrows touching $S\cup\{v\}$; $E_1$, $Z(S)$ and $q$ are $\mathcal A$-measurable. The second term uses a two-stage reveal: first the arrows into and inside $S$ (which give $Z(S)$), then $S\to v$ and the arrows from $Z(S)\setminus(S\cup\{v\})$ to $v$; for $x\notin Z(S)$ the arrows $S\to x$, $v\to x$ and $x\to v$ are then unrevealed, so the events $x\in Q$ are independent with probability $2^{-k}/4$. (ii) Minimality: every proper p-morphic image of the eight frames has at most five points; each of the eight maps onto one of the oscillating frames 13111, 14139, 15159, 30077, and all other images are present (ANCHOR). Absence is not inherited from an image (Lemma 9 goes downward only), so the eight are new minimal absent frames. (iii) The table is a first-moment proxy with $P_b$ equal to the whole pool, not an exact expected number or an upper bound. (iv) "About $2L$ points that receive no arrow from the seed" holds at the critical sizes, $\gamma\approx2$.
- Checked by a second AI session, not reviewed by a person. It found no mathematical error; it checked that every term other than $|P_y|=1$ is covered by Theorem 71 at every size, both conditionings, the Chernoff step, the reuse of Theorem 71's bound and the exponent $\ln(8/9)$, recomputed the table with exact binomials (agreeing to three digits up to $L\approx80$; the largest value falls by about $0.118$ per unit of $L$), and evaluated every presence and oscillation rule of the classifier for the eight classes (none holds).

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: every displayed formula was derived again and the sum evaluated at the worst sizes, located analytically. The cluster $P_b$ lies in a pool of mean $U/4$ and must be hit by every point outside $Z(S)$; this is forced in every partition with $|P_y|=1$ and gives the exponent $2+2\ln\gamma-\frac34\gamma-3\ln2$, largest at $\gamma=\frac83$ ($\ln\frac89=-0.1178$). The exceptional sizes of Theorem 71 ($\gamma=2$) are not the worst for this bound: there the exponent is $-0.193$. The exact logarithm of the bound, largest over a period, is $-2.25$, $-6.40$, $-15.27$, $-33.78$, $-71.14$, $-113.01$ at $L\approx40,80,160,320,640,1000$ (slope tending to $-0.1178$); the bound is asymptotic ($0.63$ at $L\approx20$). Precisions: the rate $\exp(L\ln\frac89+\dots)$ is proved for $1\le U_k\le L^3$; the other terms are super-polynomially small ($a_k\le1/k!$ for $k>L$; $e^{-U/2}$ against $a_k\le e^{L\ln U}$ for $U>L^3$); the supremum is over all $\gamma>0$, not only lattice points. No present or oscillating frame with at most six points satisfies the hypotheses.
- *Lean: verified for N_b = {s,y} (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S146`, `S146_chi`, `S146_classes` (`Maths/Statements/S146.lean`, `Maths/Random/S146Rest.lean`), at p = 1/2, the limit only, with the extra hypothesis c → b; all eight classes have it, so all eight are absent. The term |P_y| = 1 is, after a flip of arrows into v that preserves probabilities at p = 1/2, the a = 1 term of the sum of [Theorem 151](151-mutually-missed-anchor-and-seed-absent.md), which explains the common exponent ln(8/9). **Not verified:** the case N_b = {s,c,y}, the rate, the axiom-frame status. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claim verified (26 December 2026)* (`Maths/Statements/S146AxData.lean`, `S146Ax.lean`; theorems `S146Ax_axiom`, `S146Ax_images`, `S146Ax_independent`): the eight classes are axiom frames at p = 1/2; each has exactly one oscillating image (13111, 14139, 15159 or 30077, not absent by Theorem 74), and all its other images are present. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
