# Theorem 70: A chain whose last cluster is cut off

*Formerly Theorem N of remaining-frames.md. Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Theorem 70.** Let $p=\tfrac12$. Let $\mathcal F$ have distinct non-central points $s,c,y$ such that

- $s$ has no loop and $N_s=\{s,c\}$;
- $N_c=\{y\}$;
- $s$ has no arrow to $y$, or $c$ has no arrow to $y$.

Then the probability of an $\mathcal F$-partition is at most $(3+o(1))/L$.

Without the third condition the statement is false: frames 221, 30653 and 15831 satisfy the first two and are present.

*Proof.* In a partition, with $S,C,Y$ the clusters of $s,c,y$: $S$ is independent, $C=Z(S)\setminus S$, and $Y=Z(C)$. Further, either no point of $S$ sends an arrow into $Y$ or every point of $S$ does, and the same for $C$; and at least one of the two is "none". Let $N$ be the number of triples $(S,C,Y)$ with these properties.

Given $S$ independent and $Z(S)\setminus S=C$, with sizes $k$ and $c$, the remaining conditions concern arrows ending in $C$ or in $Y$. A given set $Y$ of $y$ points is $Z(C)$ with probability $2^{-cy}(1-2^{-c})^{n-y}$, and the conditions on the arrows from $S$ and $C$ to $Y$ then have probability $W_y$, where

$$
W_1=2^{-k-c},\qquad W_2\le4^{-m}\big(\tfrac34\big)^{m'}\ \text{ with }\{m,m'\}=\{k,c\},\qquad W_y\le2^{-y\min(k,c)} .
$$

(For $y=1$ each of the two blocks is "all present" or "all absent".) So

$$
E[N]=\sum_{k,c}a_k\,P(X=c)\sum_{y\ge1}\binom{n-k-c}{y}2^{-cy}(1-2^{-c})^{n-y}\,W_y .
$$

**The terms outside the main range.** Since $W_y\le2^{-y}$, the inner sum is at most $E[2^{-|Z(C)|}]\le e^{-\mu_c/3}$, and also at most $\mu_c$. As in the proof of [Theorem 52](052-type-e.md) (b): the $k>L$ contribute at most $2/\lfloor L\rfloor!$; for $U_k>L^{3}$ either $c<U_k/2$, which has probability $e^{-U_k/9}$, or $\mu_c\le n2^{-L^{3}/2}$; and for $L-3\log_2L\le k\le L$ and $c<L-2\log_2L$ the inner sum is at most $e^{-L^{2}/3}$ against $a_k\le e^{4L\ln L}$. All this is $o(1/L)$.

**A bound for $a_kP(X=c)$.** Since $a_k\le U^{k}/k!$ and $P(X=c)\le(1+o(1))U^{c}e^{-U}/c!$ in the main range, Stirling's formula gives

$$
a_k\,P(X=c)\,2^{-k-c}\le\frac{1+o(1)}{2\pi\sqrt{kc}}\Big(\frac{eU}{2k}\Big)^{k}\Big(\frac{eU}{2c}\Big)^{c}e^{-U}.
$$

As a function of $U>0$ the product on the right is largest at $U=k+c$, where it equals $\big(\frac{k+c}{2k}\big)^{k}\big(\frac{k+c}{2c}\big)^{c}\le1$; and it falls off at least like $\exp\big(-\frac{(U-k-c)^{2}}{2\max(U,k+c)}\big)$. In particular $a_kP(X=c)\le2^{k+c}$.

**The term $y=1$.** It is $(1+o(1))\,a_kP(X=c)\,\mu_ce^{-\mu_c}\,2^{-k-c}$, so by the bound above at most

$$
\frac{1+o(1)}{2\pi\sqrt{kc}}\;\mu_ce^{-\mu_c}\;\exp\Big(-\frac{(U_k-k-c)^{2}}{2\max(U_k,k+c)}\Big).
$$

The numbers $\mu_c=2^{L-c}$ form a geometric sequence with ratio $2$, so $\sum_c\mu_ce^{-\mu_c}\le3$. The numbers $U_k=2^{L-k}$ do too, and $k+c\ge2L-5\log_2L$, so for each $c$ at most three values of $k$ have $U_k$ between $\frac12(k+c)$ and $2(k+c)$; for the others the exponential is at most $e^{-L/5}$. With $\sqrt{kc}\ge L-3\log_2L$ the sum over the main range is at most $\frac{9}{2\pi L}(1+o(1))$.

**The terms $y\ge2$.** With $a_kP(X=c)\le2^{k+c}$ and $\mu_ce^{-\mu_c}\le1$: the term $y=2$ is at most $\mu_c\,2^{k+c}4^{-m}(\frac34)^{m'}$, which is $\mu_c\,(U_k/\mu_c)(\frac34)^{c}$ or $\mu_c\,(\mu_c/U_k)(\frac34)^{k}$, in both cases $n^{-0.41+o(1)}$ and summable over $c$. The terms $y\ge3$ are smaller still.

Together $E[N]\le\frac{9}{2\pi L}(1+o(1))<\frac3L$. **Q.E.D.**

| Frame | absent arrows | $s$ | $c$ | $y$ | cut |
|---|---|---|---|---|---|
| 15739 | 13 24 32 43 44 | $y_4$ | $y_2$ | $y_3$ | $s\not\to y$ |
| 15675 | 13 23 24 32 43 44 | $y_4$ | $y_2$ | $y_3$ | both |
| 14715 | 13 24 32 33 43 44 | $y_4$ | $y_2$ | $y_3$ | $s\not\to y$ |
| 30141 | 12 23 32 34 44 | $y_4$ | $y_3$ | $y_2$ | $c\not\to y$ |
| 13655 | 14 22 24 32 34 43 44 | $y_2$ | $y_3$ | $y_4$ | both |
| 13783 | 14 22 32 34 43 44 | $y_2$ | $y_3$ | $y_4$ | $c\not\to y$ |

**Numerical check** (`scripts/critical_frames_expected.py`, the exact sum for frame 15739): the largest value of $L\cdot E[N]$ over a period of $L$ is $0.16$, $0.17$, $0.19$, $0.20$, $0.21$, $0.21$ at $L\approx20,40,\dots,640$. So $E[N]\approx0.2/\log_2n$, within the bound $3/L$.

**Why.** $Y=Z(C)$ is a forced set, and the cut makes every one of its points cost a factor $1/n$. So $Y$ is a single point, and then $S$, $C$ and that point are tied together in the way of $K_9$: the count is of order $1$ at the level of powers of $n$, and a factor $1/\log n$ is left from the two cluster sizes having to match. Like $K_5$ and $K_9$, these frames are absent, but only just.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for $p=\frac12$, with probability at most $\frac9{2\pi L}(1+o(1))$ at every $n$. Precisions: the bound $P(X=c)\le(1+o(1))U^ce^{-U}/c!$ needs $c=o(n/L^3)$; for $c>\sqrt n$ use $P(X=c)\le U^c/c!$. The terms with $y\ge3$ are at most $U_k^{y-1}n2^{-(y-1)c}$, which is $n^{-1+o(1)}$ for $y=3$. The displayed $E[N]$ is an upper bound ($\le$). The lattice sum $\sum\mu_ce^{-\mu_c}$ is at most $1.4427$ at every position, against the $3$ used.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S070`, `S070_chi`, `S070_frames` (`Maths/Statements/S070.lean`, `Maths/Random/S070*.lean`), at p = 1/2, the limit only, with the six frames; no central point needed. **Not verified:** the rate (3+o(1))/L (the Lean bound is O(1/√log n)). No error found. Only the standard axioms; the Lean statement was read by the author.
