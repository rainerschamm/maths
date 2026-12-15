# Theorem 67: The class is cut off from a large cluster

*Formerly Theorem L2 of absent-frames.md. Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Theorem 67.** Let $p=\tfrac12$. Let $\mathcal F$ have distinct non-central points $s,t,w$ such that

- $s$ has no loop and $N_s=\{s,t\}$;
- $w$ has no host and receives no arrow from $s$;
- $t$ has no arrow to $w$, or $w$ has no arrow to $t$.

Then $\mathcal F$-partitions almost surely do not exist.

*Proof.* In a partition of a frame outside $E_A$: $S$ is independent, $T=Z(S)\setminus S$ is the cluster of $t$, and the cluster $Q$ of $w$ has at least $k_0$ points, lies outside $S\cup T$, receives no arrow from $S$, and has no arrows from $T$ (or none to $T$). Also, every point of $S$ sends an arrow into $T$, or none does.

Given $S$ independent and $Z(S)\setminus S=T$ with $|T|=t$, call a point outside $S\cup T$ *eligible* if it receives no arrow from $S$ and none from $T$ (respectively sends none to $T$). Each point is eligible with probability $2^{-k-t}$, independently, and independently of the conditioning. There must be at least $k_0$ eligible points. By Chernoff's bound the probability of that is at most

$$
R(k,t)=\begin{cases}e^{-\mu}\big(\frac{e\mu}{k_0}\big)^{k_0}&\mu<k_0\\ 1&\mu\ge k_0\end{cases},\qquad\mu=n2^{-k-t}=U_k2^{-t},
$$

and it decreases as $t$ grows. If $t=1$, the condition on the arrows from $S$ to $T$ has probability $2^{-k}=U_k/n$. So the expected number of such configurations is at most

$$
\sum_ka_k\Big[P(X=1)\,\frac{U_k}n\,R(k,1)+\sum_{t\ge2}P(X=t)\,R(k,t)\Big].
$$

Write $\gamma=U_k/L$ and $\lambda=0.9$.

- *$t=1$.* $P(X=1)\le2U_ke^{-U_k}$, and $R(k,1)\le e^{L r_1(\gamma)}$ with $r_1(\gamma)=\lambda(1+\ln\frac\gamma{2\lambda})-\frac\gamma2$ for $\gamma<2\lambda$ and $r_1=0$ otherwise. The supremum of $1+\ln\gamma-\gamma+r_1(\gamma)$ is $-0.080$, at $\gamma\approx1.27$. By [Lemma 65](065-weighted-independent-sets.md) this part is at most $n^{-1}e^{-0.08L+o(L)}$.
- *$t=2$.* $P(X=2)\le U_k^{2}e^{-U_k}$ and $R(k,2)\le e^{Lr_2(\gamma)}$ with $r_2(\gamma)=\lambda(1+\ln\frac\gamma{4\lambda})-\frac\gamma4$ for $\gamma<4\lambda$. The supremum of $1+\ln\gamma-\gamma+r_2(\gamma)$ is $-0.357$, at $\gamma\approx1.52$.
- *$3\le t\le L/100$.* $R(k,t)\le R(k,2)$, and $P(X\le L/100)\le e^{-U_k}e^{L\eta(\gamma)}$ with $\eta(\gamma)=\frac1{100}(1+\ln(100\gamma))$ for $\gamma\ge\frac1{100}$. The supremum of $1+\ln\gamma-\gamma+r_2(\gamma)+\eta(\gamma)$ is below $-0.28$. For $\gamma<\frac1{100}$ the factor $a_k$ alone is at most $e^{L(1+\ln\gamma)+o(L)}\le e^{-3L}$.
- *$t>L/100$.* If $U_k\le L^{3}$ then $\mu\le L^{3}n^{-1/100}$ and $R\le n^{-L/300}$, against $a_k\le e^{4L\ln L}$. If $U_k>L^{3}$, either $X<U_k/2$, which has probability at most $e^{-U_k/9}$, or $\mu\le U_k2^{-U_k/2}$ and $R\le2^{-U_kk_0/3}$; both beat $a_k\le e^{L\ln U_k}$. For $k>L$, $a_k\le1/k!$.

So the expected number tends to $0$. **Q.E.D.**

**The three frames.**

| Frame | absent arrows | $s$ | $t$ | $w$ | cut between $t$ and $w$ |
|---|---|---|---|---|---|
| 15677 | 12 23 24 32 43 44 | $y_4$ | $y_2$ | $y_3$ | both directions |
| 15741 | 12 24 32 43 44 | $y_4$ | $y_2$ | $y_3$ | $w\not\to t$ |
| 16189 | 12 23 24 43 44 | $y_4$ | $y_2$ | $y_3$ | $t\not\to w$ |

**Why.** The cluster $Q$ of $w$ has to lie among the points that receive no arrow from $S$. There are about $U$ of those, where $U$ is also the expected size of the class $T$. The cut between $T$ and $Q$ halves the candidates for $Q$ with every point of $T$. So $T$ must be very small, which is unlikely unless $U$ is small, and then there are not enough candidates for $Q$.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for $p=\frac12$ after two corrections to the statement, made above: $s,t,w$ must be **distinct** (with $w=s$ the hypotheses would hold literally for frames that are not absent, such as 215 and 221; the proof uses that $Q$ lies outside $S\cup T$, and the classifier always required distinct points), and $R(k,t)$ is $1$ for $\mu\ge k_0$ (the Chernoff expression is not a bound there; the proof used $r_1=0$, $r_2=0$ in that range, which is right). Precisions: in the case $t=1$ the constant in $P(X=1)\le eUe^{-U}$ is $e$, not $2$; the suprema, recomputed, are $-0.0799$, $-0.3573$ and $-0.297$ at $\lambda=\frac9{10}$ ($-0.071$, $-0.336$, $-0.276$ at $\lambda=\frac78$, so the theorem also holds with three non-central points; for more points run the proof with $\lceil0.9L\rceil$). The bound holds at every $n$. `CentralFrames.cutOff` (value 2) tests exactly these hypotheses.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S067`, `S067_chi`, `S067_frames` (`Maths/Statements/S066.lean`, `Maths/Random/S067*.lean`), at p = 1/2, the limit only, by a different route (a first moment over subsets of k₀ points; the factor (3/4)^k), so the numerical suprema here were not needed and not checked; frames 15677, 15741, 16189. No error found. Only the standard axioms; the Lean statement was read by the author.
