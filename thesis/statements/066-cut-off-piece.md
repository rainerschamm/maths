# Theorem 66: A piece of the class is cut off

*Formerly Theorem L1 of absent-frames.md. Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Theorem 66.** Let $p=\tfrac12$. Let $\mathcal F$ have distinct non-central points $s,c,t$ such that

- $s$ has no loop and $N_s=\{s,c,t\}$;
- $c$ has no host;
- $t$ has no arrow to $c$.

Then $\mathcal F$-partitions almost surely do not exist.

*Proof.* Take an $\mathcal F$-partition of a frame outside $E_A$ and write $S,C,T$ for the clusters of $s,c,t$. By [Lemma 38](038-set-equations.md), $S$ is independent and $Z(S)\setminus S=C\cup T$. Also $|C|\ge k_0$, $T\ne\emptyset$, and no point of $T$ sends an arrow into $C$. Moreover, depending on $\mathcal F$, either every point of $C$ sends an arrow into $T$ or none does, and the same for the points of $S$.

So there are an independent set $S$ and a subset $T$ of $Z'=Z(S)\setminus S$, with $1\le|T|\le|Z'|-k_0$, satisfying these conditions. Let $N$ be the number of such pairs $(S,T)$. Given $S$ and $Z'$ with $|Z'|=z$, the conditions for a set $T\subseteq Z'$ of $t$ points concern the arrows from $T$ to $Z'\setminus T$, from $Z'\setminus T$ to $T$, and from $S$ to $T$. None of these ends in $S$, so they are independent of the conditioning, and the probability is at most

$$
2^{-t(z-t)}\,(1-2^{-t})^{(z-t)+k},
$$

because "every point of $Y$ sends an arrow into $T$" has probability $(1-2^{-t})^{|Y|}$ and "none does" has probability $2^{-t|Y|}\le(1-2^{-t})^{|Y|}$. Hence

$$
E[N]\le\sum_ka_k\,E\Big[\sum_{t=1}^{X-k_0}\binom Xt2^{-t(X-t)}(1-2^{-t})^{X-t+k}\Big].
$$

- *$t=1$.* The term is $X\,2^{-(X-1)}\,2^{-(X-1)-k}=4X\,4^{-X}\,U_k/n$, and $4^{-X}\le2^{-k_0}2^{-X}$ because $X>k_0$. By [Lemma 65](065-weighted-independent-sets.md) with $\theta=\frac12$, this part of $E[N]$ is at most $n^{-1}\cdot n^{-0.9}\cdot n^{1+o(1)}=n^{-0.9+o(1)}$.
- *$t=2$.* The term is at most $16X^{2}\big(\tfrac3{16}\big)^{X}\big(\tfrac34\big)^{k}$. Here $(\frac34)^{k}\le n^{-0.415}(1+U_k)^{0.415}$, and $(\frac3{16})^{X}\le(\frac38)^{k_0}2^{-X}\le n^{-1.27}2^{-X}$. By [Lemma 65](065-weighted-independent-sets.md) this part is at most $n^{-0.415-1.27+1+o(1)}=n^{-0.69+o(1)}$.
- *$t\ge3$.* Then $\min(t,X-t)\ge3$. For $u=\min(t,X-t)$ we have $\binom Xt\le X^{u}$ and $t(X-t)=u(X-u)$, and $\sum_{u\ge3}X^{u}2^{-u(X-u)}\le CX^{3}2^{-3X}$ for $X\ge k_0$. Since $2^{-3X}\le2^{-2k_0}2^{-X}$, by [Lemma 65](065-weighted-independent-sets.md) this part is at most $n^{-1.8+1+o(1)}$.

So $E[N]\to0$, and with $P(E_A)\to0$ the theorem follows. **Q.E.D.**

**The seven frames.** In each, $s$ is the point without a loop whose set $N_s$ has three elements.

| Frame | absent arrows | $s$ | $c$ | $t$ |
|---|---|---|---|---|
| 4919 | 14 23 24 33 34 42 43 44 | $y_3$ | $y_2$ | $y_4$ |
| 5591 | 14 22 32 34 42 43 44 | $y_2$ | $y_3$ | $y_4$ |
| 7095 | 14 23 33 42 43 44 | $y_3$ | $y_2$ | $y_4$ |
| 13627 | 13 23 24 32 34 43 44 | $y_4$ | $y_2$ | $y_3$ |
| 13691 | 13 24 32 34 43 44 | $y_4$ | $y_2$ | $y_3$ |
| 30011 | 13 23 24 32 34 44 | $y_4$ | $y_2$ | $y_3$ |
| 30075 | 13 24 32 34 44 | $y_4$ | $y_2$ | $y_3$ |

("14" stands for $y_1\to y_4$.) In every row $t$ is the point with a host, $y_1$ is that host, and $c$ has no host because the only point with no arrow to $c$ besides possibly $c$ itself is $t$, which misses other points as well.

**Why the cut matters.** The class $Z(S)\setminus S$ is a random set of about $U$ points. For it to split into a part $C$ of at least $0.9L$ points and a part $T$ that sends nothing into $C$, each point of $T$ has to avoid $0.9L$ given points, which has probability $n^{-0.9}$, and there are only about $L$ candidates for it.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for $p=\frac12$; the bound holds at every $n$. Precisions: the proof computes with $\lambda=\frac9{10}$, i.e. at least four non-central points; for three ($\lambda=\frac78$) the three parts have exponents $-0.875$, $-0.653$, $-0.75$, so the theorem holds there too; for more points one runs the proof with $\lceil0.9L\rceil$ in place of $k_0$, since $k_0$ is used only as a lower bound on cluster sizes. In the case $t\ge3$, the bound $\sum_{u\ge3}X^u2^{-u(X-u)}\le CX^32^{-3X}$ uses the convexity of the exponent in $u$ and a factor $2$ ($t$ and $X-t$ give the same $u$). `CentralFrames.cutOff` (value 1) tests exactly these hypotheses; an independent implementation agreed on all classes with up to six points.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S066`, `S066_chi`, `S066_frames` (`Maths/Statements/S066.lean`, `Maths/Random/S066*.lean`), at p = 1/2, the limit only, by the three cases here; frames 4919, 5591, 7095, 13627, 13691, 30011, 30075. **Not verified:** the rate. No error found. Only the standard axioms; the Lean statement was read by the author.
