# Lemma 34: A given independent set gives a 221-partition

*Formerly Lemma 7 of open-frames.md. Range of $p$: p < 1 - 1/e. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

The size $k$, $U=nq^{k}$ and the constants $\theta_1<\theta_2<1$ are those fixed in [Theorem 32](032-frame-221-present.md).

**Lemma 34.** Let $S$ be a fixed set of $k$ points. Conditionally on $S$ being independent, the probability that $S$ is **not** the cluster $P_3$ of a 221-partition is at most $\varepsilon_n$, where $\varepsilon_n\to0$ depends only on $n$ and $q$.

*Proof.* Conditioning on $S$ being independent fixes the arrows inside $S$ and nothing else. We look at the other arrows in five steps; each step uses arrows that the earlier ones did not. Put $a=q\theta_1/8$.

*Step 1: the set $C$.* Look at the arrows from points outside $S$ into $S$, and let $C=Z(S)\setminus S$. Each of the $n-k$ points outside $S$ is in $C$ independently with probability $q^{k}$, so $|C|$ is binomial with mean $U'=(n-k)q^{k}\in[\frac12U,U]$. By Chernoff's bounds, outside an event of probability $e^{-U'/8}+e^{-(1-\theta_1)^{2}L/(12\theta_1)}$,

$$
aL\le\tfrac12U'\le|C|\le\theta_2L. \tag{1}
$$

In particular $C$ is non-empty, and $n^{-\theta_2}\le q^{|C|}\le n^{-a}$.

*Step 2: $S$ and $C$ point into $C$.* Look at the arrows from $S\cup C$ into $C$. A point sends none with probability $q^{|C|}$. So outside an event of probability $(k+|C|)\,q^{|C|}\le2L\,n^{-a}$, every point of $S\cup C$ sends an arrow into $C$.

*Step 3: the set $Q$.* Look at the arrows from the remaining points $R=\mathcal G\setminus(S\cup C)$ into $C$, and let $Q$ be the set of points of $R$ that send no arrow into $C$. With step 2, $Q=Z(C)$, and $Q$ is disjoint from $S\cup C$. Each point of $R$ is in $Q$ independently with probability $q^{|C|}$, and $|R|\ge n/2$, so by (1) the mean of $|Q|$ is between $\frac12n^{1-\theta_2}$ and $n^{1-a}$. By Chernoff's bounds, outside an event of probability $2e^{-n^{1-\theta_2}/16}$,

$$
\tfrac14\,n^{1-\theta_2}\le|Q|\le2\,n^{1-a}. \tag{2}
$$

*Step 4: everybody points into $Q$.* Look at the arrows from all points into $Q$. So far only arrows ending in $S$ or $C$ have been looked at, so these are new. A point sends no arrow into $Q$ with probability $q^{|Q|}$. Outside an event of probability $n\,q^{\,n^{1-\theta_2}/4}$, every point sends an arrow into $Q$.

*Step 5: the rest.* Let $A=R\setminus Q$. By (1) and (2), $|A|\ge n/2$ for large $n$. Look at the arrows from all points into $A$; they are new. Outside an event of probability $n\,q^{n/2}$, every point sends an arrow into $A$.

Outside the five exceptional events, $(A,Q,C,S)$ satisfies the conditions of [Lemma 31](031-frame-221-partitions.md): $S$ is independent; $C=Z(S)\setminus S$ and $Q=Z(C)$ are non-empty and $Q$ is disjoint from $S\cup C$; every point sends an arrow into $Q$ and into $A$. The sum of the five probabilities is $\varepsilon_n$, and every term tends to $0$. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct, with Lemma 33.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.s055_lemma34`, `s055_lemma34_fixed` (`Maths/Statements/S055.lean`). No error found. Only the standard axioms; the Lean statement was read by the author.
