# Theorem 68: Two seeds without loops and one class

*Formerly Theorem L3 of absent-frames.md. Range of $p$: every p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Theorem 68.** Let $\mathcal F$ have distinct non-central points $s,s',t$ such that $s$ and $s'$ have no loops, $N_s=\{s,t\}$ and $N_{s'}=\{s',t\}$. Then for every fixed $0<p<1$ the probability of an $\mathcal F$-partition is at most $n^{-1+o(1)}$.

*Proof.* In a partition, the clusters $S,S'$ of $s,s'$ are disjoint independent sets and $Z(S)\setminus S=Z(S')\setminus S'=T$, the cluster of $t$. So $T\ne\emptyset$, no point of $T$ sends an arrow into $S'$, and every point outside $S'\cup T$ sends one.

Given $S$ independent and $Z(S)\setminus S=T$ with $|T|=t$, the expected number of sets $S'$ of $k'$ points, disjoint from $S\cup T$, that are independent, receive no arrow from $T$ and receive an arrow from every point outside $S'\cup T$ is at most

$$
a_{k'}\,q^{tk'}\,(1-q^{k'})^{n-k'-t}.
$$

These conditions concern arrows that end in $S'$, so they are independent of the conditioning. Let $\rho=L^{3}/n$ and $t\le L^{2}$, and note $q^{tk'}=(U_{k'}/n)^{t}$. If $U_{k'}\le L^{3}$ then $q^{tk'}\le\rho^{t}$ and the last factor is at most $2e^{-U_{k'}}$; by [Lemma 65](065-weighted-independent-sets.md) with $\theta=1$ these $k'$ contribute at most $\rho^{t}e^{O(\log^{2}L)}$ (for $k'>L$ use $a_{k'}\le1/k'!$). If $U_{k'}>L^{3}$ then $k'\le L$, the last factor is at most $e^{-\frac34U_{k'}}$, and $U_{k'}^{\,t}e^{-U_{k'}/2}\le(2t/e)^{t}\le L^{3t}$; so the term is at most $\rho^{t}\,a_{k'}e^{-U_{k'}/4}\le\rho^{t}e^{-L^{3}/5}$, since $a_{k'}\le e^{L\ln U_{k'}}$. So the sum over $k'$ is at most $\rho^{t}e^{O(\log^{2}L)}$. For $t>L^{2}$, $a_{k'}q^{tk'}\le(nq^{L^{2}})^{k'}$ and the sum over $k'$ is at most $2n^{1-L}$, against $\sum_ka_k\le n^{L/4+1}$.

Hence the expected number of triples $(S,T,S')$ is at most

$$
e^{O(\log^{2}L)}\sum_ka_k\,E\big[\rho^{X};X\ge1\big]+o(1)\le e^{O(\log^{2}L)}\,\rho\sum_ka_kU_k\,e^{-(1-\rho)U_k}+o(1)=n^{-1+o(1)},
$$

using $E[\rho^{X};X\ge1]\le\rho\,(n-k)q^{k}\,(1-q^{k}(1-\rho))^{n-k-1}$ and [Lemma 65](065-weighted-independent-sets.md) with $\theta$ close to $1$. **Q.E.D.**

**Frame 30171** has the absent arrows 13, 22, 32, 34, 44. So $y_2$ and $y_4$ have no loops, $N_{y_2}=\{y_2,y_3\}$ and $N_{y_4}=\{y_4,y_3\}$.

**Why.** For one seed, an independent set that receives an arrow from all but a few points is not unusual: it exists with about the probability of a kernel times the number of exceptions allowed. Two disjoint ones with the *same* non-empty set of exceptions need that set to avoid the second seed as well, and each of its points does so with probability about $1/n$.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for every $p$, with probability $n^{-1+o(1)}$ at every $n$; the points are meant distinct, as the classifier requires.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S068` (`Maths/Statements/S066.lean`, `Maths/Random/S068*.lean`), for every 0 < p < 1, the limit only (about n^(−3/4), not n^(−1+o(1))); no central point needed; frame 30171. No error found. Only the standard axioms; the Lean statement was read by the author.
