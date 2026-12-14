# Theorem 32: Frame 221 is present for p < 1 - 1/e

*Formerly Theorem 5 of open-frames.md. Range of $p$: p < 1 - 1/e. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

*(Added later: [Theorem 55](055-frame-221-every-p.md) extends this to all $p<0.9313$, and shows that for larger $p$ the probability of a 221-partition has no limit.)*

**Theorem 32.** Let $0<p<1-1/e$, that is $q>1/e$; this includes $p=\tfrac12$. Then the probability that a random frame of size $n$ has a 221-partition tends to $1$. Hence $\chi_{221}$ is almost surely **not** valid.

The first-moment sum is dominated by partitions in which $P_2$ is unusually small for its $P_3$. The proof ignores those. It uses independent sets $S$ that are slightly smaller, for which everything that $S$ forces has its typical size. For such a set the conditions of [Lemma 31](031-frame-221-partitions.md) hold with probability tending to $1$ ([Lemma 34](034-frame-221-given-set.md)), so all that is needed is that such sets exist ([Lemma 33](033-independent-sets-exist.md)), and that is the classical second-moment argument for independent sets.

**Constants.** Put $\theta_1=\frac12\big(1+\frac1{eq}\big)$ and $\theta_2=\frac12(1+\theta_1)$. Since $q>1/e$, we have $\frac1{eq}<\theta_1<\theta_2<1$, and $\vartheta:=eq\theta_1>1$. Let $k$ be the smallest integer with $n\,q^{k}\le\theta_1L$, and put $U=nq^{k}$. Then

$$
q\,\theta_1L<U\le\theta_1L,\qquad\tfrac12L\le k\le L
$$

for large $n$ (because $k=L-\log_{1/q}U$ and $1\le U\le L$).

*Proof of Theorem 32.* Let $I$ be the number of independent $k$-sets and $B$ the number of those that are not the cluster $P_3$ of a 221-partition. By [Lemma 34](034-frame-221-given-set.md), $E[B]\le\varepsilon_nE[I]$, so $P(B\ge\frac12E[I])\le2\varepsilon_n$ by Markov's inequality. By [Lemma 33](033-independent-sets-exist.md), $P(I\le\frac12E[I])\to0$. Outside these two events $I>B$, so some independent $k$-set is the cluster $P_3$ of a 221-partition. **Q.E.D.**

## Remarks and checks

- *What the partitions of the proof look like.* $P_3=S$ has about $L-\log_{1/q}L$ points. $P_2=C$ has about $U\approx\theta L$ points with $\theta<1$, fewer than $L$. $P_1=Q$ has about $n^{1-\theta}$ points, a small power of $n$. This fits [Theorem 17](017-sparse-frames.md): $y_1$ is a host for $y_2$, so the cluster of $y_2$ may be small, and the host's cluster is then large.
- *Why the first-moment sum pointed elsewhere.* The sum is largest for somewhat smaller $S$ (about $L-\log_{1/q}2L$ points), of which there are more, combined with a set $C$ that happens to have only about $L$ points instead of the typical $2L$. Those configurations are more numerous, but each is individually unlikely, which is what makes a second-moment argument for them delicate. Counting the less numerous typical configurations avoids the problem.
- *The condition $q>1/e$.* It guarantees a size $k$ with $L/e<nq^{k}<L$, where independent sets exist and $C$ is typically small enough. For $q\le1/e$ the possible values of $nq^{k}$ are too far apart and may miss this window. Then one has to use sets $S$ for which $|C|$ must be smaller than typical; this is carried out in [Theorem 55](055-frame-221-every-p.md).
- *Numerical check* ($p=\tfrac12$, so $\theta_1\approx0.87$). The probability $\sigma$ that a given independent $k$-set works, computed from the exact formula:

  | $n$ | $2^{12}$ | $2^{20}$ | $2^{30}$ | $2^{40}$ | $2^{60}$ | $2^{100}$ |
  |---|---|---|---|---|---|---|
  | $k$ | $9$ | $16$ | $26$ | $35$ | $55$ | $94$ |
  | $U/L$ | $0.67$ | $0.80$ | $0.53$ | $0.80$ | $0.53$ | $0.64$ |
  | $\log_{10}E[I]$ | $2.6$ | $6.0$ | $4.7$ | $12.7$ | $9.7$ | $23.7$ |
  | $\sigma$ | $0.42$ | $0.47$ | $0.97$ | $0.68$ | $0.9998$ | $0.9997$ |

  $\sigma$ tends to $1$ slowly when $U/L$ is close to $\theta_1$, because $|C|$ then has to stay below $L-\log_{1/q}L$ and its fluctuations are of order $\sqrt L$.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for $q>1/e$.
- *Lean: verified, limit only (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.s055_present_q_large`, `s055_present_half` (`Maths/Statements/S055.lean`): frame 221 is present for q > 1/e, in particular p = 1/2, by a second moment with Chebyshev in place of Chernoff. No error found. Only the standard axioms; the Lean statement was read by the author.
