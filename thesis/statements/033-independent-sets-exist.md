# Lemma 33: Independent sets of a suitable size exist

*Formerly Lemma 6 of open-frames.md. Range of $p$: every p (given the lower bound on eU/k). First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

The size $k$, the number $U=nq^{k}$ and the constants $\theta_1$, $\vartheta=eq\theta_1>1$ are those fixed in [Theorem 32](032-frame-221-present.md); the proof uses only $\frac12L\le k\le L$, $U\le L$ and $eU/k\ge\vartheta>1$.

**Lemma 33.** Let $I$ be the number of independent sets of size $k$. Then $E[I]\ge\vartheta^{L/2}/(6\sqrt L)\to\infty$, and $P(I\le\frac12E[I])\to0$.

*Proof.* $E[I]=\binom nkq^{k^{2}}$. Using $\binom nk\ge(n-k)^{k}/k!$, $k!\le e\sqrt k\,(k/e)^{k}$ and $n^{k}q^{k^{2}}=U^{k}$,

$$
E[I]\ge\Big(1-\frac kn\Big)^{k}\frac{1}{e\sqrt k}\Big(\frac{eU}{k}\Big)^{k}\ge\frac{\vartheta^{k}}{2e\sqrt k}\ge\frac{\vartheta^{L/2}}{6\sqrt L},
$$

because $eU/k\ge eq\theta_1L/L=\vartheta$ and $L/2\le k\le L$.

For the second moment, two $k$-sets that share $i$ points are both independent with probability $q^{2k^{2}-i^{2}}$. So

$$
\frac{E[I^{2}]}{E[I]^{2}}=\sum_{i=0}^{k}h_i\,q^{-i^{2}},\qquad h_i=\frac{\binom ki\binom{n-k}{k-i}}{\binom nk},
$$

where the $h_i$ are probabilities adding up to $1$. Hence $E[I^{2}]/E[I]^{2}-1\le\sum_{i\ge1}h_iq^{-i^{2}}$.

- For $1\le i\le L/2$: $h_i\le\binom ki\big(\frac{k}{n-k}\big)^{i}\le\big(\frac{2k^{2}}{n}\big)^{i}$ and $q^{-i^{2}}\le(\sqrt n)^{i}$. So $h_iq^{-i^{2}}\le(2L^{2}/\sqrt n)^{i}$, and these terms add up to at most $4L^{2}/\sqrt n$.
- For $L/2<i\le k$: put $m=k-i<L/2$. Then $h_iq^{-i^{2}}=\binom km\binom{n-k}{m}q^{m(2k-m)}/E[I]$, and
  $$
  \binom km\binom{n-k}{m}q^{m(2k-m)}\le\big(k\,n\,q^{2k}q^{-m}\big)^{m}=\Big(\frac{k\,U^{2}q^{-m}}{n}\Big)^{m}\le\Big(\frac{L^{3}}{\sqrt n}\Big)^{m}.
  $$
  This is $1$ for $m=0$ and at most $L^{3}/\sqrt n$ for $m\ge1$. So these terms add up to at most $(1+L^{4}/\sqrt n)/E[I]$.

Both bounds tend to $0$, and Chebyshev's inequality gives $P(I\le\frac12E[I])\le4\,(E[I^{2}]/E[I]^{2}-1)\to0$. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct, for large $n$. (The bound $h_i\le\binom ki(k/(n-k))^i$ follows from $\binom{n-k}{k-i}/\binom nk\le k^i(n-k)^{-i}$.)

- Checked by a second AI session in December 2026 (the last statements without a recorded check, and Lemma 33 in full), not reviewed by a person. Correct in full, for large $n$ (the statement's bound on $E[I]$ needs $k^2\le n/2$, $4L^2\le\sqrt n$ and $L^3\le\sqrt n$). **The most general form the proof gives**, which covers every later use: fix $q$, a pool of $N$ points, $L=\log_{1/q}N$, an integer $1\le k\le L$ and $U=Nq^k$; if $4k^2\le\sqrt N$ and $2kU^2\le\sqrt N$, then $E[I^2]/E[I]^2-1\le4k^2/\sqrt N+(1+2kU^2/\sqrt N)/E[I]$ and $E[I]\ge\frac1{2e\sqrt k}(eU/k)^k$. So $P(I\le\frac12E[I])\to0$ whenever $k\le L$, $E[I]\to\infty$ and $kU^2=o(\sqrt N)$; the lower bound $k\ge L/2$ is needed only for the explicit form $\vartheta^{L/2}$; any $U\le CL$ works (this covers $U\le2L/q$ in Theorem 39 and the bounds $9L^3$, $18L^3$, $29L^3$ of Lemma 47 and Theorems 52 and 55); and with $n_1=n-O(L)$ points in place of $n$, $U$ and $L$ still defined from $n$, the same bounds hold. The bounds are not uniform as $q\to1$.
- *Lean: verified, limit only (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.s055_lemma33` (`Maths/Statements/S055.lean`), for q > 1/e: E I → ∞ and Pr(I ≤ E I/2) → 0. **Not verified:** the explicit constant. Only the standard axioms; the Lean statement was read by the author.
