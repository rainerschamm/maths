# Lemma 113: A covering set whose missing points all lie in a thin set

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

[Lemma 84](084-covering-general-constant.md) finds a set $R$ into which every point outside a reserved set $Q$ sends an arrow; the points of $Q$ that send none then form a further cluster. That needs $Q$ to contain a constant fraction of all points. If $Q$ has only $n^{1-\beta}$ points, a typical set $R$ with enough missing points in $Q$ has far more of them outside. Sets $R$ whose missing points *all* lie in $Q$ are rare, each has probability about $n^{-2\beta L}$, but there are about $n^{(1-\beta)L}$ candidates, and for $\beta<\frac14$ the second moment still works.

**Lemma 113.** Let $0<\beta<\frac14$ and $q=1-p$, $L=\log_{1/q}n$. In a set of $n$ points let $D$ and $Q$ be disjoint sets with $|D|\ge n^{1-\beta}$ and $|Q|\ge n^{1-\beta}$, and $M$ a set of points disjoint from $Q$ (it may contain $D$). Suppose that the arrows from $M\cup Q$ into $D$ are present independently with probability $p$. Let $\rho$ be the integer with $L<nq^{\rho}\le L/q$ and $\tau=\lceil2L\rceil$. Let $X$ be the number of $\rho$-subsets $R\subseteq D$ such that

- every point of $M$ sends an arrow into $R$, and
- exactly $\tau$ points of $Q$ send no arrow into $R$.

Then $P(X=0)\le\varepsilon_n$ with a sequence $\varepsilon_n\to0$ that depends only on $q$ and $\beta$.

*Proof.* Write $d=|D|$, $N=|Q|$ and $\theta=q^{\rho}$, so $L/n<\theta\le L/(qn)$ and $L-\log_{1/q}L-1\le\rho\le L$. In what follows $O(\cdot)$ and $o(1)$ are uniform in $D$, $Q$, $M$.

*The expected number.* For a fixed $R$ the points of $M\cup Q$ decide independently, so $R$ is good with probability

$$
\pi=(1-\theta)^{|M|}\,b,\qquad b=\binom N\tau\theta^{\tau}(1-\theta)^{N-\tau}.
$$

Here $(1-\theta)^{|M|}\ge e^{-2n\theta}\ge e^{-2L/q}$, and with $\binom N\tau\ge(N/\tau)^{\tau}$ and $N\theta\ge n^{-\beta}L$,

$$
b\ge\Big(\frac{N\theta}{\tau}\Big)^{\tau}e^{-2L/q}\ge\Big(\frac{n^{-\beta}}{3}\Big)^{\tau}e^{-2L/q}\ge q^{\,2\beta L^{2}+O(L)} .
$$

Also $\binom d\rho\ge(d/\rho)^{\rho}\ge(n^{1-\beta}/L)^{\rho}=q^{-(1-\beta)L^{2}+O(L\log L)}$. So

$$
E[X]=\binom d\rho\,\pi\ \ge\ q^{-(1-3\beta)L^{2}+O(L\log L)}\to\infty. \tag{1}
$$

*The second moment.* For two $\rho$-subsets $R,R'$ of $D$ with $|R\cap R'|=i$ let $\pi_i$ be the probability that both are good. Then

$$
\frac{E[X^{2}]}{E[X]^{2}}=\sum_{i=0}^{\rho}w_i\,\frac{\pi_i}{\pi^{2}},
$$

where $w_i$ is the probability that a random $\rho$-subset of $D$ meets a fixed one in $i$ points. Put $i_0=\lfloor(1-\beta)L-4\log_{1/q}L\rfloor$.

*Range $i\le i_0$.* A point sends no arrow into $R\cup R'$ with probability $a=q^{2\rho-i}=\theta^{2}q^{-i}$. Since $q^{-i}\le n^{1-\beta}L^{-4}$,

$$
n\,a\le\frac{L^{2}}{q^{2}n}\cdot n^{1-\beta}L^{-4}\le\frac{n^{-\beta}}{q^{2}L^{2}},\qquad N\,a\le n\,a . \tag{2}
$$

A point of $M$ sends arrows into both sets with probability $1-2\theta+a\le(1-\theta)^{2}(1+2a)$, so the points of $M$ contribute to $\pi_i/\pi^{2}$ a factor at most $e^{2na}=1+o(1)$.

For the points of $Q$: let $j$ be the number of points of $Q$ that send no arrow into $R\cup R'$. Both sets have exactly $\tau$ missing points in $Q$ with probability

$$
J=\sum_{j=0}^{\tau}\frac{N!}{j!\,(\tau-j)!^{2}\,(N-2\tau+j)!}\;a^{j}(\theta-a)^{2(\tau-j)}(1-2\theta+a)^{N-2\tau+j}.
$$

Divide the term for $j$ by $b^{2}=\binom N\tau^{2}\theta^{2\tau}(1-\theta)^{2(N-\tau)}$, in three parts.

- The powers of $a$ and $\theta$: $a^{j}(\theta-a)^{2(\tau-j)}/\theta^{2\tau}\le(a/\theta^{2})^{j}=q^{-ij}$.
- The last factor: $(1-2\theta+a)^{N-2\tau+j}\le(1-\theta)^{2(N-2\tau+j)}e^{2Na}$, and $(1-\theta)^{2(N-2\tau+j)-2(N-\tau)}=(1-\theta)^{-2(\tau-j)}\le e^{4\tau\theta}$. Both are $1+o(1)$, by (2) and $\tau\theta\le3L^{2}/(qn)$.
- The multinomial coefficient:

$$
\frac{N!}{j!\,(\tau-j)!^{2}\,(N-2\tau+j)!}\Big/\binom N\tau^{2}=\binom\tau j^{2}j!\;\frac{(N-\tau)!}{N!}\cdot\frac{(N-\tau)!}{(N-2\tau+j)!}\le\frac{\tau^{2j}}{j!}\,(N-\tau)^{-\tau}(N-\tau)^{\tau-j}=\frac1{j!}\Big(\frac{\tau^{2}}{N-\tau}\Big)^{j}.
$$

So

$$
\frac J{b^{2}}\le(1+o(1))\sum_j\frac1{j!}\Big(\frac{\tau^{2}q^{-i}}{N-\tau}\Big)^{j}\le(1+o(1))\exp\Big(\frac{\tau^{2}q^{-i}}{N-\tau}\Big),
$$

and $\tau^{2}q^{-i}/(N-\tau)\le(2L+1)^{2}\,n^{1-\beta}L^{-4}/(n^{1-\beta}-\tau)\to0$. Hence $\pi_i/\pi^{2}\le1+o(1)$ for all $i\le i_0$, uniformly, and these terms add up to at most $1+o(1)$.

*Range $i>i_0$.* Write $\mu=\rho-i$; then $0\le\mu<\rho-i_0\le\beta L+4\log_{1/q}L+1$. Use $\pi_i\le\pi$ and $w_i\le\binom\rho\mu\binom{d}{\mu}/\binom d\rho\le(\rho d)^{\mu}/\binom d\rho$:

$$
w_i\,\frac{\pi_i}{\pi^{2}}\le\frac{(\rho d)^{\mu}}{\binom d\rho\,\pi}=\frac{(\rho d)^{\mu}}{E[X]}\le\frac{(Ln)^{\beta L+4\log_{1/q}L+1}}{E[X]}=\frac{q^{-\beta L^{2}-O(L\log L)}}{E[X]} .
$$

By (1) this is at most $q^{(1-4\beta)L^{2}-O(L\log L)}$, and there are at most $L$ such terms. Since $\beta<\frac14$ their sum tends to $0$.

So $E[X^{2}]\le(1+o(1))E[X]^{2}$ and $P(X=0)\le E[X^{2}]/E[X]^{2}-1\to0$. **Q.E.D.**

## Remarks and checks

- **Why not a larger $\beta$.** The first moment tends to infinity for $\beta<\frac13$. The second moment as estimated here needs $\beta<\frac14$, because pairs of sets with more than $(1-\beta)L$ common points are bounded trivially. A finer estimate of those pairs would probably reach $\frac13$; it is not needed.
- **Why exactly $\tau$.** "At least $\tau$" would do for the application, but "exactly" makes the count of the pairs a single multinomial sum.
- **Numerical check of (1).** For $q=\frac12$, $\beta=0.2$, $d=N=n^{0.8}$, $|M|=n$ the value of $\log_2E[X]$ is $32$ at $L=20$, $313$ at $L=40$, $1751$ at $L=80$ and $8312$ at $L=160$; the leading term $(1-3\beta)L^{2}$ is $160$, $640$, $2560$, $10240$, and the difference is between $1.48$ and $1.65$ times $L\log_2L$, as stated.
- Checked by a second AI session, not reviewed by a person. It found no error and recomputed the numbers above.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct, and uniform in $D$, $Q$ and $M$ as claimed; the factor for the points of $M$ is valid also when $M$ contains $D$, $R$ or $R'$.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.s113_book`, `s113` (`Maths/Statements/S113.lean`, `Maths/Random/S113*.lean`): for every $0<p<1$ and $0<\beta<\frac14$, uniform in the sets; $D\cap Q=\emptyset$ is not needed. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
