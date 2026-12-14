# Lemma 46: The expected number of good sets tends to infinity

*Formerly Lemma 4 of frame-215.md. Range of $p$: p = 1/2. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

The sizes $k,c,j$, the numbers $U,\mu,\nu$, the events $G_{S,C,P}$, the count $W$ of good sets and the quantities $\pi_0$, $N_\omega$, $\sigma$ are those defined in [Theorem 45](045-frame-215-present.md); $q=\tfrac12$ and $L=\log_2n$.

**Lemma 46.** $E[W]\ge L^{-8}e^{0.49L}$ for large $n$. In particular $E[W]\to\infty$, and $\sigma\ge n^{-5}$.

*Proof.* As in [Proposition 30](030-frame-215-expectation.md), $\sigma$ is the product of four factors: the binomial probability $b_1$ that exactly $c$ of the $n-k$ points outside $S$ send no arrow into $S$; $(1-q^{c})^{n}$; the binomial probability $b_2$ that exactly $j$ of the $n-k-c$ remaining points receive no arrow from $C$; and $(1-q^{j})^{n-c}$.

For a binomial variable with $N$ trials and success probability $\pi\le\frac12$, $\binom Nr\ge(1-r^{2}/N)N^{r}/r!$ and $(1-\pi)^{N-r}\ge e^{-N\pi-N\pi^{2}}$, so the probability of the value $r$ is at least $(1-r^{2}/N)\,e^{-N\pi^{2}}(N\pi)^{r}e^{-N\pi}/r!$. Applied here, with $N\pi^{2}\to0$, $r^{2}/N\to0$ and $N\pi=(1-o(1/L))\,U$ or $\mu$, this gives $b_1\ge\frac14U^{c}e^{-U}/c!$ and $b_2\ge\frac14\mu^{j}e^{-\mu}/j!$ for large $n$. Similarly $\binom nkq^{k^{2}}\ge\frac12U^{k}/k!$, $(1-q^{c})^{n}\ge\frac12e^{-\mu}$ and $(1-q^{j})^{n-c}\ge\frac12e^{-\nu}\ge\frac1{2e}$. With $r!\le e\sqrt r\,(r/e)^{r}$,

$$
E[W]\ge\frac{c_0}{L^{3/2}}\Big(\frac{eU}{k}\Big)^{k}\Big(\frac{eU}{c}\Big)^{c}\Big(\frac{e\mu}{j}\Big)^{j}e^{-U-2\mu}
$$

for an absolute constant $c_0>0$. Write $U=\gamma L$ and $\mu=\beta L$, so $\gamma\in(\sqrt2,2\sqrt2\,]$ and $\beta\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$. Since $k,c\le L$ and $e\gamma>1$, $(eU/k)^{k}(eU/c)^{c}\ge(e\gamma)^{k+c}\ge(e\gamma)^{2L-2\log_2L-2}$. Since $j\le L+1$, $(e\mu/j)^{j}\ge\frac14(e\beta)^{j}\ge\frac15(e\beta)^{L}$. Hence

$$
E[W]\ge\frac{c_1}{L^{3/2}}\,(e\gamma)^{-2\log_2L-2}\,e^{L\,\Phi(\gamma,\beta)},\qquad\Phi(\gamma,\beta)=\big(2+2\ln\gamma-\gamma\big)+\big(1+\ln\beta-2\beta\big).
$$

Each bracket is a concave function, so on the given intervals it is smallest at an end point. The first is $1.279$ at $\gamma=\sqrt2$ and $1.251$ at $\gamma=2\sqrt2$; the second is $-0.747$ at $\beta=\frac1{2\sqrt2}$ and $-0.761$ at $\beta=\frac1{\sqrt2}$. So $\Phi\ge1.251-0.761=0.49$. Finally $(e\gamma)^{2\log_2L}\le(2\sqrt2\,e)^{2\log_2L}=L^{2\log_2(2\sqrt2e)}\le L^{5.9}$. This gives $E[W]\ge L^{-8}e^{0.49L}$ for large $n$.

For the last claim, $\binom nkq^{k^{2}}\le U^{k}/k!\le e^{U}\le e^{3L}\le n^{4.4}$, so $\sigma=E[W]/\binom nkq^{k^2}\ge n^{-5}$. **Q.E.D.**

The intervals for $\gamma$ and $\beta$ are forced by the fact that $nq^{k}$ can only take values that differ by factors of $2$. The best values would be $\gamma=2$, $\beta=\frac12$, where $\Phi=\ln2$; the proof needs $\Phi>0$ at the worst position.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct: each inequality was checked, and $E[W]\ge L^{-8}e^{0.49L}$ numerically at every $L$ from 20 to 1000.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S045.lemma46`, with E W ≥ e^{0.49L − 12 log(L+1) − 20}. No error found. Only the standard axioms; the Lean statement was read by the author.
