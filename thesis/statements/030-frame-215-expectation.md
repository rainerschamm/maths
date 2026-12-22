# Proposition 30: The expected number of suitable sets for frame 215

*Formerly Proposition 2 of frame-215.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

Let $Y_n$ be the number of suitable independent sets of a random frame of size $n$.

**Proposition 30.** $P(\text{a 215-partition exists})\le P(Y_n\ge1)\le E[Y_n]$, and

$$
E[Y_n]=\sum_{k,c\ge1}\binom nk\binom{n-k}c\,q^{k^{2}+ck}\,(1-q^{k})^{n-k-c}\,(1-q^{c})^{n}\;\sum_{j\ge1}\binom{n-k-c}{j}\,q^{cj}(1-q^{c})^{n-k-c-j}\,(1-q^{j})^{n-c}.
$$

*Proof.* The first claim is [Lemma 29](029-frame-215-determined.md) (1). For the formula fix disjoint sets $S$, $C$ of sizes $k$, $c$ and go through the conditions; each uses arrows that the earlier ones did not.

- $S$ independent: $q^{k^{2}}$.
- $C=Z(S)\setminus S$: no arrow from $C$ to $S$, $q^{ck}$; every other point outside $S$ sends an arrow into $S$, $(1-q^{k})^{n-k-c}$.
- (b): each of the $n$ points sends an arrow into $C$, $(1-q^{c})^{n}$. (For a point of $C$ this includes its own loop.)
- Each of the $n-k-c$ remaining points belongs to $P$ with probability $q^{c}$, independently. So $|P|=j$ has the binomial probability shown.
- (c), given $|P|=j$: each of the $n-c$ points outside $C$ sends an arrow into $P$, $(1-q^{j})^{n-c}$.

**Q.E.D.**

The formula is easy to evaluate (`scripts/frame215_expected.py`). For $p=\tfrac12$:

| $n$ | $E[Y_n]$ | simulated fraction of frames with a 215-partition | simulated mean number of suitable sets |
|---|---|---|---|
| $32$ | $0.022$ | $0.019$ | $0.019$ |
| $64$ | $0.026$ | $0.023$ | $0.024$ |
| $128$ | $0.030$ | $0.026$ | $0.026$ |
| $256$ | $0.031$ | $0.032$ | $0.032$ |
| $512$ | $0.036$ | $0.040$ | $0.040$ |
| $1024$ | $0.051$ | $0.049$ | $0.051$ |
| $2048$ | $0.078$ | $0.10$ | $0.10$ |

The simulation (`Frame215Search` in `java/`) uses 2000 random frames for $n\le256$, 300 for $n=512$, 1500 for $n=1024$ and 60 for $n=2048$, and decides each frame exactly by going through all its independent sets. The standard error is about $0.006$ at $n=1024$ and $0.04$ at $n=2048$.

Two things are visible. The formula is right. And the last two columns agree: a frame that has a suitable set almost always has exactly one. So at these sizes $Y_n$ behaves like a rare event with no clustering, and $P(\text{partition})\approx E[Y_n]$.

For larger $n$ only the formula is available:

| $n$ | $2^{12}$ | $2^{14}$ | $2^{16}$ | $2^{18}$ | $2^{20}$ | $2^{24}$ | $2^{30}$ | $2^{40}$ | $2^{60}$ | $2^{100}$ |
|---|---|---|---|---|---|---|---|---|---|---|
| $E[Y_n]$ | $0.11$ | $0.16$ | $0.25$ | $0.94$ | $2.9$ | $9.7$ | $130$ | $1.1\times10^{5}$ | $1.0\times10^{10}$ | $1.4\times10^{16}$ |
| dominant $(\lvert S\rvert,\lvert C\rvert)$ | $(8,9)$ | $(10,11)$ | $(11,13)$ | $(13,15)$ | $(15,17)$ | $(19,20)$ | $(24,26)$ | $(34,36)$ | $(53,55)$ | $(92,94)$ |

## Remarks and checks

**Why $E[Y_n]$ grows (a heuristic).** Write $L=\log_{1/q}n$, $U=nq^{k}$ and $\mu=nq^{c}$. For sets of logarithmic size the formula becomes approximately

$$
E[Y_n]\approx\sum_k\frac{U^{k}}{k!}\;\sum_c\pi(c;U)\,e^{-\mu}\;\sum_j\pi(j;\mu)\,e^{-nq^{j}} .
$$

The factors have a direct meaning.

- $U^{k}/k!$ is the expected number of independent sets of size $k$. These sets have nearly the largest possible size, which is about $L$.
- $\pi(c;U)$ is the probability that exactly $c$ points send no arrow into $S$.
- $e^{-\mu}$ is the probability that every point sends an arrow into $C$.
- $\pi(j;\mu)$ is the probability that exactly $j$ points receive no arrow from $C$, and $e^{-nq^{j}}$ that these $j$ points receive an arrow from everybody else. This forces $j\ge L-O(1)$.

With $k,c,j$ all close to $L$, $U=\gamma L$ and $\mu=\beta L$, the logarithm of the summand is about

$$
L\,\big[\,2(1+\ln\gamma)-\gamma\;+\;(1+\ln\beta)-2\beta\,\big].
$$

The maximum is at $\gamma=2$, $\beta=\tfrac12$, where the bracket equals $\ln2$. So the main term is $e^{L\ln 2}=n^{\ln2/\ln(1/q)}$, which is $n$ itself for $p=\tfrac12$. Two corrections lower this. First, $k,c,j$ are a little smaller than $L$, which costs a power of $L$ (about $L^{-5}$). Second, $U$ and $\mu$ can only take the values $nq^{k}$, $nq^{c}$, so $\gamma$ and $\beta$ can miss their best values by a factor up to $q^{-1/2}$; this costs up to a small power of $n$ and changes periodically with $\log L$. That explains the uneven growth in the table (for instance $E[Y_n]$ hardly changes between $n=2^{80}$ and $2^{90}$). Neither correction changes the conclusion that $E[Y_n]\to\infty$.

This derivation is a heuristic. For $p=\tfrac12$ the claim $E[Y_n]\to\infty$ is proved in [Lemma 46](046-frame-215-first-moment.md), which bounds from below the expected number of suitable sets of particular sizes; and [Theorem 52](052-type-e.md) (b) gives the matching upper bound $e^{L\Psi(n)+O(\log^{2}L)}$ for every $p$.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct; both tables were reproduced to all printed digits by an independent script.
- *Lean: verified (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S030.S030_markov`, `S030_formula`, `S030_bound` (`Maths/Statements/S030.lean`), for every p, with the formula as stated; j ≥ 1 in the sum because (c) at a point of S forces P ≠ ∅. **Not verified:** the numerical tables. No error found. Only the standard axioms; the Lean statement is still to be read by the author.
