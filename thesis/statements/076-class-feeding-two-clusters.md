# Theorem 76: A class that would have to feed two clusters

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Theorem 76.** Let $p=\tfrac12$. Let $\mathcal F$ have distinct non-central points $s,c,a,b$ such that

- $s$ has no loop and $N_s=\{s,c\}$;
- $N_c=\emptyset$;
- $N_a=N_b=\{c\}$.

Then the probability of an $\mathcal F$-partition is at most $300/L$ for large $n$.

**Frame 29951** has the absent arrows 31, 32, 34, 44. With $s=y_4$, $c=y_3$, $a=y_1$, $b=y_2$: $N_{y_4}=\{y_3,y_4\}$, $N_{y_3}=\emptyset$ and $N_{y_1}=N_{y_2}=\{y_3\}$.

**The idea.** With $S,C$ the clusters of $s,c$: $S$ is independent, $C=Z(S)\setminus S$, and $C$ receives an arrow from every point. Let $B$ be the set of points outside $S\cup C$ that receive no arrow from $C$. The clusters $P_a$ and $P_b$ are disjoint subsets of $B$, and each receives an arrow from every point outside $C$. A set receives an arrow from $n$ points only if it has about $L$ points, so $B$ needs about $2L$ points. But $|B|$ has mean $\mu=n2^{-|C|}$, and $C$ receives an arrow from every point only with probability $e^{-\mu}$. So $B$ must be about twice as large as is affordable. With the best sizes the exponent of the expected number is $0$, and the powers of $L$ decide.

It matters that the count is of the sets $S$ and not of the partitions: a set $B$ of $2L$ points can be divided in about $4^{L}=n^{2}$ ways, and the expected number of partitions grows like a power of $n$. The proof uses, for each size of $B$, the smaller of $1$ and the expected number of ways to divide it.

### Proof

Throughout $q=\tfrac12$; $a_k=\binom nk2^{-k^{2}}$, $U_k=n2^{-k}$, $\mu_c=n2^{-c}$, and $\pi(r;u)=u^{r}e^{-u}/r!$. Recall from [Theorem 7](007-k9-absent.md) that $\pi(r;u)\le1/\sqrt{2\pi r}$ for $r\ge1$, and $\pi(r;\rho r)\le e^{-r\varphi(\rho)}$ with $\varphi(\rho)=\rho-1-\ln\rho$. Two identities will be used:

$$
\frac1u\,\pi(r;u)=\frac1r\,\pi(r-1;u),\qquad\frac{u^{k+c}e^{-u}}{k!\,c!}=2^{k+c}\,\pi\big(k;\tfrac u2\big)\,\pi\big(c;\tfrac u2\big). \tag{1}
$$

**What a partition needs.** Let $N$ be the number of sets $S$ such that, with $C=Z(S)\setminus S$ and $B$ as above,

- (n1) $S$ is independent;
- (n2) every point sends an arrow into $C$;
- (n3) there are disjoint non-empty sets $P_a,P_b\subseteq B$ such that every point outside $C$ sends an arrow into $P_a$ and into $P_b$.

By [Lemma 38](038-set-equations.md) a partition gives such a set, so $P(\text{partition})\le E[N]$.

Condition on $S$ being independent and $Z(S)\setminus S=C$, with $|S|=k$, $|C|=c$; this concerns arrows that end in $S$. Then:

- (n2) concerns arrows that end in $C$ and has probability $(1-2^{-c})^{n}\le e^{-\mu_c}$;
- $B$ is determined by the arrows from $C$ to the points outside $S\cup C$, and $|B|$ is binomial with $n-k-c$ trials and success probability $2^{-c}$;
- given $B$ with $|B|=b$, (n3) concerns arrows from points outside $C$ into $B$. For given $P_a,P_b$ of $i$ and $j$ points it has probability $\big((1-2^{-i})(1-2^{-j})\big)^{n-c}\le\exp\big(-(n-c)(2^{-i}+2^{-j})\big)\le\exp\big(-2(n-c)2^{-b/2}\big)$, because $i+j\le b$. There are at most $3^{b}$ pairs. So (n3) has probability at most
  $$
  \min(1,V_b),\qquad V_b=3^{b}\exp\big(-2(n-c)\,2^{-b/2}\big),
  $$
  and probability $0$ if $b\le1$.

The three are independent. With $X=|Z(S)\setminus S|$ as in [Lemma 65](065-weighted-independent-sets.md),

$$
E[N]\le\sum_ka_k\sum_cP(X=c)\,(1-2^{-c})^{n}\,I_c,\qquad I_c=\sum_{b\ge2}P(|B|=b)\,\min(1,V_b). \tag{2}
$$

Two bounds for $I_c$. First, $I_c\le P(|B|\ge2)\le\mu_c^{2}$. Second, let $b_0$ be the largest integer with $b_0\le2L-2\log_2L-8$. For $b\le b_0$ and $c\le n/32$: $2^{-b/2}\ge16L/n$, so

$$
V_b\le3^{2L}e^{-31L}\le e^{-28L}. \tag{3}
$$

"Negligible" means $o(1/L)$; all the terms so called are in fact at most a negative power of $n$.

**Step 1: $k>L$ is negligible.** Then $a_k\le U_k^{k}/k!\le1/k!$, and the rest of (2) is at most $1$.

**Step 2: $U_k\ge100L$ is negligible.** For $U_k>L^{3}$ this is as in step 2 of the proof of [Theorem 52](052-type-e.md) (b), with $I_c\le\mu_c^{2}$ in place of the bound for $D_{k,c}$ there. For $100L\le U_k\le L^{3}$ we have $k\ge L/2$ and $a_k\le(eU_k/k)^{k}\le e^{L\ln(2eU_k/L)}$. The $c<U_k/2$ together have probability at most $e^{-U_k/9}$ (Chernoff). For $c\ge U_k/2$, $I_c\le\mu_c^{2}\le n^{2}2^{-U_k}$. Now $U/9-L\ln(2eU/L)$ increases with $U$ for $U\ge9L$ and is at least $4.8L$ at $U=100L$; and $U\ln2-L\ln(2eU/L)-2L\ln2\ge60L$ there. So each such $k$ contributes at most $2e^{-4.8L}$, and there are at most $L+1$ of them: this range contributes $o(1/L)$.

**Step 3: the main range, $1\le U_k<100L$.** Then $L-\log_2(100L)\le k\le L$ and $a_k\le e^{7L}$.

- *$c<L-2\log_2L$.* Then $e^{-\mu_c}\le e^{-L^{2}}$: negligible.
- *$c>\sqrt n$.* Then $I_c\le\mu_c^{2}\le n^{2}4^{-\sqrt n}$: negligible.
- *$L-2\log_2L\le c\le\sqrt n$.* Here $P(X=c)\le(1+o(1))\,U_k^{c}e^{-U_k}/c!$, so by (1), with $U=U_k$ and $\mu=\mu_c$,
  $$
  a_k\,P(X=c)\le(1+o(1))\,2^{k+c}\,\pi\big(k;\tfrac U2\big)\pi\big(c;\tfrac U2\big)=(1+o(1))\,\frac{n^{2}}{U\mu}\,\pi\big(k;\tfrac U2\big)\pi\big(c;\tfrac U2\big). \tag{4}
  $$
  Split $I_c$ at $b_0$.

  *The part $b\le b_0$.* By (3) and $\sum_{b\ge2}P(|B|=b)\le\min(1,\mu^{2})$, this part of $(1-2^{-c})^{n}I_c$ is at most $\min(1,\mu^{2})\,e^{-28L}$. With (4) and $U\ge1$ the term is at most $2n^{2}\min(\mu^{-1},\mu)\,e^{-28L}\le2n^{2}e^{-28L}\le n^{-38}$. There are at most $L\sqrt n$ such terms: negligible.

  *The part $b>b_0$.* For $b\le\sqrt n$,
  $$
  (1-2^{-c})^{n}\,P(|B|=b)\le\frac{\mu^{b}}{b!}(1-2^{-c})^{2n-k-c-b}\le(1+o(1))\,\frac{\mu^{b}e^{-2\mu}}{b!}=(1+o(1))\,2^{-b}\,\pi(b;2\mu),
  $$
  and the $b>\sqrt n$ are negligible: for them $P(|B|=b)\le\mu^{b}/b!\le(eL^{2}/\sqrt n)^{\sqrt n}$ since $\mu\le L^{2}$, while $a_k\le e^{7L}$ and $\sum_cP(X=c)\le1$. Now $2^{-b}\le2^{-(b_0+1)}2^{-(b-b_0-1)}$ and $2^{-(b_0+1)}\le256\,L^{2}/n^{2}$. With (4) and both identities of (1),
  $$
  \text{term}\le(1+o(1))\cdot256\,L^{2}\cdot\frac{\pi(k-1;\frac U2)}{2k}\cdot\pi\big(c;\tfrac U2\big)\cdot\sum_{b>b_0}2^{-(b-b_0-1)}\,\frac2b\,\pi(b-1;2\mu).
  $$
  Since $b>b_0\ge\frac32L$, $\frac2b\pi(b-1;2\mu)\le\frac2{b\sqrt{2\pi(b-1)}}\le\frac12L^{-3/2}$; and $\sum_{b>b_0}2^{-(b-b_0-1)}\le2$; and $2k\ge1.9L$. So
  $$
  \text{term}\le140\,L^{-1/2}\;\pi\big(k-1;\tfrac{U_k}2\big)\;\pi\big(c;\tfrac{U_k}2\big).
  $$

**Summing.** For fixed $k$, $\sum_c\pi(c;\frac{U_k}2)\le1$. Put $\rho_k=\frac{U_k}{2(k-1)}$. Since $\rho_{k+1}/\rho_k<\frac12$, at most two values of $k$ have $\rho_k\in(\frac12,2)$; for those $\pi(k-1;\frac{U_k}2)\le1/\sqrt{2\pi(k-1)}\le1/\sqrt{\pi L}$. For the others $\pi(k-1;\frac{U_k}2)\le e^{-(k-1)\delta}$ with $\delta=\min(\varphi(\frac12),\varphi(2))>0.19$. Hence

$$
E[N]\le140\,L^{-1/2}\Big(\frac2{\sqrt{\pi L}}+L\,e^{-0.09L}\Big)(1+o(1))+o(1/L)\le\frac{300}L
$$

for large $n$. **Q.E.D.**

## Remarks and checks

- **The true order is $L^{-3/2}$.** The proof gives away a factor $\sqrt L$ by summing $\pi(c;\frac U2)$ over all $c$, although only about $\log L$ values of $c$ have $\mu_c$ large enough. The bound (2), evaluated exactly (`scripts/frame29951_expected.py`), has largest value over a period of $L$

  | $L\approx$ | 12 | 16 | 24 | 32 | 48 | 64 | 96 |
  |---|---|---|---|---|---|---|---|
  | bound (2) | $5.2\times10^{-4}$ | $2.4\times10^{-4}$ | $1.1\times10^{-4}$ | $6.5\times10^{-5}$ | $3.2\times10^{-5}$ | $2.3\times10^{-5}$ | $1.3\times10^{-5}$ |
  | times $L^{3/2}$ | $0.021$ | $0.015$ | $0.013$ | $0.012$ | $0.011$ | $0.012$ | $0.012$ |

  (In the script $V_b$ is the exact expected number of pairs, not the bound $3^{b}\exp(\dots)$.)
- **Absent, but only by powers of $L$.** As for [Theorem 70](070-cut-off-chain.md) and $K_9$, the exponent of the count is $0$ at the best sizes ($U=2L$, $\mu=L$, $|B|\approx2L-2\log_2L$), and the frame is absent because of the polynomial factors. Unlike the four frames of [Theorem 73](073-present-at-exceptional-sizes.md), there is no choice that would bring in a growing factor: $B$ is forced by $S$.
- **Which frames.** `CentralFrames.cutOff` returns 7 for this theorem. Among the frames with at most five points it applies only to 29951.
- **One cluster instead of two.** With a single point $a$ with $N_a=\{c\}$ the frame is frame 215 ([Theorem 45](045-frame-215-present.md)), which is present: there $B$ needs only about $L$ points, and the exponent is positive.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for $p=\frac12$ after a correction to the statement, made above: $s,c,a,b$ must be **distinct**, in particular $a\ne b$ (with $a=b$ the hypotheses would hold for present frames such as 215 and 30191; the remark "One cluster instead of two" says so, and the classifier always counted two different points). The bound $158/L$ holds at every $n$.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S076`, `S076_chi`, `S076_frame` (`Maths/Statements/S076.lean`, `Maths/Random/S076*.lean`), at p = 1/2, the limit only, by the union bound (n1)–(n3) here with exact binomial identities for the Poisson approximations; no central point needed; frame 29951. **Not verified:** the rate 300/L and the constants. No error found. Only the standard axioms; the Lean statement was read by the author.
