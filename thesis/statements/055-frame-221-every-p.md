# Theorem 55: Frame 221 for every p

*Formerly Theorem F of second-moment-theorem.md. Range of $p$: every p (the conclusion depends on p). First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

Recall [Lemma 31](031-frame-221-partitions.md): a 221-partition is an independent set $S=P_3$ together with $C=Z(S)\setminus S$ and $B=Z(C)$, such that $B$ is non-empty and disjoint from $S\cup C$, every point sends an arrow into $B$, and the rest $A$ is non-empty and receives an arrow from every point. Let $Y_n$ be the number of such sets $S$; it is the number of 221-partitions.

**The exponent.** For $|S|=k$ with $nq^{k}=\gamma L$ there are about $e^{L(1+\ln\gamma)}$ independent sets, and $C$ typically has $\gamma L$ points. The set $B=Z(C)$ must receive an arrow from every point, which is free as long as $C$ has somewhat fewer than $L$ points, since then $B$ is large. So for $\gamma<1$ nothing has to be paid. For $\gamma>1$ the set $C$ must have about $L$ points where $\gamma L$ are expected, at a cost of $e^{L(1+\ln\gamma-\gamma)}$. Put

$$
g(\gamma)=\begin{cases}1+\ln\gamma&\gamma\le1\\ \Phi_1(\gamma)=2+2\ln\gamma-\gamma&\gamma\ge1,\end{cases}\qquad\psi(n)=\max_{\gamma\in\Lambda_n}g(\gamma).
$$

$g$ is positive exactly for $\frac1e<\gamma<\gamma_+$, where $\gamma_+\approx5.357$ is the larger solution of $2+2\ln\gamma=\gamma$. [Theorem 32](032-frame-221-present.md) uses only the part $\frac1e<\gamma<1$ of this window, which is why it needs $\frac1q<e$. The whole window always contains a point of $\Lambda_n$ as soon as $\frac1q<e\gamma_+\approx14.56$.

**Theorem 55.** Let $0<q<1$, $\delta>0$, and let $(n_i)$ be an increasing sequence of sizes.

- **(a)** If $\psi(n_i)\ge\delta$ for all $i$, the probability that a random frame of size $n_i$ has a 221-partition tends to $1$.
- **(b)** If $\psi(n_i)\le-\delta$ for all $i$, it tends to $0$. More precisely $P(\text{partition})\le E[Y_n]\le\exp\big(L\,\psi(n)+O(\log^{2}L)\big)$.

### Proof of (b)

The expected number is

$$
E[Y_n]\le\sum_ka_k\sum_cb_{k,c}\,D'_{k,c},\qquad D'_{k,c}=(1-q^{c})^{k+c}\sum_{j\ge1}\binom{n-k-c}{j}q^{cj}(1-q^{c})^{n-k-c-j}(1-q^{j})^{n},
$$

with $a_k$, $b_{k,c}$, $U_k$, $h$ and $\lambda$ as in the proof of [Theorem 52](052-type-e.md) (b), and the lattice $\Lambda_n$ as defined there; the condition on $A$ is dropped. $D'_{k,c}\le1$ always, and for $c>L+1$ it satisfies the bounds used for $D_{k,c}$ in steps 2 and 4 there. So steps 1, 2 and 4 apply word for word (step 0 and step 3 are not needed), and what remains is $L-\lambda\le k\le L$ and $c\le L+1$, where we use $D'_{k,c}\le1$:

$$
E[Y_n]\le e^{-\frac14L\ln L}+\sum_{L-\lambda\le k\le L}a_k\sum_{c\le L+1}b_{k,c}.
$$

By (3) of that proof, $a_k\le\exp(L(1+\ln\gamma)+O(\log^{2}L))$ with $\gamma=U_k/L$. If $\gamma\le1+\frac1L$ bound the inner sum by $1$. If $\gamma>1+\frac1L$ then $h(c;U_k)$ increases for $c\le L+1$, so the inner sum is at most $2(L+2)\exp\big(h(L+1;U_k)-U_k\big)\le\exp\big(L(1+\ln\gamma-\gamma)+O(\log L)\big)$. In both cases the term for $k$ is at most $\exp(L\,g(\gamma)+O(\log^{2}L))$, because $1+\ln\gamma-\gamma=O(L^{-2})$ for $1\le\gamma\le1+\frac1L$. **Q.E.D.**

### Proof of (a)

**Sizes.** Take $\gamma\in\Lambda_n$ with $g(\gamma)\ge\delta$; then $e^{\delta-1}\le\gamma\le\gamma_+$. Let $k$ be the integer with $U=nq^{k}=\gamma L$, so $L-\log_{1/q}(6L)\le k\le L$, and let

$$
c=\min\big(\lfloor U\rfloor,\ \lfloor L-2\log_{1/q}L\rfloor\big).
$$

Then $c\le U$, $L/3\le c\le L$ for large $n$, and $\mu:=nq^{c}\ge L^{2}$.

**Two counts.** Let $W''$ be the number of independent $k$-sets $S$ with $|Z(S)\setminus S|=c$, and $W$ the number of those that are the cluster $P_3$ of a 221-partition. So $W\le W''$, and $W\ge1$ gives a partition. Let $\sigma''$ be the probability that $|Z(S)\setminus S|=c$ given that $S$ is independent; it is the probability that a binomial variable with $n-k$ trials and success probability $q^{k}$ equals $c$. $E[W'']=\binom nkq^{k^{2}}\sigma''$.

**Step 1: $E[W'']\ge L^{-C}e^{\delta L}$, and $\sigma''\ge n^{-C}$.** As in [Lemma 46](046-frame-215-first-moment.md), $E[W'']\ge\frac{c_0}{L}\big(\frac{eU}k\big)^{k}\big(\frac{eU}c\big)^{c}e^{-U}$, and $(eU/k)^{k}\ge(e\gamma)^{k}\ge L^{-C}(e\gamma)^{L}$ because $e\gamma>1$. If $c=\lfloor U\rfloor$, then $(eU/c)^{c}e^{-U}\ge e^{c-U}\ge e^{-1}$, and $\gamma\le1$, so $E[W'']\ge L^{-C}e^{L(1+\ln\gamma)}=L^{-C}e^{Lg(\gamma)}$. Otherwise $c=\lfloor L-2\log_{1/q}L\rfloor<U$ and $(eU/c)^{c}\ge(e\gamma)^{c}\ge L^{-C}(e\gamma)^{L}$, so $E[W'']\ge L^{-C}e^{L\Phi_1(\gamma)}$; this is $L^{-C}e^{Lg(\gamma)}$ if $\gamma\ge1$, and if $\gamma<1$ then $1-\gamma\le\frac{2\log_{1/q}L+1}{L}$ and $L\,|\Phi_1(\gamma)-g(\gamma)|=L\,|1+\ln\gamma-\gamma|=o(1)$. The bound for $\sigma''$ follows from $\binom nkq^{k^{2}}\le e^{U}$.

**Step 2: $E[W]\ge(1-\varepsilon_n)E[W'']$.** Fix $S$ and a set $C$ of $c$ points and condition on $S$ being independent and $Z(S)\setminus S=C$. This involves only arrows that end in $S$. The remaining conditions of [Lemma 31](031-frame-221-partitions.md):

- Every point of $S\cup C$ sends an arrow into $C$: these arrows end in $C$, so the probability is $(1-q^{c})^{k+c}\ge1-2L\,q^{L/3}$.
- $B=Z(C)$: each of the other $n-k-c$ points is in $B$ with probability $q^{c}$, independently, so $|B|$ is binomial with mean about $\mu\ge L^{2}$. By Chernoff's bound $\frac12L^{2}\le|B|\le2\mu\le2n^{2/3}$ outside an event of probability $2e^{-L^{2}/9}$.
- Every point sends an arrow into $B$: these arrows end in $B$ and have not been looked at, so this fails with probability at most $n\,q^{L^{2}/2}$.
- $A$, the rest, has at least $n/2$ points, and the arrows that end in $A$ have not been looked at (membership of a point in $A$ depends on the arrows that *leave* it). So every point sends an arrow into $A$ outside an event of probability $n\,q^{n/2}$.

**Step 3: $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.** Let $B''_i$ be the probability that $|Z(S)\setminus S|=|Z(S')\setminus S'|=c$, given that $S$ and $S'$ are independent, when $|S\cap S'|=i$. Then $E[W''^{2}]/E[W'']^{2}=\sum_ih_iq^{-i^{2}}B''_i/\sigma''^{2}$, and [Lemma 47](047-pairs-of-independent-sets.md) applies (with $kU^{2}\le29L^{3}$).

- *$i\le L/3$.* The event is the disjoint union over pairs $(C,C')$ of: no arrow from $C$ to $S$, none from $C'$ to $S'$, and every other point sends an arrow into $S$, respectively into $S'$. For one $C$ this has probability $\pi_0=q^{ck}(1-q^{k})^{n-k-c}$. For a pair, keep the absent arrows and the requirements of the points outside $S\cup S'\cup C\cup C'$. With $x_1=|C\cap S'|$, $x_3=|C'\cap S|$, $x_5=|C\cap C'|$ and $A=x_1+x_3+x_5$, exactly $iA$ of the absent arrows are counted twice or lie inside $S$ or $S'$ (as in [Lemma 48](048-frame-215-few-common.md)). An outside point sends arrows into both $S$ and $S'$ with probability at most $(1-q^{k})^{2}(1+4q^{2k-i})$, and $n\,q^{2k-i}=U^{2}q^{-i}/n\le29L^{2}n^{-2/3}$. So the pair has probability at most $(1+o(1))\,\pi_0^{2}\,q^{-iA}\le(1+o(1))\,\pi_0^{2}\,n^{A/3}$. The number of pairs with given $x_1,x_3,x_5$ is at most $\binom{n-k}c^{2}(2L^{2}/n)^{A}$. Summing, $B''_i\le(1+o(1))\,\sigma''^{2}\sum_{A\ge0}(A+1)^{2}(2L^{2}n^{-2/3})^{A}=(1+o(1))\,\sigma''^{2}$.
- *$L/3<i\le L/2$.* $B''_i\le1$, [Lemma 47](047-pairs-of-independent-sets.md) (a) and $\sigma''\ge n^{-C}$.
- *$i>L/2$, $m=k-i\ge1$.* Then $m<L/2$. Compared with conditioning on $S$ alone, the $m$ points of $S'\setminus S$ now send no arrow into $S\cap S'$, which makes them more likely to lie in $Z(S)$; nothing else changes. So $B''_i$ is at most the largest probability that a binomial variable with $n-k-m$ trials and success probability $q^{k}$ takes a value $c-x$ with $0\le x\le m$. Since $c\le U$, going from $c$ to $c-x$ multiplies the binomial probability by at most $1+o(1)$, and so $B''_i\le2\sigma''$. With [Lemma 47](047-pairs-of-independent-sets.md) (b) and $q^{-m}\le\sqrt n$ the term is at most $2\,(29L^{3}n^{-1/2})^{m}/E[W'']$.
- *$i=k$.* The term is $1/E[W'']$.

All ranges but the first add up to $o(1)$.

**Conclusion.** $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$, so $P(W=0)\to0$. **Q.E.D.**

**Remarks.**

- This proof is simpler than that of [Theorem 52](052-type-e.md) because here everything after the choice of $C$ holds with probability near $1$. Only the event "$C$ has $c$ points" needs the second moment, and two sets $S$, $S'$ interfere in it only through $S\cap S'$.
- For $q>1/e$ it is a second proof of [Theorem 32](032-frame-221-present.md).
- [Theorem 39](039-in-seeds.md) has the same condition $q>1/e$ (A5), for the same reason. It is relaxed in [Theorem 57](057-in-seeds-every-p.md).

## Remarks and checks

**Numerical check** (`scripts/frame221_exponent.py`; the exact sum for $E[Y_n]$, at 40 sizes per period of $L$):

| $q$ | smallest $\psi$ | $L$ | largest $\ln E[Y_n]$ in the period | smallest |
|---|---|---|---|---|
| $0.5$ | $1.27$ | $20$, $40$, $80$ | $18.3$, $43.5$, $95.9$ | $16.4$, $39.9$, $88.8$ |
| $0.3$ | $1.03$ | $20$, $40$, $80$ | $20.9$, $46.5$, $99.9$ | $14.8$, $33.9$, $74.8$ |
| $0.1$ | $0.28$ | $20$, $40$, $80$ | $22.2$, $49.2$, $102.6$ | $2.6$, $7.9$, $19.6$ |
| $0.05$ | $-0.25$ | $40$, $80$, $160$ | $49.2$, $103.9$, $214.2$ | $-12.1$, $-20.8$, $-43.1$ |
| $0.02$ | $-0.99$ | $20$, $40$, $80$ | $23.5$, $49.2$, $103.9$ | $-22.9$, $-41.8$, $-78.1$ |

A simulation at $p=0.75$ (where [Theorem 32](032-frame-221-present.md) does not apply) with $n=40,80,160$ found a mean number of partitions of $0.54$, $0.81$, $0.85$ against the exact $0.49$, $0.90$, $0.87$, which confirms the formula for $q\ne\frac12$. At these sizes $L=\log_4n$ is below $4$, and about half the frames have a partition.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Parts (a) and (b) are correct, at every position of $n$. One table entry was corrected: for $q=0.1$ the smallest $\psi$ is $0.2846$, at the tie $1+\ln\gamma=\Phi_1(\gamma/q)$ ($\gamma\approx0.489$), which the grid of the scan misses.
- *Lean: verified conditionally (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.s055_present_of_second_moment` (`Maths/Statements/S055.lean`): (a) for 1/(eγ₊) < q ≤ 1/e with step 3 (the second-moment ratio → 1) as a hypothesis; for q > 1/e it holds unconditionally (Theorem 32). **Not verified:** step 3, (b), Corollary 56. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified for (a), unconditionally (update) (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.s200_present221` (`Maths/Statements/S200Apply.lean`, the second moment in `Maths/Random/S200Asym.lean`): frame 221 is present when q > 1/e or Φ(1/(eq)) > 0 with Φ(γ) = 2 + 2 ln γ − γ (explicitly for p < 0.908). **Not verified:** the one-line identification of that hypothesis with q > 1/(eγ₊); (b); Corollary 56. Only the standard axioms; the Lean statement was read by the author.
- *Lean: (b) in window form only (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S055b_window`, `S055a_window`, `s056_ident` (`Maths/Statements/S056.lean`): the probability tends to 0 along the sizes with $nq^{m+1}\le aL$ and $bL\le nq^{m}$ for some $m$ ($a<\frac1e$, $b>\gamma_+$), and to 1 along the sizes with a lattice point in $[\frac34,\Gamma]$, $\Gamma<\gamma_+$; the identification of the Lean condition for (a) with $q>1/(e\gamma_+)$ is now proved. The form $E[Y_n]\le\exp(L\psi(n)+O(\log^2L))$ of (b) is not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
