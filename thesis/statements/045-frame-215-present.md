# Theorem 45: Frame 215 is present

*Formerly Theorem 3 of frame-215.md. Range of $p$: p = 1/2 (all p < 0.7485 by Theorem 52). First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Theorem 45.** Let $p=\tfrac12$. Then the probability that a random frame of size $n$ has a 215-partition tends to $1$. Hence $\chi_{215}$ is almost surely **not** valid.

The proof is a second-moment argument for the number of suitable independent sets of prescribed sizes. Three things make it work.

- The count is over independent sets $S$, not over triples $(S,C,P)$. Since $S$ determines $C$ and $P$, two *different* configurations always have different sets $S$.
- Two independent sets of nearly maximal size rarely share many points. Pairs that do are so few that trivial bounds suffice ([Lemma 49](049-frame-215-many-common.md) and the proof of the theorem).
- For pairs that share few points, every further coincidence between the two configurations costs a factor of about $n^{-1/2}$, more than it can gain ([Lemma 48](048-frame-215-few-common.md)).

Throughout, $q=\tfrac12$ and $L=\log_2n$; we write $q$ where the value plays no role.

### Sizes and the count

Let $k$ be the smallest integer with $U:=nq^{k}\le2\sqrt2\,L$, let $c$ be the smallest integer with $\mu:=nq^{c}\le L/\sqrt2$, and let $j=\lceil L\rceil$, $\nu:=nq^{j}$. Then

$$
\sqrt2\,L<U\le2\sqrt2\,L,\qquad\frac{L}{2\sqrt2}<\mu\le\frac{L}{\sqrt2},\qquad\tfrac12<\nu\le1,
$$

and $L-\log_2L-2<k<c\le L\le j\le L+1$. For large $n$ all three sizes lie between $L/2$ and $2L$, and $U,\mu,\nu\le3L$.

For disjoint sets $S,C,P$ of sizes $k,c,j$, with $O$ the set of the remaining $n_O=n-k-c-j$ points, let $G_{S,C,P}$ be the event:

- (g1) no arrow from $C$ to $S\cup P$;
- (g2) every point of $P\cup O$ sends an arrow into $S$;
- (g3) every point sends an arrow into $C$;
- (g4) every point of $O$ receives an arrow from $C$;
- (g5) every point outside $C$ sends an arrow into $P$.

Call a $k$-set $S$ **good** if it is independent and $G_{S,C,P}$ holds for some $C,P$. By (g1) and (g2), $C=Z(S)\setminus S$; by (g1) and (g4), $P$ is the set of points outside $S\cup C$ that receive no arrow from $C$. So $C$ and $P$ are determined by $S$, a good set is suitable in the sense of [Lemma 29](029-frame-215-determined.md), and the events $G_{S,C,P}$ for different $(C,P)$ exclude each other. Let $W$ be the number of good sets.

The requirements (g1)–(g5) concern disjoint sets of arrows, none of them inside $S$. A point of $O$ has four requirements (arrows into $S$, into $C$, into $P$, and one from $C$), which hold with probability $e_0=(1-q^{k})(1-q^{c})^{2}(1-q^{j})$. So, conditionally on $S$ being independent,

$$
\pi_0:=P(G_{S,C,P})=q^{c(k+j)}\,e_0^{\,n_O}\,\iota,\qquad\iota=(1-q^{k})^{j}(1-q^{c})^{k+c+j}(1-q^{j})^{k+j},
$$

where $\iota$ collects the requirements of the points of $S\cup C\cup P$. Since each of $q^{k},q^{c},q^{j}$ is at most $3L/n$, we have $\iota\ge1-O(L^{2}/n)$. With $N_\omega=\binom{n-k}{c}\binom{n-k-c}{j}$ the number of choices of $(C,P)$,

$$
\sigma:=P(S\text{ good}\mid S\text{ independent})=N_\omega\,\pi_0,\qquad E[W]=\binom nkq^{k^{2}}\sigma .
$$

### Proof

Let $h_i$ be the proportion of $k$-sets that meet a given $k$-set in $i$ points, as in [Lemma 47](047-pairs-of-independent-sets.md). Write $B_i$ for the probability that $S$ and $S'$ are both good, given that both are independent, when $|S\cap S'|=i$. Then

$$
\frac{E[W^{2}]}{E[W]^{2}}=\sum_{i=0}^{k}h_i\,q^{-i^{2}}\,\frac{B_i}{\sigma^{2}} .
$$

Split the sum into five ranges.

- *$0\le i\le L/3$.* By [Lemma 48](048-frame-215-few-common.md), $B_i\le(1+\varepsilon_n)\sigma^{2}$. Since $h_0\le1$ and by [Lemma 47](047-pairs-of-independent-sets.md) (a), these terms add up to at most $(1+\varepsilon_n)(1+4L^{2}/\sqrt n)$.
- *$L/3<i\le L/2$.* Use $B_i\le1$, [Lemma 47](047-pairs-of-independent-sets.md) (a) and $\sigma\ge n^{-5}$ ([Lemma 46](046-frame-215-first-moment.md)): each term is at most $(2L^{2}/\sqrt n)^{L/3}n^{10}$.
- *$L/2<i<k$ with $m=k-i>L/4$.* Use $B_i\le1$ and [Lemma 47](047-pairs-of-independent-sets.md) (b) with $q^{-m}\le\sqrt n$: each term is at most $(9L^{3}/\sqrt n)^{L/4}n^{10}/E[W]$.
- *$m=k-i$ with $1\le m\le L/4$.* By [Lemma 49](049-frame-215-many-common.md), $B_i\le3(2m)^{m}\sigma$. With [Lemma 47](047-pairs-of-independent-sets.md) (b) and $q^{-m}\le n^{1/4}$, the term is at most $3\big(18mL^{3}n^{-3/4}\big)^{m}/E[W]$.
- *$i=k$.* Then $S'=S$, $B_k=\sigma$, and the term is $1/E[W]$.

All ranges except the first tend to $0$, the last two because $E[W]\to\infty$ ([Lemma 46](046-frame-215-first-moment.md)). So $E[W^{2}]/E[W]^{2}\to1$, and by Chebyshev's inequality $P(W=0)\le E[W^{2}]/E[W]^{2}-1\to0$.

If $W\ge1$ there is a good set $S$, which is suitable. With probability tending to $1$ every point of the frame has more than $n/4$ successors; then every point sends an arrow into $A=\mathcal G\setminus(S\cup C\cup P)$, which has all but at most $4L$ points, and [Lemma 29](029-frame-215-determined.md) (2) gives a 215-partition. **Q.E.D.**

## Remarks and checks

- **Other values of $p$.** Lemmas [47](047-pairs-of-independent-sets.md) to [49](049-frame-215-many-common.md) do not use $p=\tfrac12$ in an essential way; [Lemma 46](046-frame-215-first-moment.md) does. [Theorem 52](052-type-e.md) carries this out and finds that the restriction is real: the theorem holds for $p<0.7485$; for $0.7486<p<0.9509$ the probability of a 215-partition has **no limit**; and for larger $p$ the frame is probably absent. That theorem also covers frame 215 with further points that have all arrows.
- **How large $n$ must be.** For the sizes of the proof, $E[W]>1$ for all $n>2^{46.03}$ and $E[W]\ge n^{0.56}$ from $n=2^{300}$ on ($n^{0.57}$ from $2^{326}$). (Corrected in December 2026: the earlier figures $2^{43}$ and $n^{0.57}$ from $2^{300}$ came from `scripts/frame215_second_moment_sizes.py`, whose grids of $1/7$ and $1/20$ in $L$ miss the worst positions, the narrow windows just before $k$ increases, where $\gamma\to2\sqrt2$; $E[W]<1$ at $L\approx43.96$, $44.99$ and $46.02$. The proof does not use these numbers.) The count $Y_n$ of [Proposition 30](030-frame-215-expectation.md) includes all sizes and exceeds $1$ from about $n=2^{18}$. Either way, frame 215 is "present" only for frames far larger than any that can be examined.
- **Why an earlier attempt stalled.** It counted triples $(S,C,P)$ and tried to bound all overlap patterns of two triples. Pairs with the same $S$ and different $C,P$ then appear in the sum, although they cannot both occur, and a crude bound overestimates them by a power of $n$. Counting sets $S$ removes these pairs, and the remaining large overlaps are disposed of by [Lemma 47](047-pairs-of-independent-sets.md).
- **The constants are far from sharp**, for instance $e^{121L}$ in [Lemma 48](048-frame-215-few-common.md). They only need to be polynomial in $n$.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. The second-moment proof at $p=\frac12$ (this theorem with Lemmas 46 to 49) is complete and correct: the sizes exist at every position of $n$ (each interval spans a factor $2$; $c=k+2$ always, and the worst end points occur together, with exponent $0.4902$), the identity for $E[W^2]/E[W]^2$ and the five ranges were checked, the formula for $\Lambda$ in Lemma 48 was confirmed by brute force on 200,000 configurations, and a good set gives a partition (all equations of Lemma 38). Only the two numbers in the remark above were wrong.
- *Lean: verified, limit only (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S045.S045_present`, `S045_chi` (`Maths/Statements/S045.lean`, `Maths/Random/S045Sum.lean`): frame 215 is present at p = 1/2. The reduction holds for every p; Lemma 48 Step 2 by symmetric-function bounds. No error found. **Not verified:** the rates; Theorem 53. Only the standard axioms; the Lean statement was read by the author.
