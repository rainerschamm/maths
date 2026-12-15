# Lemma 63: Two good sets that share few points, for determined configurations

*Formerly Lemma K1 of eight-frames.md. Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

The frames are 30639 and 16239 with the configurations $\omega$, the events $G_\omega$ and the sizes of [Theorem 62](062-frames-30639-16239-present.md); $q=\tfrac12$. A $k$-set $S$ is *good* if it is independent and $G_\omega$ holds for some configuration $\omega$ with first set $S$; $\pi_0=P(G_\omega)$ and $N_\omega$ is the number of configurations with a given $S$, as in [Theorem 45](045-frame-215-present.md).

**Lemma 63.** Let $\varepsilon=\frac1{100}$. For independent $k$-sets $S,S'$ with $|S\cap S'|=i\le\varepsilon L$, the probability that both are good is at most $(1+o(1))\,\sigma^{2}$, where $\sigma$ is the probability that one is.

*Proof.* Steps 1 to 3 of the proof of [Lemma 48](048-frame-215-few-common.md) apply unchanged: for two configurations $\omega,\omega'$, keep the absent arrows and the requirements of the points outside all eight sets; then

$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi_0^{2}\,q^{-\Lambda}\,\Delta ,
$$

where $\Lambda$ is the number of arrows required absent by both, or by one and lying inside the independent set of the other, and $\Delta\le e^{C/L}$ unless two of the sets nearly coincide, and $\Delta\le e^{CL}$ always. Write $x_{XY'}=|X\cap Y'|$ and let $a$ be the sum of all these numbers except $x_{SS'}=i$. The number of pairs with given overlaps is at most $(1+o(1))N_\omega^{2}(9L^{2}/n)^{a}$.

What is new is the bound for $\Lambda$. An arrow $u\to w$ is counted in $\Lambda$ if $u\in X\cap X'$, $w\in Y\cap Y'$, where $X\to Y$ is a pair of clusters with no arrows in $\omega$ (or $X=Y=S$) and likewise $X'\to Y'$ in $\omega'$.

*Frame 30639.* The pairs without arrows are $C\to S$, $B\to C$, $B\to P$ and $S\to S$. Going through all combinations,

$$
\Lambda=i\,(x_{CC'}+x_{CS'}+x_{SC'})+x_{BB'}(x_{CC'}+x_{CP'}+x_{PC'}+x_{PP'})+(x_{BC'}+x_{BS'})(x_{CS'}+x_{PS'})+(x_{CB'}+x_{SB'})(x_{SC'}+x_{SP'}).
$$

Let $a_{\rm s}=x_{BB'}+x_{BC'}+x_{BS'}+x_{CB'}+x_{SB'}$ (overlaps that involve $B$ or $B'$) and $a_{\rm t}$ the sum of the eight overlaps in the second factors. These are different overlaps, so $a_{\rm s}+a_{\rm t}\le a$. In each of the three products the first factor is at most $L$ (it counts points of $B$, or of $B'$), and the second is at most $2L+1$ (points of $C\cup P$, of $S'$, or of $S$). So the products together are at most $\min\big(L\,a_{\rm t},(2L+1)\,a_{\rm s}\big)\le\frac23(L+1)\,a$.

*Frame 16239.* The pairs are $C\to S$, $C\to P$, $S\to Q$ and $S\to S$, and

$$
\Lambda=i\,(x_{CC'}+x_{CS'}+x_{SC'}+x_{QQ'}+x_{QS'}+x_{SQ'})+x_{CC'}(x_{PP'}+x_{PS'}+x_{SP'})+x_{CS'}(x_{PS'}+x_{PQ'}+x_{SQ'})+x_{SC'}(x_{SP'}+x_{QP'}+x_{QS'}).
$$

Let $a_{\rm s}=x_{CC'}+x_{CS'}+x_{SC'}$ and $a_{\rm t}$ the sum of the seven different overlaps in the second factors. Collecting by the second factor, each of those overlaps is multiplied by a number of points of $C$ or of $C'$, at most $L$; collecting by the first, each of $x_{CC'},x_{CS'},x_{SC'}$ is multiplied by at most $2L+1$. Again the products are at most $\frac23(L+1)\,a$.

In both frames the first term of $\Lambda$ is at most $i\,a\le\varepsilon La$. So $q^{-\Lambda}\le n^{(\frac23+2\varepsilon)a}$ for large $n$, and the pairs with overlaps summing to $a\ge1$ contribute at most

$$
\sigma^{2}\cdot2\,\big(9L^{2}\,n^{-\frac13+2\varepsilon}\big)^{a}\,\Delta .
$$

If two sets nearly coincide then $a\ge L/3$ (the pair $S,S'$ does not, since $i\le\varepsilon L$), and $e^{CL}$ is absorbed. Summing over the at most $(a+1)^{15}$ patterns with a given $a$ and over $a\ge1$ gives $o(\sigma^{2})$; the pairs with $a=0$ give $(1+o(1))\sigma^{2}$. **Q.E.D.**

The reason this works: an arrow counted in $\Lambda$ ends in a point that both configurations place in a cluster that is *missed*, and starts in a point that both place in a cluster that *misses*. In these frames (and in 215) every point of the first kind, apart from those of $S\cap S'$, gets such arrows only from points of clusters that are themselves never missed. So the points that pay and the points that gain are different, and a third of the cost is always left.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct: both formulae for $\Lambda$ were derived again (all 15 combinations) and confirmed by brute force on 100,000 random pairs each.
- *Lean: verified for frames 30639 and 16239 (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.s062_Lam_30639` (`Maths/Random/S062*.lean`) and the Λ bound in `Maths/Random/S062A16239.lean`, with `s063_products_le`, `s063_two_thirds` (`Maths/Statements/S059.lean`): the statement's (1+o(1))σ² holds; inside the proof for 16239 the cell S∩S′ gives the coefficient 2i rather than i, which is harmless (i is small there). No error found. Only the standard axioms; the Lean statement was read by the author.
