# Lemma 47: Pairs of independent sets by the size of their intersection

*Formerly Lemma 5 of frame-215.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

The size $k$ and $U=nq^{k}$ are as in [Theorem 45](045-frame-215-present.md); the proof uses only $k\le L$ and $kU^{2}\le9L^{3}$.

For two $k$-sets $S,S'$ with $|S\cap S'|=i$, both are independent with probability $q^{2k^{2}-i^{2}}$. Let $h_i=\binom ki\binom{n-k}{k-i}/\binom nk$ be the proportion of $k$-sets $S'$ that meet a given $S$ in $i$ points.

**Lemma 47.** For large $n$:

- (a) $h_i\,q^{-i^{2}}\le(2L^{2}/\sqrt n)^{i}$ for $1\le i\le L/2$;
- (b) with $m=k-i$ and $1\le m<L/2$: $\ \binom nkq^{k^{2}}\cdot h_i\,q^{-i^{2}}\le\big(9L^{3}q^{-m}/n\big)^{m}$.

*Proof.* As in [Lemma 33](033-independent-sets-exist.md). For (a): $h_i\le\binom ki\big(\frac k{n-k}\big)^{i}\le(2k^{2}/n)^{i}$ and $q^{-i^{2}}\le(\sqrt n)^{i}$. For (b): the left-hand side equals $\binom km\binom{n-k}{m}q^{m(2k-m)}\le(k\,n\,q^{2k}q^{-m})^{m}=(kU^{2}q^{-m}/n)^{m}$, and $kU^{2}\le9L^{3}$. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, form (b) only, inside `Maths/Statements/S045.lean`. Only the standard axioms; the Lean statement was read by the author.
