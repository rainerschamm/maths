# Theorem 39: In-seeds

*Formerly Theorem A of seed-lemma.md. Range of $p$: every p, or q > 1/e if the seed without a loop is missed by a bulk point (relaxed in Theorem 57). First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Theorem 39.** Suppose the non-central points of $\mathcal F$ can be divided into *seeds* $s_1,\dots,s_a$ ($a\ge1$), *classes* $c_1,\dots,c_a$ and *bulk points* (any number, possibly none) such that:

- **(A1)** $c_i$ has no arrow to $s_i$, for every $i$.
- **(A2)** Every other arrow among the non-central points is present, with two possible exceptions: the loop at a seed, and an arrow from a bulk point to a class.
- **(A3)** At most one seed has no loop.
- **(A4)** Let $I$ be the set of $i$ such that some bulk point has no arrow to $c_i$. For every non-empty $J\subseteq I$ there is a bulk point whose missed classes are exactly the $c_i$ with $i\in J$.
- **(A5)** If the seed without a loop is $s_i$ with $i\in I$, then $q>1/e$. *(Added later: [Theorem 57](057-in-seeds-every-p.md) replaces this by $q>1/(e\gamma_+)\approx0.068677$, and shows that for $q<1/(e\gamma_+)$ the probability of a partition has no limit.)*

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$.

In terms of [Lemma 38](038-set-equations.md): $N_{s_i}=\{c_i\}$ or $\{c_i,s_i\}$; $N_{c_i}$ consists of bulk points; and $N_b=\emptyset$ for every bulk point $b$. Frame 221 is the case $a=1$ with seed $y_3$, class $y_2$ and one bulk point $y_1$, which misses $y_2$.

### Sizes

If there is a seed without a loop and its index is in $I$, put $\theta_1=\frac12(1+\frac1{eq})$, $\theta_2=\frac12(1+\theta_1)$ and $\rho=1-\theta_2$; otherwise put $\rho=1$. Let $\tau=\rho/(4a)$. For each $i$ let $k_i$ be the smallest integer with $U_i:=n\,q^{k_i}\le u_i$, where

- $u_i=\theta_1L$ if $s_i$ has no loop and $i\in I$;
- $u_i=\tau L$ if $s_i$ has a loop and $i\in I$;
- $u_i=2L/q$ if $i\notin I$.

So $q\,u_i<U_i\le u_i$, and $\frac12L\le k_i\le L$ for large $n$. The classes with $i\in I$ will have fewer than $L$ points and those with $i\notin I$ more than $L$.

### The construction for given seeds

Let $S_1,\dots,S_a$ be disjoint sets of points with $|S_i|=k_i$. [Lemma 40](040-in-seeds-construction.md) gives a construction that turns such sets into an $\mathcal F$-partition with probability near $1$.

### Finding the seeds

*Proof of Theorem 39.* If all seeds have loops, fix $S_1,\dots,S_a$ in advance and apply [Lemma 40](040-in-seeds-construction.md).

Otherwise let $s_1$ be the seed without a loop. Fix the other seeds $S_2,\dots,S_a$ in advance, inside a set $V_0$ of $aL$ points, and let $S_1$ range over the $k_1$-subsets of the other $n_1=n-|V_0|$ points. Let $I^{*}$ be the number of these subsets that are independent.

- $E[I^{*}]\to\infty$ and $P(I^{*}\le\frac12E[I^{*}])\to0$. This is [Lemma 33](033-independent-sets-exist.md), with $n_1$ in place of $n$. Its proof goes through with changed constants: it uses only $\frac12L\le k_1\le L$, an upper bound $U_1=O(L)$, and a lower bound $eU_1/k_1\ge\vartheta>1$. If $1\in I$, then $U_1>q\theta_1L$ and $\vartheta=eq\theta_1>1$ by (A5). If $1\notin I$, then $U_1>2L$ and $\vartheta=2e$, for every $q$.
- Let $B^{*}$ be the number of independent $k_1$-subsets for which the construction of [Lemma 40](040-in-seeds-construction.md) fails. By [Lemma 40](040-in-seeds-construction.md), $E[B^{*}]\le\varepsilon_nE[I^{*}]$, so $P(B^{*}\ge\frac12E[I^{*}])\le2\varepsilon_n$.

Outside these two events $I^{*}>B^{*}$, so the construction succeeds for some $S_1$. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct with Lemma 40 for every $p$, and for $q>1/e$ when the class of the seed without a loop is missed by a bulk point (hypothesis (A5), which the classifier does not test, rightly for $p=\frac12$). The use of Lemma 33 with $U=O(L)$ is valid, and the super-polynomially many seeds are handled by an expectation and Markov's inequality, not a union bound. `CentralFrames.seed` tests exactly the hypotheses of Theorems 39, 41, 42 and 44.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S039` (`Maths/Statements/S039.lean`, `Maths/Random/S039*.lean`, `Maths/Random/S008Seeds*.lean`), with (H1)–(H5), for every 0 < p < 1; the unlooped case through the generic second moment of `S200` instead of Lemma 33; the classifier's SEED test is (H1)–(H4) (by reading). No error found. Only the standard axioms; the Lean statement was read by the author.
