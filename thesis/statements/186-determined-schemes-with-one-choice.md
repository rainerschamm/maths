# Theorem 186: Determined schemes with one chosen cluster

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. Extends [Theorems 184](184-plain-determined-schemes.md) and [185](185-determined-schemes-with-leaf-groups.md) to schemes in which one cluster is chosen inside its source set; generalises [Theorem 77](077-frame-30191-present.md) (frame 30191). Computer-assisted: the hypotheses are checked by `scripts/thm186_check.py`. [Index and notation](README.md).*

Notation and definitions as in Theorems 184 and 185: $q=\tfrac12$, $L=\log_2n$, small points $K$, seed $s$, source map $\rho$, critical points, leaves and leaf groups, own pairs, windows, $\ell_r$, the overlap bound.

## Definitions

**Scheme with one choice.** A determined scheme with leaf groups (Theorem 185), except that exactly one source $(*,Y)$, the *choice node*, has as children one critical point $c$ (the *chosen* point) and a leaf group of $r\ge0$ leaves (the *remainder*), with $r\ge1$ if $*=Z$. Every child of $c$ is a leaf (so $c$ has at most one Z-group and one D-group of leaves).

**Sizes.** Besides the window starts there is a number $\xi>1$, with $\xi\ge r+1$ if $r\ge1$. The source set $X$ gets $b=\lceil\xi L\rceil$ points; $c$ gets $k_c$ points by its window ($k_c\le L$); the remainder gets the other $b-k_c$ points, split by indices into $r$ parts if $r\ge1$. If $r=0$ (so $*=D$), the remainder is a set $Q$ of points that will belong to the large clusters, as in Theorem 77. The other sizes are as in Theorem 185.

**Exponents.** Let $\Phi_{\rm det}(\beta)$ be the exponent of Theorem 185 over all points except $c$, the leaf groups of $c$ and the remainder, plus the term $T(\xi,\beta_Y)=\xi\big(1+\ln(\beta_Y/\xi)\big)-\beta_Y$ for the size of $X$. Let

$$
\Phi_{\rm sub}(\beta)=-\beta_c\,[c\text{ has no Z-group}]+\sum_{\text{leaf groups of }c}\ell_r(\beta_c),\qquad H(\xi)=\xi\ln\xi-(\xi-1)\ln(\xi-1).
$$

**Overlap bound.** As in Theorem 185, with the remainder as one more cluster: a leaf group of size $\kappa=\xi-1$ if $r\ge1$, or, if $r=0$, a cluster $Q$ of size $\kappa=\xi-1$ whose only absent pair is $Y\not\to Q$.

**Theorem 186.** Let $p=\tfrac12$. Suppose $\mathcal F$ has a scheme with one choice, window starts and $\xi$ such that, at every position of $n$,

- **(C1)** $\Phi_{\rm det}>0$,
- **(C2)** $H+\Phi_{\rm sub}>0$,
- **(C3)** $\Phi_{\rm det}+\Phi_{\rm sub}>-\ln2$,

with infima over the positions, and the overlap constant is $\tau<1$. Then the probability that a random frame has an $\mathcal F$-partition tends to $1$.

(C1) says that the seeds with a suitable determined part are exponentially many; (C2) that such a seed has exponentially many good choices on average; (C3) that a single seed does not carry too large a share of the count.

## Proof

Constants depend on $\mathcal F$, the scheme, the windows and $\xi$; "for large $n$" is understood.

### 1. Configurations, and what a seed determines

A configuration $\omega$ is a family of disjoint sets of the prescribed sizes: one for each critical point, each leaf group (split into parts), the remainder, and $Q$ if $r=0$. $G_\omega$ consists of (R1) for the own pairs (and $Y\not\to Q$ if $r=0$), (R2) for every cluster and part other than $Q$, applied to all points, $Q$ included, and (R3) for every D-source, as in Theorem 184. For $*=D$, (R3) for $Y$ makes $D(P_Y)$ exactly the union of $c$, the remainder or $Q$, and the other clusters $c'$ with $Y\not\to c'$. Let $W_S$ be the number of configurations with $P_s=S$ for which $G_\omega$ holds, and $W=\sum_SW_S[S\text{ independent}]$.

As in Lemma A of Theorem 184, $S$ determines every cluster outside $c$, its groups and the remainder, and it determines the set $X=c\cup(\text{remainder or }Q)$. Given $c\subseteq X$, the remainder is $X\setminus c$ and the groups of $c$ are determined by $c$. So

$$
W_S\le\binom b{k_c}. \tag{1}
$$

A configuration with $G_\omega$ gives a partition as in Lemma A(b), with $Q$ in the large clusters: the points of $Q$ satisfy (R2) like all other points, and the large clusters only need $Z(P_g)=\emptyset$.

### 2. The first moment, split

Call $(S,\text{determined part})$, with $X$ as a set, *eligible* if $S$ is independent and the requirements of $G_\omega$ that do not involve $c$, its groups or the remainder hold (event $E_0$). Let $\mathcal E$ be the expected number of eligible pairs. Given $E_0$, let $V(c)$ be the event that the remaining requirements hold for the choice $c\subseteq X$, and $\vartheta=P(V(c)\mid E_0)$; by symmetry it does not depend on $c$.

$V(c)$ consists of: the arrows into $c$ (covering of $c$, or $Z(P_c)$ exactly its Z-group); the arrows out of $c$ ($D(P_c)$ exactly its D-group); the coverings of the parts of the groups of $c$ and of the remainder; and requirements of points of the clusters. The arrows into and out of $c$ that decide the first two lie between $c$ and the *free* points (those outside $S$, the determined part and $X$), which $E_0$ does not involve, and they are independent of each other. The coverings of $c$ and of the parts also involve arrows from $S$, the determined part and $X\setminus c$, on which $E_0$ does condition. But restricted to those arrows, $E_0$ is an intersection of increasing events (requirements of the form "some arrow") and of fixed absent arrows ($P_Y\to X$ if $*=D$, $X\to P_Y$ if $*=Z$), and $V(c)$ never asks for a fixed absent arrow to be present (in the case $*=Z$ the requirement (R3) for $c$ excludes the points of $P_Y$, since $c\not\to Y$, so it asks for no arrow from $c$ into $P_Y$). So by Harris's inequality the conditional probability of these requirements, given $E_0$ and the arrows between $c$ and the free points, is at least a constant (for the coverings of parts) times $1-O(L^{2}/n)$. Hence $\vartheta\ge c_0P(\text{into})P(\text{out})$, and $E[W]=\mathcal E\binom b{k_c}\vartheta$ exactly, since $G_\omega=E_0\wedge V(c)$ and $\vartheta$ does not depend on $c$. Together with the estimates of Theorem 184,

$$
\mathcal E\ge L^{-C}e^{L\Phi_{\rm det}},\qquad\binom b{k_c}\vartheta\ge L^{-C}e^{L(H+\Phi_{\rm sub})},\qquad E[W]=\mathcal E\binom b{k_c}\vartheta\ge L^{-C}e^{L(\Phi_{\rm det}+H+\Phi_{\rm sub})}. \tag{2}
$$

The pieces of (2):

- $T(\xi,\beta_Y)$ is the Poisson probability $\mathrm P(b;\beta_YL)$, paired with the factor $e^{-\beta_YL}$ of $Y$ for this kind, as in Lemma B.
- $\binom b{k_c}\ge L^{-C}e^{LH(\xi)}$, because $k_c\in[L-C\log L,L]$: for $\xi\ge2$ use $\binom b{k_c}\ge\binom b{\lfloor L-C\log L\rfloor}$; for $\xi<2$ use $\binom b{k_c}\ge\binom b{\lceil L\rceil}$, as in Theorem 77.
- $\vartheta\ge L^{-C}e^{L\Phi_{\rm sub}}$, by the Poisson bounds of Lemma B (the covering of $c$ or the size of its Z-group, and the size of its D-group), with constant factors for the coverings of parts.

By (C1)–(C3) and their sum, $E[W]\to\infty$, $\mathcal E\ge e^{\delta L}$, $\binom b{k_c}\vartheta\ge e^{\delta L}$ and $E[W]/\binom b{k_c}\ge n^{-1+\delta}$ for some $\delta>0$. Also $\sigma:=E[W_S\mid S\text{ independent}]=E[W]/A_k\ge n^{-C}$, and $\binom b{k_c}\le2^{b}\le n^{\xi+1}$.

### 3. The second moment

As in Theorem 77, $E[W^{2}]/E[W]^{2}=\sum_ih_i2^{i^{2}}B_i/\sigma^{2}$ with $B_i=E[W_SW_{S'}\mid S,S'\text{ independent}]$, $|S\cap S'|=i$, $m=k-i$, $\varepsilon=\min\big((1-\tau)/10,\delta/4\big)$.

- *$i\le\varepsilon L$.* $B_i=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$ over configurations with first sets $S,S'$, and Lemma C of Theorem 184 applies to these configurations, with $Q$ a cluster whose only absent pair is $Y\not\to Q$, large overlaps between requirement sets as in Theorem 185, and $N_\omega$ the multinomial over all the sets ($c$ and the remainder separately). The remainder and $Q$ have $(\xi-1)L+O(\log L)$ points, so by homogeneity the bound reads $\Lambda\le(\tau+2\varepsilon+o(1))L\Sigma_x$, which suffices. This gives $(1+o(1))\sigma^{2}$.
- *$\varepsilon L<i\le L/2$, and $i>L/2$ with $m\ge\varepsilon L$.* By (1), $B_i\le\binom b{k_c}^{2}\le n^{2\xi+2}$, and the terms tend to $0$ as in Theorem 184 (now with the factor $n^{2\xi+2}$, absorbed by $(2L^{2}/\sqrt n)^{\varepsilon L}$ and $(CL^{3}n^{-1/2})^{\varepsilon L}$).
- *$1\le m<\varepsilon L$.* By (1), $B_i\le\binom b{k_c}E[W_S\mid S,S'\text{ independent}]$, and Lemma D of Theorem 184 (summed over configurations) gives $E[W_S\mid S,S'\text{ indep.}]\le C(C_4m)^{m}2^{m^{2}}\sigma$. So the term is at most $\binom b{k_c}E[W]^{-1}(CL^{3}2^{m}/n)^{m}(C_4m)^{m}2^{m^{2}}\le n^{1-\delta}(C'L^{4}n^{2\varepsilon-1})^{m}$, which is $o(1)$ summed over $m$, since $2\varepsilon<\delta$.
- *$i=k$.* $B_k=\sigma+E[W_S(W_S-1)\mid S\text{ independent}]$. The first part gives $1/E[W]$; the second is bounded by Lemma E: its term is at most $C/\mathcal E\to0$.

So $E[W^{2}]/E[W]^{2}\to1$, and the theorem follows by Chebyshev's inequality and the partition of section 1.

### 4. Two choices with the same seed

**Lemma E.** $A_k\,E[W_S(W_S-1)\mid S\text{ independent}]\le C\,E[W]^{2}/\mathcal E$.

*Proof.* Fix an eligible $(S,\text{determined part},X)$; let $F$ be the set of free points, $|F|\ge n-CL$. Let $c\ne c'\subseteq X$ be $k_c$-sets with $|c\setminus c'|=m'$. For $z\in F$ let $\zeta_z=1$ if $z$ sends no arrow into $c$, $\zeta'_z$ the same for $c'$, and $\eta_z,\eta'_z$ the same for "receives no arrow from $c$, from $c'$". With $\varrho=2^{-k_c}$: $P(\zeta_z=1)=P(\zeta'_z=1)=\varrho$, $P(\zeta_z=\zeta'_z=1)=\varrho2^{-m'}$, independently over $z$, and the same for $\eta$. The $\zeta$'s and the $\eta$'s concern disjoint arrows. Put $\lambda=n\varrho=\beta_cL$.

- *Arrows into $c$ and $c'$.* If $c$ has no Z-group, $V(c)$ requires $\zeta_z=0$ for all $z\in F$ (the points of $N_c$ are not free), and the same for $c'$. The probability for both is $(1-2\varrho+\varrho2^{-m'})^{|F|}\le(1+o(1))(1-\varrho)^{2|F|}e^{\lambda2^{-m'}}$. If $c$ has a Z-group of $k_Z$ points, $V(c)$ requires exactly $k_Z$ points of $F$ to have $\zeta_z=1$, and the same for $c'$. The computation of step 3 of Theorem 77 gives at most $(1+o(1))\,P(\text{one})^{2}\exp\big(\lambda2^{-m'}(1+k_Z^{2}/\lambda^{2})\big)$, and $k_Z/\lambda$ is bounded.
- *Arrows out of $c$ and $c'$.* The same for $\eta$, with the D-group of $c$ (if any).

The other parts of $V(c)$ (coverings of parts, requirements of points of clusters) have conditional probability bounded below by a constant, so $\vartheta\ge c_0P(\text{into})P(\text{out})$. Hence, keeping only the arrows into and out of $c,c'$ from free points,

$$
P\big(V(c)\wedge V(c')\mid E_0\big)\le C\,\vartheta^{2}\exp\big(C_5L2^{-m'}\big),\qquad\text{and trivially}\le\vartheta .
$$

Let $m_0=\lceil3\log_2L\rceil$. The $c'$ with $m'>m_0$ contribute at most $2C\binom b{k_c}\vartheta^{2}$ in all. Those with $m'\le m_0$ number at most $\sum_{m'\le m_0}\binom{k_c}{m'}\binom{b-k_c}{m'}\le e^{C\log^{2}L}$ and contribute at most $\vartheta e^{C\log^{2}L}\le\binom b{k_c}\vartheta^{2}$, since $\binom b{k_c}\vartheta\ge e^{\delta L}$. So, summing over $c$, $E[W_S(W_S-1);E_0]\le C\,P(E_0)\binom b{k_c}^{2}\vartheta^{2}$. Summing over the eligible pairs and using (2): $A_kE[W_S(W_S-1)\mid S\text{ independent}]\le C\mathcal E\binom b{k_c}^{2}\vartheta^{2}\le C'E[W]^{2}/\mathcal E$. **Q.E.D.**

## Remarks

- **Frame 30191.** Its scheme has the choice node $(D,y_3)$ with the chosen point $y_2$ (with a D-leaf $y_1$) and $r=0$. The checker finds margins $0.209$, $0.180$, $0.155$ in (C1)–(C3) with $\xi=1.5$ and overlap constant $\frac9{11}$ (Theorem 77 used $\xi=1.4$, margins $0.179$, $0.076$, $0.111$, and $0.92$ from Lemma 78). So the theorem contains Theorem 77.
- **Why only leaves under the chosen point.** If $c$ had deeper derived clusters, two different choices $c,c'$ would have derived clusters whose overlaps feed further overlaps one level down, and the simple bound of Lemma E would not apply. Such schemes are not covered; in the exploration behind this theorem (scratch code, not kept) about two dozen further open seven-point classes had a scheme of this kind satisfying (C1)–(C3) and the overlap bound.
- **The seven-point classes it settles.** 28 open seven-point classes that do not satisfy Theorem 185 satisfy this theorem (`scripts/thm186_check.py seven`), so 100 are settled by Theorems 184 to 186 together. Smallest margin in (C1)–(C3): $0.0091$ (enough, as the statement is asymptotic; such classes are present only for astronomically large $n$); largest overlap constant $\frac{337}{369}$. By presence code: 8522823615 8522823677 8589795263 8589795311 8589802491 16978540541 17044600829 17045512189 17045520063 17170423791 17171406831 17171414011 17171439551 17171439607 17171447291 33687076847 33687592943 33687592951 33687600063 33688575935 33688608759 33688616443 33817100271 33817623543 33818607095 33818632127 33818632183 33818639867. Among them is 33817100271, which [Theorem 179](179-chain-with-a-hosted-middle-point.md) proved present by hand (with $\xi$-free sizes of its own); the two proofs are independent.
- **Consistency.** No class with at most six points that the classifier settles as absent or oscillating satisfies the hypotheses (`scripts/thm186_check.py classes`); the theorem applies to 0, 6 and 36 classes with four, five and six points, all already known to be present.
- **Classifier rule:** see Theorem 184.
- Checked by a second AI session, not reviewed by a person. Correct: the split of the exponent (every factor assigned once; for 30191 it reproduces $\Phi_1+g$, $H$ and $\Phi_2$ of Theorem 77), section 1 (with $Q$ in the bulk), section 2, the four ranges of section 3 and Lemma E (the covering and Z-group cases, the close/far split), and the checker. Independently: margins of three classes by dense sampling agreed with the checker to $10^{-5}$ (17044600829: $0.00911$, $0.01179$, $0.00911$); numerical maxima of $\Lambda_0$ stayed below the certificates (30191: $0.746$ against $\frac9{11}$); for 8522823615, $\ln\mathcal E/L$, $\ln(\binom b{k_c}\vartheta)/L$ and $\ln E[W]/L$ computed directly from the configuration probabilities at $L\approx10^{7}$ were $0.69151$, $0.72667$, $1.41817$ against $0.69151$, $0.72667$, $1.41818$; the 28 classes are disjoint from the 72 of Theorem 185. Its corrections (a latent bug in the certificate code that merged the chosen point with the remainder, not triggered by any class; the independence argument for $\vartheta$; wording) are made.
- *Lean: verified conditionally for frame 30191 (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.GenSM.s186_present_of_bound`, `s186_mult`, `s186_ex_W_sq_le` (`Maths/Random/GenSM30191.lean`), through the general second-moment framework `Maths/Random/GenSM*.lean`: the probabilistic part, with at most C(b,m) good configurations per seed (the bound (1)); presence assumes one explicit analytic limit (the first moment, the middle ranges, Lemmas D and E). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean (15 December 2026)*: for frame 30191 now unconditional, `Modal.S077B.s077_present` (see [Theorem 77](077-frame-30191-present.md)); the earlier reduction `s186_present_of_bound` is too lossy (its hypothesis is very likely false), the new proof splits the pairs with the same seed as step 3 here does. The general theorem is not verified. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified without leaf groups (16 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.GenSM.S186`, `s186g_present_of_data`, `S186_30191`, `S186_classes` (`Maths/Statements/S186.lean`, `Maths/Random/S186*.lean`), at p = 1/2, the limit only, without leaf groups and large points; frame 30191 re-derived; 23 of the 28 classes present. **Not verified:** the classes 8589795263, 16978540541, 33687076847, 33818607095 (leaf groups; 33817100271 is present by Theorem 179). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: with leaf groups (22 December 2026, update)*, `Modal.GenSM.S186B`, `S186B_33818607095`, `S186B_classes` (`Maths/Statements/S186B.lean`, `Maths/Random/S186B*.lean`): the theorem with leaf groups under the restriction $2^{a_Y}>r$ of Theorem 185, at p = 1/2, limit only; the class 33818607095 present, so 25 of the 28 classes (33817100271 by Theorem 179). **Not verified:** 8589795263, 16978540541, 33687076847, which need the Poisson regime $\beta_Y<r$. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
- *Lean: the Poisson regime (22 December 2026, update)*, `Modal.GenSM.S186P`, `S186P_all_classes` (`Maths/Statements/S186P.lean`, `Maths/Random/S186P*.lean`): leaf groups without the restriction $2^{a_Y}>r$, at p = 1/2, limit only; the three classes 8589795263, 16978540541, 33687076847, so **all 28 classes** are present in Lean. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
