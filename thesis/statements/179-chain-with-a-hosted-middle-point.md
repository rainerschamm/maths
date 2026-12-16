# Theorem 179: The two-leaf chain with a host for its middle point is present (seven-point class 33817100271)

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. From the one-point extensions of the axiom frame 16241663 ([Proposition 177](177-frame-29951-has-no-axiom-extension.md), remarks). [Index and notation](README.md).*

**The frame.** $\mathcal F_B$ has the central point $x$ and the non-central points $s,c,b,l_1,l_2,w$. Every arrow is present except

$$
s\not\to s,\quad c\not\to s,\quad b\not\to c,\quad b\not\to l_1,\quad b\not\to l_2,\quad w\not\to c ,
$$

so $N_s=\{s,c\}$, $N_c=\{b,w\}$, $N_{l_1}=N_{l_2}=\{b\}$ and $N_b=N_w=N_x=\emptyset$ ([Lemma 38](038-set-equations.md)). Without $w$ it is the axiom frame 16241663, absent at $p=\tfrac12$ through a tie ([Theorem 106](106-two-leaves-tie.md)), and $w$ is a host for $c$. In the labels of 16241663 ($s=y_5$, $c=y_4$, $b=y_3$, $l_1=y_1$, $l_2=y_2$) it is the one-point extension with $w=y_6$ and the further absent arrow 64: class 33817100271, formerly in [seven-point-unsettled.txt](../seven-point-unsettled.txt) (it is now settled in the classifier by [Theorem 186](186-determined-schemes-with-one-choice.md), whose rule covers it; this theorem is an independent proof).

**Theorem 179.** Let $p=\tfrac12$. The probability that a random frame has an $\mathcal F_B$-partition tends to $1$.

**The idea.** In 16241663 the cluster $B$ of $b$ is forced: it is the set of all points that send no arrow into the cluster $C$ of $c$. It must receive an arrow from every point, so it has at least about $L-\log_2L$ points, and the two leaves must fit among the points that receive no arrow from $B$; the powers of $n$ cancel. With the host $w$, the points that send no arrow into $C$ may also go to the cluster $P_w$ of $w$. So $B$ becomes a *choice* of about $L-\log_2L$ points inside $Z(C)$, which is now taken to have about $2L-\log_2L$ points. The number of choices, about $4^L$, makes the expected number of configurations grow like $e^{0.85L}$. The proof follows that of [Theorem 77](077-frame-30191-present.md), where a cluster is chosen inside a determined set in the same way, with [Lemma 180](180-coinciding-arrows-hosted-middle.md) in place of Lemma 78.

Throughout $q=\tfrac12$, $L=\log_2n$, and $C_0,C_1,\dots$ are absolute constants.

## Sizes and configurations

Let $d=\lceil L\rceil$ and $p_w=\lceil L\rceil+1$. Let $k$ and $b$ be the smallest integers with

$$
U:=n2^{-k}\le2\sqrt2\,L,\qquad n2^{-b}\le1.6\,L,
$$

and write $\gamma=U/L\in(\sqrt2,2\sqrt2]$ and $\lambda=n2^{-b}/L\in(0.8,1.6]$. Put $z=b+p_w$, and let $c$ be the smallest integer with $\mu:=n2^{-c}\le\sqrt2\,z$, so $\mu/z\in(\frac1{\sqrt2},\sqrt2]$. Then

$$
z=2L-\log_2L+O(1),\qquad L-\log_2L-2<k,c,b\le L,\qquad \nu:=n2^{-d}\in(\tfrac12,1],\qquad n2^{-p_w}\le\tfrac12 .
$$

Put $M=L+2$. Then $k,c,b,p_w,d\le M$, $2d\le2M$, and $n2^{-|X|}\le3L$ for every class size: for $k,b,d$ directly, for $c$ because $\mu\le\sqrt2z<2\sqrt2L$, and $n2^{-p_w}\le\frac12$.

Fix an order of the $n$ points. A **configuration** is a tuple $\omega=(S,C,B,P_w,D)$ of disjoint sets with $|S|=k$, $|C|=c$, $|B|=b$, $|P_w|=p_w$ and $|D|=2d$. Let:

- $Z=B\cup P_w$ (so $|Z|=z$);
- $L_1$ be the first $d$ points of $D$ in the fixed order, and $L_2=D\setminus L_1$;
- $\mathcal U$ be the union of the five sets, and $O$ the set of the other $n_O=n-k-c-z-2d$ points.

Let $G_\omega$ be the event that

- (g1) no point of $C$ sends an arrow into $S$, and every point outside $S\cup C$ sends one;
- (g2) no point of $Z$ sends an arrow into $C$, and every point outside $Z$ sends one;
- (g3) every point sends an arrow into $B$, and every point sends one into $P_w$;
- (g4) no point of $B$ sends an arrow into $D$, and every point of $O$ receives one from $B$;
- (g5) every point outside $B$ sends an arrow into $L_1$ and one into $L_2$.

For a $k$-set $S$ let $W_S$ be the number of configurations with first set $S$ for which $G_\omega$ holds, and $W=\sum_SW_S\,1[S\text{ independent}]$.

**What $S$ determines.** If $S$ is independent and $G_\omega$ holds, then $C=Z(S)\setminus S$ by (g1), and $Z=Z(C)$ by (g2). Given $B\subseteq Z$, the set $D$ is the set of points outside $S\cup C\cup Z$ that receive no arrow from $B$, by (g4). So such a configuration is determined by $S$ and $B$, and

$$
W_S\le\binom zb\quad\text{always.} \tag{1}
$$

**A good configuration gives a partition.** Let $S$ be independent and $G_\omega$ hold, and put $A=O$. With probability tending to $1$ every point has more than $n/4$ successors, and then every point sends an arrow into $A$, since $|\mathcal U|\le7M$. By Lemma 38 the following equations make $(A,S,C,B,L_1,L_2,P_w)$ an $\mathcal F_B$-partition:

- $Z(S)=S\cup C$, by (g1);
- $Z(C)=B\cup P_w$, by (g2);
- $Z(B)=Z(P_w)=\emptyset$, by (g3);
- $Z(L_1)=Z(L_2)=B$, by (g4) and (g5);
- $Z(A)=\emptyset$.

So it suffices to show $P(W=0)\to0$.

**The probability of one configuration.** A point of $O$ must send arrows into $S$, $C$, $B$, $P_w$, $L_1$ and $L_2$, and receive one from $B$. These seven requirements concern different arrows, and

$$
e_0:=(1-2^{-k})(1-2^{-c})(1-2^{-b})^2(1-2^{-p_w})(1-2^{-d})^2\ \ge\ 1-\frac{21L}n .
$$

The arrows that $G_\omega$ and "$S$ independent" require to be absent are those of $S\times S$, $C\times S$, $Z\times C$ and $B\times D$. Put $\pi_0=2^{-ck-zc-2bd}e_0^{\,n_O}$. The remaining requirements are those of the points of $\mathcal U$; there are at most $50M$, and each fails with probability at most $3L/n$. As in (2) of Theorem 77,

$$
\sigma:=E[W_S\mid S\text{ independent}]=(1+o(1))\,N_\omega\pi_0,\qquad N_\omega=\binom{n-k}c\binom{n-k-c}z\binom zb\binom{n-k-c-z}{2d},
$$

and $E[W]=a_k\sigma$ with $a_k=\binom nk2^{-k^2}$.

## Step 1: the expected number

**Claim.** For large $n$,

$$
E[W]\ge e^{0.85L},\qquad \frac{E[W]}{\binom zb}\ge n^{-0.78},\qquad \sigma\ge n^{-5}. \tag{2}
$$

*Proof.* As in Theorem 77, using $n^{k}2^{-k^2}=U^k$, $n^c2^{-ck}=U^c$, $n^z2^{-zc}=\mu^z$ and $n^{2d}2^{-2bd}=(\lambda L)^{2d}$:

$$
E[W]\ge C_0\,\frac{U^k}{k!}\frac{U^c}{c!}e^{-U}\cdot\frac{\mu^z}{z!}e^{-\mu}\cdot\binom zb\cdot e^{-\lambda L}\,\frac{(\lambda L)^{2d}}{(2d)!}e^{-\lambda L}\cdot e^{-1/2-2\nu}.
$$

The factors $e^{-U}$, $e^{-\mu}$, the two factors $e^{-\lambda L}$, $e^{-1/2}$ and $e^{-2\nu}$ come from the requirements into $S$, into $C$, into $B$, from $B$, into $P_w$, and into $L_1,L_2$.

- $\dfrac{U^k}{k!}\dfrac{U^c}{c!}e^{-U}\ge L^{-C_1}e^{L\Phi_1(\gamma)}$ with $\Phi_1(\gamma)=2+2\ln\gamma-\gamma\ge1.251$, as in [Lemma 46](046-frame-215-first-moment.md); $c$ lies between $L-\log_2L-2$ and $L$.
- $\dfrac{\mu^z}{z!}e^{-\mu}\ge L^{-C_1}\exp\big(z(1+\ln r-r)\big)$ with $r=\mu/z\in(\frac1{\sqrt2},\sqrt2]$, and $1+\ln r-r\ge-0.068$; so this is at least $L^{-C_1}e^{-0.136L}$.
- $\dbinom zb\ge\dfrac{2^z}{2z}e^{-2(z/2-b)^2/z}\ge L^{-C_1}4^L$, since $z/2-b=O(\log L)$.
- $e^{-\lambda L}\dfrac{(\lambda L)^{2d}}{(2d)!}e^{-\lambda L}\ge L^{-C_1}e^{L\,h(\lambda)}$ with $h(\lambda)=2+2\ln\frac\lambda2-2\lambda$. $h$ is concave with $h(0.8)=-1.433$ and $h(1.6)=-1.646$, so $h\ge-1.647$.

The exponents add up to at least $1.251-0.136+1.386-1.647=0.854$. Without $\binom zb$ they add up to $-0.532>-0.78\ln2$. For the third claim, $a_k\le e^U\le n^{4.1}$ and $E[W]\ge1$. **Q.E.D.**

Call $S$ **eligible** for $C$, $Z$ if it is independent, $C=Z(S)\setminus S$ and $Z(C)=Z$. Let $\mathcal E$ be the expected number of eligible triples $(S,C,Z)$ with $|C|=c$, $|Z|=z$. By the first two items,

$$
\mathcal E\ge L^{-C_1}e^{(1.251-0.136)L}\ge e^{1.1L}. \tag{3}
$$

## Step 2: the second moment, by the overlap of the seeds

As in Theorem 77, with $h_i$ from [Lemma 47](047-pairs-of-independent-sets.md) and $B_i=E[W_SW_{S'}\mid S,S'\text{ independent}]$ for $|S\cap S'|=i$,

$$
\frac{E[W^2]}{E[W]^2}=\sum_{i=0}^kh_i\,2^{i^2}\frac{B_i}{\sigma^2}.
$$

Let $\varepsilon=\frac1{100}$ and $m=k-i$.

**Range 1: $i\le\varepsilon L$.** Claim: $B_i\le(1+\varepsilon_n)\sigma^2$. The proof is that of range 1 of Theorem 77, with these changes.

- *One pair.* A point outside $\mathcal U\cup\mathcal U'$ has seven requirements for each configuration. A failure of both events needs a failure for each: $36$ pairs "no arrow into $X$" and "no arrow into $X'$" ($X\in\{S,C,B,P_w,L_1,L_2\}$), one pair "none from $B$" and "none from $B'$", each of probability $2^{-|X\cup X'|}$, and mixed pairs in opposite directions of probability at most $(3L/n)^2$. With the same definition of a large overlap, (5) of Theorem 77 holds:
  $$
  P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi_0^2\,2^{\Lambda-i^2}\Delta,
  $$
  with $\Delta\le e^{C_2/L}$ without a large overlap and $\Delta\le e^{C_2L}$ always.
- *The exponent.* By [Lemma 180](180-coinciding-arrows-hosted-middle.md), $\Lambda-i^2\le i\,a+0.92Ma\le0.94La$ for large $n$. So $2^{\Lambda-i^2}\le n^{0.94a}$.
- *Counting.* The number of pairs of configurations with given numbers in the $24$ cells other than $S\cap S'$ is at most $(1+o(1))N_\omega^2(4M^2/n)^a$. Forcing one point of a class of $\omega'$ into a given class of $\omega$ costs a factor at most $(2M)^2/(n-7M)$, since all classes have at most $2M$ points.
- *Summing.* The pairs with $a=0$ contribute at most $(1+o(1))\sigma^2$. Those with a given pattern and $a\ge1$ contribute at most $2\sigma^2(4M^2n^{-0.06})^a\Delta$. A large overlap other than $S\cap S'$ has more than $L/3$ points in $a$, and then $e^{C_2L}(4M^2n^{-0.06})^a\le n^{-L/100}$. With at most $(a+1)^{24}$ patterns for each $a\le7M$, the pairs with $a\ge1$ contribute $o(\sigma^2)$.

**Range 2: $\varepsilon L<i\le L/2$.** By (1), $B_i\le\binom zb^2\le4^z\le n^{4}$. With Lemma 47 (a) and $\sigma\ge n^{-5}$ each term is at most $(2L^2/\sqrt n)^{L/100}n^{14}$.

**Range 3: $i>L/2$, $m>L/4$.** Again $B_i\le n^4$, and by Lemma 47 (b) the term is at most $(9L^3/\sqrt n)^{L/4}n^4/(\sigma E[W])\le(9L^3/\sqrt n)^{L/4}n^{9}$.

**Range 4: $1\le m\le L/4$.** By (1), $B_i\le\binom zb\,E[W_S\mid S,S'\text{ independent}]$. Claim: $E[W_S\mid S,S'\text{ independent}]\le5\sigma$ (the proof gives $2\sigma$).

*Proof.* As in range 4 of Theorem 77. The conditioning on $S'$ helps only through the absent arrows of $G_\omega$ inside $S'$. Let $x_1=|C\cap S'|$, $x_2=|Z\cap S'|$ and $x_4=|D\cap S'|$; these points lie in $S'\setminus S$, so $x_1+x_2+x_4\le m$. The absent arrows of $G_\omega$ inside $S'$ are those of $(C\cap S')\times(S\cap S')$, $(Z\cap S')\times(C\cap S')$ and $(B\cap S')\times(D\cap S')$: at most $x_1i+x_1x_2+x_2x_4$.

Placing a point of $S'\setminus S$ in a class of $\omega$ costs a factor at most $m|X|/(n-7M)$. This is at most $(1+o(1))mL/n$ for $X=C$ (as $c\le L$) and at most $2mM/n$ for $X\subseteq Z$ or $X=D$. Since $2^i=n/(U2^m)$ and $U>\sqrt2L$, we have $(1+o(1))\frac{mL}n2^i\le\frac{m2^{-m}}{\sqrt2}(1+o(1))\le0.36$. As there, $2^{x_1x_2+x_2x_4}\le2^{m(x_2+x_4)}$ and $2^m\le n^{1/4}$, so the factors for $x_2$, $x_4$ are at most $(2mMn^{-3/4})^{x_2+x_4}$. The sum over $x_1,x_2,x_4$ is at most $(1+o(1))/(1-0.36)\le2$. **Q.E.D.**

With Lemma 47 (b) the term for $m$ is at most $\frac{5\binom zb}{E[W]}\big(\frac{9L^32^m}n\big)^m$. For $m=1$ this is at most $90L^3n^{-1}\cdot n^{0.78}\to0$ by (2). For $m\ge2$ the sum is at most $162L^6n^{-3/2}\cdot5n^{0.78}\to0$.

**Range 5: $S=S'$.** $B_k=\sigma+E[W_S(W_S-1)\mid S\text{ independent}]$. The first part gives $1/E[W]$. Step 3 shows

$$
a_k\,E[W_S(W_S-1)\mid S\text{ independent}]\le\frac{C_3E[W]^2}{\mathcal E}, \tag{4}
$$

so this range contributes at most $1/E[W]+C_3/\mathcal E\to0$ by (2), (3).

**Conclusion.** All ranges except the first tend to $0$, so $E[W^2]/E[W]^2\to1$ and $P(W=0)\to0$ by Chebyshev's inequality. With (4) proved below, the theorem follows.

## Step 3: two configurations with the same seed

Fix disjoint sets $S,C,Z$ of $k,c,z$ points. Let $E_0$ be the event that $S$ is eligible for $C$, $Z$; it concerns the arrows that end in $S$ or in $C$. Let $Y$ be the set of the other $n_Y=n-k-c-z$ points. For $B\subseteq Z$ with $|B|=b$ let $D(B)$ be the set of points of $Y$ that receive no arrow from $B$, and $X_B=|D(B)|$. If $G_\omega$ holds for a configuration with these $S,C,Z$ and this $B$, then $E_0$ holds and

- (r1) every point of $Y$ sends an arrow into $B$;
- (r2) $X_B=2d$.

These concern the arrows from $Y$ to $B$ and from $B$ to $Y$. So they are independent of $E_0$ and of each other, and

$$
\vartheta:=P(\text{r1})P(\text{r2})=(1-2^{-b})^{n_Y}\,P(X_B=2d).
$$

Conversely, given $E_0$, (r1) and (r2), the remaining requirements of $G_\omega$ are of three kinds:

- the requirements of the points of $Y$ into $P_w$, which concern new arrows and hold with probability at least $(1-2^{-p_w})^n\ge e^{-0.6}$;
- those into $L_1$ and $L_2$, which concern arrows inside $Y$ and hold with probability at least $e^{-2.2}$;
- the requirements of the points of $S\cup C\cup Z$. Each fails with probability $O(L/n)$, since $E_0$ fixes only the arrows that end in $S$ or $C$, and none of these requirements asks for an arrow into $S$ or $C$ that $E_0$ forbids.

Hence

$$
E[W]\ge\tfrac1{20}\,\mathcal E\binom zb\vartheta. \tag{5}
$$

Now let $B,B'\subseteq Z$ be two different $b$-sets with $|B\setminus B'|=m'\ge1$, and put $\Lambda_Y=n_Y2^{-b}\in(0.8L(1-o(1)),1.6L]$.

*(r1) for both.* $P(\text{r1 for both})\le(1+o(1))P(\text{r1})^2e^{\Lambda_Y2^{-m'}}$, as in Theorem 77.

*(r2) for both.* As in Theorem 77, with $2d$ in place of $d$:

$$
P(X_B=X_{B'}=2d)\le(1+o(1))\Big(\frac{\Lambda_Y^{2d}e^{-\Lambda_Y}}{(2d)!}\Big)^2\exp\Big(\Lambda_Y2^{-m'}\big(1+\tfrac{(2d)^2}{\Lambda_Y^2}\big)\Big),
$$

and $2d/\Lambda_Y\le2.6$ for large $n$. So $P(\text{r2 for both})\le(1+o(1))P(\text{r2})^2e^{8\Lambda_Y2^{-m'}}$; also, trivially, it is at most $P(\text{r2})$. Hence

$$
P(\text{r1, r2 for both})\le(1+o(1))\,\vartheta^2\min\Big(e^{9\Lambda_Y2^{-m'}},\ \frac{e^{\Lambda_Y2^{-m'}}}{P(\text{r2})}\Big). \tag{6}
$$

*Summing over $B'$.* Let $m_0=\lceil3\log_2L\rceil$.

- *$m'>m_0$.* Then $9\Lambda_Y2^{-m'}\le15L^{-2}$, and (6) is at most $2\vartheta^2$. There are at most $\binom zb$ such sets $B'$.
- *$m'\le m_0$.* There are at most $\binom b{m'}\binom{z-b}{m'}\le M^{2m'}$ sets $B'$ with a given $m'$, so at most $e^{C_4\log^2L}$ in all. By (6) each contributes at most $2\vartheta^2e^{\Lambda_Y/2}/P(\text{r2})$. Also $P(\text{r2})\ge L^{-C_5}\exp\big(L(2+2\ln\frac\lambda2-\lambda)\big)$. So this part is at most
  $$
  \vartheta^2\exp\Big(L\,f(\lambda)+C_6\log^2L\Big),\qquad f(\lambda)=\tfrac32\lambda-2-2\ln\tfrac\lambda2 .
  $$
  $f$ is convex with $f(0.8)=1.033$ and $f(1.6)=0.846$. So the part is at most $\vartheta^2e^{1.04L}\le\vartheta^2\binom zbe^{-0.3L}$, since $\binom zb\ge L^{-C_1}4^L$.

So for each $B$ the sum of (6) over $B'\ne B$ is at most $3\binom zb\vartheta^2$, and $E[W_S(W_S-1);E_0]\le P(E_0)\cdot3\binom zb^2\vartheta^2$. Summing over $(S,C,Z)$ and using (5):

$$
a_k\,E[W_S(W_S-1)\mid S\text{ independent}]\le3\,\mathcal E\binom zb^2\vartheta^2\le1200\,\frac{E[W]^2}{\mathcal E}.
$$

This is (4). **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** Steps 1 and 3 and ranges 2 to 5 are complete. Range 1 takes the single-pair bound and the counting from Theorem 77 (and through it from [Lemma 48](048-frame-215-few-common.md)), with seven requirements per outside point and five classes; what is specific to this frame there is [Lemma 180](180-coinciding-arrows-hosted-middle.md), which is complete.
- **The margins.** $0.854$ in the exponent of $E[W]$; $1.115$ for the eligible seeds; $0.06$ in the exponent per overlapping point in range 1 (from Lemma 180's $0.92$); $0.22$ in range 4 ($E[W]/\binom zb\ge n^{-0.78}$); $0.35$ in step 3 ($2\ln2-f$). `scripts/thm179_check.py` evaluates these exponents on the intervals of the proof.
- **Why $|Z(C)|$ is about $2L$.** The host's cluster $P_w=Z\setminus B$ must receive an arrow from every point, so it needs about $L$ points, and $B$ needs about $L-\log_2L$. Making $Z(C)$ larger costs nothing in the expected number (its size is a Poisson variable whose mean can be matched by the choice of $c$). It would increase $\binom zb$, but range 4 needs $E[W]/\binom zb\ge n^{-1+\delta}$, and with $|Z|=2L$ the margin is already only $0.22$.
- **For the extensions of 16241663.** With [Theorem 178](178-two-leaves-with-a-hosted-leaf.md) (a), all three open extensions of 16241663 are present. So **16241663 has no one-point extension that is an axiom frame** at $p=\tfrac12$: its other 2,045 labelled extensions are present (2: with absent arrow 65, $w$ a host for $s$, by [Theorem 58](058-anchored-out-seed.md), every $p$; with 63 by [Theorem 132](132-frame-15831-with-typed-points.md), $p=\tfrac12$) or have an absent proper image (2,043), by the classifier.
- Like frames 215 and 30191, this frame is present only for frames far larger than any that can be examined; no simulation is possible.
- Checked by a second AI session, not reviewed by a person. Correct: the frame and the equations of Lemma 38, the sizes, the product formula, every number of step 1 (the second bound of (2) has a margin of about $0.009$ in the exponent, enough asymptotically), ranges 1 to 5 and step 3 were rederived; the counts of the remark were recomputed with the classifier. Its presentation fixes (the bound $n2^{-|X|}\le3L$ for every class, the statements behind the two present extensions) are made.
- *Lean: verified conditionally (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S179.s179_mapsOnto_of_good`, `s179_present_half_of_ratio` (`Maths/Statements/S179.lean`): the partition step and the reduction; presence assumes E[W²]/E[W]² → 1. **Not verified:** steps 1–3. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S179.S179_present`, `S179_chi` (`Maths/Statements/S179B.lean`, `Maths/Random/S179B*.lean`), at p = 1/2, the limit only, unconditionally, through the general second-moment framework; own sizes, and the Poisson estimate (6) replaced by uniqueness for near choices and the pair bound for the others. No error found. Only the standard axioms; the Lean statement is still to be read by the author.
