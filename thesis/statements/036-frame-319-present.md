# Theorem 36: Frame 319 is present

*Formerly Theorem 3 of open-frames.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Theorem 36.** For every fixed $0<p<1$, the probability that a random frame of size $n$ has a 319-partition tends to $1$. Hence $\chi_{319}$ is almost surely **not** valid.

The proof builds a partition in five stages, each of which looks only at arrows that the earlier stages did not use. Only stage 2 is more than a union bound: it needs a small second-moment argument, [Lemma 37](037-covering.md).

**Constants.** Put $\kappa_j=\dfrac{\ln(1/q)}{\ln\big(1/(1-q^{j})\big)}$, so that $(1-q^{j})^{\kappa_jL}=1/n$. Fix an integer $j$, depending only on $q$, such that

$$
\text{(K1)}\quad j\Big(1-\frac{q}{(1-q^{j})^{2}}\Big)\ge\frac32,\qquad\text{(K2)}\quad\frac{j\,q^{j-1}}{(1-q^{j})^{2}}\le\frac12,\qquad\text{(K3)}\quad\frac q8\,(1-q^{j})\,j\ln\frac1q\ge4 .
$$

All three hold for large $j$. (For $p=\tfrac12$, $j=93$ works.)

*Proof of Theorem 36.* Fix three disjoint sets of points: $T_0$ with $t_0$ points, and $\Pi_J$, $\Pi_D$ with $\lfloor n/3\rfloor$ points each. Choose $t_0\ge1$ such that

$$
\rho:=n\,q^{t_0}\in\Big(\tfrac q2\,j\kappa_jL,\;\tfrac12\,j\kappa_jL\Big].
$$

This is possible for large $n$ because consecutive values of $nq^{t_0}$ differ by the factor $q$. Note $\rho=O(L)$.

**Stage 1 (the points $T_0$ misses).** Look at all arrows that end in $T_0$. Let $R=Z(T_0)$. Each of the $n$ points is in $R$ independently with probability $q^{t_0}$, so $|R|$ is binomial with mean $\rho$, and by Chernoff's bound $|R|\le\frac32\rho\le\frac34j\kappa_jL$ outside an event of probability $e^{-\rho/12}=n^{-c}$.

**Stage 2 (covering them).** Look at the arrows from $R$ to $\Pi=\Pi_J\setminus R$. They have not been looked at, and $|\Pi|\ge n/4$. By [Lemma 37](037-covering.md) there is, outside an event of probability $Bn^{-1/2}$, a $j$-set $J\subseteq\Pi$ into which every point of $R$ sends an arrow. Put $T=T_0\cup J$. Then **every point sends an arrow into $T$**: the points of $R$ into $J$, all others into $T_0$.

**Stage 3 (the points $T$ misses).** Look at the arrows from $T$ to $\Pi'=\Pi_D\setminus R$. These have not been looked at: stage 1 used arrows ending in $T_0$, stage 2 arrows starting in $R$, and $J\cap R=\emptyset$. Let $D$ be the set of points of $\Pi'$ that receive no arrow from $T$. Each point of $\Pi'$ is in $D$ independently with probability $q^{t_0+j}$, and $|\Pi'|\ge n/4$, so

$$
E|D|\ge\frac n4\,q^{t_0}q^{j}=\frac{\rho\,q^{j}}{4}\ge\frac q8\,j\,\kappa_jq^{j}\,L\ge\frac q8\,j\,(1-q^{j})\ln\frac1q\;L\ge4L,
$$

using $\kappa_jq^{j}\ge(1-q^{j})\ln\frac1q$ (from $\ln\frac1{1-x}\le\frac x{1-x}$) and (K3). Also $E|D|\le\rho$. By Chernoff's bounds, $3L\le|D|\le2\rho$ outside an event of probability $n^{-c}$.

**Stage 4 (splitting them).** Split $D$ into two parts $P_1$, $P_2$ of sizes $\lfloor|D|/2\rfloor$ and $\lceil|D|/2\rceil$; each has at least $\frac54L$ points for large $n$. Look at the arrows from points outside $T$ to $D$. The only arrows ending in $D$ that were looked at before are those starting in $T$ (stage 3). So each point outside $T$ sends no arrow into $P_1$ with probability $q^{|P_1|}\le n^{-5/4}$, and the same for $P_2$. Outside an event of probability $2n^{-1/4}$, **every point outside $T$ sends an arrow into $P_1$ and into $P_2$**.

**Stage 5 (the rest).** Let $A$ be the set of all remaining points. The sets $T$, $P_1$, $P_2$ together have $O(L)$ points. Outside an event of probability $ne^{-pn/8}$ every point of $\mathcal G$ has at least $pn/2$ successors, and then every point sends an arrow into $A$.

**The partition.** Outside the exceptional events, $(A,P_1,P_2,T)$ satisfies (a)–(d) of [Lemma 35](035-frame-319-partitions.md): (a) by stage 2, (b) by the definition of $D$, (c) by stage 4, (d) by stage 5. The total probability of the exceptional events tends to $0$. **Q.E.D.**

## Remarks and checks

- *Why a construction works here.* In frame 319 no cluster has to be independent. The set $T$ only has to receive an arrow from everybody, and such sets are plentiful; the difficulty is to make $T$ a little smaller than a typical set with this property, so that enough points remain that $T$ misses. Stage 2 does this by choosing the last $j$ points of $T$ carefully. In frames 215 and 221 the cluster of $y_3$ is an independent set close to the largest possible size, which cannot be built step by step; there one needs a second-moment argument for the existence of the set itself ([Lemma 33](033-independent-sets-exist.md)).
- *The bound is asymptotic.* The constant $j=93$ for $p=\tfrac12$ is far from what is needed in practice; the simulation shows partitions in every frame from $n=48$ on.
- *The first present frame beyond anchors.* The anchor construction ([Lemma 10](010-anchor-construction.md)) builds partitions from single points and large clusters. Here $T$, $P_1$ and $P_2$ all have between $L$ and a constant times $L$ points.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$; the stages use disjoint arrows (the arrows from $T$ to $\Pi'$ in stage 3 are new although $T_0\cap R$ may be non-empty, since stage 2 looked only at arrows ending in $\Pi_J$), and $j=93$ for $p=\frac12$ is right.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S036_present`, `S036_chi` (`Maths/Statements/S036.lean`), for every 0 < p < 1, the limit only, **by a different proof**: the staged out-forest construction of [Theorem 85](085-out-forests.md), not Lemma 37 with (K1)–(K3). No error found. Only the standard axioms; the Lean statement was read by the author.
