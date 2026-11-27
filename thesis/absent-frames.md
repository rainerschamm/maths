# Eleven absent frames, and one that was not

*Written in November 2026 as a follow-up to `eight-frames.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

`eight-frames.md` left 32 five-point frames open and expected twelve of them to be absent. This note proves **eleven** of the twelve absent. The twelfth, frame 30139, is **present**: the sorting had overlooked a way of realising it. 20 five-point frames remain open.

| Theorem | Frames | Statement | Range of $p$ |
|---|---|---|---|
| **L1** | 4919, 5591, 7095, 13627, 13691, 30011, 30075 | absent | $p=\tfrac12$ |
| **L2** | 15677, 15741, 16189 | absent | $p=\tfrac12$ |
| **L3** | 30171 | absent | every $p$ |
| **H** (extended) | 30139 | present | $p=\tfrac12$ |

All three absence theorems concern a point $s$ without a loop. Its cluster $S$ is an independent set, and $Z(S)\setminus S$ is the union of the clusters of the other points that have no arrow to $s$. The theorems say that such a seed cannot exist if its class is tied to the rest of the frame in certain ways. Each proof bounds the expected number of a small sub-configuration, so it does not depend on any assumption about the sizes of the clusters.

Throughout: $q=1-p$, $L=\log_{1/q}n$, $Z(X)$ is the set of points that send no arrow into $X$, $N_t$ is the set of non-central points of $\mathcal F$ with no arrow to $t$, and "Lemma 1" is Lemma 1 of `seed-lemma.md`.

## Tools

**Independent sets.** Let $a_k=\binom nkq^{k^{2}}$ be the expected number of independent $k$-sets and $U_k=nq^{k}$. Given that a $k$-set $S$ is independent, $X=|Z(S)\setminus S|$ is binomial with $n-k$ trials and success probability $q^{k}$, so with mean about $U_k$; and the set $Z(S)\setminus S$ is determined by the arrows that end in $S$. For $0\le\rho\le1$ and $r\ge0$,

$$
E[\rho^{X}]=(1-q^{k}(1-\rho))^{n-k},\qquad E[X^{r}\rho^{X}]\le C_r\,(1+U_k)^{r}\,e^{-(1-\rho)U_k}\quad(k\le L,\ n\text{ large}).
$$

**Lemma P.** Let $\varphi$ be a function on $(0,\infty)$ with $\varphi(\gamma)\le A+B\ln^{+}\gamma-\theta\gamma$ for constants $A,B\ge0$, $\theta>0$. Then for every $r\ge0$

$$
\sum_{k\ge1}a_k\,(1+U_k)^{r}\,e^{L\varphi(U_k/L)}\le\exp\Big(L\,\sup_{\gamma>0}\big(1+\ln\gamma+\varphi(\gamma)\big)+O(\log^{2}L)\Big).
$$

In particular $\sum_ka_k(1+U_k)^{r}e^{-\theta U_k}\le\exp\big(L\ln\frac1\theta+O(\log^{2}L)\big)$ for $0<\theta\le1$; for $q=\tfrac12$ this is $n^{\log_2(1/\theta)+o(1)}$.

*Proof.* As steps 1, 2 and 5 of the proof of Theorem E (b) in `second-moment-theorem.md`. For $k>L$, $a_k\le1/k!$ and the other factors are at most $2^{r}e^{AL}$. For $U_k>L^{3}$, $a_k\le e^{L\ln U_k}$ and the factor $e^{-\theta U_k}$ in $e^{L\varphi}$ dominates everything. For $1\le U_k\le L^{3}$, $a_k\le\exp(L(1+\ln\gamma)+O(\log^{2}L))$ with $\gamma=U_k/L$ by (3) there, and there are at most $3\log_{1/q}L+1$ such $k$. **Q.E.D.**

**Clusters without a host are not small.** By Lemma A of `sparse-frames-proof.md` there is an event $E_A$ of probability tending to $0$ outside which, in every $\mathcal F$-partition, the cluster of every non-central point that has no host has at least $k_0=\lceil\lambda L\rceil$ points, where $\lambda=\frac{2m+1}{2m+2}$ and $m$ is the number of non-central points. For five-point frames $\lambda=\frac9{10}$. The numbers below are for $q=\tfrac12$ and $\lambda=\frac9{10}$.

## Theorem L1: a piece of the class is cut off

**Theorem L1.** Let $p=\tfrac12$. Let $\mathcal F$ have non-central points $s,c,t$ such that

- $s$ has no loop and $N_s=\{s,c,t\}$;
- $c$ has no host;
- $t$ has no arrow to $c$.

Then $\mathcal F$-partitions almost surely do not exist.

*Proof.* Take an $\mathcal F$-partition of a frame outside $E_A$ and write $S,C,T$ for the clusters of $s,c,t$. By Lemma 1, $S$ is independent and $Z(S)\setminus S=C\cup T$. Also $|C|\ge k_0$, $T\ne\emptyset$, and no point of $T$ sends an arrow into $C$. Moreover, depending on $\mathcal F$, either every point of $C$ sends an arrow into $T$ or none does, and the same for the points of $S$.

So there are an independent set $S$ and a subset $T$ of $Z'=Z(S)\setminus S$, with $1\le|T|\le|Z'|-k_0$, satisfying these conditions. Let $N$ be the number of such pairs $(S,T)$. Given $S$ and $Z'$ with $|Z'|=z$, the conditions for a set $T\subseteq Z'$ of $t$ points concern the arrows from $T$ to $Z'\setminus T$, from $Z'\setminus T$ to $T$, and from $S$ to $T$. None of these ends in $S$, so they are independent of the conditioning, and the probability is at most

$$
2^{-t(z-t)}\,(1-2^{-t})^{(z-t)+k},
$$

because "every point of $Y$ sends an arrow into $T$" has probability $(1-2^{-t})^{|Y|}$ and "none does" has probability $2^{-t|Y|}\le(1-2^{-t})^{|Y|}$. Hence

$$
E[N]\le\sum_ka_k\,E\Big[\sum_{t=1}^{X-k_0}\binom Xt2^{-t(X-t)}(1-2^{-t})^{X-t+k}\Big].
$$

- *$t=1$.* The term is $X\,2^{-(X-1)}\,2^{-(X-1)-k}=4X\,4^{-X}\,U_k/n$, and $4^{-X}\le2^{-k_0}2^{-X}$ because $X>k_0$. By Lemma P with $\theta=\frac12$, this part of $E[N]$ is at most $n^{-1}\cdot n^{-0.9}\cdot n^{1+o(1)}=n^{-0.9+o(1)}$.
- *$t=2$.* The term is at most $16X^{2}\big(\tfrac3{16}\big)^{X}\big(\tfrac34\big)^{k}$. Here $(\frac34)^{k}\le n^{-0.415}(1+U_k)^{0.415}$, and $(\frac3{16})^{X}\le(\frac38)^{k_0}2^{-X}\le n^{-1.27}2^{-X}$. By Lemma P this part is at most $n^{-0.415-1.27+1+o(1)}=n^{-0.69+o(1)}$.
- *$t\ge3$.* Then $\min(t,X-t)\ge3$. For $u=\min(t,X-t)$ we have $\binom Xt\le X^{u}$ and $t(X-t)=u(X-u)$, and $\sum_{u\ge3}X^{u}2^{-u(X-u)}\le CX^{3}2^{-3X}$ for $X\ge k_0$. Since $2^{-3X}\le2^{-2k_0}2^{-X}$, by Lemma P this part is at most $n^{-1.8+1+o(1)}$.

So $E[N]\to0$, and with $P(E_A)\to0$ the theorem follows. **Q.E.D.**

**The seven frames.** In each, $s$ is the point without a loop whose set $N_s$ has three elements.

| Frame | absent arrows | $s$ | $c$ | $t$ |
|---|---|---|---|---|
| 4919 | 14 23 24 33 34 42 43 44 | $y_3$ | $y_2$ | $y_4$ |
| 5591 | 14 22 32 34 42 43 44 | $y_2$ | $y_3$ | $y_4$ |
| 7095 | 14 23 33 42 43 44 | $y_3$ | $y_2$ | $y_4$ |
| 13627 | 13 23 24 32 34 43 44 | $y_4$ | $y_2$ | $y_3$ |
| 13691 | 13 24 32 34 43 44 | $y_4$ | $y_2$ | $y_3$ |
| 30011 | 13 23 24 32 34 44 | $y_4$ | $y_2$ | $y_3$ |
| 30075 | 13 24 32 34 44 | $y_4$ | $y_2$ | $y_3$ |

("14" stands for $y_1\to y_4$.) In every row $t$ is the point with a host, $y_1$ is that host, and $c$ has no host because the only point with no arrow to $c$ besides possibly $c$ itself is $t$, which misses other points as well.

**Why the cut matters.** The class $Z(S)\setminus S$ is a random set of about $U$ points. For it to split into a part $C$ of at least $0.9L$ points and a part $T$ that sends nothing into $C$, each point of $T$ has to avoid $0.9L$ given points, which has probability $n^{-0.9}$, and there are only about $L$ candidates for it.

## Theorem L2: the class is cut off from a large cluster

**Theorem L2.** Let $p=\tfrac12$. Let $\mathcal F$ have non-central points $s,t,w$ such that

- $s$ has no loop and $N_s=\{s,t\}$;
- $w$ has no host and receives no arrow from $s$;
- $t$ has no arrow to $w$, or $w$ has no arrow to $t$.

Then $\mathcal F$-partitions almost surely do not exist.

*Proof.* In a partition of a frame outside $E_A$: $S$ is independent, $T=Z(S)\setminus S$ is the cluster of $t$, and the cluster $Q$ of $w$ has at least $k_0$ points, lies outside $S\cup T$, receives no arrow from $S$, and has no arrows from $T$ (or none to $T$). Also, every point of $S$ sends an arrow into $T$, or none does.

Given $S$ independent and $Z(S)\setminus S=T$ with $|T|=t$, call a point outside $S\cup T$ *eligible* if it receives no arrow from $S$ and none from $T$ (respectively sends none to $T$). Each point is eligible with probability $2^{-k-t}$, independently, and independently of the conditioning. There must be at least $k_0$ eligible points. By Chernoff's bound the probability of that is at most

$$
R(k,t)=\min\Big(1,\ e^{-\mu}\Big(\frac{e\mu}{k_0}\Big)^{k_0}\Big),\qquad\mu=n2^{-k-t}=U_k2^{-t},
$$

and it decreases as $t$ grows. If $t=1$, the condition on the arrows from $S$ to $T$ has probability $2^{-k}=U_k/n$. So the expected number of such configurations is at most

$$
\sum_ka_k\Big[P(X=1)\,\frac{U_k}n\,R(k,1)+\sum_{t\ge2}P(X=t)\,R(k,t)\Big].
$$

Write $\gamma=U_k/L$ and $\lambda=0.9$.

- *$t=1$.* $P(X=1)\le2U_ke^{-U_k}$, and $R(k,1)\le e^{L r_1(\gamma)}$ with $r_1(\gamma)=\lambda(1+\ln\frac\gamma{2\lambda})-\frac\gamma2$ for $\gamma<2\lambda$ and $r_1=0$ otherwise. The supremum of $1+\ln\gamma-\gamma+r_1(\gamma)$ is $-0.080$, at $\gamma\approx1.27$. By Lemma P this part is at most $n^{-1}e^{-0.08L+o(L)}$.
- *$t=2$.* $P(X=2)\le U_k^{2}e^{-U_k}$ and $R(k,2)\le e^{Lr_2(\gamma)}$ with $r_2(\gamma)=\lambda(1+\ln\frac\gamma{4\lambda})-\frac\gamma4$ for $\gamma<4\lambda$. The supremum of $1+\ln\gamma-\gamma+r_2(\gamma)$ is $-0.357$, at $\gamma\approx1.52$.
- *$3\le t\le L/100$.* $R(k,t)\le R(k,2)$, and $P(X\le L/100)\le e^{-U_k}e^{L\eta(\gamma)}$ with $\eta(\gamma)=\frac1{100}(1+\ln(100\gamma))$ for $\gamma\ge\frac1{100}$. The supremum of $1+\ln\gamma-\gamma+r_2(\gamma)+\eta(\gamma)$ is below $-0.28$. For $\gamma<\frac1{100}$ the factor $a_k$ alone is at most $e^{L(1+\ln\gamma)+o(L)}\le e^{-3L}$.
- *$t>L/100$.* If $U_k\le L^{3}$ then $\mu\le L^{3}n^{-1/100}$ and $R\le n^{-L/300}$, against $a_k\le e^{4L\ln L}$. If $U_k>L^{3}$, either $X<U_k/2$, which has probability at most $e^{-U_k/9}$, or $\mu\le U_k2^{-U_k/2}$ and $R\le2^{-U_kk_0/3}$; both beat $a_k\le e^{L\ln U_k}$. For $k>L$, $a_k\le1/k!$.

So the expected number tends to $0$. **Q.E.D.**

**The three frames.**

| Frame | absent arrows | $s$ | $t$ | $w$ | cut between $t$ and $w$ |
|---|---|---|---|---|---|
| 15677 | 12 23 24 32 43 44 | $y_4$ | $y_2$ | $y_3$ | both directions |
| 15741 | 12 24 32 43 44 | $y_4$ | $y_2$ | $y_3$ | $w\not\to t$ |
| 16189 | 12 23 24 43 44 | $y_4$ | $y_2$ | $y_3$ | $t\not\to w$ |

**Why.** The cluster $Q$ of $w$ has to lie among the points that receive no arrow from $S$. There are about $U$ of those, where $U$ is also the expected size of the class $T$. The cut between $T$ and $Q$ halves the candidates for $Q$ with every point of $T$. So $T$ must be very small, which is unlikely unless $U$ is small, and then there are not enough candidates for $Q$.

## Theorem L3: two seeds without loops and one class

**Theorem L3.** Let $\mathcal F$ have distinct non-central points $s,s',t$ such that $s$ and $s'$ have no loops, $N_s=\{s,t\}$ and $N_{s'}=\{s',t\}$. Then for every fixed $0<p<1$ the probability of an $\mathcal F$-partition is at most $n^{-1+o(1)}$.

*Proof.* In a partition, the clusters $S,S'$ of $s,s'$ are disjoint independent sets and $Z(S)\setminus S=Z(S')\setminus S'=T$, the cluster of $t$. So $T\ne\emptyset$, no point of $T$ sends an arrow into $S'$, and every point outside $S'\cup T$ sends one.

Given $S$ independent and $Z(S)\setminus S=T$ with $|T|=t$, the expected number of sets $S'$ of $k'$ points, disjoint from $S\cup T$, that are independent, receive no arrow from $T$ and receive an arrow from every point outside $S'\cup T$ is at most

$$
a_{k'}\,q^{tk'}\,(1-q^{k'})^{n-k'-t}.
$$

These conditions concern arrows that end in $S'$, so they are independent of the conditioning. For $t\le L^{2}$ the last factor is at most $2e^{-U_{k'}}$; by Lemma P the $k'<L-3\log_{1/q}L$ contribute a negligible amount, and for the others $q^{tk'}\le(L^{3}/n)^{t}$. So the sum over $k'$ is at most $\rho^{t}e^{O(\log^{2}L)}$ with $\rho=L^{3}/n$. For $t>L^{2}$, $a_{k'}q^{tk'}\le(nq^{L^{2}})^{k'}$ and the sum over $k'$ is at most $2n^{1-L}$, against $\sum_ka_k\le n^{L/4+1}$.

Hence the expected number of triples $(S,T,S')$ is at most

$$
e^{O(\log^{2}L)}\sum_ka_k\,E\big[\rho^{X};X\ge1\big]+o(1)\le e^{O(\log^{2}L)}\,\rho\sum_ka_kU_k\,e^{-(1-\rho)U_k}+o(1)=n^{-1+o(1)},
$$

using $E[\rho^{X};X\ge1]\le\rho\,(n-k)q^{k}\,(1-q^{k}(1-\rho))^{n-k-1}$ and Lemma P with $\theta$ close to $1$. **Q.E.D.**

**Frame 30171** has the absent arrows 13, 22, 32, 34, 44. So $y_2$ and $y_4$ have no loops, $N_{y_2}=\{y_2,y_3\}$ and $N_{y_4}=\{y_4,y_3\}$.

**Why.** For one seed, an independent set that receives an arrow from all but a few points is not unusual: it exists with about the probability of a kernel times the number of exceptions allowed. Two disjoint ones with the *same* non-empty set of exceptions need that set to avoid the second seed as well, and each of its points does so with probability about $1/n$.

## Frame 30139 is present

Frame 30139 has the absent arrows 13, 23, 32, 34, 44. So $N_{y_4}=\{y_3,y_4\}$, $N_{y_3}=\{y_1,y_2\}$, $N_{y_2}=\{y_3\}$, $N_{y_1}=\emptyset$, and a partition is a cover with

$$
S=P_4\text{ independent},\qquad Z(S)=S\cup T,\qquad Z(T)=P_1\cup Q,\qquad Z(Q)=T,\qquad Z(P_1)=\emptyset,
$$

where $T=P_3$ and $Q=P_2$. The sorting in `anchored-frames.md` looked at this frame with $T$ a single point, in which case $S$ would have to receive an arrow from every other point, and concluded that it is absent. But $T$ can have about $0.45L$ points:

- an independent set $S$ whose class $T=Z(S)\setminus S$ has $0.45L$ points is not rare;
- the points that have no arrows to or from $T$ then number about $n^{0.1}$, and $Q$ can be any $2L$ of them;
- the points that send no arrow into $T$ number about $n^{0.55}$, and all of them except $Q$ form $P_1$.

**Theorem H, fourth frame.** For $p=\tfrac12$, frame 30139 is present.

*Proof.* As for the other frames of Theorem H in `anchored-frames.md`. Let $\gamma\in\Lambda_n\cap(\frac12,1]$, let $k$ be the integer with $U=n2^{-k}=\gamma L$, and $c=\min(\lfloor U\rfloor,\lfloor0.45L\rfloor)$. Let $W''$ be the number of independent $k$-sets $S$ with $|Z(S)\setminus S|=c$, and $W$ the number of those that give a partition.

*The second moment of $W''$.* Since $c\le U$, steps 1 and 3 of the proof of Theorem F (a) in `second-moment-theorem.md` apply as they stand. In step 1,

$$
E[W'']\ge\frac{c_0}{L}\Big(\frac{eU}k\Big)^{k}\Big(\frac{eU}c\Big)^{c}e^{-U}\ge L^{-C}\exp\Big(L\big[1+\ln\gamma+\chi\,(1+\ln\tfrac\gamma\chi)-\gamma\big]\Big),\qquad\chi=\frac cL .
$$

For $\frac12<\gamma\le1$ and $\chi=0.45$ the bracket is at least $0.30$. So $E[W'']\to\infty$ and $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.

*Given $S$ and $T$, the rest works with probability near $1$.* Condition on $S$ being independent and $Z(S)\setminus S=T$, a fixed set of $c\ge0.44L$ points. Only arrows ending in $S$ are involved.

- Every point of $S\cup T$ sends an arrow into $T$, except with probability $2L\,2^{-0.44L}$.
- Let $Z_T$ be the set of points outside $S\cup T$ that send no arrow into $T$; $|Z_T|\ge\frac12n2^{-c}\ge\frac12n^{0.55}$ outside an event of probability $e^{-n^{0.5}}$. Among the points of $Z_T$, those that also receive no arrow from $T$ form a set whose size is binomial with mean at least $\frac12n^{0.55}\cdot n^{-0.45}$; so there are at least $2L$ of them outside an event of probability $e^{-n^{0.05}}$. Let $Q$ be the first $2L$.
- The arrows into $Q$ from points outside $T$ have not been looked at, so every point outside $T$ sends an arrow into $Q$, except with probability $n2^{-2L}$.
- Put $P_1=Z_T\setminus Q$. A point of $Z_T$ that receives an arrow from $T$ is in $P_1$. So a point of $T$ sends an arrow into $P_1$ as soon as it has a successor in $Z_T$, and whether a point lies in $Z_T$ depends only on the arrows that leave it. Every point outside $T$ sends an arrow into $P_1$ as well, since the arrows from such points into $Z_T$ have not been looked at.
- Let $A$ be the rest; it has at least $n/2$ points and every point sends an arrow into it.

Then $Z(S)=S\cup T$, $Z(T)=Z_T=P_1\cup Q$, $Z(Q)=T$ and $Z(P_1)=Z(A)=\emptyset$, which is a partition by Lemma 1. So $E[W]\ge(1-\varepsilon_n)E[W'']$, and $P(W=0)\to0$ as in Theorem F. **Q.E.D.**

**Simulation** (`scripts/chain_frames_sim.py 30139`: all independent sets $S$, with $Q$ taken as *all* points that have no arrows to or from $T$, and a direct test of the definition): a partition was found in 6 of 200 frames at $n=40$, 8 of 120 at $n=80$, 21 of 60 at $n=160$, 10 of 24 at $n=320$ and 10 of 10 at $n=640$ (mean number of partitions $2.9$). The search is narrower than the theorem, since it does not try subsets for $Q$.

## What this says about the sorting

*Added later: `remaining-frames.md` goes through the 20 frames again. Eleven are settled there (ten absent, one present); nine remain.*

The sorting in `anchored-frames.md` gave each open frame an exponent computed in one of two ways of realising it: with the hosted point as a single-point cluster, or with all clusters of about $L$ points. Frame 30139 is realised in a third way, with the cluster of the hosted point of size a fraction of $L$ and its class of polynomial size, as in Theorems A and F. That possibility was not examined for any of the frames.

- For the eleven frames proved absent here this no longer matters: the proofs make no assumption about sizes.
- For the 20 frames still open it does. Thirteen were labelled "critical at $p=\tfrac12$" and seven "absent or critical". These labels are now **unreliable**, and each frame needs to be looked at again before anything is attempted.

A quick check shows that none of the 20 has the exact structure of 30139 (a point $s$ without a loop whose only other missing point is the hosted one). That rules out this particular mechanism, not others.

## What it covers

`CentralFrames.cutOff` checks the hypotheses of Theorems L1 to L3 and the classifier gives the status CUTOFF; `chainSeed5` recognises frame 30139 (status CHAIN).

- The three theorems apply to exactly these eleven frames among those that were open, and to **no** frame with at most five points that is classified present (a unit test). That is a real check: the hypotheses are short and could easily have been too generous.
- None of the eleven maps onto a smaller absent frame, so they are minimal: five-point frames now give **396** independent axioms (385 before).

Five-point frames: 2954 absent, 70 present, **20 open**: 7607, 13111, 13655, 13783, 14139, 14715, 15159, 15671, 15675, 15739, 15799, 15831, 29951, 30077, 30141, 30191, 38845, 40375, 40699, 46973.

## Reproducing

```sh
python3 scripts/chain_frames_sim.py 30139        # frame 30139: partitions appear as n grows
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 5 | head -1
```
