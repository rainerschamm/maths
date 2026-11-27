# Frame 215: rare at every size one can simulate, but present

*Written in November 2026 as a follow-up to `critical-frames-proof.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else. The first version of this note ended in a conjecture; it now contains a proof (Theorem 3), for $p=\tfrac12$. The simulations and computations that led to it are kept.*

Frame 215 has the non-central points $y_1,y_2,y_3$ with the arrows

$$
y_1\to y_1,\quad y_1\to y_2,\quad y_1\to y_3,\quad y_2\to y_2,\quad y_3\to y_1,\quad y_3\to y_2 .
$$

The absent arrows are $y_2\to y_1$, $y_2\to y_3$ and the loop at $y_3$. It has no host and only three absent arrows, so none of the theorems so far applies, and its first-moment sum grows like $n^{1.9}$.

## Summary

| Statement | Status |
|---|---|
| A frame has a 215-partition iff it has a *suitable* independent set (Lemma 1) | **proved**; also checked against brute force on 3000 random frames |
| The expected number $E[Y_n]$ of suitable sets is given by an explicit sum (Proposition 2) | **proved** |
| $P(\text{a 215-partition exists})\le E[Y_n]$. For $p=\tfrac12$ the sum is at most $0.06$ at $n=2^{5},\dots,2^{10}$ and $0.25$ at $n=2^{16}$ | **proved** (the numbers are computed from the sum, at powers of 2) |
| In simulation, $P(\text{partition})$ agrees with $E[Y_n]$: about $2$–$5\%$ for $n=16,\dots,1024$ | **simulation**, 1500–2000 frames per size (60 frames at $n=2048$: 6 with a partition) |
| $E[Y_n]\to\infty$, roughly like $n^{0.7}$ to $n$ divided by a power of $\log n$ | **computed** up to $n=2^{100}$, with a heuristic derivation |
| Frame 215 is present for $p=\tfrac12$: $P(\text{partition})\to1$ (Theorem 3) | **proved**, by a second-moment argument |

So frame 215 is **present**, but in a way no other frame so far is. At $n=1000$ about one random frame in twenty has a 215-partition. The probability should pass $\tfrac12$ only around $n\approx2^{18}$ and approach $1$ beyond $n\approx2^{25}$. No simulation can reach those sizes.

## Lemma 1: the partition is determined by one independent set

For a set $S$ of points of a frame $\mathcal G$ write $Z(S)$ for the set of points that send **no** arrow into $S$.

**Definition.** A non-empty independent set $S$ of $\mathcal G$ is *suitable* if, with $C=Z(S)\setminus S$ and $P=\{v\notin S\cup C:\text{no point of }C\text{ sends an arrow to }v\}$:

- (a) $C$ is non-empty;
- (b) every point of $\mathcal G$ sends an arrow into $C$;
- (c) every point outside $C$ sends an arrow into $P$.

**Lemma 1.**

1. If $\mathcal G$ has a 215-partition $(A,P_1,P_2,P_3)$, then $P_3$ is a suitable independent set, with $C=P_2$ and $P_1\subseteq P$.
2. Conversely, let $S$ be suitable and put $A=\mathcal G\setminus(S\cup C\cup P)$. If $A$ is non-empty and every point of $\mathcal G$ sends an arrow into $A$, then $(A,P,C,S)$ is a 215-partition.

*Proof.* Recall what a 215-partition requires. Write $s\to t$ for "every point of the cluster of $s$ has a successor in the cluster of $t$" and $s\not\to t$ for "no arrow from the cluster of $s$ to that of $t$". Then: $x$ has $\to$ to and from all four clusters; $y_1\to y_1,y_2,y_3$; $y_2\to y_2$; $y_3\to y_1,y_2$; and $y_2\not\to y_1$, $y_2\not\to y_3$, $y_3\not\to y_3$.

(1) $P_3$ is independent because $y_3\not\to y_3$. Which points send no arrow into $P_3$? The points of $A$ and $P_1$ do send one ($x\to y_3$, $y_1\to y_3$); the points of $P_2$ and $P_3$ do not. So $Z(P_3)=P_2\cup P_3$ and $C=P_2$, which is non-empty. (b) holds because all four of $x,y_1,y_2,y_3$ have an arrow to $y_2$. Since $y_2\not\to y_1$, no point of $P_1$ receives an arrow from $P_2=C$, so $P_1\subseteq P$. Every point outside $P_2$ sends an arrow into $P_1$ ($x\to y_1$, $y_1\to y_1$, $y_3\to y_1$), hence into $P$; that is (c).

(2) Go through the requirements with $P_1=P$, $P_2=C$, $P_3=S$.

- $y_3\not\to y_3$: $S$ is independent. $y_2\not\to y_3$: $C\subseteq Z(S)$. $y_2\not\to y_1$: by definition of $P$.
- Arrows into $P_3=S$ are required from $A$ and $P_1$: these sets are disjoint from $Z(S)=C\cup S$.
- Arrows into $P_2=C$ are required from every cluster: (b).
- Arrows into $P_1=P$ are required from $A$, $P_1$, $P_3$, which are outside $C$: (c).
- Arrows into $A$ are required from every cluster: the assumption on $A$.

**Q.E.D.**

The assumption on $A$ in (2) matters only for small frames. If every point has more than $|S\cup C\cup P|$ successors it holds automatically, and in a random frame all out-degrees are about $pn$ while the three sets have $O(\log n)$ points. For small frames a subset of $P$ may be needed as $P_1$; the program tries all subsets, and it is this exact version that was tested against brute force.

**What the lemma shows.** The cluster of $y_3$ determines the cluster of $y_2$ completely and the cluster of $y_1$ up to a choice of subset. The first-moment sum counts every such subset. That is why it is large: there are few frames with a partition, and each has many.

## Proposition 2: the expected number of suitable sets

Let $Y_n$ be the number of suitable independent sets of a random frame of size $n$.

**Proposition 2.** $P(\text{a 215-partition exists})\le P(Y_n\ge1)\le E[Y_n]$, and

$$
E[Y_n]=\sum_{k,c\ge1}\binom nk\binom{n-k}c\,q^{k^{2}+ck}\,(1-q^{k})^{n-k-c}\,(1-q^{c})^{n}\;\sum_{j\ge1}\binom{n-k-c}{j}\,q^{cj}(1-q^{c})^{n-k-c-j}\,(1-q^{j})^{n-c}.
$$

*Proof.* The first claim is Lemma 1 (1). For the formula fix disjoint sets $S$, $C$ of sizes $k$, $c$ and go through the conditions; each uses arrows that the earlier ones did not.

- $S$ independent: $q^{k^{2}}$.
- $C=Z(S)\setminus S$: no arrow from $C$ to $S$, $q^{ck}$; every other point outside $S$ sends an arrow into $S$, $(1-q^{k})^{n-k-c}$.
- (b): each of the $n$ points sends an arrow into $C$, $(1-q^{c})^{n}$. (For a point of $C$ this includes its own loop.)
- Each of the $n-k-c$ remaining points belongs to $P$ with probability $q^{c}$, independently. So $|P|=j$ has the binomial probability shown.
- (c), given $|P|=j$: each of the $n-c$ points outside $C$ sends an arrow into $P$, $(1-q^{j})^{n-c}$.

**Q.E.D.**

The formula is easy to evaluate (`scripts/frame215_expected.py`). For $p=\tfrac12$:

| $n$ | $E[Y_n]$ | simulated fraction of frames with a 215-partition | simulated mean number of suitable sets |
|---|---|---|---|
| $32$ | $0.022$ | $0.019$ | $0.019$ |
| $64$ | $0.026$ | $0.023$ | $0.024$ |
| $128$ | $0.030$ | $0.026$ | $0.026$ |
| $256$ | $0.031$ | $0.032$ | $0.032$ |
| $512$ | $0.036$ | $0.040$ | $0.040$ |
| $1024$ | $0.051$ | $0.049$ | $0.051$ |
| $2048$ | $0.078$ | $0.10$ | $0.10$ |

The simulation (`Frame215Search` in `../java`) uses 2000 random frames for $n\le256$, 300 for $n=512$, 1500 for $n=1024$ and 60 for $n=2048$, and decides each frame exactly by going through all its independent sets. The standard error is about $0.006$ at $n=1024$ and $0.04$ at $n=2048$.

Two things are visible. The formula is right. And the last two columns agree: a frame that has a suitable set almost always has exactly one. So at these sizes $Y_n$ behaves like a rare event with no clustering, and $P(\text{partition})\approx E[Y_n]$.

For larger $n$ only the formula is available:

| $n$ | $2^{12}$ | $2^{14}$ | $2^{16}$ | $2^{18}$ | $2^{20}$ | $2^{24}$ | $2^{30}$ | $2^{40}$ | $2^{60}$ | $2^{100}$ |
|---|---|---|---|---|---|---|---|---|---|---|
| $E[Y_n]$ | $0.11$ | $0.16$ | $0.25$ | $0.94$ | $2.9$ | $9.7$ | $130$ | $1.1\times10^{5}$ | $1.0\times10^{10}$ | $1.4\times10^{16}$ |
| dominant $(\lvert S\rvert,\lvert C\rvert)$ | $(8,9)$ | $(10,11)$ | $(11,13)$ | $(13,15)$ | $(15,17)$ | $(19,20)$ | $(24,26)$ | $(34,36)$ | $(53,55)$ | $(92,94)$ |

## Why $E[Y_n]$ grows (heuristic)

Write $L=\log_{1/q}n$, $U=nq^{k}$ and $\mu=nq^{c}$. For sets of logarithmic size the formula becomes approximately

$$
E[Y_n]\approx\sum_k\frac{U^{k}}{k!}\;\sum_c\pi(c;U)\,e^{-\mu}\;\sum_j\pi(j;\mu)\,e^{-nq^{j}} .
$$

The factors have a direct meaning.

- $U^{k}/k!$ is the expected number of independent sets of size $k$. These sets have nearly the largest possible size, which is about $L$.
- $\pi(c;U)$ is the probability that exactly $c$ points send no arrow into $S$.
- $e^{-\mu}$ is the probability that every point sends an arrow into $C$.
- $\pi(j;\mu)$ is the probability that exactly $j$ points receive no arrow from $C$, and $e^{-nq^{j}}$ that these $j$ points receive an arrow from everybody else. This forces $j\ge L-O(1)$.

With $k,c,j$ all close to $L$, $U=\gamma L$ and $\mu=\beta L$, the logarithm of the summand is about

$$
L\,\big[\,2(1+\ln\gamma)-\gamma\;+\;(1+\ln\beta)-2\beta\,\big].
$$

The maximum is at $\gamma=2$, $\beta=\tfrac12$, where the bracket equals $\ln2$. So the main term is $e^{L\ln 2}=n^{\ln2/\ln(1/q)}$, which is $n$ itself for $p=\tfrac12$. Two corrections lower this. First, $k,c,j$ are a little smaller than $L$, which costs a power of $L$ (about $L^{-5}$). Second, $U$ and $\mu$ can only take the values $nq^{k}$, $nq^{c}$, so $\gamma$ and $\beta$ can miss their best values by a factor up to $q^{-1/2}$; this costs up to a small power of $n$ and changes periodically with $\log L$. That explains the uneven growth in the table (for instance $E[Y_n]$ hardly changes between $n=2^{80}$ and $2^{90}$). Neither correction changes the conclusion that $E[Y_n]\to\infty$.

This derivation has not been made rigorous. The claim $E[Y_n]\to\infty$ rests on the computed values.

## Theorem 3: frame 215 is present

**Theorem 3.** Let $p=\tfrac12$. Then the probability that a random frame of size $n$ has a 215-partition tends to $1$. Hence $\chi_{215}$ is almost surely **not** valid.

The proof is a second-moment argument for the number of suitable independent sets of prescribed sizes. Three things make it work.

- The count is over independent sets $S$, not over triples $(S,C,P)$. Since $S$ determines $C$ and $P$, two *different* configurations always have different sets $S$.
- Two independent sets of nearly maximal size rarely share many points. Pairs that do are so few that trivial bounds suffice (Lemma 7 and the proof of the theorem).
- For pairs that share few points, every further coincidence between the two configurations costs a factor of about $n^{-1/2}$, more than it can gain (Lemma 6).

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

Call a $k$-set $S$ **good** if it is independent and $G_{S,C,P}$ holds for some $C,P$. By (g1) and (g2), $C=Z(S)\setminus S$; by (g1) and (g4), $P$ is the set of points outside $S\cup C$ that receive no arrow from $C$. So $C$ and $P$ are determined by $S$, a good set is suitable in the sense of Lemma 1, and the events $G_{S,C,P}$ for different $(C,P)$ exclude each other. Let $W$ be the number of good sets.

The requirements (g1)–(g5) concern disjoint sets of arrows, none of them inside $S$. A point of $O$ has four requirements (arrows into $S$, into $C$, into $P$, and one from $C$), which hold with probability $e_0=(1-q^{k})(1-q^{c})^{2}(1-q^{j})$. So, conditionally on $S$ being independent,

$$
\pi_0:=P(G_{S,C,P})=q^{c(k+j)}\,e_0^{\,n_O}\,\iota,\qquad\iota=(1-q^{k})^{j}(1-q^{c})^{k+c+j}(1-q^{j})^{k+j},
$$

where $\iota$ collects the requirements of the points of $S\cup C\cup P$. Since each of $q^{k},q^{c},q^{j}$ is at most $3L/n$, we have $\iota\ge1-O(L^{2}/n)$. With $N_\omega=\binom{n-k}{c}\binom{n-k-c}{j}$ the number of choices of $(C,P)$,

$$
\sigma:=P(S\text{ good}\mid S\text{ independent})=N_\omega\,\pi_0,\qquad E[W]=\binom nkq^{k^{2}}\sigma .
$$

### Lemma 4: the expected number tends to infinity

**Lemma 4.** $E[W]\ge L^{-8}e^{0.49L}$ for large $n$. In particular $E[W]\to\infty$, and $\sigma\ge n^{-5}$.

*Proof.* As in Proposition 2, $\sigma$ is the product of four factors: the binomial probability $b_1$ that exactly $c$ of the $n-k$ points outside $S$ send no arrow into $S$; $(1-q^{c})^{n}$; the binomial probability $b_2$ that exactly $j$ of the $n-k-c$ remaining points receive no arrow from $C$; and $(1-q^{j})^{n-c}$.

For a binomial variable with $N$ trials and success probability $\pi\le\frac12$, $\binom Nr\ge(1-r^{2}/N)N^{r}/r!$ and $(1-\pi)^{N-r}\ge e^{-N\pi-N\pi^{2}}$, so the probability of the value $r$ is at least $(1-r^{2}/N)\,e^{-N\pi^{2}}(N\pi)^{r}e^{-N\pi}/r!$. Applied here, with $N\pi^{2}\to0$, $r^{2}/N\to0$ and $N\pi=(1-o(1/L))\,U$ or $\mu$, this gives $b_1\ge\frac14U^{c}e^{-U}/c!$ and $b_2\ge\frac14\mu^{j}e^{-\mu}/j!$ for large $n$. Similarly $\binom nkq^{k^{2}}\ge\frac12U^{k}/k!$, $(1-q^{c})^{n}\ge\frac12e^{-\mu}$ and $(1-q^{j})^{n-c}\ge\frac12e^{-\nu}\ge\frac1{2e}$. With $r!\le e\sqrt r\,(r/e)^{r}$,

$$
E[W]\ge\frac{c_0}{L^{3/2}}\Big(\frac{eU}{k}\Big)^{k}\Big(\frac{eU}{c}\Big)^{c}\Big(\frac{e\mu}{j}\Big)^{j}e^{-U-2\mu}
$$

for an absolute constant $c_0>0$. Write $U=\gamma L$ and $\mu=\beta L$, so $\gamma\in(\sqrt2,2\sqrt2\,]$ and $\beta\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$. Since $k,c\le L$ and $e\gamma>1$, $(eU/k)^{k}(eU/c)^{c}\ge(e\gamma)^{k+c}\ge(e\gamma)^{2L-2\log_2L-2}$. Since $j\le L+1$, $(e\mu/j)^{j}\ge\frac14(e\beta)^{j}\ge\frac15(e\beta)^{L}$. Hence

$$
E[W]\ge\frac{c_1}{L^{3/2}}\,(e\gamma)^{-2\log_2L-2}\,e^{L\,\Phi(\gamma,\beta)},\qquad\Phi(\gamma,\beta)=\big(2+2\ln\gamma-\gamma\big)+\big(1+\ln\beta-2\beta\big).
$$

Each bracket is a concave function, so on the given intervals it is smallest at an end point. The first is $1.279$ at $\gamma=\sqrt2$ and $1.251$ at $\gamma=2\sqrt2$; the second is $-0.747$ at $\beta=\frac1{2\sqrt2}$ and $-0.761$ at $\beta=\frac1{\sqrt2}$. So $\Phi\ge1.251-0.761=0.49$. Finally $(e\gamma)^{2\log_2L}\le(2\sqrt2\,e)^{2\log_2L}=L^{2\log_2(2\sqrt2e)}\le L^{5.9}$. This gives $E[W]\ge L^{-8}e^{0.49L}$ for large $n$.

For the last claim, $\binom nkq^{k^{2}}\le U^{k}/k!\le e^{U}\le e^{3L}\le n^{4.4}$, so $\sigma=E[W]/\binom nkq^{k^2}\ge n^{-5}$. **Q.E.D.**

The intervals for $\gamma$ and $\beta$ are forced by the fact that $nq^{k}$ can only take values that differ by factors of $2$. The best values would be $\gamma=2$, $\beta=\frac12$, where $\Phi=\ln2$; the proof needs $\Phi>0$ at the worst position.

### Lemma 5: pairs of independent sets

For two $k$-sets $S,S'$ with $|S\cap S'|=i$, both are independent with probability $q^{2k^{2}-i^{2}}$. Let $h_i=\binom ki\binom{n-k}{k-i}/\binom nk$ be the proportion of $k$-sets $S'$ that meet a given $S$ in $i$ points.

**Lemma 5.** For large $n$:

- (a) $h_i\,q^{-i^{2}}\le(2L^{2}/\sqrt n)^{i}$ for $1\le i\le L/2$;
- (b) with $m=k-i$ and $1\le m<L/2$: $\ \binom nkq^{k^{2}}\cdot h_i\,q^{-i^{2}}\le\big(9L^{3}q^{-m}/n\big)^{m}$.

*Proof.* As in Lemma 6 of `open-frames.md`. For (a): $h_i\le\binom ki\big(\frac k{n-k}\big)^{i}\le(2k^{2}/n)^{i}$ and $q^{-i^{2}}\le(\sqrt n)^{i}$. For (b): the left-hand side equals $\binom km\binom{n-k}{m}q^{m(2k-m)}\le(k\,n\,q^{2k}q^{-m})^{m}=(kU^{2}q^{-m}/n)^{m}$, and $kU^{2}\le9L^{3}$. **Q.E.D.**

### Lemma 6: two sets that share few points

**Lemma 6.** There is a sequence $\varepsilon_n\to0$ such that for all $k$-sets $S,S'$ with $|S\cap S'|=i\le L/3$,

$$
P(S\text{ and }S'\text{ are good}\mid S,S'\text{ independent})\le(1+\varepsilon_n)\,\sigma^{2}.
$$

*Proof.* Condition on $S$ and $S'$ being independent. This fixes the arrows inside $S$ and inside $S'$ as absent and nothing else. The probability in question is the sum of $P(G_\omega\wedge G_{\omega'})$ over all $\omega=(S,C,P)$ and $\omega'=(S',C',P')$. Write $\mathcal U=S\cup C\cup P$ and $\mathcal U'=S'\cup C'\cup P'$.

**Step 1: a bound for one pair.** Keep only the following requirements of $G_\omega\wedge G_{\omega'}$:

- the absent arrows: none from $C$ to $S\cup P$, none from $C'$ to $S'\cup P'$;
- for every point $v$ outside $\mathcal U\cup\mathcal U'$, its four requirements with respect to $\omega$ (event $E_v$) and its four with respect to $\omega'$ (event $E'_v$).

These concern disjoint sets of arrows: the first kind lie inside $\mathcal U\cup\mathcal U'$, and the second kind join $v$ with $\mathcal U\cup\mathcal U'$.

*Absent arrows.* Let $f=c(k+j)$. The two sets of absent arrows have $2f-|F\cap F'|$ elements together, where $F=C\times(S\cup P)$ and $F'=C'\times(S'\cup P')$. Some of them lie inside $S'$ or inside $S$ and are absent already. Let $\Lambda$ be the number of arrows that are counted twice or are absent already. The absent arrows then have probability $q^{2f-\Lambda}$. Name the overlaps

$$
x_1=|C\cap S'|,\ x_2=|P\cap S'|,\ x_3=|C'\cap S|,\ x_4=|P'\cap S|,\ x_5=|C\cap C'|,\ x_6=|C\cap P'|,\ x_7=|P\cap C'|,\ x_8=|P\cap P'| .
$$

Then $F\cap F'=(C\cap C')\times\big((S\cup P)\cap(S'\cup P')\big)$ has $x_5(i+x_2+x_4+x_8)$ elements; the arrows of $F$ inside $S'$ are $(C\cap S')\times\big((S\cup P)\cap S'\big)$, $x_1(i+x_2)$ of them; and the arrows of $F'$ inside $S$ number $x_3(i+x_4)$. So

$$
\Lambda=i\,(x_1+x_3+x_5)+x_2(x_1+x_5)+x_4(x_3+x_5)+x_8x_5 .
$$

Put $A=x_1+x_3+x_5$ and $B=x_2+x_4+x_8$. Since $x_1+x_5\le c$, $x_3+x_5\le c$ and each is at most $A$,

$$
\Lambda\le i\,A+\min(A,c)\,B. \tag{1}
$$

*Outside points.* For $v$ outside $\mathcal U\cup\mathcal U'$, $P(E_v)=P(E'_v)=e_0\ge\frac12$, and

$$
P(E_v\wedge E'_v)\le P(E_v)P(E'_v)+P(\neg E_v\wedge\neg E'_v)\le e_0^{2}\,\big(1+4\,P(\neg E_v\wedge\neg E'_v)\big).
$$

(The first inequality is inclusion–exclusion: $P(E\wedge E')=1-P(\neg E)-P(\neg E')+P(\neg E\wedge\neg E')$.) The event $\neg E_v\wedge\neg E'_v$ means that one of the four requirements for $\omega$ fails and one of the four for $\omega'$. If both are of the kind "no arrow from $v$ into $X$", "no arrow from $v$ into $X'$", this has probability $q^{|X\cup X'|}=q^{|X|+|X'|-|X\cap X'|}$; the same holds for "no arrow from $C$", "no arrow from $C'$". In the six mixed cases the two failures concern arrows in opposite directions and have probability at most $(3L/n)^{2}$. Now

$$
n\,q^{|X|+|X'|-|X\cap X'|}=\big(n\,q^{|X|}\big)\,q^{\,|X'|-|X\cap X'|}\le3L\cdot q^{\,|X'|-|X\cap X'|}.
$$

Say that the pair has a **large overlap** if $|X\cap X'|>|X'|-2\log_2L$ for some $X\in\{S,C,P\}$, $X'\in\{S',C',P'\}$. Summing over the at most $n$ outside points and the ten pairs of failures:

$$
\prod_vP(E_v\wedge E'_v)\le e_0^{\,2|V_{\rm out}|}\cdot\Delta,\qquad\Delta\le\begin{cases}\exp(120/L+o(1))&\text{without a large overlap,}\\ e^{121L}&\text{in any case.}\end{cases}
$$

Here $V_{\rm out}$ is the set of outside points, and $|V_{\rm out}|\ge n_O-(k+c+j)$. Since $e_0\ge1-12L/n$, $e_0^{2|V_{\rm out}|}\le(1+o(1))\,e_0^{2n_O}$. Together with $\iota\ge1-o(1)$:

$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\;\pi_0^{2}\;q^{-\Lambda}\;\Delta. \tag{2}
$$

The $o(1)$ depends only on $n$.

**Step 2: counting pairs.** Let $a=x_1+\dots+x_8$. The number of pairs $\big((C,P),(C',P')\big)$ with given $x_1,\dots,x_8$ is at most $(1+o(1))\,N_\omega^{2}\,(4L^{2}/n)^{a}$. Indeed, forcing one point of $C$ to lie in a given set of at most $2L$ points changes the number of choices of $C$ by a factor of at most $(2L)\cdot c/(n-3L)\le4L^{2}/n\cdot(1+o(1/L))$, and the same holds for each of the other seven kinds of overlap.

**Step 3: the pairs with $a=0$.** Then $\Lambda=0$, and the only overlap is $S\cap S'$ with $i\le L/3$ points, which is not large. By (2) each such pair has probability at most $(1+o(1))\pi_0^{2}$, and there are at most $N_\omega^{2}$ of them. Their total contribution is at most $(1+o(1))\,\sigma^{2}$.

**Step 4: the pairs with $a\ge1$.** Let $T(x)$ be the total contribution of the pairs with overlaps $x=(x_1,\dots,x_8)$, divided by $\sigma^{2}$. By (2) and step 2, $T(x)\le2\,(4L^{2}/n)^{a}\,q^{-\Lambda}\Delta$.

- *$A\le L/2$, no large overlap.* By (1), $q^{-\Lambda}\le q^{-iA}q^{-AB}\le n^{A/3}n^{B/2}$, because $q^{-L}=n$, $i\le L/3$ and $A\le L/2$. So
  $$
  T(x)\le3\,(4L^{2}/n)^{a}\,n^{a/2}=3\,\big(4L^{2}n^{-1/2}\big)^{a}.
  $$
- *$A\le L/2$, with a large overlap.* A large overlap other than $S\cap S'$ involves at least $L/2-2\log_2L$ of the points counted by $a$, so $a\ge L/3$. Then $T(x)\le3(4L^{2}n^{-1/2})^{a}e^{121L}\le n^{-L/8}$ for large $n$.
- *$A>L/2$.* By (1), $q^{-\Lambda}\le n^{A/3}q^{-cB}=n^{A/3}(n/\mu)^{B}$. So $T(x)\le2\,(4L^{2})^{a}\,n^{-a}\,n^{A/3}\,n^{B}\,e^{121L}\le2\,(4L^{2})^{6L}\,n^{-2A/3}\,e^{121L}\le n^{-L/4}$ for large $n$, using $a\le6L$ and $A>L/2$.

There are at most $(a+1)^{8}$ vectors $x$ with a given sum $a$ and at most $(2L+2)^{8}$ in all. Hence

$$
\sum_{x:\,a\ge1}T(x)\le3\sum_{a\ge1}(a+1)^{8}\big(4L^{2}n^{-1/2}\big)^{a}+2\,(2L+2)^{8}\,n^{-L/8}\longrightarrow0 .
$$

Steps 3 and 4 together prove the lemma. **Q.E.D.**

### Lemma 7: two sets that share many points

**Lemma 7.** Let $S,S'$ be $k$-sets with $|S\cap S'|=k-m$, where $1\le m\le L/4$. Then

$$
P(S\text{ good}\mid S,S'\text{ independent})\le3\,(2m)^{m}\,\sigma .
$$

*Proof.* Compared with conditioning on $S$ alone, the arrows inside $S'$ are now absent as well. For a fixed $(C,P)$ this can only help the requirement (g1), for the arrows of $C\times(S\cup P)$ that lie inside $S'$; there are $x_1(k-m+x_2)\le x_1k$ of them, where $x_1=|C\cap S'|$ and $x_2=|P\cap S'|$. Dropping the requirements of the at most $k$ points of $S'$ costs a factor $1+o(1)$. So $P(G_{S,C,P})\le(1+o(1))\,\pi_0\,q^{-x_1k}=(1+o(1))\,\pi_0\,(n/U)^{x_1}$. The points of $C$ and $P$ in $S'$ lie in $S'\setminus S$, which has $m$ points; the number of $(C,P)$ with given $x_1,x_2$ is at most $(1+o(1))N_\omega(mc/n)^{x_1}(mj/n)^{x_2}$. Summing,

$$
P(S\text{ good})\le(1+o(1))\,\sigma\sum_{x_1=0}^{m}\Big(\frac{mc}{U}\Big)^{x_1}\sum_{x_2\ge0}\Big(\frac{mj}{n}\Big)^{x_2}\le3\,(2m)^{m}\,\sigma,
$$

because $mc/U\le m$ and so the first sum is at most $(m+1)m^{m}\le(2m)^{m}$. **Q.E.D.**

### Proof of Theorem 3

Write $B_i$ for the probability that $S$ and $S'$ are both good, given that both are independent, when $|S\cap S'|=i$. Then

$$
\frac{E[W^{2}]}{E[W]^{2}}=\sum_{i=0}^{k}h_i\,q^{-i^{2}}\,\frac{B_i}{\sigma^{2}} .
$$

Split the sum into five ranges.

- *$0\le i\le L/3$.* By Lemma 6, $B_i\le(1+\varepsilon_n)\sigma^{2}$. Since $h_0\le1$ and by Lemma 5 (a), these terms add up to at most $(1+\varepsilon_n)(1+4L^{2}/\sqrt n)$.
- *$L/3<i\le L/2$.* Use $B_i\le1$, Lemma 5 (a) and $\sigma\ge n^{-5}$ (Lemma 4): each term is at most $(2L^{2}/\sqrt n)^{L/3}n^{10}$.
- *$L/2<i<k$ with $m=k-i>L/4$.* Use $B_i\le1$ and Lemma 5 (b) with $q^{-m}\le\sqrt n$: each term is at most $(9L^{3}/\sqrt n)^{L/4}n^{10}/E[W]$.
- *$m=k-i$ with $1\le m\le L/4$.* By Lemma 7, $B_i\le3(2m)^{m}\sigma$. With Lemma 5 (b) and $q^{-m}\le n^{1/4}$, the term is at most $3\big(18mL^{3}n^{-3/4}\big)^{m}/E[W]$.
- *$i=k$.* Then $S'=S$, $B_k=\sigma$, and the term is $1/E[W]$.

All ranges except the first tend to $0$, the last two because $E[W]\to\infty$ (Lemma 4). So $E[W^{2}]/E[W]^{2}\to1$, and by Chebyshev's inequality $P(W=0)\le E[W^{2}]/E[W]^{2}-1\to0$.

If $W\ge1$ there is a good set $S$, which is suitable. With probability tending to $1$ every point of the frame has more than $n/4$ successors; then every point sends an arrow into $A=\mathcal G\setminus(S\cup C\cup P)$, which has all but at most $4L$ points, and Lemma 1 (2) gives a 215-partition. **Q.E.D.**

### Remarks on the proof

- **Other values of $p$.** Lemmas 5 to 7 do not use $p=\tfrac12$ in an essential way; Lemma 4 does. `second-moment-theorem.md` carries this out and finds that the restriction is real: the theorem holds for $p<0.7485$; for $0.7486<p<0.9509$ the probability of a 215-partition has **no limit**; and for larger $p$ the frame is probably absent. The same note extends the theorem to frame 215 with further points that have all arrows.
- **How large $n$ must be.** For the sizes of the proof, $E[W]>1$ for all $n>2^{43}$ and $E[W]\ge n^{0.57}$ from $n=2^{300}$ on (`scripts/frame215_second_moment_sizes.py`). The count $Y_n$ of Proposition 2 includes all sizes and exceeds $1$ from about $n=2^{18}$. Either way, frame 215 is "present" only for frames far larger than any that can be examined.
- **Why an earlier attempt stalled.** It counted triples $(S,C,P)$ and tried to bound all overlap patterns of two triples. Pairs with the same $S$ and different $C,P$ then appear in the sum, although they cannot both occur, and a crude bound overestimates them by a power of $n$. Counting sets $S$ removes these pairs, and the remaining large overlaps are disposed of by Lemma 5.
- **The constants are far from sharp**, for instance $e^{121L}$ in Lemma 6. They only need to be polynomial in $n$.

## What this changes

- **The four-point classification is complete for $p=\tfrac12$**: 92 frames absent, 12 present (two of them with a restriction on $p$ that includes $p=\tfrac12$: frame 221 for $p<0.9313$ and this one for $p<0.7485$, see `second-moment-theorem.md`).
- **A new kind of present frame.** The nine present 4-point frames found first all come from the anchor construction, with clusters that are single points or large. In frame 215 all three clusters have about $\log_2n$ points, and no choice of sizes makes the forced sets typical: every suitable set pays for an event of probability $n^{-c}$.
- **Numerics can mislead in both directions.** Patterns 3, 7, 12 and 14 have a growing first-moment sum and are absent. Frame 215 has a growing first-moment sum for a reason that says little about existence, a probability of a few percent at every size that can be simulated, and is nevertheless present.
- **The right count.** The useful quantity is not the number of partitions but the number of configurations after everything forced has been removed: here the good sets.
- **The method should carry over.** The 55 open five-point frames in which a point misses two others have the same difficulty. The scheme of this proof (count the seed sets, bound pairs with few common points crudely, dispose of the rest by counting) does not depend on the particular frame.
- **The answer depends on $p$**, and for some $p$ there is none (`second-moment-theorem.md`).
- **The axioms.** For $p=\tfrac12$, $\chi_{215}$ is not an axiom of $ML^{as}$, although it is valid in about $95\%$ of all frames with $1000$ points.

## The other two frames

Frames 221 and 319 are treated in `open-frames.md`. Both are present, and for them one can choose the sizes so that everything forced is typical, which gives short proofs. For frame 215 there is no such regime: the set $C$ has to receive an arrow from every point, which typically needs more than $L$ points, and it has to leave about $L$ points that receive no arrow from it, which needs fewer than $L-\log_2L$ points. That is why it needed a second-moment argument.

## Reproducing

```sh
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.Frame215Search 256 2000 1 count   # n, trials, seed; "count" also counts suitable sets
python3 ../thesis/scripts/frame215_expected.py                                 # E[Y_n] for n = 2^5 ... 2^100
```

The run for $n=1024$ with 1500 frames takes about ten minutes.
