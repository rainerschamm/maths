# Frame 215: rare at every size one can simulate, but probably present

*Written in November 2026 as a follow-up to `critical-frames-proof.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else. Unlike the other notes in this folder, this one does **not** end in a proof of the main claim. It says exactly what is proved, what is computed and what is conjectured.*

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
| Frame 215 is present: $P(\text{partition})\to1$ | **conjecture**; needs a second-moment proof |

So the likely answer is **present**, but in a way no other frame so far is. At $n=1000$ about one random frame in twenty has a 215-partition. The probability should pass $\tfrac12$ only around $n\approx2^{18}$ and approach $1$ beyond $n\approx2^{25}$. No simulation can reach those sizes.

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

## What is conjectured, and what a proof needs

**Conjecture.** $P(Y_n\ge1)\to1$, so frame 215 is present and $\chi_{215}$ is almost surely **not** valid.

The evidence is that $E[Y_n]\to\infty$ and that, where it can be tested, suitable sets occur singly, as rare independent events would. If $Y_n$ is approximately Poisson, then $P(\text{partition})\approx1-e^{-E[Y_n]}$: about $5\%$ at $n=2^{10}$, $22\%$ at $2^{16}$, $60\%$ at $2^{18}$, $95\%$ at $2^{20}$ and more than $99.99\%$ at $2^{24}$.

A proof would be a **second-moment argument**: show that $E[Y_n^{2}]\le(1+o(1))E[Y_n]^{2}$. For this one must bound the contribution of pairs of suitable sets $(S,C)$, $(S',C')$ according to how they overlap. Three things make this more work than for the earlier results.

- $S$ is an independent set of nearly maximal size. As for cliques in random graphs, pairs with a large overlap need separate treatment.
- Conditions (b) and (c) are global: they involve every point of the frame. For disjoint pairs they are nearly independent, but this has to be quantified.
- $C$ and $P$ are defined exactly ("all points that ..."), so the overlap of two configurations is constrained in several ways at once.

Nothing here looks like an obstacle in principle. It is a long computation, and it has not been done.

A failure of the conjecture would require suitable sets to cluster at sizes beyond $n=1024$ in a way they do not below. There is no sign of this, but the kernel frames show that such clustering can happen (there, between the existence of a kernel and the number of partitions).

## What this changes

- **A new kind of present frame.** The nine present 4-point frames known so far all come from the anchor construction, with clusters that are single points or large. In frame 215 all three clusters have about $\log_{1/q}n$ points. If the conjecture holds, this is the first present frame of that kind.
- **Numerics can mislead in both directions.** Patterns 3, 7, 12 and 14 have a growing first-moment sum and are absent. Frame 215 has a growing first-moment sum for a reason that says little about existence, a probability of a few percent at every size that can be simulated, and is nevertheless (conjecturally) present.
- **The right count.** The useful quantity is not the number of partitions but the number of configurations after everything forced has been removed: here the suitable sets. For the absent frames this was done implicitly (kernels instead of partitions, pairs of sets instead of triples). A general rule should be stated in terms of such reduced counts.
- **The axioms.** If frame 215 is present, $\chi_{215}$ is not an axiom of $ML^{as}$, although it is valid in about $95\%$ of all frames with $1000$ points.

## The second-moment proof: where it stands

An attempt at the proof was started and **not completed**. This is what the analysis showed.

**Set-up.** Fix the sizes $(k,c,j)$ that dominate $E[Y_n]$ and count configurations $\omega=(S,C,P)$ of these sizes that satisfy the conditions of Lemma 1 exactly (so that $\omega$ is determined by $S$). Let $W$ be their number. One has to show $\sum_{\omega,\omega'}P(\omega\text{ and }\omega'\text{ both occur})\le(1+o(1))\,E[W]^{2}$.

**Disjoint pairs are no problem.** If the six sets of $\omega$ and $\omega'$ are pairwise disjoint, the two events are independent except for the $O(L^{2})$ arrows between $C$ and the sets of $\omega'$ and between $C'$ and the sets of $\omega$. On these, one event asks each row and the other each column to contain an arrow, and the column conditions hold with probability $1-O(L^{2}/n)$ anyway. So such pairs contribute at most $(1+O(L^{2}/n))E[W]^{2}$. This part is elementary.

**Pairs with a small overlap are no problem either.** Each shared point costs a factor of about $L^{2}/n$ in the number of pairs. As long as no two of the six sets share almost all their points, the gain from shared constraints is at most a small power of $n$ per shared point.

**The difficulty is the pairs with a large overlap.** There the crude bounds fail, for two reasons that both come from the structure in Lemma 1.

- If $S'=S$, then $C'=C$ and $P'=P$ are forced. A bound that treats $C'$ and $P'$ as free overestimates the contribution by a positive power of $n$ (about $n^{0.44}$ for $p=\tfrac12$), enough to spoil the estimate. The proof has to use that such pairs do not exist.
- The margin is small. $E[W]$ is only about $n^{0.7}$ to $n$, while the three probabilities that make a given independent set suitable multiply to about $n^{-1.44}$. Sharing one of the three global conditions between $\omega$ and $\omega'$ gains a power of $n$ that is comparable to $E[W]$, so each such case needs its exact combinatorial factor.

A complete proof must go through the overlap patterns of two triples of sets (nine intersection sizes) and show that the total contribution of the non-disjoint ones is $o(E[W]^{2})$. We know of no reason why this should fail, but it is a longer and more delicate computation than any proof in these notes, and it should be done with the same care.

## The other two open frames

Frames 221 and 319 are treated in `open-frames.md`, and both are proved present there (221 for $p<1-1/e$). So frame 215 is not typical of the three: it is the one where existence is hardest to see and hardest to prove.

**The shortcut that worked for frame 221 does not work here.** For 221 one counts independent sets of a slightly smaller size, for which everything they force is typical; a given set then works with probability near $1$, and no overlap analysis is needed. For frame 215 there is no such regime. The set $C$ has to receive an arrow from every point, which typically needs more than $L$ points, and it has to leave at least about $L$ points that receive no arrow from it, which needs fewer than $L-\log_{1/q}L$ points. So every suitable set pays for an event of probability $n^{-c}$, the expected number of suitable sets is correspondingly small, and the second moment has to be computed in earnest.

## Reproducing

```sh
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.Frame215Search 256 2000 1 count   # n, trials, seed; "count" also counts suitable sets
python3 ../thesis/scripts/frame215_expected.py                                 # E[Y_n] for n = 2^5 ... 2^100
```

The run for $n=1024$ with 1500 frames takes about ten minutes.
