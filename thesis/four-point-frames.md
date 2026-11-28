# Four-point frames with a central point

*Written in November 2026 as a follow-up to section 3.3.6 of `zeroone.md` and to the 3-point proofs in this folder. It is not part of the 2002 thesis and has not been reviewed by anyone else. The classification relies on the 3-point results, which are also unreviewed drafts.*

## Setting

A 4-point frame with central point $x$ has points $x,y_1,y_2,y_3$. The arrows to and from $x$ are fixed (including the loop at $x$), and the 9 possible arrows among $y_1,y_2,y_3$ are free. That gives $2^9=512$ frames, which fall into **104 classes** up to relabelling $y_1,y_2,y_3$.

In `../java`, `CentralFrames` encodes such a frame as an integer: bit $3(i-1)+(j-1)$ is the arrow $y_i\to y_j$. Each class is listed by its smallest code. In the tables below, a frame is also written by its arrows among the $y$'s: "13 22" means $y_1\to y_3$ and a loop at $y_2$, and nothing else among the $y$'s. For 3-point frames the same encoding gives the "pattern" numbers used so far.

As before, $\mathcal F$-partitions are the preimages of onto p-morphisms $\mathcal G\to\mathcal F$ (Definition 3.31). Random frames have $n$ points, with each of the $n^2$ arrows present independently with probability $p$, and $q=1-p$. The numerics use $p=\tfrac12$.

## Two general lemmas

### Lemma 1 (transfer down)

*If $\mathcal F$ maps p-morphically onto $\mathcal F'$, and $\mathcal F'$-partitions almost surely do not exist, then $\mathcal F$-partitions almost surely do not exist. Moreover $\chi_{\mathcal F'}\models\chi_{\mathcal F}$.*

*Proof.* If $g:\mathcal G\to\mathcal F$ and $h:\mathcal F\to\mathcal F'$ are onto p-morphisms, so is $h\circ g$. So every frame with an $\mathcal F$-partition also has an $\mathcal F'$-partition, and $P(\mathcal F\text{-partition})\le P(\mathcal F'\text{-partition})\to 0$. The second claim is Theorem 3.34. **Q.E.D.**

Two facts make this easy to use.

- **Images stay central.** If $x$ is central in $\mathcal F$ and $h$ is onto, then $h(x)$ is central in $\mathcal F'$ by the forth condition. So only smaller frames *with a central point* need to be checked.
- **The kernel result is a special case.** A frame with a central point has a kernel exactly when it maps onto the 2-point frame $F_2$ (`kernel-proof.md`).

The second half of the lemma matters for the axiomatisation programme. **A frame settled by transfer gives no new axiom**, because its $\chi_{\mathcal F}$ already follows from a smaller frame's formula. Conversely, an absent frame with no smaller absent image gives an axiom that is independent of all the others (Corollary 2 of `frame-20-proof.md`).

### Lemma 2 (anchor construction)

This generalises the construction in `existence-proof.md`.

*Let $\mathcal F$ have central point $x$. Suppose there is a set $S$ of non-central points (possibly empty), with complement $B$ ($x\in B$), such that:*

- *(A1) all arrows among the points of $B$ are present in $\mathcal F$ (loops included);*
- *(A2) for every vector $a\in\{0,1\}^S$ there is a "covering" point $c_a\in B$ with $c_a\to s$ exactly when $a_s=1$, and $s\to c_a$ for every $s\in S$.*

*Then a random frame almost surely has an $\mathcal F$-partition. For $p=\tfrac12$, the probability that it has none is at most*

$$
(1-2^{-r^{2}})^{\lfloor\sqrt n\rfloor}+4^{r}e^{-c n}+n m\,q^{\,n/(4m4^{r})-1}
$$

*for large $n$, where $r=|S|$, $m$ is the number of points of $\mathcal F$, and $c>0$ depends only on $r$. For other $p$ the same proof works with $2^{-1}$ replaced by $\min(p,q)$.*

In words: each anchor $s\in S$ becomes a single point $v_s$. Every other point is sorted by its arrows to and from the anchors. Condition (A2) guarantees that every point fits somewhere.

*Proof.* Reveal the random frame $\mathcal G$ in three stages.

**Stage 1 (choose the anchors).** Let $D$ be the first $r\lfloor\sqrt n\rfloor$ points, split into $\lfloor\sqrt n\rfloor$ blocks of $r$ points. Reveal all arrows inside $D$. Take the first block whose induced subframe matches $\mathcal F$ restricted to $S$ under a fixed bijection, loops included, and call its points $v_s$. Each block matches with probability at least $\min(p,q)^{r^2}$. So this fails with probability at most $(1-\min(p,q)^{r^2})^{\lfloor\sqrt n\rfloor}$, which is the first term for $p=\tfrac12$.

**Stage 2 (sort the other points).** Reveal all arrows between anchors and non-anchors. A non-anchor $w$ has the *type* $(a,b)\in\{0,1\}^S\times\{0,1\}^S$, where $a_s=[w\to v_s]$ and $b_s=[v_s\to w]$. Call $w$ *compatible* with $c\in B$ if $a_s=f(c,s)$ and $b_s\le f(s,c)$ for all $s$. The covering point $c_a$ is compatible with every type whose first part is $a$, so every point has at least one compatible cluster. Put $P_s=\{v_s\}$. Within each type, deal the points outside $D$ round-robin to the compatible clusters, and put the points in $D$ into any compatible cluster.

For points outside $D$, the anchor arrows were not revealed in stage 1. So each such point has each type independently with probability at least $\min(p,q)^{2r}$. By Hoeffding's inequality, outside an event of probability at most $4^re^{-cn}$, every type has at least $n\min(p,q)^{2r}/2$ points outside $D$. Then every $P_c$ ($c\in B$) receives at least $n/(4m4^r)$ points outside $D$ (taking $p=\tfrac12$, for large $n$). It also receives at least one point of each type that is compatible with it.

**Stage 3 (all other arrows).** Every requirement of Definition 3.31 now holds by construction, except "every point of $P_c$ has a successor in $P_{c'}$" for $c,c'\in B$:

- *anchor to anchor:* exact by stage 1;
- *$c\to s$:* $w\in P_c$ has $w\to v_s$ exactly when $f(c,s)=1$, by compatibility;
- *$s\to c$ forbidden:* compatibility gives $b_s=0$, so there is no arrow;
- *$s\to c$ required:* $P_c$ contains a point of type $(f(c,\cdot),e_s)$, which is compatible with $c$. That point receives an arrow from $v_s$.

For the remaining requirement, (A1) says it is required for all $c,c'\in B$. A point $w$ needs an arrow to some $z\in P_{c'}\setminus D$ with $z\ne w$. These arrows join two non-anchors, $z\notin D$ and $z\neq w$, so stages 1 and 2 never revealed them. The clusters depend only on stages 1 and 2. So, conditionally, the arrows are independent and

$$
P(w\text{ has no successor in }P_{c'}\setminus(D\cup\{w\}))\le q^{\,n/(4m4^r)-1}.
$$

A union bound over the $n$ points and $m$ clusters gives the last term. **Q.E.D.**

**Checks against the 3-point case.** For pattern 15, $S=\emptyset$ and (A2) is trivial. For pattern 10, $S=\{y_1\}$: the covering points are $x$ (for $a=1$) and $y_2$ (for $a=0$). Patterns 5, 11 and 13 work the same way. Lemma 2 reproduces exactly the five "present" 3-point frames and none of the others.

## The classification

`CentralFrames` applies the rules in this order:

1. KERNEL: the frame has a kernel.
2. TRANSFER: Lemma 1 with an "absent" smaller frame.
3. BESPOKE: the separate 3-point proofs (patterns 1/8 and 9).
4. SPARSE: the sparse-frame theorem of `sparse-frames-proof.md` (added after the numerics below were done).
5. MERGED: Theorem 5 of `host-frames-proof.md` (also added later).
6. CYCLE: Theorem 1 of `critical-frames-proof.md` (also added later).
7. ANCHOR: Lemma 2.
8. OPEN: everything else.

It recomputes the smaller classifications recursively, so the same program runs for 5-point frames. A unit test checks that no frame is classified "absent" and also satisfies Lemma 2.

| | 2 points | 3 points | 4 points |
|---|---|---|---|
| classes | 2 | 10 | 104 |
| KERNEL (absent) | 1 | 5 | 47 |
| TRANSFER (absent, redundant) | – | – | 23 |
| BESPOKE (absent) | – | 2 | – |
| SPARSE (absent) | – | – | 18 |
| MERGED (absent) | – | – | 2 |
| CYCLE (absent) | – | – | 2 |
| ANCHOR (present) | 1 | 3 | 9 |
| SEED (present) | – | – | 2 |
| MOMENT (present; frame 215) | – | – | 1 |
| OPEN | – | – | **0** |

The 23 TRANSFER frames have no kernel but map onto pattern 1/8 or pattern 9.

Before the sparse-frame theorem, 25 frames were open: the 18 that are now SPARSE, frames 93 and 107 that are now MERGED, frames 311 and 371 that are now CYCLE, frames 221 and 319 that are now proved present (`open-frames.md`), and frame 215, which remains (conjectured present). The next section records the numerics that were done for all 25, and that led to the theorem.

## Numerics for the 25 frames that were open

Two new programs in `../java` compute the first-moment sum $\sum\Psi_{\mathcal F}$ at $p=\tfrac12$:

- `FullSum` evaluates all $\binom{n-1}{3}$ cluster-size combinations in log space (practical to $n\approx 3000$). It records the dominant combination $[k_x,k_1,k_2,k_3]$, which shows which clusters are large.
- `TruncatedSum` is a log-space version of `LargeN`. It keeps the three non-central clusters below $2\log_2 n+20$, which is valid when they are small in the dominant terms, and runs up to $n=10^{100}$.

Frames with identical rows from $n=10^9$ on are grouped; they share the same dominant structure.

**(a) 18 frames: fast decay.** In the dominant terms all three $y$-clusters have logarithmic size (6 or 7 points at $n=1600$), and $\log_{10}E$ falls at least as fast as $-c(\log n)^2$, the same behaviour as pattern 1 ($K_5$).

| Frames (code: arrows) | $n=10^3$ | $10^6$ | $10^{12}$ | $10^{30}$ |
|---|---|---|---|---|
| 20: 13 22 | $-50.4$ | $-272$ | $-1369$ | $-10200$ |
| 21: 11 13 22 · 28: 13 21 22 · 82: 12 22 31 | $-39.2$ | $-208$ | $-1035$ | $-7674$ |
| 98: 12 23 31 | $-39.9$ | $-212$ | $-1041$ | $-7697$ |
| 73: 11 21 31 | $-36.7$ | $-202$ | $-1022$ | $-7636$ |
| 113: 11 22 23 31 | $-28.5$ | $-145$ | $-702$ | $-5149$ |
| 99: 11 12 23 31 · 105: 11 21 23 31 | $-26.7$ | $-142$ | $-694$ | $-5132$ |
| 29: 11 13 21 22 · 83: 11 12 22 31 · 89: 11 21 22 31 | $-25.9$ | $-138$ | $-689$ | $-5110$ |
| 214: 12 13 22 31 32 · 285: 11 13 21 22 33 · 309: 11 13 22 23 33 | $-15.6$ | $-74.6$ | $-357$ | $-2585$ |
| 115: 11 12 22 23 31 · 121: 11 21 22 23 31 · 211: 11 12 22 31 32 | $-14.2$ | $-72.0$ | $-349$ | $-2568$ |

Values are $\log_{10}$ of the first-moment sum. The 3-frame groups agree to all printed digits only from about $n=10^9$; at $n=10^3$ they differ in the first decimal, and the value shown is for the first frame listed.

**All 18 are now proved absent** by the sparse-frame theorem in `sparse-frames-proof.md`. (Frame 20 was first proved in `frame-20-proof.md` and frame 98, the directed 3-cycle $C_3$, in `cycle-frames-proof.md`.) They are minimal absent frames, so by Corollary 2 of `frame-20-proof.md` each $\chi_{\mathcal F}$ is a **new axiom**, independent of $ML^r$ and of the formulae of all frames that are not its images. Four of them (20, 21, 28, 29) have no smaller central image at all.

**(b) 2 frames: slow, kernel-like decay.** Both are now **proved absent** in `critical-frames-proof.md`, with rate $(\log n)^{-3/2}$. Frames 311 (11 12 13 22 23 33) and 371 (11 12 22 23 31 33) give identical values: $\log_{10}E = -2.15,\ -2.98,\ -4.24,\ -3.83,\ -4.57,\ -6.72,\ -7.08$ at $n=10^3, 10^6, 10^{12}, 10^{18}, 10^{30}, 10^{50}, 10^{100}$. All clusters are small. The non-monotone values are the same oscillation as for patterns 6 and 9, so a proof would need the Poisson technique of `pattern-6-frame-proof.md`.

**(c) 2 frames with a big cluster and a singleton or small set: both decay.** Both are now **proved absent** in `host-frames-proof.md`; the heuristics below are what that proof makes rigorous. In frames 93 (11 13 21 22 31) and 107 (11 12 21 23 31), the dominant terms have $x$ and $y_1$ of linear size, so neither `TruncatedSum` (all $y$-clusters small) nor `FullSum` (too slow beyond $n\approx 3000$) is enough. `HybridSum` lets clusters $0$ and $y_1$ take all sizes and enumerates $y_2,y_3$ up to $2\log_2 n+20$. The sum over $k_1$ is exact for the 2000 values at each end and uses the trapezoid rule around the single interior peak, since the terms are log-concave in $k_1$. It reproduces `FullSum` to 4 decimals at $n=300$ to $4500$ and is reliable to about $n=10^{13}$ in double precision.

| $\log_{10}n$ | 3.5 | 4 | 5 | 6 | 8 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|
| frame 93 | $-2.73$ | $-3.17$ | $-4.06$ | $-4.93$ | $-6.65$ | $-8.80$ | $-10.07$ | $-10.78$ | $-11.38$ |
| frame 107 | $-1.298$ | $-1.414$ | $-1.557$ | $-1.636$ | $-1.603$ | $-1.865$ | $-2.307$ | $-2.292$ | $-1.905$ |
| model $M(n)$ for 107 | $-1.298$ | $-1.414$ | $-1.557$ | $-1.636$ | $-1.603$ | $-1.865$ | $-2.307$ | $-2.292$ | $-1.906$ |

*Frame 93* falls by about $0.9$ per decade, so $E\approx n^{-0.9}$. That fits the count: a looped singleton $v$ for $y_2$ ($n$ choices), $x$ = the predecessors of $v$, $y_1$ = the rest, and a kernel-like $y_3$-cluster $T$ of size $k\approx\log_2 n$ with no arrows to or from $v$ (cost $4^{-k}\approx n^{-2}$ up to logarithms). So $E\approx n\cdot 4^{-k}\cdot\pi(k;u_k)$, which is about $(\log n)^2/n$. **Very likely tends to $0$.**

*Frame 107* does not decay like a power of $n$. It oscillates, slowly drifting down, like the kernel count itself. A first heuristic ($n^{-0.415}$, assuming a fixed pair for $y_3$) was wrong: the dominant $y_3$-cluster grows with $n$ (2 points up to $n\approx10^5$, then 3, then 4 from $n\approx10^{12}$). The correct structure is **a kernel inside a kernel**:

- $U$ = the $y_2$-cluster, of size $k\approx\log_2 n$, is a kernel of $\mathcal G$ minus $W$. It is independent, and every point of $x\cup y_1$ has an arrow into it.
- $W$ = the $y_3$-cluster, of size $w\approx\log_2\log_2 n$, is a kernel of $\mathcal G[U\cup W]$. It is independent, every point of $U$ has an arrow into $W$, and $W$ has no arrows into $U$.
- $y_1$ = the points outside $U\cup W$ with no arrow into $W$, and $x$ = the rest.

Counting exactly these configurations gives, with $u_k=n2^{-k}$ and $\pi(k;u)=u^ke^{-u}/k!$,

$$
M(n)=\sum_{k}\pi(k;u_k)\;\sum_{w}\frac{(u_k2^{-w})^{w}\,(1-2^{-w})^{k}}{w!} .
$$

The first factor is the kernel term from `kernel-proof.md`. The inner sum is a second Poisson-type sum one scale down, at "size" $u_k\approx\log n$ instead of $n$. As the table shows, $M(n)$ agrees with the full expectation to 4 decimals. The inner sum stays between $0.1$ and $0.5$ for all $n$ checked, so

$$
E[X^n_{107}]\approx M(n)\le C\sum_k\pi(k;u_k)=O\!\left(\frac{1}{\sqrt{\log n}}\right)\longrightarrow 0
$$

by the lemma of `pattern-6-frame-proof.md`. The model alone continues the oscillation: $\log_{10}M=-3.20$, $-2.04$, $-3.26$ at $n=10^{20}$, $10^{30}$, $10^{50}$. **So frame 107's partitions almost surely do not exist, and frame 107 is another candidate new axiom.**

To turn this into a proof, two things are needed. First, a rigorous upper bound on the full sum by a constant times $M(n)$ plus negligible terms, which is the usual case analysis. Second, a uniform bound on the inner sum. The inner sum is a sum of Poisson-like terms $\pi(w;t_w)\,e^{t_w-k2^{-w}}$ with $t_w=u_k2^{-w}$, and these are at most $\pi(w;t_w)$ whenever $k\ge u_k$. For $k<u_k$ the kernel factor is already exponentially small.

**(d) 3 frames: growing expectation.** All three turn out to be present or probably present: frames 319 and 221 are proved present (`open-frames.md`); frame 215 is present too, proved for $p=\tfrac12$ by a second-moment argument, although only a few percent of the frames of any size that can be simulated have a partition (`frame-215.md`). The remark below that 319 is plausibly absent was wrong. For frames 215 (11 12 13 22 31 32) and 221 (11 13 21 22 31 32), all clusters are small and $E$ grows roughly like $n^{1.9}$. For frame 319 (11 12 13 21 22 23 33), the dominant terms have two large interchangeable clusters ($y_1$ and $y_2$ have identical arrows), and $E$ grows exponentially.

A growing expectation decides nothing, as patterns 3, 7, 12 and 14 showed. In 319 the growth plainly comes from the $2^{\Theta(n)}$ ways of splitting one set between the interchangeable $y_1$ and $y_2$. Any single partition still needs a small dominating set $T$ for $y_3$ (with loops) that has no arrows into $y_1\cup y_2$. And $y_1\cup y_2$ must be non-empty, so it is the common non-successor set of $T$, which has size only about $n\,2^{-|T|}$. This looks like a kernel-type obstruction, so 319 is plausibly *absent*. 215 and 221 need a closer look.

## Toward a general rule ($m\to m+1$)

What the 4-point case suggests:

1. **Recursion handles most frames, but less of them as $m$ grows.** Lemma 1 settles every frame with an absent image (70 of 104 here), and these give no new axioms. So the work at size $m+1$ is only on frames whose every proper central image is "present" or open. Running `CentralFrames 5` (about a second) gives the 5-point picture:

   | | 3 points | 4 points | 5 points |
   |---|---|---|---|
   | classes | 10 | 104 | 3044 |
   | absent by kernel, transfer or the 3-point proofs | 7 | 70 | 2558 |
   | absent by the sparse-frame theorem (incl. its subset version) | – | 18 | 370 |
   | absent by merging (`host-frames-proof.md`) | – | 2 | 11 |
   | absent by a critical cycle (`critical-frames-proof.md`) | – | 2 | 4 |
   | present by Lemma 2 | 3 | 9 | 21 |
   | present by the seed theorems (`seed-lemma.md`) | – | 2 | 10 |
   | present by the second-moment theorem (`frame-215.md`, `second-moment-theorem.md`) | – | 1 | 1 |
   | present by Theorems G and H (`anchored-frames.md`) | – | – | 29 |
   | present by Theorems I, J, K (`eight-frames.md`) | – | – | 8 |
   | absent by Theorems L1 to L3 (`absent-frames.md`) | – | – | 11 |
   | absent by Theorems M and N; present by Theorem H, fifth frame (`remaining-frames.md`) | – | – | 10; 1 |
   | almost absent (Theorem O) | – | – | 4 |
   | open | 0 | 0 | 5 (0.2%) |

   Before the sparse-frame theorem the open counts were 25 and 1127 (37%). One general statement removed nine tenths of the open cases, which case-by-case proofs could not have done. What is left are frames with a host and the critical frames (see `sparse-frames-proof.md`).
2. **Clusters are small or big.** In every dominant term above, each cluster has either $O(\log n)$ points or a linear number. A forbidden arrow can never join two big clusters, and a big cluster can never lack its loop. In this language, Lemma 2 is the case where every small cluster is a single point and all big clusters are complete among themselves.
3. **A plausible dichotomy to aim for.** Partitions are almost surely present exactly when some "small/big" labelling of the points of $\mathcal F$ is realisable by points definable from finitely many anchors. They are almost surely absent when every labelling forces some small cluster to be a kernel-like set, meaning independent or loopless and dominating a big set, with extra constraints that cost more than the $\binom{n}{k}$ choices gain. Frame 107 shows that the obstruction can be nested: a kernel at scale $n$ containing a kernel at scale $\log n$, which costs a second Poisson factor. Frames 93 and 319 are further test cases: they mix a big cluster, a singleton and a kernel-like cluster.

A rule of this kind would, if true, classify all finite frames with a central point by a finite check on $\mathcal F$, and also characterise which $\chi_{\mathcal F}$ are almost surely valid. Point 3 is a guess, not a theorem. It is also incomplete as stated: Le Bars (LICS 2002) gave a modal formula with no asymptotic probability, so a third case, "no limit", has to be allowed. A frame whose expected number of partitions oscillates at constant order, instead of decaying like the kernel count, would be a candidate.

## Reproducing

```sh
cd ../java
./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 4             # classification
java -cp target/classes com.corbalab.thesis.FullSum open 50 200 800     # all SPARSE/MERGED/CYCLE/ANCHOR/OPEN frames, full sums (minutes)
java -cp target/classes com.corbalab.thesis.FullSum frame 4 93 400 1600
java -cp target/classes com.corbalab.thesis.TruncatedSum 4 20 3 6 12 30 # log10 E for n = 10^3, 10^6, ...
java -cp target/classes com.corbalab.thesis.HybridSum 4 107 1 4 6 8 10 13  # clusters 0 and y1 big
```
