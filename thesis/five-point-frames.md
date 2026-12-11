# Five-point frames

*Written in November 2026. It is not part of the 2002 thesis and has not been reviewed by anyone else. This is the third of three documents that follow the work through the frame sizes, after [three-point-frames.md](three-point-frames.md) and [four-point-frames.md](four-point-frames.md). Statements are numbered globally and each has its own file, with its proof, in [statements/](statements/README.md).*

## Setting

A five-point frame with central point $x$ has four non-central points $y_1,\dots,y_4$ and sixteen possible arrows among them. That gives $2^{16}$ frames in **3044 classes** up to relabelling. `CentralFrames` encodes a frame as an integer: bit $4(i-1)+(j-1)$ is the arrow $y_i\to y_j$, and a class is named by its smallest code. "13 24" stands for the arrows $y_1\to y_3$ and $y_2\to y_4$. Where a list of arrows is called *absent* or *missing*, it lists the arrows that the frame does not have.

## The answer

For $p=\tfrac12$: **2966 classes are absent, 74 are present and 4 are oscillating. None is open.** The categories are defined in [classification.md](classification.md).

| Rule | Status in the classifier | Classes | Statement |
|---|---|---|---|
| the frame has a kernel | KERNEL (absent) | 1238 | [Theorem 3](statements/003-frames-with-kernel.md) |
| it maps onto a smaller absent frame | TRANSFER (absent, redundant axiom) | 1320 | [Lemma 9](statements/009-transfer-down.md) |
| sparse-frame theorem, with its subset version | SPARSE (absent) | 370 | [Theorem 17](statements/017-sparse-frames.md), [Theorem 50](statements/050-sparse-subset.md) |
| a merged host | MERGED (absent) | 11 | [Theorem 25](statements/025-merged-hosts.md) |
| a critical cycle | CYCLE (absent) | 4 | [Theorem 27](statements/027-critical-cycles.md) |
| first-moment theorems for a small sub-configuration | CUTOFF (absent) | 23 | [Theorem 66](statements/066-cut-off-piece.md), [Theorem 67](statements/067-cut-off-cluster.md), [Theorem 68](statements/068-two-seeds-one-class.md), [Theorem 69](statements/069-isolated-pair.md), [Theorem 70](statements/070-cut-off-chain.md), [Theorem 75](statements/075-isolated-pair-independent-exception.md), [Theorem 76](statements/076-class-feeding-two-clusters.md) |
| anchor construction | ANCHOR (present) | 21 | [Lemma 10](statements/010-anchor-construction.md) |
| seed theorems, and frame 40703 | SEED (present) | 11 | [Theorem 39](statements/039-in-seeds.md), [Theorem 41](statements/041-out-seed.md), [Theorem 42](statements/042-forests.md), [Theorem 44](statements/044-precise-link.md), [Theorem 61](statements/061-frame-40703-present.md) |
| second-moment theorems | MOMENT (present) | 11 | [Theorem 52](statements/052-type-e.md), [Theorem 62](statements/062-frames-30639-16239-present.md), [Theorem 64](statements/064-anchor-with-seed.md), [Theorem 77](statements/077-frame-30191-present.md), [Theorem 79](statements/079-mutual-pair-frames-present.md) |
| an anchor with an out-seed | ANCHORED (present) | 26 | [Theorem 58](statements/058-anchored-out-seed.md) |
| chains from a seed without a loop | CHAIN (present) | 5 | [Theorem 59](statements/059-chains.md) |
| absent at almost all sizes, present at the others | OSCILLATING | 4 | [Theorem 71](statements/071-almost-absent.md), [Theorem 73](statements/073-present-at-exceptional-sizes.md) |

The 408 classes with status SPARSE, MERGED, CYCLE or CUTOFF have no smaller absent image, so by [Corollary 12](statements/012-minimal-absent-frames.md) their formulae are independent axioms.

![The 3044 five-point frames](five-point-frames.svg)

(The figure is large; open it directly and zoom.)

## What carried over from four points

The kernel theorem, transfer, the sparse-frame theorem, merged hosts, critical cycles, the anchor construction and the seed theorems are stated for frames of any size. Applied to five points they left 79 classes open.

**The sparse-frame theorem for a subset.** Eleven of the 79 have a cycle among their missing arrows and looked like candidates for the critical-cycle theorem [Theorem 27](statements/027-critical-cycles.md). Its hypotheses fail for all eleven. Looking at them gave something else:

- [Theorem 50](statements/050-sparse-subset.md): the sparse-frame theorem holds for any set of points without hosts that has more missing arrows among its points than points. The frame may then have hosts elsewhere.

It settles nine frames: 14173 and 14205 among the eleven, and 6583, 13117, 13659, 13661, 13693, 14141 and 15165. That left 70.

## An exponent decides, and it depends on $p$

Frame 30207 is frame 215 with one more point that has all arrows. Stating the proof of [Theorem 45](statements/045-frame-215-present.md) for this family and for every $p$ showed that the answer changes with $p$.

- [Lemma 51](statements/051-type-e-suitable.md): for a frame of *type E* (frame 215 with any number of further points that have all arrows), a partition gives a suitable independent set, as for frame 215.
- [Theorem 52](statements/052-type-e.md): the expected number of suitable sets is $e^{L\Psi(n)}$ up to lower-order factors, where the exponent $\Psi$ depends on $q$ and on the *position* of $n$, a number in $[0,1)$ that records how the integers near $\log_{1/q}n$ sit relative to $n$. Where $\Psi$ stays positive the frame has a partition with probability tending to $1$; where it stays negative, with probability tending to $0$.
- [Corollary 53](statements/053-type-e-present.md): present for $q>0.2515$, in particular for $p=\tfrac12$. [Corollary 54](statements/054-type-e-oscillating.md): for $0.0491<q<0.2514$ the probability has no limit.

The same was then done for frame 221 and for the seed theorem it comes from:

- [Theorem 55](statements/055-frame-221-every-p.md) and [Corollary 56](statements/056-frame-221-ranges.md): frame 221 is present for $q>0.0687$, well beyond the range $q>1/e$ of [Theorem 32](statements/032-frame-221-present.md), and has no limiting probability for smaller $q$.
- [Theorem 57](statements/057-in-seeds-every-p.md): the same for all frames of [Theorem 39](statements/039-in-seeds.md) that carried the condition $q>1/e$ (at five points: 30651 and 30655).

What this showed:

- **Whether a frame is present can depend on $p$.** All earlier results in this repository are either proved for every $p$ or carry a restriction on $p$ that looked like a limitation of the proof (frame 221: $p<1-1/e$). For frames of type E the restriction is real. For frame 221 it is partly real: [Theorem 55](statements/055-frame-221-every-p.md) shows that frame 221 is present for all $p<0.9313$, well beyond $1-1/e\approx0.632$, and has no limiting probability for larger $p$.
- **A formula $\chi_{\mathcal F}$ need not have an asymptotic probability.** For $0.75<p<0.95$, $\chi_{215}$ is valid in almost all frames of some sizes and almost none of others. The cause is arithmetic: the partition needs three sets whose sizes are integers near $\log_{1/q}n$ and hit certain targets within a bounded factor, and for small $q$ a step of one point changes those targets by the large factor $1/q$.
- **For $p=\tfrac12$ nothing changes.** The set of almost surely valid formulae at $p=\tfrac12$ is not affected, and the classification in `classification.md` is for $p=\tfrac12$.
- **The proof gives a budget.** An independent seed with its class contributes at most $2\ln2$ to the exponent, and each further cluster whose size must be exact up to $O(1)$ costs at least $\ln2$.

A frame whose probability has no limit is called **oscillating** in [classification.md](classification.md).

## Presence by constructions with an anchor

Most of the remaining frames have a point with a host. Such a point can be realised as a single point $v$, an *anchor*. The other clusters then have to lie on prescribed sides of $v$: among the points that send an arrow to $v$ or among those that do not, and similarly for arrows from $v$.

- [Theorem 58](statements/058-anchored-out-seed.md): if a point has a host and the rest of the frame is an out-seed frame ([Theorem 41](statements/041-out-seed.md)), the frame is present, for every $p$ and whatever the other arrows of that point are. The out-seed is built on the prescribed side. This settles **26** frames, among them one with seven missing arrows (5495).
- [Theorem 59](statements/059-chains.md): frames 16253, 30203, 30653, 30139 and 15831 are present for $p=\tfrac12$. (For 15831 the proof is written out in full in [Theorem 125](statements/125-frame-15831-second-moment.md).) In each, a seed $S$ without a loop determines the partition, and once its class $Z(S)\setminus S$ has a prescribed size everything else is typical. The five frames use classes of different sizes: about $\log_2n$ points, about $0.45\log_2n$, and in 15831 a further forced cluster of about $2\log_2\log_2n$ points that has to be independent.

## Eight frames by three further arguments

- [Theorem 61](statements/061-frame-40703-present.md): frame 40703 is present, for every $p$. The out-seed construction is applied twice, which needs [Lemma 60](statements/060-covering-by-subset.md): a set that receives an arrow from everybody, but is thinner than typical, can be found inside a set of only $O(\log n)$ points.
- [Theorem 62](statements/062-frames-30639-16239-present.md): frames 30639 and 16239 are present for $p=\tfrac12$, by the second moment of frame 215. The estimate for two configurations that share few points takes a simpler and more general form here, [Lemma 63](statements/063-determined-few-common.md): the points that pay for a coincidence and the points that gain from it are always different.
- [Theorem 64](statements/064-anchor-with-seed.md): five frames (15163, 15227, 16187, 30167, 30205) with an anchor *and* a seed without a loop are present for $p=\tfrac12$, by a second moment over pairs (anchor, seed).

## Absence by counting a small sub-configuration

The absence proofs at five points all have the same form: find a few sets that every partition must contain, and bound their expected number. No assumption is made about the sizes of the clusters. The tool is [Lemma 65](statements/065-weighted-independent-sets.md), a bound for sums over independent sets with weights.

All concern a point $s$ without a loop. Its cluster $S$ is independent, and $Z(S)\setminus S$, its *class*, is the union of the clusters of the other points that have no arrow to $s$.

- [Theorem 66](statements/066-cut-off-piece.md): absent if a piece of the class is cut off from the rest of it (7 frames).
- [Theorem 67](statements/067-cut-off-cluster.md): absent if the class is cut off from a large cluster that also receives nothing from $S$ (3 frames).
- [Theorem 68](statements/068-two-seeds-one-class.md): absent if two such seeds have the same class (frame 30171; every $p$).
- [Theorem 69](statements/069-isolated-pair.md): absent if two clusters with loops and no arrows between them share an exception that is cut off from them twice (4 frames; every $p$; probability about $n^{-0.8}$).
- [Theorem 70](statements/070-cut-off-chain.md): absent if the frame has a chain $S$, $C=Z(S)\setminus S$, $Y=Z(C)$ and $Y$ is cut off from $S$ or from $C$ (6 frames; probability at most $3/\log_2n$).

- [Theorem 75](statements/075-isolated-pair-independent-exception.md): absent if two clusters without arrows between them have a common exception that is cut off from one of them, is independent, and receives arrows from both (frame 15799; every $p$; probability $O(L^{-1-\eta})$). The proof is that of $K_9$ in [Theorem 7](statements/007-k9-absent.md) with one more factor inside the sum.
- [Theorem 76](statements/076-class-feeding-two-clusters.md): absent if the class $C$ of a seed without a loop receives an arrow from every point and two further clusters both consist of points that receive no arrow from $C$ (frame 29951; probability at most $300/\log_2n$, in fact of order $L^{-3/2}$).

The frames of [Theorem 70](statements/070-cut-off-chain.md), [Theorem 75](statements/075-isolated-pair-independent-exception.md) and [Theorem 76](statements/076-class-feeding-two-clusters.md) are absent only just, like $K_9$: the exponent of the count is $0$ and a power of $\log n$ decides. For Theorem 70 the exact expected number is about $0.2/\log_2n$.

**The exact count for frame 15799.** Frame 15799 has the missing arrows $y_1\not\to y_4$, $y_2\not\to y_3$, $y_3\not\to y_2$, $y_4\not\to y_3$ and no loop at $y_4$. By [Lemma 38](statements/038-set-equations.md),

$$
Z(P_2)=P_3,\qquad Z(P_3)=P_2\cup P_4,\qquad Z(P_4)=P_1\cup P_4,\qquad Z(P_1)=\emptyset .
$$

So $P_2$ and $P_3$ have no arrows between them, as the two clusters of $K_9$ do; $P_4$ is an independent set; and $P_1$ is determined by $P_4$. A partition is determined by the triple $(P_2,P_3,P_4)$, and for sets of sizes $k_2,k_3,j$ the conditions that involve only these three sets hold with probability

$$
q^{2k_2k_3+j^{2}+jk_3}\,(1-q^{k_3})^{n-k_2-j}\,(1-q^{k_2})^{n-k_3}\,(1-q^{j})^{k_2+k_3}.
$$

The factors are: no arrows between $P_2$ and $P_3$; $P_4$ independent and without arrows into $P_3$; every other point sends an arrow into $P_3$; every point outside $P_3$ sends an arrow into $P_2$; every point of $P_2\cup P_3$ sends an arrow into $P_4$. Summing over all triples gives an upper bound $E_n$ for the probability of a partition.

**Computed values** (`scripts/frame15799_expected.py`, $p=\tfrac12$):

- $E_n$ agrees with the full first-moment sum from `HybridSum` to four decimals at $n=10^{3},10^{4},10^{5}$ ($\log_{10}$: $-2.595$, $-3.027$, $-3.364$). So the other conditions of a partition cost nothing.
- $E_n$ has peaks where $n\approx k\,2^{k}$ for an integer $k$, as the kernel and $K_9$ counts do. At the peaks:

  | $\log_2n$ | $10$ | $19.1$ | $36$ | $69$ | $134$ | $263$ |
  |---|---|---|---|---|---|---|
  | $E_n$ | $2.5\times10^{-3}$ | $3.7\times10^{-4}$ | $8.0\times10^{-5}$ | $2.0\times10^{-5}$ | $5.4\times10^{-6}$ | $1.5\times10^{-6}$ |
  | $E_n\cdot(\log_2n)^{2}$ | $0.25$ | $0.14$ | $0.10$ | $0.10$ | $0.10$ | $0.10$ |

  Between the peaks $E_n$ is smaller.

So $E_n\approx0.1/(\log_2n)^{2}$ at its largest; [Theorem 75](statements/075-isolated-pair-independent-exception.md) proves $O(L^{-1.04})$.

**Why $(\log n)^{-2}$.** The pair $(P_2,P_3)$ contributes the $K_9$ term, of order $1/\log n$. The set $P_4$ has to be small, since it is independent, yet every one of the roughly $2\log_2n$ points of $P_2\cup P_3$ must send an arrow into it. For $j$ points this costs $(1-q^{j})^{2L}$, and summing the resulting factor over $j$ gives another $1/\log n$.


## Four frames without a limiting probability

- [Theorem 71](statements/071-almost-absent.md): for frames 13111, 14139, 15159 and 30077 the probability of a partition is at most $e^{L\psi(n)}$ up to lower-order factors, where $\psi(n)\le0$ and $\psi(n)=0$ only at one position of $n$. [Corollary 72](statements/072-almost-absent-density.md): so the probability tends to $0$ along a set of sizes of density $1$.
- [Theorem 73](statements/073-present-at-exceptional-sizes.md): at the remaining sizes, where the lattice $\Lambda_n$ has a point within $K/\sqrt L$ of $2$, the probability of a partition tends to $1$. There the expected number of configurations grows like $\sqrt{\log n}$ (it is $4.7$ at $n=2^{640}$): each possible size of the class contributes a number of order $1$, and about $\sqrt L$ sizes are possible. The proof is a second moment in the manner of [Theorem 64](statements/064-anchor-with-seed.md), with no room to spare.
- [Corollary 74](statements/074-oscillating-at-half.md): so these four frames are **oscillating at $p=\tfrac12$**. Their formulae have no asymptotic probability on finite frames with the uniform distribution.

The configuration is the same in all four: a point $s$ without a loop gives an independent set $S$; its class $Z(S)\setminus S$ consists of a cluster $C$ that receives an arrow from every point, and of one further point $v$ that is cut off from $C$ and has a host. The four frames differ in the loop at $v$ and in the arrows from $S$ to $v$.

Until Theorem 73 these frames had the label *almost absent*. The step from Theorem 71 to Theorem 73 is the largest claim of the five-point classification and the one most in need of a second reader.

## Frame 30191: a cluster that has to be chosen

Frame 30191 (absent arrows 21 32 34 44) is frame 215 with one more point $u$ that only the point $t$ of frame 215 misses. As there, $S=P_4$ is independent, $C=Z(S)\setminus S$ receives an arrow from every point, and the cluster $P$ of $t$ consists of points that receive no arrow from $C$ and receives an arrow from every point outside $C$. In addition $P$ must leave about $L$ points that receive no arrow from it, the cluster of $u$. So $P$ cannot be taken as large as possible, as in frame 215; it is a subset of the set $B$ of points that receive no arrow from $C$, and has to be chosen.

- [Theorem 77](statements/077-frame-30191-present.md): frame 30191 is present, for $p=\tfrac12$. The count is of the pairs $(S,P)$ with $|B|$ prescribed as $1.4\,L$. With that size a seed has at most polynomially many candidates $P$, and there are still exponentially many eligible seeds. (At $|B|=2L$, where the expected number of pairs is largest, the count sits on a few seeds with about $n$ sets $P$ each, and a second moment fails.) The second moment has a new range, two configurations with the same seed, and uses [Lemma 78](statements/078-coinciding-arrows-chain.md) for pairs with different seeds: two overlapping configurations share at most $0.92\,L$ forbidden arrows per overlapping point, where $L$ would cancel the cost.

An earlier version of this document estimated the exponent as "about $+0.02$, nothing can be said". That estimate had taken $P$ to be all of $B$.

Like frame 215, the frame is present only for sizes beyond about $2^{80}$; nothing can be simulated.

## The last two frames: a pair of clusters with no arrows between them

Frames 46973 (absent arrows 12 24 34 43) and 40699 (13 31 42 43) have loops at all four points. Both contain two clusters $R$, $Q$ with no arrows between them, as in $K_9$, and a third cluster $T$ that sends nothing into $Q$: so $Z(R)=Q$ and $Z(Q)=R\cup T$. In $K_9$ the corresponding count tends to $0$ like $1/\log n$. Here $Z(Q)$ is divided into $R$ and $T$, which can be done in about $4^{L}=n^{2}$ ways, and that makes the expected number of configurations a power of $n$. ([Theorem 75](statements/075-isolated-pair-independent-exception.md) is the case where the exception set is independent and therefore small; then the frame is absent.)

- [Theorem 79](statements/079-mutual-pair-frames-present.md): both frames are present, for $p=\tfrac12$. There is no independent set to organise the count, as in all earlier second-moment proofs. What takes its place is that the set $R$ determines the whole configuration. Pairs of configurations are of three kinds. If $R'$ shares at most three quarters of its points with $R$ and with $Q$, the forbidden arrows of the two configurations coincide too rarely to matter ([Lemma 80](statements/080-coinciding-arrows-mutual-pair.md)). If $R'$ is almost $R$, or almost $Q$, counting coinciding arrows gives nothing, but then the second configuration is nearly determined by the first, and the few points in which it differs have to be cut off from a fixed set of about $L$ points.

The expected number grows like $e^{1.1L}$ for frame 46973 and like $e^{0.42L}$ for frame 40699 (at the worst sizes). Neither frame can be simulated.

With this, **every five-point frame is classified for $p=\tfrac12$**: 2966 absent, 74 present, 4 oscillating. Statements 73 to 80 were written within a few days and have been checked only by a second AI session. The classification is complete on paper; nobody has reviewed it.

## What five points showed

- **The answer can depend on $p$, and need not exist, not even for $p=\tfrac12$.** See above and [classification.md](classification.md).
- **Being absent has degrees**: $n^{-0.8}$ ([Theorem 69](statements/069-isolated-pair.md)), $1/\log n$ ([Theorem 70](statements/070-cut-off-chain.md)), and "at almost all sizes" ([Theorem 71](statements/071-almost-absent.md)), which turned out not to be absence at all ([Theorem 73](statements/073-present-at-exceptional-sizes.md)).
- **Forced or chosen.** The same single-point cluster costs a factor $1/\log n$ when it is forced ([Theorem 70](statements/070-cut-off-chain.md)) and gains $\sqrt{\log n}$ when it is chosen among about $\log n$ candidates ([Theorem 71](statements/071-almost-absent.md)). When it is not cut off at all it can be larger than one point, and the frame is present ([Theorem 59](statements/059-chains.md)).
- **Clusters come in more sizes than expected**: one point; about $\log\log n$ points; a fraction of $\log n$; about $\log n$; a power of $n$; a constant fraction of $n$.
- **The number of missing arrows is a poor guide.** Frame 5495 has seven missing arrows among four points and is present.
- **Sorting frames by ways of realising them failed.** A heuristic exponent, computed for each open frame in one or two ways of realising it, predicted eight frames present (correctly) and twelve absent (one of them, 30139, is present); and its label "critical" lumped together frames that behave in four different ways. The account is in [HISTORY.md](../HISTORY.md). Only proofs that count a forced sub-configuration, whatever the sizes, are safe.
- **Simulation helps when the construction is explicit** ([Theorem 58](statements/058-anchored-out-seed.md), [Theorem 59](statements/059-chains.md), [Theorem 64](statements/064-anchor-with-seed.md): a partition in nearly every frame with a few hundred points) and not otherwise (frames 215, 16239: a few percent at every size that can be examined).

## Reproducing

```sh
cd java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 5             # the counts
java -cp target/classes com.corbalab.thesis.CentralFrames 5 all         # every class with its status
cd ../thesis/scripts
python3 frame215_exponent.py                 # the exponent of Theorem 52 and exact counts for any q
python3 frame221_exponent.py                 # the same for frame 221
python3 anchored_frames_sim.py 40955         # simulation of the construction of Theorem 58
python3 chain_frames_sim.py 30203            # Theorem 59
python3 anchor_seed_sim.py 30205             # Theorem 64
python3 eight_frames_sizes.py                # expected counts for Theorems 62 and 64
python3 critical_frames_expected.py          # exact counts for Theorems 70 and 71 and for frame 15831
python3 oscillating_frames_sim.py 14139      # Theorem 73: simulation and exact expected numbers
python3 frame15799_expected.py               # frame 15799 (Theorem 75)
python3 frame29951_expected.py               # the bound of Theorem 76
python3 frame30191_expected.py sizes         # Theorem 77: expected numbers with the sizes of the proof
python3 lemma78_check.py                     # Lemma 78: direct tests of the bound
python3 mutual_pair_frames.py                # Theorem 79: expected numbers; Lemma 80: direct test
```
