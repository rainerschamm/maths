# The open five-point frames, and the eleven with a cycle of missing arrows

*Written in November 2026 as a follow-up to `seed-lemma.md` and `critical-frames-proof.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else. This note is a survey: it contains one proved result (by reference), exact computations, and observations. It says which is which.*

After the seed theorems, 79 of the 3044 five-point classes were open. Eleven of them have the following shape: no non-central point misses two others, but the "misses" relation has a cycle. They looked like candidates for the critical-cycle theorem of `critical-frames-proof.md`. This note records what happened when that was tried.

**Outcome.**

- The critical-cycle theorem applies to **none** of the eleven as it stands: its hypotheses fail for every one of them. Each has a point with a host, and the cycle is not sent arrows by all the other points.
- Looking at them led to a stronger form of the sparse-frame theorem (Theorem 2 of `sparse-frames-proof.md`). It proves **two** of the eleven absent, and **seven** other open five-point frames. **70 classes are now open.**
- For one more of the eleven (15799) the expected number of partitions was computed exactly up to $n=2^{263}$. It tends to $0$ like $0.1/(\log_2n)^{2}$, so that frame is very probably absent. A proof along the lines of the $K_9$ proof looks feasible but is not written.
- Four of the eleven have fast-growing first-moment sums and are more likely present than absent. The remaining four are unclear at the sizes that can be computed.

## The eleven frames

"$c{>}t$" means that $c$ has no arrow to $t$; "$(t)$" that $t$ has no loop. The sums are $\log_{10}$ of the first-moment sum at $p=\tfrac12$ (`FullSum`).

| Code | Missing arrows | Points with a host | $n=20$ | $40$ | $80$ | $160$ | Status |
|---|---|---|---|---|---|---|---|
| 14173 | 1>2 (2) 2>4 3>4 4>3 (4) | $y_2$ | $-2.6$ | $-3.2$ | $-4.6$ | $-6.4$ | **proved absent** (Theorem 2 with $Y'=\{y_3,y_4\}$) |
| 14205 | 1>2 2>4 3>4 4>3 (4) | $y_2$ | $-1.3$ | $-1.2$ | $-2.0$ | $-3.0$ | **proved absent** (Theorem 2 with $Y'=\{y_3,y_4\}$) |
| 15799 | 1>4 2>3 3>2 4>3 (4) | $y_4$ | $-2.2$ | $-1.9$ | $-2.0$ | $-2.2$ | very probably absent, see below |
| 14715 | 1>3 2>4 3>2 (3) 4>3 (4) | $y_3$ | $-2.1$ | $-1.9$ | $-1.9$ | $-2.0$ | unclear |
| 15739 | 1>3 2>4 3>2 4>3 (4) | $y_3$ | $-2.0$ | $-1.7$ | $-1.7$ | $-1.8$ | unclear |
| 15741 | 1>2 2>4 3>2 4>3 (4) | $y_2$ | $-1.9$ | $-1.4$ | $-1.1$ | $-1.0$ | unclear, slowly rising |
| 46973 | 1>2 2>4 3>4 4>3 | $y_2$ | $-1.1$ | $-0.5$ | $0.0$ | $0.6$ | unclear, slowly rising |
| 14203 | 1>3 2>4 3>4 4>3 (4) | $y_3,y_4$ | $-0.3$ | $1.4$ | $2.9$ | $4.9$ | growing fast |
| 15735 | 1>4 2>4 3>2 4>3 (4) | $y_4$ | $-0.5$ | $1.1$ | $2.8$ | $4.8$ | growing fast |
| 46971 | 1>3 2>4 3>4 4>3 | $y_3,y_4$ | $0.1$ | $2.0$ | $3.8$ | $5.8$ | growing fast |
| 48503 | 1>4 2>4 3>2 4>3 | $y_4$ | $-0.5$ | $1.2$ | $2.9$ | $4.9$ | growing fast |

The lesson of frames 215 and 319 applies: a growing sum does not mean present, and a flat sum at $n\le160$ says little about the limit. The last eight rows are therefore open, with a tendency noted.

## Frames 14173 and 14205: absent

In both, $y_3$ and $y_4$ have no arrows between them and $y_4$ has no loop, which makes three absent arrows among two points; and neither $y_3$ nor $y_4$ has a host. Theorem 2 of `sparse-frames-proof.md` applies with $Y'=\{y_3,y_4\}$: both clusters must have about $\log_{1/q}n$ points, and two such sets with no arrows between them, one of them independent, almost surely do not exist.

The seven other frames that Theorem 2 settles have the codes 6583, 13117, 13659, 13661, 13693, 14141 and 15165. They belong to the group in which some point misses two others.

## Frame 15799: the expected number tends to 0

Frame 15799 has the missing arrows $y_1\not\to y_4$, $y_2\not\to y_3$, $y_3\not\to y_2$, $y_4\not\to y_3$ and no loop at $y_4$. By Lemma 1 of `seed-lemma.md`,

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

So $E_n\approx0.1/(\log_2n)^{2}$ at its largest, and frame 15799 is very probably absent.

**Why $(\log n)^{-2}$.** The pair $(P_2,P_3)$ contributes the $K_9$ term, of order $1/\log n$. The set $P_4$ has to be small, since it is independent, yet every one of the roughly $2\log_2n$ points of $P_2\cup P_3$ must send an arrow into it. For $j$ points this costs $(1-q^{j})^{2L}$, and summing the resulting factor over $j$ gives another $1/\log n$.

**What a proof needs.** The method of `pattern-9-frame-proof.md` with one more factor: bound the sum over $j$ uniformly, and check that the off-diagonal terms ($k_2\ne k_3$) remain negligible when multiplied by it. This is not done here.

A first, quicker estimate for this frame had suggested that $E_n$ oscillates at constant size, which would have made it a candidate for a frame with no limiting probability. That estimate had left out the factor $(1-q^{j})^{k_2+k_3}$. The exact computation corrected it.

## What is open now

*Superseded by `anchored-frames.md`, which proves 29 of these present and sorts the remaining 40. In particular several frames with a cycle of missing arrows (14203, 15735, 46971, 48503) turned out to be present, not slowly decaying. The table below is the state before that note.*

69 of the 3044 five-point classes (70 before `second-moment-theorem.md`, which settles frame 30207):

| Kind | Number | Remark |
|---|---|---|
| a point misses two or more others | 54 | the difficulty of frame 215: two sets with a common $Z$. Frame 215 and frame 30207 are proved present (`second-moment-theorem.md`). In most of the others one seed does not determine the configuration; frames 29951 and 30191 have exponent $0$ and look critical |
| a cycle of missing arrows, no point missing two | 9 | the last nine rows of the table above |
| a point without a loop has a parent | 5 | a forced set would have to be independent |
| a chain with a root without a loop | 1 | frame 30653, see `seed-lemma.md` |

## Reproducing

```sh
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 5 | head -1          # the counts
java -cp target/classes com.corbalab.thesis.FullSum frame 5 15799 20 40 80 160
python3 ../thesis/scripts/frame15799_expected.py                               # E_n for n = 2^6 ... 2^78
```
