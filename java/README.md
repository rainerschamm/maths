# Zero-One Laws thesis experiments (Java)

These are the numerical experiments written in 2001–2002 for the dissertation *Zero-One Laws and Almost Sure Validities on Finite Structures* (see `../thesis/zeroone.md`, especially sections 3.3.5–3.3.6 and the Appendix). They estimate, for random frames (directed graphs with loops) of size $n$ and edge probability $p = 1/2$, how likely kernels, double kernels and $f$-partitions are, or how many to expect.

The sources were originally stored in `CORBALab/source/com/corbalab/Thesis`. This folder is a Maven version of them.

## Build and run

Requires JDK 21. The Maven wrapper is included, so no separate Maven install is needed.

```sh
./mvnw verify                      # compile + run the JUnit tests
./mvnw test -Dtest=FrameTest       # run a single test class
./mvnw exec:java                   # run GeneralMorphismFrame (default main class)
./mvnw exec:java -Dexec.mainClass=com.corbalab.thesis.KernelFrame
./mvnw exec:java -Dexec.args="50 0 15"   # GeneralMorphismFrame with the thesis appendix settings
```

None of the programs read input, apart from `GeneralMorphismFrame`'s optional arguments. All other parameters are constants in the source, as they were in 2001.

## Programs

| Class | What it computes |
|---|---|
| `Frame` | The random frame (boolean adjacency matrix) used by most programs. Thesis Appendix 5.2. `main` prints a random 3-element frame. |
| `GeneralMorphismFrame` | Expected number of $f$-partitions of a random $n$-frame for each 3-element target frame $f$ (patterns 0–15 = choices of the edges among points 1, 2). It sums over all compositions of $n$ into 3 parts. Thesis Appendix 5.3. Args: `[n] [firstPattern] [lastPattern]`, default `1000 6 6` (the values left in the source); the thesis used `50 0 15`. |
| `SizeCheck` | Same calculation for one pattern (14), printing the partitions that contribute most. |
| `MorphismFrame` | Earlier version of the above with explicit loops for 3 parts, for a random target frame and $n = 6..19$. Also contains `doubleKernelEstimation()` (not called from `main`). |
| `KernelFrame` | Expected number of kernels of the predicted size $m = \lceil \log_{1/q} n - \log_{1/q}\log_{1/q} n \rceil$ for $n = 5$ up to $10^6$ (prints a line for every $n$). |
| `KernelGraph` | Prints that predicted kernel size $m$ for $n = 1000, 2000, \dots, 5000$. |
| `AntiFrame` | Monte Carlo estimate (10,000 random 20-frames) of the probability of a stable set that dominates all points reachable from point 0. |
| `AntiFrameCalc` | Closed-form version of `AntiFrame` for frame sizes 10–1000, compared against the predicted size. |
| `AntiDiGraph` | Monte Carlo estimate (100,000 random 100-frames) of the probability of a dominating stable set of size 1–7. |
| `GeneticAlg` | Toy genetic algorithm that maximises $\cos x - \sin 2x$ on $[0, 2\pi]$. |
| `GeneticDGraph` | Genetic algorithm searching for the kernel size $m$ that maximises the expected number of kernels in a 50-frame. |
| `GeneticFrame` | Genetic algorithm searching for the 3-part partition of a 100-frame that contributes most to the expected number of $f$-partitions (pattern 15). |
| `LargeN` | **Added in 2026, not an original source.** Evaluates the same sum as `GeneralMorphismFrame` in log-space, for $n$ up to about $10^{300}$, for 2- and 3-point frames with a central point. It only enumerates non-central clusters of size up to $\log_2 n + 40$, so it is not valid for the complete frame. `LargeNTest` checks it against `GeneralMorphismFrame` at $n = 50$. Args: `check`, `table`, or `scan <from> <to> <step>` (range of $\log_2 n$). |
| `CentralFrames` | **Added in 2026.** Classifies the m-point frames with a central point (default m = 4) by the rules in `../thesis/four-point-frames.md`: kernel, transfer from an "absent" smaller frame, the separate 3-point proofs, the sparse-frame theorem (`sparse`, see [Theorem 17](../thesis/statements/017-sparse-frames.md)), the merged conditions (`merged`, see [Theorem 25](../thesis/statements/025-merged-hosts.md)), a critical cycle (`criticalCycle`, see [Theorem 27](../thesis/statements/027-critical-cycles.md)), the anchor construction, the seed theorems (`seed`, see `../thesis/four-point-frames.md`), or open. Args: `[m]`, optionally followed by `all` to list every class with its status (the input for the figures in `../thesis/classification.md`). With `open` instead of `all` it lists the classes that are not settled. Classes are enumerated by marking orbits, and the transfer rule goes through the quotients of a frame, so six points (291,968 classes) take a few seconds. Theorem 190 (out-forests with hosts; `hostedOutForest`, `anchoredHostedOutForest`, statuses SEED and ANCHORED) comes after all other rules, so it changes only frames that would be open: none with at most six points, 1,244 seven-point classes. Proposition 192 (`joinOfSchemes`, status JOIN: the absent graph has two components of at least two points each, one part satisfies Theorem 185 or 191, the other does too or is an out-forest) comes last, after the rule of Theorem 191: none with at most six points, 15 seven-point classes. |
| | `CentralFrames.criterion(e, false)` is the first-moment criterion of Theorem 88 (status CRITERION; does not depend on p) and `criterion(e, true)` that of Theorem 90 (status LEAVES; for p = 1/2): a check over all divisions of the points into small and large ones. The flags `pinsAllowed`, `cappedAllowed`, `tiedAllowed` switch off parts of the rule of Theorem 90. |
| `Axioms` | **Added in 2026.** Lists the irredundant axiom frames of a size (absent, with no smaller absent image), by code, with their absent arrows, the classifier status and the statement that proves absence; with `formula`, also the formula of chi_F. Args: `m [formula]`. Output used in `../thesis/axioms.md`. |
| `SampleFrames` | **Added in 2026.** A stratified random sample of the m-point frames with a central point, for sizes at which the classes cannot all be listed: for each number of missing arrows it draws frames at random and classifies them with `CentralFrames.status`. Args: `m [frames per stratum = 300] [seed = 11]`. Six points can be listed in full (`CentralFrames 6`), so this is for seven. |
| | `SampleFrames` works for 7 to 10 points: images with more than six points are classified on the fly by `CentralFrames.status` (cached by matrix), since `classify` lists all classes only up to six points. Ten points with 1,000 frames per stratum takes about an hour. |
| `SevenPointClasses` | **Added in 2026.** All isomorphism classes of the seven-point central frames with given numbers f of missing arrows (`SevenPointClasses f...`), each tested against the 720 relabellings and classified by `CentralFrames.status`; prints the classes that are neither absent nor present and, to standard error, the count of each status. f up to 14 takes about ten minutes; output in `thesis/seven-point-unsettled.txt` and `thesis/seven-point-classes.tsv` (the latter, for all f, from an independent enumerator of a second session). |
| `OnePointExtensions` | **Added in 2026.** One-point extensions of the axiom frames (Theorem 176, Proposition 177): `OnePointExtensions m` looks, for every axiom class of size m (at most 6), for an extension certified to be an axiom frame and lists the classes without one; `OnePointExtensions m code` gives every class of extensions of one frame with its status or its smallest absent image and the statement behind it. Size 6 takes about 30 seconds. |
| `TwoPointExtensions` | **Added in 2026.** Two-point extensions of one frame (Proposition 183): `TwoPointExtensions m code` goes through every labelled extension by two new non-central points (using the swap of the two), counts them by outcome (an absent proper image; a certified axiom frame, i.e. classified absent with every proper image classified present or oscillating; absent with an image the classifier leaves unsettled; or the status of a non-absent frame), and lists the classes without an absent image, with their status, absent arrows, whether they are simple, the outcomes of the two one-point restrictions and, for at most seven points, their proper images. About 25 s for 29951 and 8 minutes for each of 16241663 and 18841591. |
| `AxiomShare` | **Added in 2026.** The share of the axiom frames among uniformly random labelled frames with m points: each frame is classified with `CentralFrames.status` and counted as an axiom frame if it is absent and its status is not KERNEL or TRANSFER. Args: `m samples [seed = 1]`. One line of output with the counts and the statuses. A sample, not a proof; documented for up to ten points (eleven to thirteen run, about 0.1 s, 0.6 s and 3.7 s per frame). Output for 5 to 13 points: `thesis/axiom-share-sample.txt`, summarised in `thesis/axiom-patterns.md`, section 6. `AxiomShareTest` compares it with the exact share at three and four points. |
| `Converses` | **Added in 2026.** Converses of frames (section 3 of `thesis/axiom-patterns.md`; observations, not theorems). `Converses m` (m = 3 to 6 points): the axiom classes by what makes their converse absent, and the classes that are not absent by whether their converse is absent and has an absent collapse image (a restriction to a set $C$ such that every point outside $C$ has arrows to all of $C$). `Converses 7 axioms` and `Converses 7 collapse`: the same two counts for seven points, over the classes that Theorem 102 does not decide (about ten minutes each on all cores). |
| `DeterminedSchemes` | **Added in 2026.** Theorems 184 to 187 (p = 1/2): presence of frames with a determined scheme, with leaf groups, with one chosen cluster, or with one tiny hosted point; a port of `thesis/scripts/thm184_check.py`, `thm186_check.py` and `thm187_check.py` (same scheme search, window search, exact minimum over positions, exact rational LP certificate verified independently of the solver). Used by `CentralFrames.status` as the last rule of all (status MOMENT; it changes only frames that would otherwise be OPEN). `DeterminedSchemes code...` tests seven-point presence codes; `DeterminedSchemes check m` runs the rule on every class with m points and counts the statuses where it applies (none absent or oscillating for m <= 6; about 25 s for m = 6). `theorem191` is Theorem 191 (the same with a pair of points that miss each other as the root; a port of `thm191_check.py`), a separate classifier rule after that of Theorem 190: 37 seven-point classes, none with at most six points. |
| `FirstMoment` | **Added in 2026.** A numerical evaluation of the main terms of the first-moment sum of Theorem 88, for any frame with a central point and p = 1/2: clusters are small (at most 1.3 log2 n + 6 points) or large, small clusters are summed over exactly, every other point must fit some large cluster, and the divisions that Theorem 88 excludes are left out. Not a rigorous bound. Args: `m code [L ...]` for one frame, or `m open [L ...]` for all classes of size m that are not settled (the file `../thesis/six-point-bounds.txt`). System properties: `-Dfirstmoment.uncovered=true` sums only the sets of small clusters that Theorems 88 and 90 leave uncovered, `-Dfirstmoment.masks=true` prints the contribution of each set. See `../thesis/six-point-frames.md`. |
| `Frame215Search` | **Added in 2026.** Decides exactly whether a frame has a partition of the 4-point type 215 by going through its independent sets (see [Lemma 29](../thesis/statements/029-frame-215-determined.md)), and estimates the probability by simulation. Args: `n trials [seed] [count]`. |
| `OpenFrameSearch` | **Added in 2026.** Searches a frame for partitions of the 4-point types 221 (exact, via independent sets) and 319 (via sets that receive an arrow from every point), and simulates; see [Lemma 31](../thesis/statements/031-frame-221-partitions.md) and [Lemma 35](../thesis/statements/035-frame-319-partitions.md). Args: `221 n trials [seed]` or `319 n trials tmax [seed]`. |
| `FullSum` | **Added in 2026.** The sum of $\Psi_F$ over *all* cluster sizes in log space ($\binom{n-1}{m-1}$ terms, practical to n ≈ 3000), with the dominant cluster sizes. Valid for every frame. Args: `open n1 n2 ...` (all open/anchor 4-point frames) or `frame m code n1 n2 ...`. |
| `TruncatedSum` | **Added in 2026.** Log-space `LargeN` for any m, non-central clusters up to $2\log_2 n + 20$, n up to about $10^{300}$. Only valid when those clusters are small in the dominant terms. Args: `m code exp1 exp2 ...` (n = 10^exp). |
| `HybridSum` | **Added in 2026.** Like `TruncatedSum`, but cluster 0 *and* one chosen cluster b take all sizes (exact at both ends, trapezoid around the log-concave peak), for frames with two large clusters. Matches `FullSum` to 4 decimals; reliable to about n = 10^13. Args: `m code b exp1 exp2 ...`. |

Shared code: `Combinatorics` (exact binomial coefficients via `BigInteger`) and `BitVector` (the genetic algorithms' chromosome).

## Changes from the 2001–2002 sources

The calculations are unchanged. The only edits were those needed for a modern build, plus some de-duplication:

- The package is now `com.corbalab.thesis` (was `com.corbalab.Thesis`). Line endings are LF instead of CRLF, and unused imports are removed.
- The `combination` methods, copied identically into nine classes, now live in `Combinatorics`.
- `GeneticAlg`, `GeneticDGraph` and `GeneticFrame` each declared their own top-level `BitVector` and `Farm` classes, so they could not be compiled together. `BitVector` is now a single shared class. Each `Farm` (they differ) is now a static nested class of its program.
- `new Integer(bv).doubleValue()` (removed from modern Java) is now a plain widening conversion. `Frame` is now `public`.
- `GeneralMorphismFrame.main` takes optional arguments, with the original hard-coded values as defaults.
- Three compiler lint warnings are fixed: static members are qualified by type, and `(long)` casts on an `int` became `(int)`. The results are identical.

Known quirks kept as-is:
- Very large expected counts print as `9223372036854775807`, because `Math.round` caps at `Long.MAX_VALUE`.
- `MorphismFrame.main` uses a `while (true) { ... break; }` loop.
- `KernelFrame` prints about a million lines.
