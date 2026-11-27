# The classification in pictures

*Written in November 2026. It is not part of the 2002 thesis and has not been reviewed by anyone else. This note contains no new proofs. It shows the state of the classification of the frames with a central point and up to four other points, and records the patterns that are visible in it.*

A frame with a central point and $m$ other points is determined by the arrows among those $m$ non-central points. It is **absent** if its partitions almost surely do not exist in a random frame (then $\chi_{\mathcal F}$ is almost surely valid), **present** if they almost surely exist, and **open** if neither is proved.

## The figures

- [three-point-frames.svg](three-point-frames.svg): the 16 frames with two non-central points (10 up to relabelling).
- [four-point-frames.svg](four-point-frames.svg): the 104 frames with three non-central points.
- [five-point-frames.svg](five-point-frames.svg): the 3044 frames with four non-central points. This file is large (3.4 MB); open it directly and zoom. Hovering over a frame shows its code.

In the last two figures only the non-central points are drawn, since the central point has all arrows in every frame. The frames are arranged in rows by the number of **missing arrows** among the non-central points (loops included), and inside a row by classification.

![The 104 four-point frames](four-point-frames.svg)

![The 3044 five-point frames](five-point-frames.svg)

The colours:

| Colour | Classification | Where proved |
|---|---|---|
| dark blue | absent: the frame has a kernel | `kernel-proof.md` |
| light blue | absent: it maps onto a smaller absent frame, so its axiom is redundant | `four-point-frames.md`, Lemma 1 |
| purple | absent: sparse-frame theorem | `sparse-frames-proof.md` |
| pink | absent: host merged into the centre | `host-frames-proof.md` |
| ochre | absent: critical cycle | `critical-frames-proof.md` |
| brown | absent: first-moment theorems L1 to L3, M and N | `absent-frames.md`, `remaining-frames.md` |
| green | present: anchor construction | `four-point-frames.md`, Lemma 2 |
| light green | present: seed theorems | `seed-lemma.md` |
| dark teal | present: second-moment theorems (215, 30207 and seven more) | `frame-215.md`, `second-moment-theorem.md`, `eight-frames.md` |
| pale teal | present: anchor with an out-seed (Theorem G) | `anchored-frames.md` |
| lime | present: chain from a seed without a loop (Theorem H) | `anchored-frames.md` |
| orange | open | `remaining-frames.md` |

The purple, pink and ochre frames are the ones that give **new independent axioms**: they are absent and have no smaller absent image.

## The numbers

| Non-central points | 2 | 3 | 4 |
|---|---|---|---|
| frames up to relabelling | 10 | 104 | 3044 |
| absent | 7 | 92 | 2964 |
| present | 3 | 12 | 71 |
| open | 0 | 0 | 9 |
| absent with no smaller absent image | 2 | 22 | 406 |

## Pattern 1: the number of missing arrows

Let $f$ be the number of missing arrows among the $m$ non-central points, out of $m^{2}$ possible.

**Four points** ($m=3$):

| $f$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| absent | 0 | 1 | 4 | 12 | 23 | 24 | 17 | 8 | 2 | 1 |
| present | 1 | 1 | 4 | 5 | 1 | 0 | 0 | 0 | 0 | 0 |

**Five points** ($m=4$):

| $f$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14–16 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| absent | 0 | 1 | 4 | 18 | 67 | 183 | 364 | 513 | 584 | 515 | 373 | 203 | 95 | 32 | 12 |
| present | 1 | 1 | 5 | 14 | 24 | 18 | 7 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| open | 0 | 0 | 0 | 0 | 4 | 2 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

What this shows:

- **Many missing arrows force absence.** With $m=2,3,4$, every frame with at least $3$, $5$, $8$ missing arrows is proved absent. The sparse-frame theorem explains the bulk of this: $m+1$ missing arrows suffice when there is no host.
- **Present frames have fewer missing arrows, but not as few as it first seemed.** The largest $f$ of a frame proved present is $2$, $4$, $7$ for $m=2,3,4$. Before Theorem G of `anchored-frames.md` it was $6$ for $m=4$, and the pattern $2m-2$ suggested itself; frame 5495, with seven missing arrows, ended that.
- **The open frames sit in between**, at $f=4$ to $7$ for $m=4$.

So $f\ge2m-1$ does not force absence: it fails for $m=4$.

## Pattern 2: hosts

A non-central point $c$ is a *host* for $y$ if $c$ has every arrow to and from the non-central points except the arrow $c\to y$ (`sparse-frames-proof.md`). A point *has a host* if some other point is a host for it.

| Points that have a host | absent | present | open |
|---|---|---|---|
| **four points:** none | 85 | 3 | 0 |
| one | 7 | 9 | 0 |
| **five points:** none | 2768 | 7 | 3 |
| one | 195 | 55 | 6 |
| two | 1 | 9 | 0 |

- **Without a host a frame is almost always absent**: 2768 of 2778 at five points. The four present exceptions are the complete frame, two frames of the kind of Theorem B of `seed-lemma.md`, where one cluster receives arrows from everybody, and frame 30207, which is frame 215 with one more point. At four points the three are the complete frame, frame 319 and frame 215.
- **Almost all present and open frames have a host.** A host is what allows a cluster to be small, and every construction of a partition so far uses a small cluster.

So the presence of a host is the best single indicator. It separates the "easy absent" frames from the rest much more sharply than the number of missing arrows does.

## Pattern 3: loops

| Non-central points without a loop | absent | present | open |
|---|---|---|---|
| **four points:** 0 | 10 | 6 | 0 |
| 1 | 30 | 6 | 0 |
| 2 | 36 | 0 | 0 |
| 3 | 16 | 0 | 0 |
| **five points:** 0 | 187 | 29 | 2 |
| 1 | 710 | 37 | 5 |
| 2 | 1097 | 5 | 2 |
| 3 | 752 | 0 | 0 |
| 4 | 218 | 0 | 0 |

- **With enough points without a loop, every frame is absent**: two or more for $m=2$ and $m=3$, three or more for $m=4$. A cluster of a point without a loop is an independent set, which can have at most about $\log_{1/q}n$ points, and the frames cannot accommodate that many small clusters.
- Present frames have at most one point without a loop, with five exceptions at five points (three from Theorem I of `eight-frames.md`, where one of the two is a single-point anchor, and frame 15831).

## What the patterns suggest

1. **Absence is the rule, and it has a simple cause in most cases**: no host, and more missing arrows than a few logarithmic clusters can pay for. This is the sparse-frame theorem and its subset version.
2. **Presence needs a small cluster and a place for the points that miss it**, that is, a host. All the existence proofs (anchors, seed theorems) build on this.
3. **The open cases are mostly frames with a host in which the small cluster is still constrained from two sides.** In the language of `seed-lemma.md`, some cluster must lie in $Z(P_t)\cap Z(P_{t'})$. Frame 215, the last four-point frame to be settled, is of this kind (although it has no host), and its proof in `frame-215.md` is the model for them.

None of the three patterns is a theorem as stated. They are observations on the frames with at most five points.

## A second caution: four open frames may have no limit at all

For frames 13111, 14139, 15159 and 30077 the probability of a partition tends to $0$ along almost all sizes, but the expected number of configurations grows like $\sqrt{\log n}$ along the others (Theorem O of `remaining-frames.md`). They are drawn as open. If the probability does not tend to $0$ at those sizes, "absent or present" is not a complete list of possibilities even for $p=\tfrac12$.

## A caution: all of this is for $p=\tfrac12$

The classification above is for $p=\tfrac12$. Most of the proofs hold for every $p$, but not all of the answers do: by `second-moment-theorem.md`, frames 215 and 30207 are present for $p<0.7485$, have no limiting probability for $0.7486<p<0.9509$, and are probably absent beyond. Frame 221 is present for $p<0.9313$ and has no limiting probability beyond. So the picture, and with it the set of axioms, can change with $p$.

## Reproducing

```sh
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 4 all > /tmp/classes4.txt
java -cp target/classes com.corbalab.thesis.CentralFrames 5 all > /tmp/classes5.txt
cd .. && python3 thesis/scripts/frames_overview_svg.py 4 /tmp/classes4.txt thesis/four-point-frames.svg
python3 thesis/scripts/frames_overview_svg.py 5 /tmp/classes5.txt thesis/five-point-frames.svg
```
