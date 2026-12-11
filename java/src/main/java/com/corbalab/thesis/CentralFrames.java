/**
 * Thesis CentralFrames.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;


import java.util.ArrayList;
import java.util.EnumMap;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;


/**
 * Classifies the finite frames with m points whose point 0 is central, up to relabelling the
 * non-central points 1..m-1. The statements cited by number are in thesis/statements/; the story
 * is told in thesis/three-point-frames.md, four-point-frames.md and five-point-frames.md. The
 * classification is for p = 1/2.
 *
 * <ol>
 *   <li>KERNEL: the frame has a kernel, i.e. maps onto F2 (Theorem 3). Partition absent.
 *   <li>TRANSFER: maps p-morphically onto a smaller central frame whose partition is almost surely
 *       absent (Lemma 9). Partition absent, and chi_F follows from the smaller frame's formula.
 *   <li>BESPOKE: settled absent by a separate first-moment proof (3-point patterns 1/8 and 9:
 *       Theorems 5 and 7).
 *   <li>SPARSE: the sparse-frame theorem applies (Theorem 17), in its original form or, after the
 *       next two rules, in the subset form (Theorem 50). Partition absent.
 *   <li>MERGED: after merging some clusters into the central one, the remaining conditions are
 *       those of the K5 proof, the K9 proof or the nested-kernel theorem (Theorem 25). Absent.
 *   <li>CYCLE: the critical-cycle theorem applies (Theorem 27). Partition absent.
 *   <li>CUTOFF: absent by a first-moment theorem about a small sub-configuration: a seed without
 *       a loop whose class is cut off (Theorems 66 to 68), an isolated pair with a common
 *       exception (Theorem 69), a chain whose last cluster is cut off (Theorem 70), an isolated
 *       pair with an independent exception (Theorem 75), a class that would have to feed two
 *       clusters (Theorem 76).
 *   <li>CRITERION: absent by the first-moment criterion of Theorem 88 (for every p): for every
 *       way of dividing the clusters into small and large ones, the division is impossible, or
 *       the number of choices of the small clusters is outweighed by the arrows that must be
 *       absent (crudely, or sharply by Lemma 87). The rule is placed after the other absence
 *       rules, so the status shows only the frames it alone settles; it holds for most absent
 *       frames.
 *   <li>LEAVES: absent by Theorem 90 (for p = 1/2), the same criterion in which a cluster may hang
 *       on a cycle of absent arrows by a single arrow (leaves, pins, capped and tied leaves;
 *       Lemma 89).
 *   <li>TIE: absent by Theorem 91 (chainTie), Theorem 106 (twoLeafTie), Theorem 111 (seedTie) or Theorem 145 (pairTwoLeafTie), for p = 1/2: for Theorem 91, the criterion of Theorem 90 fails for one set only,
 *       where the cost of a chain equals the gain of a hosted point; the first moment is of the
 *       order of 1 / sqrt(log n).
 *   <li>ANCHOR: the anchor construction applies (Lemma 10). Partition present.
 *   <li>SOURCE: present by Lemma 103 (p = 1/2): a source missed by a single point t, such that
 *       collapsing the source gives frame 5, 215, 30191, 30639, 40699 or 46973 with t in a qualifying
 *       role (a seed, or the cluster Q of Theorem 79).
 *   <li>JOIN: present by Lemma 100 and Lemma 101 (p = 1/2): the absent graph has two components, one
 *       part satisfies condition (X) (frames 5, 215, 46973, 40699) and the other condition (Y)
 *       (frames 5, 11, 215, 221, 46973, 40699).
 *       Also Proposition 192 ({@code joinOfSchemes}, placed after all other rules): (X) and (Y) for a
 *       part with a determined scheme of Theorem 185 or 191, (Y) for an out-forest.
 *   <li>SEED: the seed theorems apply (Theorems 39, 41, 42, 44; they contain the proofs for the
 *       4-point frames 221 and 319), or the frame is 40703 (Theorem 61). Partition present.
 *   <li>MOMENT (includes frame 16119775, Theorem 104, the tree frames of Corollary 105, and, placed last of all rules so that it
 *       changes only frames that would be OPEN, the determined schemes of Theorems 184 to 187, {@link DeterminedSchemes}, and, after all other rules, the images of the
 *       frame F_t of Theorem 208 and of the fifteen other frames of Theorem 210, {@link IndependentSetFrames}, and of the frames F_A, F_C of Theorem 178,
 *       {@link HostedLeafFrames}): present by a second-moment theorem: frame 215 and the frames obtained from it by
 *       adding points that have all arrows (Theorems 45 and 52; for 1 - p > 0.2515, for larger p
 *       these frames oscillate or are absent), frames 30639 and 16239 (Theorem 62), an anchor
 *       with a seed without a loop (Theorem 64), frame 30191 (Theorem 77), frames 46973 and 40699
 *       (Theorem 79), class 24625019 (Theorem 115), class 20905711 (Theorem 117), a mutual pair with typed further points (Theorem 118, mutualPairTyped), class 20446973 (Theorem 119), class 25017853 (Theorem 121, a cycle of three absent arrows), classes 20839933, 20840189, 20840317 (Theorem 123, a triangle).
 *   <li>(SEED and ANCHORED also cover Theorem 85: out-forests, without and with an anchor; and
 *       ANCHORED covers Theorem 86: in-star frames with an anchor.)
 *   <li>ANCHORED: present by Theorem 58: a point with a host serves as a single-point anchor and
 *       the rest of the frame is an out-seed frame (Theorem 41).
 *   <li>CHAIN: present by Theorem 59 (5-point frames 15831, 16253, 30139, 30203, 30653): a seed
 *       without a loop whose class has a prescribed size.
 *       Also Theorems 112 and 114 (seedClass, p = 1/2; placed after the other presence rules): such a seed and
 *       class with further points that differ from complete points only at the class, with at most one
 *       absent arrow from the seed (Theorem 112) or one absent arrow among them (Theorem 114, with Lemma 113).
 *   <li>OSCILLATING also covers Corollary 94 (Theorems 92 and 93): the probability tends to 0 at
 *       almost all sizes and is at least a positive constant at infinitely many; the upper limit
 *       is exactly 1 - e^{-0.0899} = 0.0860 (Theorems 159 and 161, a Poisson limit).
 *   <li>OSCILLATING: Theorems 71 and 73 (Corollary 74; with further points, Theorem 83(b), the 16 such six-point classes): for p = 1/2 the probability of a partition
 *       tends to 0 along a set of sizes of density 1 and to 1 along another infinite set of sizes,
 *       so it has no limit. The 5-point frames 13111, 14139, 15159, 30077. Neither absent nor
 *       present; not used for TRANSFER.
 *   <li>ALMOST_ABSENT: Theorem 71 only (or, placed after all other rules, Theorem 209: the frame realises
 *       the 3-type T_2, {@link CriticalTypes}): the probability of a partition tends to 0 along a set of
 *       sizes of density 1; at the other sizes nothing is known. No frame with at most 5 points
 *       has this status any more (the four that had it are OSCILLATING); it can occur for larger
 *       frames. Not counted as absent, so it is not used for TRANSFER.
 *   <li>OPEN: none of the above.
 * </ol>
 *
 * A frame is encoded as an int: bit b is the arrow (i,j), 1 <= i,j <= m-1, with b = (i-1)(m-1)+(j-1).
 * For m = 3 this is the "pattern" numbering of GeneralMorphismFrame and LargeN.pattern3.
 *
 * Args: [m] (default 4), optionally followed by "all" to list every class with its status.
 */
public class CentralFrames {

  public enum Status {
    KERNEL, TRANSFER, BESPOKE, SPARSE, MERGED, CYCLE, CUTOFF, CRITERION, LEAVES, TIE, ANCHOR, JOIN, SOURCE, SEED, MOMENT, ANCHORED, CHAIN, OSCILLATING,
    ALMOST_ABSENT, OPEN;
    public boolean absent() {
      // a positive list, so that a status added later is not absent by default (the transfer rule uses this)
      return this == KERNEL || this == TRANSFER || this == BESPOKE || this == SPARSE || this == MERGED || this == CYCLE
          || this == CUTOFF || this == CRITERION || this == LEAVES || this == TIE;
    }
  }

  /** Frames settled absent by their own proofs: m = 3, patterns 1 (K5) and 9 (K9). */
  static boolean bespoke(int m, int canon) { return m == 3 && (canon == 1 || canon == 9); }

  static boolean[][] frame(int m, int bits) {
    if (m > 6) throw new IllegalArgumentException("int codes hold at most 25 arrows (six points); got " + m + " points");
    boolean[][] e = new boolean[m][m];
    for (int i = 0; i < m; i++) { e[0][i] = true; e[i][0] = true; }
    for (int i = 1; i < m; i++)
      for (int j = 1; j < m; j++)
        if ((bits >> ((i - 1) * (m - 1) + (j - 1)) & 1) != 0) e[i][j] = true;
    return e;
  }

  static int encode(boolean[][] e) {
    if (e.length > 6) throw new IllegalArgumentException("int codes hold at most 25 arrows (six points); got " + e.length + " points");
    int m = e.length, bits = 0;
    for (int i = 1; i < m; i++)
      for (int j = 1; j < m; j++)
        if (e[i][j]) bits |= 1 << ((i - 1) * (m - 1) + (j - 1));
    return bits;
  }

  /** Smallest code over all relabellings of the points 1..m-1. */
  static int canonical(int m, int bits) {
    if (m > 6) throw new IllegalArgumentException("int codes hold at most 25 arrows (six points); got " + m + " points");
    boolean[][] e = frame(m, bits);
    int[] perm = new int[m - 1];
    for (int i = 0; i < perm.length; i++) perm[i] = i + 1;
    int best = Integer.MAX_VALUE;
    do {
      int c = 0;
      for (int i = 1; i < m; i++)
        for (int j = 1; j < m; j++)
          if (e[perm[i - 1]][perm[j - 1]]) c |= 1 << ((i - 1) * (m - 1) + (j - 1));
      best = Math.min(best, c);
    } while (nextPermutation(perm));
    return best;
  }

  static boolean nextPermutation(int[] a) {
    int i = a.length - 2;
    while (i >= 0 && a[i] >= a[i + 1]) i--;
    if (i < 0) return false;
    int j = a.length - 1;
    while (a[j] <= a[i]) j--;
    int t = a[i]; a[i] = a[j]; a[j] = t;
    for (int l = i + 1, r = a.length - 1; l < r; l++, r--) { t = a[l]; a[l] = a[r]; a[r] = t; }
    return true;
  }

  /** A kernel: non-empty, no arrows inside (so no loops), every other point has an arrow into it. */
  static boolean hasKernel(boolean[][] e) {
    int m = e.length;
    for (int set = 1; set < (1 << m); set++) {
      boolean ok = true;
      for (int a = 0; a < m && ok; a++)
        for (int b = 0; b < m && ok; b++)
          if ((set >> a & 1) != 0 && (set >> b & 1) != 0 && e[a][b]) ok = false;
      for (int w = 0; w < m && ok; w++) {
        if ((set >> w & 1) != 0) continue;
        boolean dom = false;
        for (int k = 0; k < m; k++) if ((set >> k & 1) != 0 && e[w][k]) dom = true;
        ok = dom;
      }
      if (ok) return true;
    }
    return false;
  }

  /** Is there a p-morphism from f onto g? Brute force over all maps. */
  static boolean ontoPMorphism(boolean[][] f, boolean[][] g) {
    int n = f.length, m = g.length;
    int[] map = new int[n];
    long total = 1;
    for (int i = 0; i < n; i++) total *= m;
    for (long code = 0; code < total; code++) {
      long c = code;
      int used = 0;
      for (int i = 0; i < n; i++) { map[i] = (int) (c % m); c /= m; used |= 1 << map[i]; }
      if (used != (1 << m) - 1) continue;
      if (isPMorphism(f, g, map)) return true;
    }
    return false;
  }

  static boolean isPMorphism(boolean[][] f, boolean[][] g, int[] map) {
    int n = f.length, m = g.length;
    for (int s = 0; s < n; s++)
      for (int t = 0; t < n; t++)
        if (f[s][t] && !g[map[s]][map[t]]) return false; // forth
    for (int s = 0; s < n; s++)
      for (int u = 0; u < m; u++) {
        if (!g[map[s]][u]) continue;
        boolean found = false;
        for (int t = 0; t < n && !found; t++) found = f[s][t] && map[t] == u;
        if (!found) return false; // back
      }
    return true;
  }

  /**
   * The anchor construction (four-point-frames.md): a set S of non-central points (possibly empty)
   * such that, with B the other points (x included),
   *
   * <ul>
   *   <li>all arrows among B are present, and
   *   <li>for every vector a in {0,1}^S there is a b in B with (b -> s) = a_s for all s in S and
   *       s -> b for all s in S ("covering" points).
   * </ul>
   *
   * Arrows from anchors to non-covering points of B may be missing. Returns S as a bit set over
   * points, or -1 if there is none.
   */
  static int anchors(boolean[][] e) {
    int m = e.length;
    for (int set = 0; set < (1 << m); set += 2) { // point 0 is never an anchor
      int r = Integer.bitCount(set);
      if (r >= m - 1) continue;
      boolean ok = true;
      for (int s = 0; s < m && ok; s++)
        for (int b = 0; b < m && ok; b++)
          if ((set >> s & 1) == 0 && (set >> b & 1) == 0 && !e[s][b]) ok = false;
      if (!ok) continue;
      boolean[] seen = new boolean[1 << r];
      int count = 0;
      for (int b = 0; b < m; b++) {
        if ((set >> b & 1) != 0) continue;
        boolean covering = true;
        int v = 0, idx = 0;
        for (int s = 0; s < m; s++)
          if ((set >> s & 1) != 0) {
            if (e[b][s]) v |= 1 << idx;
            if (!e[s][b]) covering = false;
            idx++;
          }
        if (covering && !seen[v]) { seen[v] = true; count++; }
      }
      if (count == (1 << r)) return set;
    }
    return -1;
  }

  /**
   * The hypotheses of the sparse-frame theorem (Theorem 17), with y = m-1 non-central
   * points:
   *
   * <ul>
   *   <li>(S1) at least y+1 of the y*y possible arrows among the non-central points are absent;
   *   <li>(S2) there is no "host": a non-central point c that has all arrows to and from all
   *       non-central points (its loop included) except exactly one arrow c -> j, j != c.
   * </ul>
   */
  static boolean sparse(boolean[][] e) {
    int m = e.length, y = m - 1, absent = 0;
    for (int i = 1; i < m; i++)
      for (int j = 1; j < m; j++)
        if (!e[i][j]) absent++;
    if (absent < y + 1) return false;
    for (int c = 1; c < m; c++) {
      int missOut = 0, missIn = 0;
      for (int j = 1; j < m; j++) {
        if (!e[c][j]) missOut++;
        if (!e[j][c]) missIn++;
      }
      if (missOut == 1 && missIn == 0) return false; // the loop is present, so the missing arrow is c -> j, j != c
    }
    return true;
  }

  private static boolean noArrows(boolean[][] e, int from, int to) {
    for (int i = 0; i < e.length; i++)
      if ((from >> i & 1) != 0)
        for (int j = 0; j < e.length; j++)
          if ((to >> j & 1) != 0 && e[i][j]) return false;
    return true;
  }

  /** Does every point in the set "who" have an arrow into the set "into"? */
  private static boolean allPointInto(boolean[][] e, int who, int into) {
    for (int i = 0; i < e.length; i++) {
      if ((who >> i & 1) == 0) continue;
      boolean has = false;
      for (int j = 0; j < e.length && !has; j++) has = (into >> j & 1) != 0 && e[i][j];
      if (!has) return false;
    }
    return true;
  }

  /**
   * The three "merged" conditions of Theorem 25. S and T range over disjoint non-empty
   * sets of non-central points; "rest" is every other point, the central one included. Returns 1,
   * 2 or 3 for the first that applies, 0 for none:
   *
   * <ol>
   *   <li>(K5 type) S has no arrows inside, there are no arrows between S and T, and every point
   *       of rest has an arrow into S;
   *   <li>(K9 type) there are no arrows between S and T, and every point of rest has an arrow into
   *       S and an arrow into T;
   *   <li>(nested kernel) S and T have no arrows inside, there is no arrow from T to S, every point
   *       of S has an arrow into T, and every point of rest has an arrow into S.
   * </ol>
   */
  static int merged(boolean[][] e) {
    int m = e.length, all = (1 << m) - 1;
    for (int type = 1; type <= 3; type++)
      for (int s = 2; s < (1 << m); s += 2)
        for (int t = 2; t < (1 << m); t += 2) {
          if ((s & t) != 0) continue;
          int rest = all & ~s & ~t;
          boolean ok = switch (type) {
            case 1 -> noArrows(e, s, s) && noArrows(e, s, t) && noArrows(e, t, s) && allPointInto(e, rest, s);
            case 2 -> noArrows(e, s, t) && noArrows(e, t, s) && allPointInto(e, rest, s) && allPointInto(e, rest, t);
            default -> noArrows(e, s, s) && noArrows(e, t, t) && noArrows(e, t, s) && allPointInto(e, s, t)
                && allPointInto(e, rest, s);
          };
          if (ok) return type;
        }
    return 0;
  }

  /**
   * The subset version of the sparse-frame theorem (Theorem 50): a
   * non-empty set of non-central points, none of which has a host, with more absent arrows among
   * them (loops included) than points. Returns the set as a bit set over points, or -1.
   */
  static int sparseSubset(boolean[][] e) {
    int m = e.length, unhosted = 0;
    for (int z = 1; z < m; z++) if (!hasHostFor(e, z)) unhosted |= 1 << z;
    for (int set = unhosted; set != 0; set = (set - 1) & unhosted) {
      int absent = 0;
      for (int u = 1; u < m; u++)
        if ((set >> u & 1) != 0)
          for (int v = 1; v < m; v++)
            if ((set >> v & 1) != 0 && !e[u][v]) absent++;
      if (absent > Integer.bitCount(set)) return set;
    }
    return -1;
  }

  /** Is there a host for the non-central point z (Theorem 17)? */
  static boolean hasHostFor(boolean[][] e, int z) {
    int m = e.length;
    for (int c = 1; c < m; c++) {
      if (c == z || e[c][z]) continue;
      boolean ok = true;
      for (int y = 1; y < m && ok; y++) ok = e[y][c] && (y == z || e[c][y]);
      if (ok) return true;
    }
    return false;
  }

  /**
   * The hypotheses of the critical-cycle theorem (Theorem 27): a set Z of at least
   * three non-central points such that
   *
   * <ul>
   *   <li>no point of Z has a host,
   *   <li>every point outside Z (the central one included) has an arrow to every point of Z, and
   *   <li>Z can be arranged in a cycle so that between any two neighbours at least one of the two
   *       arrows is absent.
   * </ul>
   *
   * Returns Z as a bit set over points, or -1.
   */
  static int criticalCycle(boolean[][] e) {
    int m = e.length;
    for (int set = 2; set < (1 << m); set += 2) {
      int len = Integer.bitCount(set);
      if (len < 3) continue;
      int[] z = new int[len];
      boolean ok = true;
      for (int i = 0, idx = 0; i < m; i++) if ((set >> i & 1) != 0) z[idx++] = i;
      for (int zi : z) if (hasHostFor(e, zi)) ok = false;
      for (int r = 0; r < m && ok; r++)
        if ((set >> r & 1) == 0)
          for (int zi : z) if (!e[r][zi]) ok = false;
      if (!ok) continue;
      int[] rest = new int[len - 1];
      System.arraycopy(z, 1, rest, 0, len - 1);
      do {
        boolean cyc = true;
        int prev = z[0];
        for (int i = 0; i < len && cyc; i++) {
          int next = i < len - 1 ? rest[i] : z[0];
          cyc = !e[prev][next] || !e[next][prev];
          prev = next;
        }
        if (cyc) return set;
      } while (nextPermutation(rest));
    }
    return -1;
  }

  /**
   * The hypotheses of the seed theorems of thesis/four-point-frames.md. Returns 1 if Theorem 39 (in-seeds)
   * applies, 3 or 4 if Theorem 42 or 44 (forests, see {@link #forest}) applies, 2 if Theorem 41
   * (out-seed) applies, 0 if none.
   *
   * <p>Theorem 39: the non-central points are divided into seeds s_1..s_a, classes c_1..c_a and
   * bulk points so that (i) c_i has no arrow to s_i; (ii) every other arrow among non-central
   * points is present, except possibly loops at seeds and arrows from bulk points to classes;
   * (iii) at most one seed has no loop; (iv) if I is the set of classes missed by some bulk
   * point, every non-empty subset of I is the set of classes missed by some bulk point.
   *
   * <p>Theorem 41: a looped non-central point t that receives arrows from all non-central points,
   * sends no arrow to at least one of them, and such that all arrows among the other non-central
   * points are present.
   */
  static int seed(boolean[][] e) {
    if (inSeeds(e, new int[e.length], 0)) return 1;
    int f = forest(e);
    if (f > 0) return f;
    int m = e.length;
    for (int t = 1; t < m; t++) {
      if (!e[t][t]) continue;
      boolean ok = true;
      int missed = 0;
      for (int y = 1; y < m && ok; y++) {
        if (y == t) continue;
        ok = e[y][t];
        if (!e[t][y]) missed++;
        for (int y2 = 1; y2 < m && ok; y2++) if (y2 != t) ok = e[y][y2];
      }
      if (ok && missed > 0) return 2;
    }
    return 0;
  }

  /**
   * Theorem 58. Returns a point y (1-based index among all points) such that y
   * has a host and the frame without y satisfies Theorem 41 (some point t has a loop, receives an
   * arrow from every other non-central point, misses at least one point, and all other arrows are
   * present). Returns 0 if there is none. The arrows between y and the other points are arbitrary,
   * apart from those of the host.
   */
  static int anchoredOutSeed(boolean[][] e) {
    int m = e.length;
    for (int y = 1; y < m; y++) {
      if (!hasHostFor(e, y)) continue;
      for (int t = 1; t < m; t++) {
        if (t == y || !e[t][t]) continue;
        boolean ok = true;
        int missed = 0;
        for (int a = 1; a < m && ok; a++) {
          if (a == y) continue;
          for (int b = 1; b < m && ok; b++) {
            if (b == y || e[a][b]) continue;
            if (a == t && b != t) missed++;
            else ok = false;
          }
        }
        if (ok && missed > 0) return y;
      }
    }
    return 0;
  }

  /**
   * Theorem 59, for frames with four non-central points s, c, u, w whose
   * absent arrows are exactly: the loop at s, c -> s, u -> c, and one of c -> w [frame 30203],
   * w -> u [frame 30653], s -> w [frame 16253].
   */
  static boolean chainSeed(boolean[][] e) {
    int m = e.length;
    if (m != 5) return false;
    int missing = 0;
    for (int i = 1; i < m; i++) for (int j = 1; j < m; j++) if (!e[i][j]) missing++;
    if (missing != 4) return false;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++)
        for (int u = 1; u < m; u++)
          for (int w = 1; w < m; w++) {
            if (s == c || s == u || s == w || c == u || c == w || u == w) continue;
            if (e[s][s] || e[c][s] || e[u][c]) continue;
            if (!e[c][w] || !e[w][u] || !e[s][w]) return true;
          }
    return false;
  }

  /**
   * The fourth frame of Theorem 59 (30139): the absent arrows are exactly the loop at s, c -> s,
   * u -> c, c -> w and w -> c.
   */
  static boolean chainSeed5(boolean[][] e) {
    int m = e.length;
    if (m != 5 || missingCount(e) != 5) return false;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++)
        for (int u = 1; u < m; u++)
          for (int w = 1; w < m; w++) {
            if (s == c || s == u || s == w || c == u || c == w || u == w) continue;
            if (!e[s][s] && !e[c][s] && !e[u][c] && !e[c][w] && !e[w][c]) return true;
          }
    return false;
  }

  private static int missingCount(boolean[][] e) {
    int missing = 0;
    for (int i = 1; i < e.length; i++) for (int j = 1; j < e.length; j++) if (!e[i][j]) missing++;
    return missing;
  }

  /**
   * Theorem 61 (frame 40703): four non-central points t, r, u, w, all with loops,
   * whose absent arrows are exactly t -> r, t -> u and r -> w.
   */
  static boolean outTree(boolean[][] e) {
    int m = e.length;
    if (m != 5 || missingCount(e) != 3) return false;
    for (int t = 1; t < m; t++)
      for (int r = 1; r < m; r++)
        for (int u = 1; u < m; u++)
          for (int w = 1; w < m; w++) {
            if (t == r || t == u || t == w || r == u || r == w || u == w) continue;
            if (!e[t][r] && !e[t][u] && !e[r][w]) return true;
          }
    return false;
  }

  /**
   * Theorem 79 (frames 46973 and 40699): four non-central points r, q, t, w whose absent arrows are
   * exactly r -> q, q -> r, t -> q, and one of w -> t (type A) and t -> w (type B). All loops are
   * present.
   */
  static boolean mutualPair(boolean[][] e) {
    int m = e.length;
    if (m != 5 || missingCount(e) != 4) return false;
    for (int r = 1; r < m; r++)
      for (int q = 1; q < m; q++)
        for (int t = 1; t < m; t++)
          for (int w = 1; w < m; w++) {
            if (r == q || r == t || r == w || q == t || q == w || t == w) continue;
            if (!e[r][q] && !e[q][r] && !e[t][q] && (!e[w][t] || !e[t][w])) return true;
          }
    return false;
  }

  /**
   * Theorem 115 (class 24625019): five non-central points r, q, t, w1, w2 whose absent arrows are exactly
   * r -> q, q -> r, t -> q, w1 -> t and w2 -> t. All loops are present. This is frame 46973 with w doubled.
   */
  static boolean mutualPairDoubled(boolean[][] e) {
    int m = e.length;
    if (m != 6 || missingCount(e) != 5) return false;
    for (int r = 1; r < m; r++)
      for (int q = 1; q < m; q++)
        for (int t = 1; t < m; t++) {
          if (r == q || r == t || q == t || e[r][q] || e[q][r] || e[t][q]) continue;
          int w = 0;
          for (int u = 1; u < m; u++) if (u != r && u != q && u != t && !e[u][t]) w++;
          if (w == 2) return true;
        }
    return false;
  }

  /**
   * Theorem 117 (class 20905711): five non-central points r, q, t, w, b whose absent arrows are exactly
   * r -> q, q -> r, t -> q, t -> w and b -> t. All loops are present. Frames 46973 and 40699 combined.
   */
  static boolean mutualPairBoth(boolean[][] e) {
    int m = e.length;
    if (m != 6 || missingCount(e) != 5) return false;
    for (int r = 1; r < m; r++)
      for (int q = 1; q < m; q++)
        for (int t = 1; t < m; t++)
          for (int w = 1; w < m; w++)
            for (int b = 1; b < m; b++) {
              if (r == q || r == t || r == w || r == b || q == t || q == w || q == b || t == w || t == b || w == b) continue;
              if (!e[r][q] && !e[q][r] && !e[t][q] && !e[t][w] && !e[b][t]) return true;
            }
    return false;
  }

  /**
   * Theorem 118: all loops are present; non-central points r, q, t with no arrows between r and q and none from t to
   * q; every other absent arrow joins t and a further point (not r, q); and some further point has no arrow to t
   * and receives one from t. Contains frame 46973 and the classes of Theorems 115 and 117.
   */
  static boolean mutualPairTyped(boolean[][] e) {
    int m = e.length;
    for (int t = 1; t < m; t++) if (!e[t][t]) return false;
    for (int r = 1; r < m; r++)
      for (int q = 1; q < m; q++)
        for (int t = 1; t < m; t++) {
          if (r == q || r == t || q == t || e[r][q] || e[q][r] || e[t][q]) continue;
          boolean ok = true, z = false;
          for (int a = 1; a < m && ok; a++)
            for (int b = 1; b < m && ok; b++) {
              if (e[a][b]) continue;
              if ((a == r && b == q) || (a == q && b == r) || (a == t && b == q)) continue;
              if ((a == t) != (b == t) && a != r && a != q && b != r && b != q) continue;
              ok = false;
            }
          if (!ok) continue;
          for (int u = 1; u < m; u++) if (u != r && u != q && u != t && !e[u][t] && e[t][u]) z = true;
          if (z) return true;
        }
    return false;
  }

  /**
   * Theorem 119 (class 20446973): five non-central points r, q, t, w, u whose absent arrows are exactly
   * r -> q, q -> r, t -> q, w -> t and r -> u. All loops are present. Frame 46973 with a point that only r misses.
   */
  static boolean mutualPairMissed(boolean[][] e) {
    int m = e.length;
    if (m != 6 || missingCount(e) != 5) return false;
    for (int r = 1; r < m; r++)
      for (int q = 1; q < m; q++)
        for (int t = 1; t < m; t++)
          for (int w = 1; w < m; w++)
            for (int u = 1; u < m; u++) {
              if (r == q || r == t || r == w || r == u || q == t || q == w || q == u || t == w || t == u || w == u) continue;
              if (!e[r][q] && !e[q][r] && !e[t][q] && !e[w][t] && !e[r][u]) return true;
            }
    return false;
  }

  /**
   * Theorem 121 (class 25017853): five non-central points r, q, s, t, w whose absent arrows are exactly
   * q -> r, s -> q, r -> s (a cycle), t -> s and w -> t. All loops are present.
   */
  static boolean threeCyclePendant(boolean[][] e) {
    int m = e.length;
    if (m != 6 || missingCount(e) != 5) return false;
    for (int r = 1; r < m; r++)
      for (int q = 1; q < m; q++)
        for (int s = 1; s < m; s++)
          for (int t = 1; t < m; t++)
            for (int w = 1; w < m; w++) {
              if (r == q || r == s || r == t || r == w || q == s || q == t || q == w || s == t || s == w || t == w) continue;
              if (!e[q][r] && !e[s][q] && !e[r][s] && !e[t][s] && !e[w][t]) return true;
            }
    return false;
  }

  /**
   * Theorem 123 (classes 20839933, 20840189, 20840317): five non-central points a, b, c, t, v whose absent arrows
   * are exactly b -> a, c -> a, c -> b (a triangle that is not a cycle), v -> t, and one arrow from t to a, b or c.
   * All loops are present.
   */
  static boolean trianglePendant(boolean[][] e) {
    int m = e.length;
    if (m != 6 || missingCount(e) != 5) return false;
    for (int a = 1; a < m; a++)
      for (int b = 1; b < m; b++)
        for (int c = 1; c < m; c++)
          for (int t = 1; t < m; t++)
            for (int v = 1; v < m; v++) {
              if (a == b || a == c || a == t || a == v || b == c || b == t || b == v || c == t || c == v || t == v) continue;
              if (!e[b][a] && !e[c][a] && !e[c][b] && !e[v][t] && (!e[t][a] || !e[t][b] || !e[t][c])) return true;
            }
    return false;
  }

  /**
   * Theorem 77 (frame 30191): four non-central points s, c, t, u whose absent arrows are exactly
   * the loop at s, c -> s, c -> t and t -> u. This is frame 215 with a point u that only t misses.
   */
  static boolean chainWithChoice(boolean[][] e) {
    int m = e.length;
    if (m != 5 || missingCount(e) != 4) return false;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++)
        for (int t = 1; t < m; t++)
          for (int u = 1; u < m; u++) {
            if (s == c || s == t || s == u || c == t || c == u || t == u) continue;
            if (!e[s][s] && !e[c][s] && !e[c][t] && !e[t][u]) return true;
          }
    return false;
  }

  /**
   * Corollary 105 (tree frames): the six-point classes for which scripts/tree_frames_check.py finds
   * parameters satisfying conditions (C1) to (C4) of Theorem 105; (C5), added in December 2026, holds for the three
   * of them with two leaf levels, and none has more than one node in mode choose.
   */
  private static final java.util.Set<Integer> TREE_FRAMES = java.util.Set.of(4193759, 4193789, 8256991, 8257021,
      8370171, 8372093, 16056311, 16119799, 16121567, 16121597, 16242655, 16242683, 16244575, 16244605);

  static boolean treeFrame(boolean[][] e) {
    return e.length == 6 && TREE_FRAMES.contains(canonical(6, encode(e)));
  }

  /**
   * Theorem 104 (frame 16119775): five non-central points s, c, t, u, v whose absent arrows are
   * exactly the loop at s, c -> s, c -> t, t -> u and u -> v. This is frame 30191 with a point v
   * that only u misses.
   */
  static boolean chainWithTwoChoices(boolean[][] e) {
    int m = e.length;
    if (m != 6 || missingCount(e) != 5) return false;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++)
        for (int t = 1; t < m; t++)
          for (int u = 1; u < m; u++)
            for (int v = 1; v < m; v++) {
              if (s == c || s == t || s == u || s == v || c == t || c == u || c == v || t == u || t == v || u == v) continue;
              if (!e[s][s] && !e[c][s] && !e[c][t] && !e[t][u] && !e[u][v]) return true;
            }
    return false;
  }

  /**
   * Theorem 62: four non-central points s, c, b, w whose absent arrows are exactly
   * the loop at s, c -> s, and either (b -> c and b -> w) [frame 30639] or (c -> w and s -> b)
   * [frame 16239].
   */
  static boolean determinedChain(boolean[][] e) {
    int m = e.length;
    if (m != 5 || missingCount(e) != 4) return false;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++)
        for (int b = 1; b < m; b++)
          for (int w = 1; w < m; w++) {
            if (s == c || s == b || s == w || c == b || c == w || b == w) continue;
            if (e[s][s] || e[c][s]) continue;
            if (!e[b][c] && !e[b][w]) return true;
            if (!e[c][w] && !e[s][b]) return true;
          }
    return false;
  }

  /**
   * Theorem 64, and for further points Theorem 83 (a) (the method is anchorFamily for any number of points):
   * four non-central points y, h, s, c such that h is a host for y;
   * among h, s, c the only absent arrows are c -> s and the loop at s; and y has arrows to s and
   * to c. The loop at y and the arrows s -> y, c -> y are arbitrary.
   */
  static boolean anchorSeed(boolean[][] e) { return anchorFamily(e, false); }

  /**
   * Theorem 83: non-central points y, h, s, c and any number of further points b. Among the points
   * other than y the only absent arrows are c -> s and the loop at s; h has no arrow to y and y has
   * one to h. Case (a) (oscillating = false, Theorem 64 for four points): y has arrows to s and to c.
   * Case (b) (oscillating = true, Theorem 73 for four points): y has an arrow to c and none to s, and
   * c has none to y. The loop at y and the other arrows between y and s, c and the points b are free.
   */
  static boolean anchorFamily(boolean[][] e, boolean oscillating) {
    int m = e.length;
    if (m < 5) return false;
    for (int y = 1; y < m; y++)
      for (int h = 1; h < m; h++)
        for (int s = 1; s < m; s++)
          for (int c = 1; c < m; c++) {
            if (y == h || y == s || y == c || h == s || h == c || s == c) continue;
            if (e[h][y] || !e[y][h] || !e[y][c]) continue;
            if (oscillating ? (e[y][s] || e[c][y]) : !e[y][s]) continue;
            boolean ok = true;
            for (int a = 1; a < m && ok; a++)
              for (int b = 1; b < m; b++) {
                if (a == y || b == y) continue;
                boolean absent = (a == c && b == s) || (a == s && b == s);
                if (e[a][b] == absent) { ok = false; break; }
              }
            if (ok) return true;
          }
    return false;
  }

  /**
   * Theorem 85 (a): every non-central point has a loop, every non-central point is missed by at most
   * one other (its parent), and no point is its own ancestor.
   */
  static boolean outForest(boolean[][] e) {
    int m = e.length;
    int[] parent = new int[m];
    for (int t = 1; t < m; t++) {
      if (!e[t][t]) return false;
      for (int u = 1; u < m; u++)
        if (u != t && !e[u][t]) {
          if (parent[t] != 0) return false;
          parent[t] = u;
        }
    }
    for (int t = 1; t < m; t++) {
      int u = t, steps = 0;
      while (parent[u] != 0) { u = parent[u]; if (++steps > m) return false; }
    }
    return true;
  }

  /**
   * Theorem 190 (a): an out-forest with hosts. Every non-central point has a loop. A <i>host</i> is a point that
   * receives an arrow from every non-central point and misses exactly one; among the other points every point is
   * missed by at most one other (its parent), and no point is its own ancestor. (Without hosts: Theorem 85 (a).)
   */
  static boolean hostedOutForest(boolean[][] e) {
    int m = e.length;
    boolean[] host = new boolean[m];
    for (int h = 1; h < m; h++) {
      if (!e[h][h]) return false;
      int misses = 0;
      boolean receivesAll = true;
      for (int u = 1; u < m; u++) {
        if (!e[h][u]) misses++;
        if (!e[u][h]) receivesAll = false;
      }
      host[h] = receivesAll && misses == 1;
    }
    int[] parent = new int[m];
    for (int t = 1; t < m; t++) {
      if (host[t]) continue;
      for (int u = 1; u < m; u++)
        if (u != t && !host[u] && !e[u][t]) {
          if (parent[t] != 0) return false;
          parent[t] = u;
        }
    }
    for (int t = 1; t < m; t++) {
      int u = t, steps = 0;
      while (parent[u] != 0) { u = parent[u]; if (++steps > m) return false; }
    }
    return true;
  }

  /** Theorem 190 (b): some non-central point y has a host, and the frame without y is an out-forest with hosts. */
  static boolean anchoredHostedOutForest(boolean[][] e) {
    for (int y = 1; y < e.length; y++) if (hasHostFor(e, y) && hostedOutForest(without(e, y))) return true;
    return false;
  }

  /** Theorem 85 (b): some non-central point y has a host, and the frame without y is an out-forest. */
  static boolean anchoredOutForest(boolean[][] e) {
    for (int y = 1; y < e.length; y++) if (hasHostFor(e, y) && outForest(without(e, y))) return true;
    return false;
  }

  /**
   * An in-star frame: every non-central point has a loop, every non-central point misses at most one
   * other, and a point that is missed misses nobody.
   */
  static boolean inStar(boolean[][] e) {
    int m = e.length;
    int[] target = new int[m];
    for (int u = 1; u < m; u++) {
      if (!e[u][u]) return false;
      for (int w = 1; w < m; w++)
        if (w != u && !e[u][w]) {
          if (target[u] != 0) return false;
          target[u] = w;
        }
    }
    for (int u = 1; u < m; u++) if (target[u] != 0 && target[target[u]] != 0) return false;
    return true;
  }

  /** Theorem 86: some non-central point y has a host, and the frame without y is an in-star frame. */
  static boolean anchoredInStar(boolean[][] e) {
    for (int y = 1; y < e.length; y++) if (hasHostFor(e, y) && inStar(without(e, y))) return true;
    return false;
  }

  /** The frame without the point y. */
  static boolean[][] without(boolean[][] e, int y) {
    int m = e.length;
    boolean[][] g = new boolean[m - 1][m - 1];
    for (int i = 0, a = 0; i < m; i++) {
      if (i == y) continue;
      for (int j = 0, b = 0; j < m; j++) {
        if (j == y) continue;
        g[a][b++] = e[i][j];
      }
      a++;
    }
    return g;
  }

  /** Corollary 82: the frame without its complete points (non-central points with all arrows). */
  static boolean[][] withoutCompletePoints(boolean[][] e) {
    int m = e.length;
    List<Integer> keep = new ArrayList<>();
    keep.add(0);
    for (int v = 1; v < m; v++) {
      boolean complete = true;
      for (int u = 1; u < m; u++) if (!e[v][u] || !e[u][v]) complete = false;
      if (!complete) keep.add(v);
    }
    int k = keep.size();
    boolean[][] f = new boolean[k][k];
    for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) f[i][j] = e[keep.get(i)][keep.get(j)];
    return f;
  }

  /** The non-central points with no arrow to t, as a bit set (bit i for point i). */
  private static int missers(boolean[][] e, int t) {
    int set = 0;
    for (int i = 1; i < e.length; i++) if (!e[i][t]) set |= 1 << i;
    return set;
  }

  /**
   * Theorems 66 to 68. With N(t) the set of non-central points that have no
   * arrow to t, and s a point without a loop:
   *
   * <ul>
   *   <li>1: N(s) = {s, c, t}, c has no host, and t has no arrow to c;
   *   <li>2: N(s) = {s, t}, and some point w without a host receives no arrow from s and has no
   *       arrow from t or none to t;
   *   <li>3: N(s) = {s, t} and N(s2) = {s2, t} for a second point s2 without a loop.
   * </ul>
   *
   * Returns the number of one that applies (1 to 7 for Theorems 66, 67, 68, 69, 70, 75, 76), or 0. Rules 2 and 3
   * share a loop, so 3 can be returned where 2 also applies with a later s; only "greater than 0" matters for the
   * status. The numbers 4 to 7 are described in the code below. All points named in a rule are distinct.
   */
  static int cutOff(boolean[][] e) {
    int m = e.length;
    for (int s = 1; s < m; s++) {
      if (e[s][s]) continue;
      int ns = missers(e, s);
      for (int c = 1; c < m; c++)
        for (int t = 1; t < m; t++)
          if (c != t && c != s && t != s && ns == (1 << s | 1 << c | 1 << t) && !hasHostFor(e, c) && !e[t][c]) return 1;
    }
    for (int s = 1; s < m; s++) {
      if (e[s][s]) continue;
      int ns = missers(e, s);
      for (int t = 1; t < m; t++) {
        if (t == s || ns != (1 << s | 1 << t)) continue;
        for (int w = 1; w < m; w++)
          if (w != s && w != t && !hasHostFor(e, w) && !e[s][w] && (!e[t][w] || !e[w][t])) return 2;
        for (int s2 = 1; s2 < m; s2++)
          if (s2 != s && s2 != t && !e[s2][s2] && missers(e, s2) == (1 << s2 | 1 << t)) return 3;
      }
    }
    // Theorem 69: r and q have loops and no arrows between them, both without
    // a host; every other point with no arrow to r or to q is one point t; and at least two of the
    // four kinds of arrows between t and r, q are absent.
    for (int r = 1; r < m; r++)
      for (int q = r + 1; q < m; q++) {
        if (!e[r][r] || !e[q][q] || e[r][q] || e[q][r] || hasHostFor(e, r) || hasHostFor(e, q)) continue;
        for (int t = 1; t < m; t++) {
          if (t == r || t == q) continue;
          int allowedR = 1 << q | 1 << t, allowedQ = 1 << r | 1 << t;
          if ((missers(e, r) & ~allowedR) != 0 || (missers(e, q) & ~allowedQ) != 0) continue;
          int absent = (e[t][r] ? 0 : 1) + (e[t][q] ? 0 : 1) + (e[r][t] ? 0 : 1) + (e[q][t] ? 0 : 1);
          if (absent >= 2) return 4;
        }
      }
    // Theorem 70: s has no loop, N(s) = {s, c}, N(c) = {y}, and s or c has no
    // arrow to y.
    for (int s = 1; s < m; s++) {
      if (e[s][s]) continue;
      for (int c = 1; c < m; c++) {
        if (c == s || missers(e, s) != (1 << s | 1 << c)) continue;
        for (int y = 1; y < m; y++)
          if (y != s && y != c && missers(e, c) == 1 << y && (!e[s][y] || !e[c][y])) return 5;
      }
    }
    // Theorem 75: r and q have no arrows between them; every other point with no arrow to r or to
    // q is one point t; t has no loop and no arrow to q; r and q have arrows to t.
    for (int r = 1; r < m; r++)
      for (int q = 1; q < m; q++) {
        if (r == q || e[r][q] || e[q][r]) continue;
        for (int t = 1; t < m; t++) {
          if (t == r || t == q || e[t][t] || e[t][q] || !e[r][t] || !e[q][t]) continue;
          if ((missers(e, r) & ~(1 << q | 1 << t)) == 0 && (missers(e, q) & ~(1 << r | 1 << t)) == 0) return 6;
        }
      }
    // Theorem 76: s has no loop, N(s) = {s, c}, N(c) is empty, and two further points a, b have
    // N(a) = N(b) = {c}.
    for (int s = 1; s < m; s++) {
      if (e[s][s]) continue;
      for (int c = 1; c < m; c++) {
        if (c == s || missers(e, s) != (1 << s | 1 << c) || missers(e, c) != 0) continue;
        int cnt = 0;
        for (int a = 1; a < m; a++) if (a != s && a != c && missers(e, a) == 1 << c) cnt++;
        if (cnt >= 2) return 7;
      }
    }
    return 0;
  }

  /**
   * The fifth frame of Theorem 59 (15831): the absent arrows are exactly the loops at s and t,
   * c -> s, t -> c and h -> t.
   */
  static boolean chainSeed15831(boolean[][] e) {
    int m = e.length;
    if (m != 5 || missingCount(e) != 5) return false;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++)
        for (int t = 1; t < m; t++)
          for (int h = 1; h < m; h++) {
            if (s == c || s == t || s == h || c == t || c == h || t == h) continue;
            if (!e[s][s] && !e[t][t] && !e[c][s] && !e[t][c] && !e[h][t]) return true;
          }
    return false;
  }

  /**
   * Theorem 73 (with Theorem 71: Corollary 74), and for further points Theorem 83 (b) (the method is anchorFamily
   * for any number of points): the non-central points y, h, s, c, where
   * h is a host for y; among h, s, c only c -> s and the loop at s are absent; y has an arrow to c
   * and none to s; and c has no arrow to y. The loop at y and the arrow s -> y are free.
   */
  static boolean oscillating(boolean[][] e) { return anchorFamily(e, true); }

  /**
   * Theorem 71: s has no loop, N(s) = {s, c, y}, every non-central point has
   * an arrow to c, and c has no arrow to y.
   */
  static boolean almostAbsent(boolean[][] e) {
    int m = e.length;
    for (int s = 1; s < m; s++) {
      if (e[s][s]) continue;
      int ns = missers(e, s);
      for (int c = 1; c < m; c++)
        for (int y = 1; y < m; y++)
          if (c != s && y != s && c != y && ns == (1 << s | 1 << c | 1 << y) && missers(e, c) == 0 && !e[c][y]) return true;
    }
    return false;
  }

  /**
   * Theorem 52: there are non-central points c, s, t such that the only
   * absent arrows among the non-central points are c -> s, c -> t and the loop at s. (All other
   * non-central points then have all arrows.)
   */
  static boolean secondMoment(boolean[][] e) {
    int m = e.length;
    int missing = 0;
    for (int i = 1; i < m; i++) for (int j = 1; j < m; j++) if (!e[i][j]) missing++;
    if (missing != 3) return false;
    for (int c = 1; c < m; c++)
      for (int s = 1; s < m; s++)
        for (int t = 1; t < m; t++)
          if (c != s && c != t && s != t && !e[c][s] && !e[c][t] && !e[s][s]) return true;
    return false;
  }

  /**
   * Theorems 42 and 44. Say that c is a child of t if c != t and c has no arrow to
   * t. Returns 3 if
   *
   * <ul>
   *   <li>every non-central point has at most one parent, and there are no cycles (a forest);
   *   <li>a non-central point without a loop is a root and has a child;
   *   <li>every point that has children has a child without children;
   * </ul>
   *
   * and 4 if the last condition fails only along one chain r, t, c: r is a root with a loop whose
   * only child is t, the only child of t is c, and c has a child without children. Returns 0
   * otherwise.
   */
  static int forest(boolean[][] e) {
    int m = e.length;
    int[] parent = new int[m], kids = new int[m], only = new int[m];
    for (int c = 1; c < m; c++)
      for (int t = 1; t < m; t++)
        if (t != c && !e[c][t]) { if (parent[c] != 0) return 0; parent[c] = t; }
    for (int c = 1; c < m; c++) {
      int steps = 0;
      for (int v = c; parent[v] != 0; v = parent[v]) if (++steps > m) return 0;   // cycle
      if (parent[c] != 0) { kids[parent[c]]++; only[parent[c]] = c; }
    }
    java.util.List<Integer> tight = new java.util.ArrayList<>();
    for (int t = 1; t < m; t++) {
      if (!e[t][t] && (parent[t] != 0 || kids[t] == 0)) return 0;
      if (kids[t] == 0) continue;
      boolean leafChild = false;
      for (int c = 1; c < m; c++) if (parent[c] == t && kids[c] == 0) leafChild = true;
      if (!leafChild) tight.add(t);
    }
    if (tight.isEmpty()) return 3;
    if (tight.size() != 2) return 0;
    int r = parent[tight.get(0)] == 0 ? tight.get(0) : tight.get(1);
    int t = r == tight.get(0) ? tight.get(1) : tight.get(0);
    if (parent[r] != 0 || !e[r][r] || kids[r] != 1 || only[r] != t || kids[t] != 1) return 0;
    return 4;   // the child c of t is not tight, so it has a child without children
  }

  /** role[v]: 0 = bulk, +i = seed i, -i = class i. Tries to add seed/class pairs (seeds in increasing order). */
  private static boolean inSeeds(boolean[][] e, int[] role, int pairs) {
    int m = e.length;
    if (pairs > 0 && inSeedsCheck(e, role, pairs)) return true;
    for (int s = 1; s < m; s++) {
      if (role[s] != 0) continue;
      boolean last = true;
      for (int v = s + 1; v < m; v++) if (role[v] > 0) last = false;
      if (!last) continue;
      for (int c = 1; c < m; c++) {
        if (c == s || role[c] != 0 || e[c][s] || !e[c][c] || !e[s][c]) continue;
        role[s] = pairs + 1; role[c] = -(pairs + 1);
        boolean found = inSeeds(e, role, pairs + 1);
        role[s] = 0; role[c] = 0;
        if (found) return true;
      }
    }
    return false;
  }

  private static boolean inSeedsCheck(boolean[][] e, int[] role, int a) {
    int m = e.length, unlooped = 0;
    int[] cls = new int[a + 1];
    for (int v = 1; v < m; v++) if (role[v] < 0) cls[-role[v]] = v;
    for (int u = 1; u < m; u++)
      for (int v = 1; v < m; v++) {
        if (role[u] < 0 && role[v] == -role[u]) { if (e[u][v]) return false; continue; }   // class -/-> its seed
        boolean mayBeAbsent = u == v ? role[u] > 0 : role[u] == 0 && role[v] < 0;
        if (!e[u][v] && !mayBeAbsent) return false;
        if (u == v && !e[u][v]) unlooped++;
      }
    if (unlooped > 1) return false;
    int union = 0;
    java.util.Set<Integer> missSets = new java.util.HashSet<>();
    for (int b = 1; b < m; b++) {
      if (role[b] != 0) continue;
      int miss = 0;
      for (int i = 1; i <= a; i++) if (!e[b][cls[i]]) miss |= 1 << i;
      union |= miss; missSets.add(miss);
    }
    for (int sub = union; sub != 0; sub = (sub - 1) & union) if (!missSets.contains(sub)) return false;
    return true;
  }

  // ---------------------------------------------------------------------------------------------
  // Theorem 88: the first-moment criterion.
  // ---------------------------------------------------------------------------------------------

  /** Theorem 88: every proper set S of points is excluded, crudely bounded or sharply bounded. */
  static boolean criterion(boolean[][] e) { return criterion(e, true); }

  /**
   * leaves = false: Theorem 88, a condition that does not depend on p. leaves = true: Theorem 90,
   * where a cluster may hang on a cycle of absent arrows by one arrow; for p = 1/2.
   */
  static boolean criterion(boolean[][] e, boolean leaves) {
    boolean old = LEAVES.get();
    LEAVES.set(leaves);
    try {
      for (int mask = 0; mask < (1 << e.length) - 1; mask++) if (criterionRule(e, mask) == 0) return false;
      return true;
    } finally {
      LEAVES.set(old);
    }
  }

  /**
   * Theorem 91 (p = 1/2): the criterion of Theorem 90 fails for exactly one set S0, and S0 is a
   * tie of the following kind. Its forced points are s, c, b: s has no loop; exactly one arrow
   * between c and s is absent; exactly one arrow between c and b is absent; all other arrows among
   * s, c, b are present. The fourth point y of S0 is not forced, and at least two of s, c, b have
   * no arrow to y.
   */
  static boolean chainTie(boolean[][] e) {
    // the other sets by Theorems 88, 90, 108, 109 only (addendum to Theorem 109), not 110 or 144
    return withLayers(true, true, false, false, () -> chainTie0(e));
  }

  private static boolean chainTie0(boolean[][] e) {
    int m = e.length, s0 = -1;
    for (int mask = 0; mask < (1 << m) - 1; mask++) if (criterionRule(e, mask) == 0) { if (s0 >= 0) return false; s0 = mask; }
    if (s0 < 0 || Integer.bitCount(s0) != 4) return false;
    boolean[] forced = forcedPoints(e, s0);
    if (forced == null) return false;
    List<Integer> r = new ArrayList<>();
    int y = -1;
    for (int t = 0; t < m; t++) if ((s0 >> t & 1) != 0) { if (forced[t]) r.add(t); else y = t; }
    if (r.size() != 3 || y < 0) return false;
    int[][] perms = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
    for (int[] pm : perms) {
      int ps = r.get(pm[0]), pc = r.get(pm[1]), pb = r.get(pm[2]);
      if (e[ps][ps] || !e[pc][pc] || !e[pb][pb]) continue;
      if ((e[pc][ps] ? 0 : 1) + (e[ps][pc] ? 0 : 1) != 1) continue;
      if ((e[pc][pb] ? 0 : 1) + (e[pb][pc] ? 0 : 1) != 1) continue;
      if (!e[ps][pb] || !e[pb][ps]) continue;
      int absent = (e[ps][y] ? 0 : 1) + (e[pc][y] ? 0 : 1) + (e[pb][y] ? 0 : 1);
      if (absent >= 2) return true;
    }
    return false;
  }

  /**
   * Theorem 93 (p = 1/2): the non-central points are h, y, r, q, t, where h is a host for y; among
   * h, r, q, t the only absent arrows are r -> q, q -> r and t -> q; and y has arrows to r, q and t.
   * (The loop at y and the arrows from r, q, t to y are free.) Then a partition exists with
   * probability at least a positive constant at infinitely many sizes.
   */
  static boolean anchoredMutualPair(boolean[][] e) {
    int m = e.length;
    if (m != 6) return false;
    for (int h = 1; h < m; h++) for (int y = 1; y < m; y++) {
      if (y == h || e[h][y]) continue;
      int[] rest = new int[3];
      int k = 0;
      for (int x = 1; x < m; x++) if (x != h && x != y) rest[k++] = x;
      int[][] perms = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
      for (int[] pm : perms) {
        int r = rest[pm[0]], q = rest[pm[1]], t = rest[pm[2]];
        boolean ok = e[y][h] && e[y][r] && e[y][q] && e[y][t];
        int[] four = {h, r, q, t};
        for (int a : four) for (int b : four) {
          boolean absent = (a == r && b == q) || (a == q && b == r) || (a == t && b == q);
          if (e[a][b] == absent) ok = false;
        }
        if (ok) return true;
      }
    }
    return false;
  }

  /**
   * Theorem 111 (p = 1/2): the criterion (Theorems 88 to 110) fails for exactly one set S0 of four points;
   * three of them are forced and have a cover by cycles of absent arrows; the fourth, z, has no loop, an
   * absent arrow to or from a forced point of S0, and at least two forced points of S0 have an arrow to z.
   */
  static boolean seedTie(boolean[][] e) {
    int m = e.length, s0 = -1;
    for (int mask = 0; mask < (1 << m) - 1; mask++) if (criterionRule(e, mask) == 0) { if (s0 >= 0) return false; s0 = mask; }
    if (s0 < 0 || Integer.bitCount(s0) != 4) return false;
    boolean[] forced = forcedPoints(e, s0);
    if (forced == null) return false;
    List<Integer> core = new ArrayList<>();
    int z = -1;
    for (int t = 0; t < m; t++) if ((s0 >> t & 1) != 0) { if (forced[t]) core.add(t); else z = t; }
    if (core.size() != 3 || z < 0 || e[z][z]) return false;
    if (!cycleCover(e, core, new int[3], new boolean[3], 0)) return false;
    boolean tied = false;
    int pins = 0;
    for (int t : core) { if (!e[z][t] || !e[t][z]) tied = true; if (e[t][z]) pins++; }
    return tied && pins >= 2;
  }

  /**
   * Theorem 106: five non-central points s, c, b, l1, l2 with s -> s absent, an absent arrow between c
   * and s and between b and c (in some direction), b -> l1 and b -> l2 absent; the set S0 of these
   * five points has all five among its forced points; and every other proper set of points is covered by
   * Theorems 88 and 90 (criterionRule != 0). Only frames with exactly five non-central points.
   */
  static boolean twoLeafTie(boolean[][] e) {
    // the other sets by Theorems 88, 90, 108, 109 only (addendum to Theorem 109), not 110 or 144
    return withLayers(true, true, false, false, () -> twoLeafTie0(e));
  }

  private static boolean twoLeafTie0(boolean[][] e) {
    int m = e.length;
    if (m != 6) return false;
    int s0 = (1 << m) - 2;                                // all non-central points
    for (int mask = 1; mask < (1 << m) - 1; mask++) if (mask != s0 && criterionRule(e, mask) == 0) return false;
    boolean[] forced = forcedPoints(e, s0);
    if (forced == null) return false;
    for (int s = 1; s < m; s++) {
      if (e[s][s] || !forced[s]) continue;
      for (int c = 1; c < m; c++) {
        if (c == s || !forced[c] || (e[c][s] && e[s][c])) continue;
        for (int b = 1; b < m; b++) {
          if (b == s || b == c || !forced[b] || (e[b][c] && e[c][b])) continue;
          int leaves = 0;
          for (int l = 1; l < m; l++) if (l != s && l != c && l != b && !e[b][l] && forced[l]) leaves++;
          if (leaves == 2) return true;
        }
      }
    }
    return false;
  }

  /** Frames that satisfy (X), resp. (Y), of Lemma 100 at p = 1/2, as (number of points, canonical code). */
  private static final long[] JOIN_X = {3L << 32 | 5, 4L << 32 | 215, 5L << 32 | 46973, 5L << 32 | 40699};
  private static final long[] JOIN_Y = {3L << 32 | 5, 3L << 32 | 11, 4L << 32 | 215, 4L << 32 | 221, 5L << 32 | 46973, 5L << 32 | 40699};

  /**
   * Lemma 100 with Lemmas 100 (a) and 101 (p = 1/2): the absent graph (absent arrows between distinct
   * non-central points) has exactly two components, and the two parts (the central point with the
   * points of one component) are frames from JOIN_X and JOIN_Y respectively.
   */
  static boolean joinPresent(boolean[][] e) {
    int m = e.length;
    int[] comp = new int[m];
    java.util.Arrays.fill(comp, -1);
    int nc = 0;
    for (int s0 = 1; s0 < m; s0++) if (comp[s0] < 0) {
      java.util.ArrayDeque<Integer> st = new java.util.ArrayDeque<>();
      st.push(s0); comp[s0] = nc;
      while (!st.isEmpty()) { int x = st.pop(); for (int y = 1; y < m; y++) if (comp[y] < 0 && y != x && (!e[x][y] || !e[y][x])) { comp[y] = nc; st.push(y); } }
      nc++;
    }
    if (nc != 2) return false;
    long[] part = new long[2];
    for (int c = 0; c < 2; c++) {
      List<Integer> pts = new ArrayList<>();
      pts.add(0);
      for (int i = 1; i < m; i++) if (comp[i] == c) pts.add(i);
      int k = pts.size();
      if (k > 6) return false;
      boolean[][] g = new boolean[k][k];
      for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) g[i][j] = e[pts.get(i)][pts.get(j)];
      part[c] = (long) k << 32 | canonical(k, encode(g));
    }
    return (contains(JOIN_X, part[0]) && contains(JOIN_Y, part[1])) || (contains(JOIN_X, part[1]) && contains(JOIN_Y, part[0]));
  }

  /**
   * Proposition 192 (p = 1/2): the absent graph has exactly two components, each with at least two points, and the
   * two parts satisfy (X) and (Y) of Lemma 100 respectively. (X) and (Y) hold for a part with a determined scheme of
   * Theorem 185 or 191 (every point of a connected part is small in it) and for the frames of JOIN_X; (Y) also for an
   * out-forest (Theorem 85 (a); a connected part has no free points) and for the frames of JOIN_Y.
   */
  static boolean joinOfSchemes(boolean[][] e) {
    int m = e.length;
    int[] comp = new int[m];
    java.util.Arrays.fill(comp, -1);
    int nc = 0;
    for (int s0 = 1; s0 < m; s0++) if (comp[s0] < 0) {
      java.util.ArrayDeque<Integer> st = new java.util.ArrayDeque<>();
      st.push(s0); comp[s0] = nc;
      while (!st.isEmpty()) { int x = st.pop(); for (int y = 1; y < m; y++) if (comp[y] < 0 && y != x && (!e[x][y] || !e[y][x])) { comp[y] = nc; st.push(y); } }
      nc++;
    }
    if (nc != 2) return false;
    boolean[] isX = new boolean[2], isY = new boolean[2];
    for (int c = 0; c < 2; c++) {
      List<Integer> pts = new ArrayList<>();
      pts.add(0);
      for (int i = 1; i < m; i++) if (comp[i] == c) pts.add(i);
      int k = pts.size();
      if (k < 3) return false;
      boolean[][] g = new boolean[k][k];
      for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) g[i][j] = e[pts.get(i)][pts.get(j)];
      long key = k <= 6 ? (long) k << 32 | canonical(k, encode(g)) : -1;
      isX[c] = contains(JOIN_X, key) || DeterminedSchemes.theorem185(g) || DeterminedSchemes.theorem191(g);
      isY[c] = isX[c] || contains(JOIN_Y, key) || outForest(g);
    }
    return (isX[0] && isY[1]) || (isX[1] && isY[0]);
  }

  /**
   * Theorem 107: a point z with arrows to every point and from every point except s and possibly
   * the hosted point y, where s has no loop, and points y, h, c with (I1)-(I3) of Theorem 64 for this s (h a host for y; among h, s, c
   * only c -> s and the loop at s absent; y -> s and y -> c). The loop at y is arbitrary.
   */
  static boolean anchorSeedSource(boolean[][] e) {
    int m = e.length;
    if (m != 6) return false;                            // the theorem has exactly five non-central points
    for (int z = 1; z < m; z++) {
      boolean src = true;
      for (int j = 0; j < m; j++) if (!e[z][j]) src = false;
      if (!src) continue;
      for (int s = 1; s < m; s++) {
        if (s == z || e[s][s] || e[s][z]) continue;
        for (int y = 1; y < m; y++) for (int h = 1; h < m; h++) for (int c = 1; c < m; c++) {
          if (y == z || h == z || c == z || y == s || h == s || c == s || y == h || y == c || h == c) continue;
          // (I4): every point other than s and y has an arrow to z (y -> z optional)
          boolean in = true;
          for (int j = 1; j < m; j++) if (j != s && j != y && !e[j][z]) in = false;
          if (!in) continue;
          boolean host = !e[h][y];
          for (int w = 1; w < m && host; w++) { if (!e[w][h]) host = false; if (w != y && !e[h][w]) host = false; }
          if (!host) continue;
          int[] hs = {h, s, c};
          boolean ok = true;
          for (int u : hs) for (int w : hs) {
            boolean shouldBeAbsent = (u == c && w == s) || (u == s && w == s);
            if (e[u][w] == shouldBeAbsent) ok = false;
          }
          if (ok && e[y][s] && e[y][c]) return true;
        }
      }
    }
    return false;
  }

  /**
   * Lemma 103 (p = 1/2): qualifying (frame, point) pairs, as (number of points, canonical code,
   * point): frame 5 point 2 (the seed), 215 point 3, 30191 point 4, 30639 its point without a loop,
   * 40699 point 3 and 46973 point 4 (the cluster Q of Theorem 79).
   */
  private static final int[][] SOURCE_ROLES = {{3, 5, 2}, {4, 215, 3}, {5, 30191, 4}, {5, 30639, -1}, {5, 40699, 3}, {5, 46973, 4}};

  /** Lemma 103: some source s, missed only by t, collapses to a frame of SOURCE_ROLES with t in the listed role. */
  static boolean sourceAdded(boolean[][] e) {
    int m = e.length;
    if (m < 4 || m > 7) return false;
    for (int s = 1; s < m; s++) {
      boolean src = true;
      for (int j = 0; j < m; j++) if (!e[s][j]) src = false;
      if (!src) continue;
      int t = -1, miss = 0;
      for (int j = 1; j < m; j++) if (!e[j][s]) { miss++; t = j; }
      if (miss != 1 || t == s) continue;
      boolean[][] g = without(e, s);
      int ti = t < s ? t : t - 1;                         // index of t in g
      int code = canonical(m - 1, encode(g));
      for (int[] r : SOURCE_ROLES) {
        if (r[0] != m - 1 || r[1] != code) continue;
        boolean[][] h = frame(m - 1, code);
        int point = r[2];
        if (point < 0) for (int i = 1; i < m - 1; i++) if (!h[i][i]) point = i;
        // is there an isomorphism g -> h sending ti to point?
        int[] perm = new int[m - 1];
        if (isoWith(g, h, perm, new boolean[m - 1], 1, ti, point)) return true;
      }
    }
    return false;
  }

  private static boolean isoWith(boolean[][] g, boolean[][] h, int[] p, boolean[] used, int i, int a, int b) {
    int m = g.length;
    if (i == m) {
      for (int x = 0; x < m; x++) for (int y = 0; y < m; y++) if (g[x][y] != h[p[x]][p[y]]) return false;
      return p[a] == b;
    }
    for (int j = 1; j < m; j++) if (!used[j]) {
      used[j] = true; p[i] = j;
      if (isoWith(g, h, p, used, i + 1, a, b)) return true;
      used[j] = false;
    }
    return false;
  }

  private static boolean contains(long[] a, long x) { for (long y : a) if (y == x) return true; return false; }

  /** The forced points of the set S (Theorem 88), or null if S is excluded. */
  static boolean[] forcedPoints(boolean[][] e, int mask) {
    int m = e.length;
    boolean[] small = new boolean[m];
    for (int i = 0; i < m; i++) small[i] = (mask >> i & 1) != 0;
    for (int a = 0; a < m; a++) for (int b = 0; b < m; b++) if (!small[a] && !small[b] && !e[a][b]) return null;
    java.util.Set<Integer> patterns = new java.util.HashSet<>();
    for (int a = 0; a < m; a++) if (!small[a]) {
      int pat = 0;
      boolean reached = true;
      for (int t = 0; t < m; t++) if (small[t]) { if (e[a][t]) pat |= 1 << t; if (!e[t][a]) reached = false; }
      if (reached) patterns.add(pat);
    }
    if (!patterns.contains(mask)) return null;
    boolean[] forced = new boolean[m];
    for (int t = 0; t < m; t++) if (small[t] && !patterns.contains(mask & ~(1 << t))) {
      forced[t] = true;
      for (int a = 0; a < m; a++) if (!small[a] && (!e[a][t] || !e[t][a])) return null;
    }
    return forced;
  }

  /** Whether equality is accepted in (S) when a cost comes from a capped or tied leaf (Theorem 92). */
  private static final ThreadLocal<Boolean> TIES = ThreadLocal.withInitial(() -> false);

  /**
   * Theorem 92 (p = 1/2): every set S is excluded, crudely bounded, or sharply bounded with leaves
   * where the costs may equal the gains if one of the costs is that of a capped or tied leaf. Then
   * the probability of a partition tends to 0 along all sizes outside a set of density 0.
   */
  static boolean criterionWithTies(boolean[][] e) {
    TIES.set(true);
    try {
      return criterion(e, true);
    } finally {
      TIES.set(false);
    }
  }

  /** Whether the sharp part may use leaves (Theorem 90) in the current thread. */
  private static final ThreadLocal<Boolean> LEAVES = ThreadLocal.withInitial(() -> true);

  /**
   * Theorem 88 for one set S of small points (bit i of mask: point i is small; point 0 may be
   * small). Returns 1, 2, 3 if S is excluded by (E1), (E2), (E3); 4 if it is crudely bounded;
   * 5 if it is sharply bounded; 0 if none of these.
   */
  static int criterionRule(boolean[][] e, int mask) {
    int m = e.length;
    boolean[] small = new boolean[m];
    for (int i = 0; i < m; i++) small[i] = (mask >> i & 1) != 0;
    for (int a = 0; a < m; a++) for (int b = 0; b < m; b++) if (!small[a] && !small[b] && !e[a][b]) return 1;
    java.util.Set<Integer> patterns = new java.util.HashSet<>();
    for (int a = 0; a < m; a++) if (!small[a]) {       // the large points that every small point has an arrow to
      int pat = 0;
      boolean reached = true;
      for (int t = 0; t < m; t++) if (small[t]) { if (e[a][t]) pat |= 1 << t; if (!e[t][a]) reached = false; }
      if (reached) patterns.add(pat);
    }
    if (!patterns.contains(mask)) return 2;
    boolean[] forced = new boolean[m];
    for (int t = 0; t < m; t++) if (small[t] && !patterns.contains(mask & ~(1 << t))) {
      forced[t] = true;
      for (int a = 0; a < m; a++) if (!small[a] && (!e[a][t] || !e[t][a])) return 3;
    }
    int[] anchor = new int[m];
    java.util.Arrays.fill(anchor, -1);
    if (crudelyBounded(e, small, forced, anchor, new boolean[m], 0)) return 4;
    boolean[] largeCap = new boolean[m], joint = new boolean[m];     // Theorem 108
    boolean jointOn = jointAllowed && JOINT_ON.get() && LEAVES.get();
    if (jointOn) for (int u = 0; u < m; u++) if (small[u]) {
      for (int a = 0; a < m; a++) if (!small[a] && !e[a][u]) largeCap[u] = true;
    }
    if (jointOn) for (int u = 0; u < m; u++) if (small[u]) for (int t = 0; t < m; t++) if (t != u && largeCap[t]) {
      boolean missed = false;                          // some pattern of a large point in G* omits both t and u
      for (int pat : patterns) if ((pat >> t & 1) == 0 && (pat >> u & 1) == 0) missed = true;
      if (!missed) joint[u] = true;
    }
    boolean[][] pairs = new boolean[m][m];
    if (jointOn && PAIR_ON.get()) for (int t = 0; t < m; t++) for (int u = 0; u < m; u++) if (t != u && largeCap[t] && largeCap[u]) {
      boolean missed = false;
      for (int pat : patterns) if ((pat >> t & 1) == 0 && (pat >> u & 1) == 0) missed = true;
      pairs[t][u] = !missed;
    }
    LARGE_CAP.set(largeCap); JOINT.set(joint); PAIR.set(pairs);
    if (sharplyBounded(e, small, forced)) return 5;
    return 0;
  }

  /**
   * Chooses the pendants: each small point gets no anchor, or a forced anchor to or from which it
   * has an absent arrow (a forced point anchors at most one pendant, and following anchors never
   * returns). Then checks the quadratic form on the points that are not pendants.
   */
  private static boolean crudelyBounded(boolean[][] e, boolean[] small, boolean[] forced, int[] anchor, boolean[] taken, int u) {
    int m = e.length;
    if (u == m) {
      for (int x = 0; x < m; x++) {
        int y = x, steps = 0;
        while (anchor[y] >= 0) { y = anchor[y]; if (++steps > m) return false; }
      }
      boolean[] in = new boolean[m];
      for (int x = 0; x < m; x++) in[x] = small[x] && anchor[x] < 0;
      return formNegative(e, in, forced);
    }
    if (crudelyBounded(e, small, forced, anchor, taken, u + 1)) return true;
    if (!small[u]) return false;
    for (int t = 0; t < m; t++) if (t != u && forced[t] && !taken[t] && (!e[u][t] || !e[t][u])) {
      anchor[u] = t; taken[t] = true;
      boolean ok = crudelyBounded(e, small, forced, anchor, taken, u + 1);
      anchor[u] = -1; taken[t] = false;
      if (ok) return true;
    }
    return false;
  }

  /** The form Q of Theorem 88 on the points marked in: sum of kappa_u minus kappa_c kappa_u over the absent arrows used. */
  private static int form(boolean[][] e, boolean[] in, boolean[] forced, int[] kappa) {
    int m = e.length, q = 0;
    for (int u = 0; u < m; u++) if (in[u]) q += kappa[u];
    for (int c = 0; c < m; c++) for (int u = 0; u < m; u++) if (in[c] && in[u] && !e[c][u]) {
      if (c == u && !forced[u]) continue;
      q -= kappa[c] * kappa[u];
    }
    return q;
  }

  /**
   * For every set H of points that are not forced points without a loop: f(beta) = Q(kappa), with
   * kappa = beta on H, 1 on the other forced points and 0 elsewhere, has f(2) <= -1, is
   * non-increasing for beta >= 2, and is not constant unless H is empty. f is a quadratic with
   * integer coefficients, f = -A beta^2 + C beta + D with A >= 0, so f(2), f(3), f(4) decide.
   */
  private static boolean formNegative(boolean[][] e, boolean[] in, boolean[] forced) {
    int m = e.length;
    List<Integer> free = new ArrayList<>();
    for (int u = 0; u < m; u++) if (in[u] && !(forced[u] && !e[u][u])) free.add(u);
    for (int h = 0; h < (1 << free.size()); h++) {
      int[] f = new int[3];
      for (int beta = 2; beta <= 4; beta++) {
        int[] kappa = new int[m];
        for (int u = 0; u < m; u++) if (in[u]) kappa[u] = forced[u] ? 1 : 0;
        for (int i = 0; i < free.size(); i++) if ((h >> i & 1) != 0) kappa[free.get(i)] = beta;
        f[beta - 2] = form(e, in, forced, kappa);
      }
      int twoA = -(f[2] - 2 * f[1] + f[0]);
      if (f[0] > -1) return false;                              // f(2) <= -1
      if (2 * (f[1] - f[0]) + twoA > 0) return false;           // f'(2) = C - 4A <= 0
      if (h != 0 && f[1] >= f[0]) return false;                 // not constant
    }
    return true;
  }

  /**
   * Theorems 88 and 90, sharply bounded (for p = 1/2; without leaves this is Theorem 88). A set of forced points, the core, is covered by
   * disjoint cycles of absent arrows (a point without a loop; two points without arrows between
   * them; three or more points, each consecutive pair with an absent arrow in at least one
   * direction). Every other small point gets a role:
   * <ul>
   *   <li>leaf of a core point t, by an absent arrow to or from t;
   *   <li>pendant of a forced point t outside the core, by an absent arrow to or from t (a point
   *       has at most one pendant, and following pendants never returns);
   *   <li>paid.
   * </ul>
   * Every other absent arrow among the small points (not inside the core) may be given to one of
   * its ends: to a leaf (any such arrow, its own absent loop included), or to a paid point if the
   * other end is forced (its own absent loop if it is forced itself). A paid point needs e >= 2
   * arrows. If i forced points have an arrow to it (pins), it gains the least value of
   * k (e - 1) + i log2(1 / (1 - 2^-k)) over k >= 1. A leaf with d arrows weakens its anchor by
   * 2^-d; an anchor weakened by theta < 1 in all costs log2(1 / (1 - theta)). An anchor with a
   * single leaf that is capped (the leaf is forced and has a forced pendant) costs at most 2. An
   * anchor with a single leaf that is tied (the leaf is forced, and it was given d >= 1 arrows or
   * has an absent arrow to or from a paid point that was given to the paid point) costs at most
   * 2 - d.
   * Several leaves of the same core point may be merged instead (see sharpMerged).
   * The costs must be less than the gains. Without leaves the condition does not depend on p
   * (the costs are 0 and every gain is at least 1); with leaves it is for p = 1/2.
   */
  private static boolean sharplyBounded(boolean[][] e, boolean[] small, boolean[] forced) {
    int m = e.length;
    List<Integer> r = new ArrayList<>();
    for (int u = 0; u < m; u++) if (small[u] && forced[u]) r.add(u);
    for (int sub = (1 << r.size()) - 1; sub >= 0; sub--) {
      List<Integer> core = new ArrayList<>();
      boolean[] inCore = new boolean[m];
      for (int i = 0; i < r.size(); i++) if ((sub >> i & 1) != 0) { core.add(r.get(i)); inCore[r.get(i)] = true; }
      if (!cycleCover(e, core, new int[core.size()], new boolean[core.size()], 0)) continue;
      int[] role = new int[m], anchor = new int[m];
      java.util.Arrays.fill(anchor, -1);
      if (sharpRoles(e, small, forced, inCore, role, anchor, new boolean[m], 0)) return true;
    }
    return false;
  }

  private static final int PAID = 0, LEAF = 1, PENDANT = 2, FREE = 3;

  /** For counts: switch off the gain from pins, the capped leaves of Theorem 90, tied or merged leaves, or Theorem 108. */
  static boolean pinsAllowed = true, cappedAllowed = true, tiedAllowed = true, mergedAllowed = true, jointAllowed = true, pinnedAllowed = true;
  /** Theorem 144: merged leaves that all send an arrow to a paid point u count as pins of u (switch off for counts). */
  static boolean pinFamilyAllowed = true;

  /**
   * Theorem 108, for the current set S (set by criterionRule): LARGE_CAP[u] if some large point has
   * no arrow to u (so more than B' outside points miss P_u, and |P_u| < K); JOINT[u] if there is a
   * small t != u with LARGE_CAP[t] such that no pattern of a large point of G* omits both t and u
   * (then |P_u| exceeds any fixed J, and a paid u gains any fixed amount).
   */
  private static final ThreadLocal<boolean[]> LARGE_CAP = new ThreadLocal<>(), JOINT = new ThreadLocal<>();

  /** Theorem 109: PAIR[t][u] if t != u are both capped by a large point and no pattern of G* omits both (a joint pair). */
  private static final ThreadLocal<boolean[][]> PAIR = new ThreadLocal<>();

  /** Whether Theorem 108 is used in the current thread (see criterionWithoutJoint). */
  private static final ThreadLocal<Boolean> JOINT_ON = ThreadLocal.withInitial(() -> true);

  /** Whether Theorem 109 (joint pairs) is used in the current thread (see criterionWithoutPairs). */
  private static final ThreadLocal<Boolean> PAIR_ON = ThreadLocal.withInitial(() -> true);

  /** Whether Theorem 110 (pinned leaves, free partners) is used in the current thread. */
  private static final ThreadLocal<Boolean> PINNED_ON = ThreadLocal.withInitial(() -> true);

  /** criterion(e, true) with Theorems 108 and 109 but without Theorem 110 (thread-safe; for labelling). */
  /** Whether Theorem 144 (pinning families of merged leaves) is used in the current thread (for labelling). */
  private static final ThreadLocal<Boolean> PIN_FAMILY_ON = ThreadLocal.withInitial(() -> true);

  /** Runs f with the extensions of Theorem 90 switched as given (108, 109, 110, 144), restoring the switches after. */
  private static boolean withLayers(boolean joint, boolean pair, boolean pinned, boolean pinFamily, java.util.function.BooleanSupplier f) {
    boolean j = JOINT_ON.get(), pr = PAIR_ON.get(), pn = PINNED_ON.get(), pf = PIN_FAMILY_ON.get();
    JOINT_ON.set(j && joint); PAIR_ON.set(pr && pair); PINNED_ON.set(pn && pinned); PIN_FAMILY_ON.set(pf && pinFamily);
    try {
      return f.getAsBoolean();
    } finally {
      JOINT_ON.set(j); PAIR_ON.set(pr); PINNED_ON.set(pn); PIN_FAMILY_ON.set(pf);
    }
  }

  /** criterion(e, true) without Theorem 144 (thread-safe; for labelling). */
  static boolean criterionWithoutPinFamily(boolean[][] e) {
    PIN_FAMILY_ON.set(false);
    try {
      return criterion(e, true);
    } finally {
      PIN_FAMILY_ON.set(true);
    }
  }

  static boolean criterionWithoutPinned(boolean[][] e) {
    PINNED_ON.set(false);
    try {
      return criterion(e, true);
    } finally {
      PINNED_ON.set(true);
    }
  }

  /** criterion(e, true) with Theorem 108 but without Theorems 109 and 110 (thread-safe; for labelling). */
  static boolean criterionWithoutPairs(boolean[][] e) {
    PAIR_ON.set(false); PINNED_ON.set(false);
    try {
      return criterion(e, true);
    } finally {
      PAIR_ON.set(true); PINNED_ON.set(true);
    }
  }

  /** criterion(e, true) without the changes of Theorems 108, 109 and 110 (switching off JOINT_ON also switches off Theorem 110; thread-safe; for labelling). */
  static boolean criterionWithoutJoint(boolean[][] e) {
    JOINT_ON.set(false);
    try {
      return criterion(e, true);
    } finally {
      JOINT_ON.set(true);
    }
  }

  /** The gain given to a jointly forced paid point: any fixed amount works; this exceeds every sum of costs. */
  private static final double JOINT_GAIN = 1000;

  /** For analysis only (not thread-safe): the least value of costs minus gains seen since it was last reset. */
  static double sharpBest = Double.POSITIVE_INFINITY;

  /**
   * The gain of a paid point with e >= 2 given arrows and i pins, for p = 1/2: the least value of
   * k (e - 1) + i log2(1 / (1 - 2^-k)) over k >= 1 (k is the number of points of its cluster).
   */
  static double paidGain(int e, int pins) {
    double best = Double.POSITIVE_INFINITY;
    for (int k = 1; k <= 64; k++) best = Math.min(best, k * (e - 1.0) - pins * Math.log(1 - Math.pow(0.5, k)) / Math.log(2));
    return best;
  }

  private static boolean sharpRoles(boolean[][] e, boolean[] small, boolean[] forced, boolean[] inCore,
                                    int[] role, int[] anchor, boolean[] hasPendant, int u) {
    int m = e.length;
    if (u == m) {
      for (int x = 0; x < m; x++) {                    // following pendants never returns
        int y = x, steps = 0;
        while (role[y] == PENDANT && anchor[y] >= 0) { y = anchor[y]; if (++steps > m) return false; }
      }
      return sharpArrows(e, small, forced, inCore, role, anchor);
    }
    if (!small[u] || inCore[u]) return sharpRoles(e, small, forced, inCore, role, anchor, hasPendant, u + 1);
    role[u] = PAID; anchor[u] = -1;
    if (sharpRoles(e, small, forced, inCore, role, anchor, hasPendant, u + 1)) return true;
    for (int t = 0; t < m; t++) if (t != u && small[t] && (!e[u][t] || !e[t][u])) {
      if (inCore[t]) {
        if (!LEAVES.get()) continue;
        role[u] = LEAF; anchor[u] = t;
        if (sharpRoles(e, small, forced, inCore, role, anchor, hasPendant, u + 1)) return true;
      } else if (forced[t] && !hasPendant[t]) {
        role[u] = PENDANT; anchor[u] = t; hasPendant[t] = true;
        boolean ok = sharpRoles(e, small, forced, inCore, role, anchor, hasPendant, u + 1);
        hasPendant[t] = false;
        if (ok) return true;
      }
    }
    boolean[][] pr = PAIR.get();                       // Theorem 110: a free partner of a joint pair
    if (pinnedAllowed && JOINT_ON.get() && PINNED_ON.get() && pr != null) for (int t = 0; t < m; t++)
      if (pr[t][u] && !inCore[t] && !e[t][u] && !e[u][t] && !e[u][u]) {
        role[u] = FREE; anchor[u] = t;
        if (sharpRoles(e, small, forced, inCore, role, anchor, hasPendant, u + 1)) return true;
      }
    role[u] = PAID; anchor[u] = -1;
    return false;
  }

  /**
   * Theorem 90, merged leaves (p = 1/2). The m >= 2 leaves of a core point t are counted through
   * their union: they must all be forced, have their absent arrow to t in the same direction and
   * carry no pendants, and some paid point u must have an absent arrow to all of them or from all
   * of them. Such a direction counts as m arrows for u; the other arrows between u and these
   * leaves are not used. The core point then costs log2((1+m)^(1+m) / m^m). A core point with a
   * single leaf costs 2 if the leaf is forced and is capped or has an absent arrow to or from a
   * paid point. All other absent arrows between a paid point and a forced point go to the paid point.
   */
  private static boolean sharpMerged(boolean[][] e, boolean[] small, boolean[] forced, boolean[] inCore, int[] role, int[] anchor, boolean[][] used) {
    int m = e.length;
    int[] leaves = new int[m];
    boolean anyMerged = false;
    for (int u = 0; u < m; u++) if (small[u] && !inCore[u] && role[u] == LEAF) { leaves[anchor[u]]++; if (!forced[u]) return false; }
    boolean[] merged = new boolean[m];
    for (int u = 0; u < m; u++) if (small[u] && !inCore[u] && role[u] == LEAF && leaves[anchor[u]] >= 2) { merged[u] = true; anyMerged = true; }
    if (!anyMerged) return false;
    for (int w = 0; w < m; w++) if (small[w] && !inCore[w] && role[w] == PENDANT && merged[anchor[w]]) return false;
    int[] given = new int[m];
    double cost = 0;
    for (int t = 0; t < m; t++) if (leaves[t] >= 2) {
      boolean allTo = true, allFrom = true;
      for (int l = 0; l < m; l++) if (merged[l] && anchor[l] == t) { if (e[l][t]) allTo = false; if (e[t][l]) allFrom = false; }
      if (!allTo && !allFrom) return false;
      int common = 0;
      for (int u = 0; u < m; u++) if (small[u] && !inCore[u] && role[u] == PAID) {
        boolean out = true, in = true;
        for (int l = 0; l < m; l++) if (merged[l] && anchor[l] == t) { if (e[l][u]) out = false; if (e[u][l]) in = false; }
        int c = (out ? 1 : 0) + (in ? 1 : 0);
        common += c;
        given[u] += leaves[t] * c;
      }
      if (common == 0) return false;
      int k = leaves[t];
      cost += ((k + 1) * Math.log(k + 1) - k * Math.log(k)) / Math.log(2);
    } else if (leaves[t] == 1) {
      int l = -1;
      for (int x = 0; x < m; x++) if (small[x] && !inCore[x] && role[x] == LEAF && anchor[x] == t) l = x;
      boolean ok = false;
      for (int w = 0; w < m; w++) if (small[w] && !inCore[w]) {
        if (role[w] == PENDANT && anchor[w] == l && forced[w]) ok = true;
        if (role[w] == PAID && (!e[l][w] || !e[w][l])) ok = true;
      }
      if (!ok) return false;
      cost += 2;
    }
    double gain = 0;
    for (int u = 0; u < m; u++) if (small[u] && !inCore[u] && role[u] == PAID) {
      int g = given[u], pins = 0;
      if (forced[u] && !e[u][u]) g++;
      for (int x = 0; x < m; x++) if (x != u && small[x] && forced[x] && !merged[x]) {
        // an arrow between two forced paid points is given to the one with the smaller number
        boolean mine = !(role[x] == PAID && !inCore[x] && forced[u] && x < u);
        if (mine && !e[u][x] && !used[u][x]) g++;
        if (mine && !e[x][u] && !used[x][u]) g++;
        if (e[x][u]) pins++;
      }
      if (g < 2) return false;
      if (pinFamilyAllowed && PIN_FAMILY_ON.get()) for (int t = 0; t < m; t++) if (leaves[t] >= 2) {   // Theorem 144: a pinning family
        boolean all = true;
        for (int l = 0; l < m; l++) if (merged[l] && anchor[l] == t && !e[l][u]) all = false;
        if (all) pins += leaves[t];
      }
      gain += paidGain(g, pinsAllowed ? pins : 0);
    }
    return cost - gain < -1e-9;
  }

  /**
   * Gives the free absent arrows to their ends so that costs minus gains is least; true if negative. Tries merged leaves first.
   * Theorem 109: a joint pair (two small points, each capped by a large point, missed together by no pattern of G*) gains
   * as much as needed through an absent arrow between them or through two absent loops; the arrows used for that gain are
   * reserved and given to nobody. A core point that is a cycle by itself and whose m >= 2 leaves are all capped by large
   * points costs (m + 1) log2(m + 1).
   */
  private static boolean sharpArrows(boolean[][] e, boolean[] small, boolean[] forced, boolean[] inCore, int[] role, int[] anchor) {
    int m = e.length;
    boolean[][] used = new boolean[m][m];                 // the arrow that makes u a leaf or pendant; the arrows of a free partner
    boolean free = false;
    for (int u = 0; u < m; u++) if (small[u] && !inCore[u] && role[u] == FREE) {
      int t = anchor[u];
      if (role[t] == FREE) return false;                 // the partner of a free point has a role of its own
      used[t][u] = used[u][t] = used[u][u] = true;
      free = true;
    }
    for (int u = 0; u < m; u++) if (small[u] && !inCore[u] && role[u] != PAID && role[u] != FREE) {
      int t = anchor[u];
      if (!e[u][t]) used[u][t] = true; else used[t][u] = true;
    }
    if (!free && mergedAllowed && sharpMerged(e, small, forced, inCore, role, anchor, used)) return true;
    if (sharpPick(e, small, forced, inCore, role, anchor, used, free ? JOINT_GAIN : 0)) return true;
    if (free) return false;
    boolean[][] pair = PAIR.get();
    if (pair == null) return false;
    for (int t = 0; t < m; t++) for (int u = t + 1; u < m; u++) {
      if (!pair[t][u] || inCore[t] || inCore[u]) continue;
      List<int[][]> options = new ArrayList<>();          // the reserved arrows of each way to gain
      if (!e[t][u] && !used[t][u]) options.add(new int[][] {{t, u}});
      if (!e[u][t] && !used[u][t]) options.add(new int[][] {{u, t}});
      if (!e[t][t] && !e[u][u]) options.add(new int[][] {{t, t}, {u, u}});
      for (int[][] opt : options) {
        boolean[][] res = new boolean[m][];
        for (int i = 0; i < m; i++) res[i] = used[i].clone();
        for (int[] a : opt) res[a[0]][a[1]] = true;
        if (sharpPick(e, small, forced, inCore, role, anchor, res, JOINT_GAIN)) return true;
      }
    }
    return false;
  }

  /** The choice of the given arrows for fixed roles and reserved arrows; extraGain is added to the gains. */
  private static boolean sharpPick(boolean[][] e, boolean[] small, boolean[] forced, boolean[] inCore, int[] role, int[] anchor,
                                   boolean[][] used, double extraGain) {
    int m = e.length;
    List<int[]> choice = new ArrayList<>();               // arrows that can go to either end
    int[] got = new int[m];
    for (int c = 0; c < m; c++) for (int u = 0; u < m; u++) {
      if (!small[c] || !small[u] || e[c][u] || used[c][u] || (inCore[c] && inCore[u])) continue;
      boolean toC = !inCore[c] && (role[c] == LEAF || (role[c] == PAID && forced[u]));
      boolean toU = c != u && !inCore[u] && (role[u] == LEAF || (role[u] == PAID && forced[c]));
      if (toC && toU) choice.add(new int[] {c, u});
      else if (toC) got[c]++;
      else if (toU) got[u]++;
    }
    for (int pick = 0; pick < (1 << choice.size()); pick++) {
      int[] g = got.clone();
      int[] shared = new int[m];                           // arrows between a forced leaf and a paid point, given to the paid point
      for (int i = 0; i < choice.size(); i++) {
        int to = choice.get(i)[(pick >> i) & 1], other = choice.get(i)[1 - ((pick >> i) & 1)];
        g[to]++;
        if (role[to] == PAID && role[other] == LEAF && !inCore[other]) shared[other]++;
      }
      double gain = extraGain, cost = 0;
      boolean lattice = false;                             // some cost is that of a capped or tied leaf
      double[] theta = new double[m];
      int[] leaves = new int[m], capped = new int[m], cappedLarge = new int[m];
      boolean[] ownCycles = new boolean[m];                // core points that take the cost of Theorem 109 and must be cycles by themselves
      double[] selfCap = new double[m];                    // cost of an anchor whose single leaf is forced and tied: 2 - d
      boolean ok = true;
      int[] pinsOf = new int[m];
      for (int u = 0; u < m && ok; u++) if (small[u] && !inCore[u]) {
        if (role[u] == PAID) {
          if (g[u] < 2) { ok = false; break; }
          int pins = 0;                                    // forced points with an arrow to u
          if (pinsAllowed) for (int t = 0; t < m; t++) if (t != u && small[t] && forced[t] && e[t][u]) pins++;
          pinsOf[u] = pins;
          boolean[] jt = JOINT.get();
          gain += jt != null && jt[u] ? JOINT_GAIN : paidGain(g[u], pins);
        } else if (role[u] == LEAF) {
          leaves[anchor[u]]++;
          theta[anchor[u]] += Math.pow(0.5, g[u]);         // 1 if the leaf got no arrow
          boolean cap = false;                             // a forced leaf with a forced pendant is capped
          if (cappedAllowed && forced[u]) for (int w = 0; w < m; w++) if (small[w] && !inCore[w] && role[w] == PENDANT && anchor[w] == u && forced[w]) cap = true;
          boolean[] lc = LARGE_CAP.get();
          if (!cap && lc != null && lc[u]) { cap = true; cappedLarge[anchor[u]]++; }   // Theorem 108: a leaf capped by a large point
          if (cap) capped[anchor[u]]++;
          selfCap[anchor[u]] = tiedAllowed && forced[u] && g[u] + shared[u] >= 1 ? 2.0 - g[u] : Double.POSITIVE_INFINITY;
        }
      }
      if (!ok) continue;
      double[] stdCost = new double[m];
      for (int t = 0; t < m; t++) if (leaves[t] > 0) {
        double c = theta[t] < 1 - 1e-12 ? -Math.log(1 - theta[t]) / Math.log(2) : Double.POSITIVE_INFINITY;
        double c4 = Double.POSITIVE_INFINITY;                         // the costs that come from Lemma 89
        if (leaves[t] == 1 && capped[t] == 1) c4 = 2.0;               // log_{1/q} 4 at q = 1/2
        if (leaves[t] == 1) c4 = Math.min(c4, selfCap[t]);            // log_{1/q} 4 - d
        double c5 = Double.POSITIVE_INFINITY;                         // Theorem 109: (m+1)^((m+1)L)
        if (jointAllowed && JOINT_ON.get() && PAIR_ON.get() && leaves[t] >= 2 && cappedLarge[t] == leaves[t] && !e[t][t])
          c5 = (leaves[t] + 1) * Math.log(leaves[t] + 1) / Math.log(2);
        if (c5 < Math.min(c, c4)) { c4 = c5; ownCycles[t] = true; }
        // Theorem 92 accepts equality only for the costs of Lemma 89 that it states (not for Theorem 108)
        boolean only108 = cappedLarge[t] >= 1 && !(leaves[t] == 1 && selfCap[t] <= 2.0);
        if (c4 <= c && c4 < Double.POSITIVE_INFINITY && !only108) lattice = true;
        stdCost[t] = Math.min(c, c4);
        if (stdCost[t] == Double.POSITIVE_INFINITY) ok = false; else cost += stdCost[t];
      }
      if (ok && !ownCycle(e, inCore, ownCycles)) ok = false;   // one cycle decomposition with all of them as single points
      if (ok && cost - gain < sharpBest) sharpBest = cost - gain;
      if (ok && cost - gain < -1e-9) return true;
      if (ok && TIES.get() && lattice && cost - gain < 1e-9) return true;   // Theorem 92: equality
      if (pinnedAllowed && JOINT_ON.get() && PINNED_ON.get() && sharpPinned(e, small, forced, inCore, role, anchor, g, leaves, stdCost, ownCycles, pinsOf, extraGain))
        return true;
    }
    return false;
  }

  /**
   * Theorem 110: a core point t without a loop, a cycle by itself, whose only leaf l has an arrow to a paid point u. Every
   * point of P_l must send an arrow into P_u, which thins the leaf to the weight 1 - 2^-|P_u|; t then costs at most
   * n^|P_u|, which is paid for by counting u with one absent arrow fewer and without l as a pin. Tries every such
   * assignment (each core point with a single leaf either keeps its cost or is coupled to one paid point).
   */
  private static boolean sharpPinned(boolean[][] e, boolean[] small, boolean[] forced, boolean[] inCore, int[] role, int[] anchor,
                                     int[] g, int[] leaves, double[] stdCost, boolean[] ownCycles, int[] pinsOf, double extraGain) {
    int m = e.length;
    List<Integer> ts = new ArrayList<>();
    List<List<Integer>> cands = new ArrayList<>();
    int[] leafOf = new int[m];
    for (int x = 0; x < m; x++) if (small[x] && !inCore[x] && role[x] == LEAF) leafOf[anchor[x]] = x;
    for (int t = 0; t < m; t++) if (leaves[t] == 1 && !e[t][t]) {
      List<Integer> c = new ArrayList<>();
      for (int u = 0; u < m; u++) if (small[u] && !inCore[u] && role[u] == PAID && e[leafOf[t]][u]) c.add(u);
      if (!c.isEmpty()) { ts.add(t); cands.add(c); }
    }
    if (ts.isEmpty()) return false;
    int[] pick = new int[ts.size()];                     // 0: keep the cost; i: coupled to the i-th candidate
    while (true) {
      boolean any = false;
      for (int p : pick) if (p > 0) any = true;
      if (any) {
        double cost = 0, gain = extraGain;
        boolean ok = true;
        boolean[] own = ownCycles.clone();
        int[] coupled = new int[m], lostPins = new int[m];
        for (int i = 0; i < ts.size(); i++) {
          int t = ts.get(i);
          if (pick[i] == 0) continue;
          int u = cands.get(i).get(pick[i] - 1), l = leafOf[t];
          coupled[u]++;
          if (pinsAllowed && forced[l]) lostPins[u]++;      // l was counted as a pin of u
          own[t] = true;
        }
        for (int t = 0; t < m && ok; t++) if (leaves[t] > 0) {
          int i = ts.indexOf(t);
          if (i >= 0 && pick[i] > 0) continue;
          if (stdCost[t] == Double.POSITIVE_INFINITY) ok = false; else cost += stdCost[t];
        }
        boolean[] jt = JOINT.get();
        for (int u = 0; u < m && ok; u++) if (small[u] && !inCore[u] && role[u] == PAID) {
          int eu = g[u] - coupled[u];
          if (eu < 2) { ok = false; break; }
          gain += jt != null && jt[u] ? JOINT_GAIN : paidGain(eu, pinsOf[u] - lostPins[u]);
        }
        if (ok && ownCycle(e, inCore, own) && cost - gain < -1e-9) return true;
      }
      int i = 0;
      while (i < pick.length && pick[i] == cands.get(i).size()) { pick[i] = 0; i++; }
      if (i == pick.length) return false;
      pick[i]++;
    }
  }

  /** Whether the core minus the marked points has a cycle cover, so that the marked points (without loops) can be cycles by themselves. */
  private static boolean ownCycle(boolean[][] e, boolean[] inCore, boolean[] single) {
    List<Integer> rest = new ArrayList<>();
    for (int x = 0; x < e.length; x++) if (inCore[x] && !single[x]) rest.add(x);
    return cycleCover(e, rest, new int[rest.size()], new boolean[rest.size()], 0);
  }

  /** A permutation of r each of whose cycles is a cycle of absent arrows. */
  private static boolean cycleCover(boolean[][] e, List<Integer> r, int[] sigma, boolean[] used, int i) {
    int n = r.size();
    if (i == n) {
      for (int x = 0; x < n; x++) {
        int a = r.get(x), b = r.get(sigma[x]);
        if (sigma[x] == x) { if (e[a][a]) return false; }
        else if (sigma[sigma[x]] == x) { if (e[a][b] || e[b][a]) return false; }
        else if (e[a][b] && e[b][a]) return false;
      }
      return true;
    }
    for (int j = 0; j < n; j++) if (!used[j]) {
      used[j] = true; sigma[i] = j;
      if (cycleCover(e, r, sigma, used, i + 1)) return true;
      used[j] = false;
    }
    return false;
  }

  /**
   * Corollaries 165 and 166: f is a frame without complete points, obtained from a frame with complete points that no
   * earlier rule settles. Returns the status of the frame with the complete points (that of f under the presence
   * theorems from 100 on, by Lemma 81 or Lemma 163; OSCILLATING for the frames of Theorem 147 and Corollary 94), or
   * null. If Theorem 71 or 92 holds for the frame itself (almostAbsentItself), only OSCILLATING is returned: presence
   * would contradict those theorems.
   */
  static Status withCompletePoints(boolean[][] f, boolean almostAbsentItself) {
    Status st = null;
    if (chainWithTwoChoices(f) || treeFrame(f) || mutualPairDoubled(f) || mutualPairBoth(f) || mutualPairTyped(f) || mutualPairMissed(f)
        || threeCyclePendant(f) || trianglePendant(f) || mutualPairMissedFourth(f) || mutualPairPendantMissed(f) || bipartitePath(f) || coreWithLeaf(f)) st = Status.MOMENT;
    else if (joinPresent(f)) st = Status.JOIN;
    else if (sourceAdded(f) || anchorSeedSource(f) || anchorSeedSourceFree(f)) st = Status.SOURCE;
    else if (seedClass(f) > 0 || seedClassMissed(f) || seedClassKernel(f) || seedClassAvoided(f) || seedClassIndependentMissed(f) || seedClassInnerSet(f)
        || seedSplitClass(f) || seedClassTypedAtT(f) || seedThreeLevelChain(f)) st = Status.CHAIN;
    else if (anchorSeedSplitClass(f)) st = Status.ANCHORED;
    else if (mutualPairSeedHosts(f)) st = Status.MOMENT;
    else if (anchorSeedTwoParts(f)) st = Status.ANCHORED;
    else if (thinAnchor215(f)) st = Status.MOMENT;
    else if (chainSourcePresent(f)) st = Status.CHAIN;
    else if (anchorSetInSeedClass(f)) st = Status.ANCHORED;
    else if (seedTwoPartsTwoLeaves(f)) st = Status.CHAIN;
    else if (pairRegionLeaf(f)) st = Status.MOMENT;
    else if (seedClassSharedLeaf(f)) st = Status.CHAIN;
    else if ((anchoredMutualPair(f) && criterionWithTies(f)) || cutOffReachedByAnchor(f)) st = Status.OSCILLATING;
    if (st != null && st != Status.OSCILLATING && almostAbsentItself) return null;
    return st;
  }

  /**
   * The status of one frame, by the first rule that applies. bespoke: whether it is one of the
   * 3-point frames K5, K9. TRANSFER uses the classification of all smaller frames.
   */
  static Status status(boolean[][] e, boolean bespoke) {
    boolean[][] e0 = withoutCompletePoints(e);   // Corollary 82 for the rules of the theorems in its table (59, 61, 62, 77, 79); Corollaries 165, 166 below for the others
    Status st, st0;
    if (hasKernel(e)) st = Status.KERNEL;
    else if (hasAbsentImage(e)) st = Status.TRANSFER;
    else if (bespoke) st = Status.BESPOKE;
    else if (sparse(e)) st = Status.SPARSE;
    else if (merged(e) > 0) st = Status.MERGED;
    else if (criticalCycle(e) >= 0) st = Status.CYCLE;
    else if (sparseSubset(e) >= 0) st = Status.SPARSE;
    else if (cutOff(e) > 0) st = Status.CUTOFF;
    else if (criterion(e, false)) st = Status.CRITERION;
    else if (criterion(e, true)) st = Status.LEAVES;
    else if (chainTie(e) || twoLeafTie(e) || seedTie(e) || pairTwoLeafTie(e)) st = Status.TIE;   // ... Theorem 145
    else if (cutOffMissedByAnchor(e) || chainSourceAbsent(e) || missedAnchorAndSeed(e)) st = Status.CUTOFF;   // Theorems 146, 148, 151
    else if (anchors(e) >= 0) st = Status.ANCHOR;
    else if (seed(e) > 0 || outTree(e0)) st = Status.SEED;
    else if (secondMoment(e)) st = Status.MOMENT;
    else if (anchoredOutSeed(e) > 0) st = Status.ANCHORED;
    else if (chainSeed(e0) || chainSeed5(e0) || chainSeed15831(e0)) st = Status.CHAIN;
    else if (determinedChain(e0) || anchorSeed(e) || chainWithChoice(e0) || mutualPair(e0) || chainWithTwoChoices(e) || treeFrame(e) || mutualPairDoubled(e) || mutualPairBoth(e) || mutualPairTyped(e) || mutualPairMissed(e) || threeCyclePendant(e) || trianglePendant(e)
        || mutualPairMissedFourth(e) || mutualPairPendantMissed(e) || bipartitePath(e) || coreWithLeaf(e)) st = Status.MOMENT;   // ... Theorems 131, 135, 136, 138
    else if (outForest(e)) st = Status.SEED;
    else if (anchoredOutForest(e) || anchoredInStar(e)) st = Status.ANCHORED;
    else if (joinPresent(e)) st = Status.JOIN;
    else if (sourceAdded(e) || anchorSeedSource(e) || anchorSeedSourceFree(e)) st = Status.SOURCE;   // Lemma 103, Theorems 107, 139
    else if (seedClass(e) > 0 || seedClassMissed(e) || seedClassKernel(e) || seedClassAvoided(e) || seedClassIndependentMissed(e) || seedClassInnerSet(e) || seedSplitClass(e)
        || seedClassTypedAtT(e) || seedThreeLevelChain(e)) st = Status.CHAIN;   // Theorems 112, 114, 124, 126 to 130, 132, 133
    else if (anchorSeedSplitClass(e)) st = Status.ANCHORED;   // Theorem 140
    else if (mutualPairSeedHosts(e)) st = Status.MOMENT;   // Theorem 141 (placed last, so that its other classes keep their earlier statuses)
    else if (anchorSeedTwoParts(e)) st = Status.ANCHORED;   // Theorem 142
    else if (thinAnchor215(e)) st = Status.MOMENT;   // Theorem 143
    else if (chainSourcePresent(e)) st = Status.CHAIN;   // Theorem 149
    else if (anchorSetInSeedClass(e)) st = Status.ANCHORED;   // Theorem 150
    else if (seedTwoPartsTwoLeaves(e)) st = Status.CHAIN;   // Theorem 153
    else if (pairRegionLeaf(e)) st = Status.MOMENT;   // Theorem 155
    else if (seedClassSharedLeaf(e)) st = Status.CHAIN;   // Theorem 158
    else if (oscillating(e) || (anchoredMutualPair(e) && criterionWithTies(e)) || cutOffReachedByAnchor(e)) st = Status.OSCILLATING;   // ... Theorem 147   // Corollary 74; Corollary 94
    else if (e0.length < e.length && (st0 = withCompletePoints(e0, almostAbsent(e) || criterionWithTies(e))) != null) st = st0;   // Corollaries 165, 166
    else if (almostAbsent(e) || criterionWithTies(e)) st = Status.ALMOST_ABSENT;
    else if (DeterminedSchemes.present(e)) st = Status.MOMENT;   // Theorems 184 to 187: placed last, so it changes only frames that would be OPEN
    else if (hostedOutForest(e)) st = Status.SEED;   // Theorem 190 (a): placed after all older rules, so it changes only frames that would be OPEN
    else if (anchoredHostedOutForest(e)) st = Status.ANCHORED;   // Theorem 190 (b)
    else if (DeterminedSchemes.theorem191(e)) st = Status.MOMENT;   // Theorem 191: after all others again, so it changes only frames that would be OPEN
    else if (joinOfSchemes(e)) st = Status.JOIN;   // Proposition 192: after all others again, so it changes only frames that would be OPEN
    else if (IndependentSetFrames.imageOfFt(e)) st = Status.MOMENT;   // Theorem 208: after all others again, so it changes only frames that would be OPEN
    else if (IndependentSetFrames.imageOfVariant(e)) st = Status.MOMENT;   // Theorem 210: after all others again
    else if (HostedLeafFrames.imageOfHostedLeafFrame(e)) st = Status.MOMENT;   // Theorem 178: images of F_A, F_C; after all others again
    else if (CriticalTypes.realisesT2(e)) st = Status.ALMOST_ABSENT;   // Theorem 209: after all others, so it changes only frames that would be OPEN
    else st = Status.OPEN;
    return st;
  }

  /**
   * Theorems 112 and 114: a seed s without a loop, its class point c (the only other point with no arrow to s; c has a
   * loop and receives an arrow from s) and third points with loops, such that some third point f (not a, b, r below) has
   * no arrow to c and receives one from c, and either
   * (1, Theorem 112) all arrows among the third points are present, and s has arrows to all of them except possibly one
   * point r that has arrows to and from c; or
   * (2, Theorem 114) s has arrows to all third points and exactly one arrow a -> b between different third points is absent.
   * The arrows between c and the third points are otherwise free. Returns 1 or 2, or 0 if neither holds.
   */
  static int seedClass(boolean[][] e) {
    int m = e.length;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++) {
        if (s == c || e[s][s] || e[c][s] || !e[c][c] || !e[s][c]) continue;
        boolean ok = true;
        int r = 0, a = 0, b = 0, extra = 0;
        for (int t = 1; t < m && ok; t++) {
          if (t == s || t == c) continue;
          if (!e[t][t] || !e[t][s]) ok = false;
          if (!e[s][t]) { if (r != 0) ok = false; r = t; }
          for (int u = 1; u < m; u++) if (u != s && u != c && u != t && !e[t][u]) { extra++; a = t; b = u; }
        }
        if (!ok || extra > 1) continue;
        if (r != 0 && (extra > 0 || !e[r][c] || !e[c][r])) continue;
        boolean free = false;
        for (int t = 1; t < m; t++) if (t != s && t != c && t != a && t != b && t != r && !e[t][c] && e[c][t]) free = true;
        if (free) return extra == 0 ? 1 : 2;
      }
    return 0;
  }

  /**
   * Theorem 124 (class 8371963): five non-central points s, c, f, r, g whose absent arrows are exactly the loop at s,
   * c -> s, f -> c, s -> r and g -> r.
   */
  static boolean seedClassMissed(boolean[][] e) {
    int m = e.length;
    if (m != 6) return false;
    int missing = 0;
    for (int a = 1; a < m; a++) for (int b = 1; b < m; b++) if (!e[a][b]) missing++;
    if (missing != 5) return false;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++)
        for (int f = 1; f < m; f++)
          for (int r = 1; r < m; r++)
            for (int g = 1; g < m; g++) {
              if (s == c || s == f || s == r || s == g || c == f || c == r || c == g || f == r || f == g || r == g) continue;
              if (!e[s][s] && !e[c][s] && !e[f][c] && !e[s][r] && !e[g][r]) return true;
            }
    return false;
  }

  /**
   * Theorem 126 (class 8252919): five non-central points s, c, t, w1, w2 whose absent arrows are exactly the loops at
   * s and t, c -> s, t -> c, w1 -> c and w2 -> t.
   */
  static boolean seedClassKernel(boolean[][] e) {
    int m = e.length;
    if (m != 6) return false;
    int missing = 0;
    for (int a = 1; a < m; a++) for (int b = 1; b < m; b++) if (!e[a][b]) missing++;
    if (missing != 6) return false;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++)
        for (int t = 1; t < m; t++)
          for (int w1 = 1; w1 < m; w1++)
            for (int w2 = 1; w2 < m; w2++) {
              if (s == c || s == t || s == w1 || s == w2 || c == t || c == w1 || c == w2 || t == w1 || t == w2 || w1 == w2) continue;
              if (!e[s][s] && !e[t][t] && !e[c][s] && !e[t][c] && !e[w1][c] && !e[w2][t]) return true;
            }
    return false;
  }

  /**
   * Theorem 127 (class 16117239): five non-central points s, c, t, w1, w2 whose absent arrows are exactly the loops at
   * s and t, c -> s, c -> t, w1 -> c and w2 -> t.
   */
  static boolean seedClassAvoided(boolean[][] e) {
    int m = e.length;
    if (m != 6) return false;
    int missing = 0;
    for (int a = 1; a < m; a++) for (int b = 1; b < m; b++) if (!e[a][b]) missing++;
    if (missing != 6) return false;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++)
        for (int t = 1; t < m; t++)
          for (int w1 = 1; w1 < m; w1++)
            for (int w2 = 1; w2 < m; w2++) {
              if (s == c || s == t || s == w1 || s == w2 || c == t || c == w1 || c == w2 || t == w1 || t == w2 || w1 == w2) continue;
              if (!e[s][s] && !e[t][t] && !e[c][s] && !e[c][t] && !e[w1][c] && !e[w2][t]) return true;
            }
    return false;
  }

  /**
   * Theorem 128 (class 8109819): five non-central points s, c, t, w1, w2 whose absent arrows are exactly the loops at
   * s and t, c -> s, s -> t, w1 -> c and w2 -> t.
   */
  static boolean seedClassIndependentMissed(boolean[][] e) {
    int m = e.length;
    if (m != 6) return false;
    int missing = 0;
    for (int a = 1; a < m; a++) for (int b = 1; b < m; b++) if (!e[a][b]) missing++;
    if (missing != 6) return false;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++)
        for (int t = 1; t < m; t++)
          for (int w1 = 1; w1 < m; w1++)
            for (int w2 = 1; w2 < m; w2++) {
              if (s == c || s == t || s == w1 || s == w2 || c == t || c == w1 || c == w2 || t == w1 || t == w2 || w1 == w2) continue;
              if (!e[s][s] && !e[t][t] && !e[c][s] && !e[s][t] && !e[w1][c] && !e[w2][t]) return true;
            }
    return false;
  }

  /**
   * Theorem 129 (class 8109821): five non-central points s, x, t, w1, w2 whose absent arrows are exactly the loops at
   * s and t, x -> s, t -> s, w1 -> x and w2 -> t.
   */
  static boolean seedClassInnerSet(boolean[][] e) {
    int m = e.length;
    if (m != 6) return false;
    int missing = 0;
    for (int a = 1; a < m; a++) for (int b = 1; b < m; b++) if (!e[a][b]) missing++;
    if (missing != 6) return false;
    for (int s = 1; s < m; s++)
      for (int x = 1; x < m; x++)
        for (int t = 1; t < m; t++)
          for (int w1 = 1; w1 < m; w1++)
            for (int w2 = 1; w2 < m; w2++) {
              if (s == x || s == t || s == w1 || s == w2 || x == t || x == w1 || x == w2 || t == w1 || t == w2 || w1 == w2) continue;
              if (!e[s][s] && !e[t][t] && !e[x][s] && !e[t][s] && !e[w1][x] && !e[w2][t]) return true;
            }
    return false;
  }

  /**
   * Theorem 130: a seed s without a loop, the class points K (the points other than s with no arrow to s; loops, all
   * arrows among them, s -> K), further points Y (loops, all arrows among them, s -> Y except possibly one point r with
   * arrows to and from all of K), and sizes theta_c (searched in steps of 1/20, total in [0.4, 2.5], margin 1/20 from 1)
   * such that every pattern P of missed class points with theta(P) < 1 has a free point (pattern P, receives from all of
   * K) and every other further point u has theta(P_u) + theta(R_u) < 1.
   */
  static boolean seedSplitClass(boolean[][] e) {
    int m = e.length;
    for (int s = 1; s < m; s++) {
      if (e[s][s]) continue;
      List<Integer> kk = new ArrayList<>(), yy = new ArrayList<>();
      for (int t = 1; t < m; t++) if (t != s) { if (!e[t][s]) kk.add(t); else yy.add(t); }
      if (kk.isEmpty()) continue;
      boolean ok = true;
      for (int c : kk) { if (!e[s][c]) ok = false; for (int d : kk) if (!e[c][d]) ok = false; }
      int r = 0;
      for (int t : yy) {
        if (!e[t][t]) ok = false;
        for (int u : yy) if (u != t && !e[t][u]) ok = false;
        if (!e[s][t]) { if (r != 0) ok = false; r = t; }
      }
      if (!ok) continue;
      if (r != 0) for (int c : kk) if (!e[r][c] || !e[c][r]) ok = false;
      if (ok && splitSizes(e, kk, yy, r, new int[kk.size()], 0)) return true;
    }
    return false;
  }

  private static boolean splitSizes(boolean[][] e, List<Integer> kk, List<Integer> yy, int r, int[] th, int i) {
    int k = kk.size();
    if (i < k) {
      for (int v = 1; v <= 30; v++) { th[i] = v; if (splitSizes(e, kk, yy, r, th, i + 1)) return true; }
      return false;
    }
    int tot = 0;
    for (int v : th) tot += v;
    if (tot < 8 || tot > 50) return false;
    for (int mask = 1; mask < (1 << k); mask++) {
      int sum = 0;
      for (int j = 0; j < k; j++) if ((mask >> j & 1) != 0) sum += th[j];
      if (sum == 20) return false;
      if (sum < 20) {
        boolean found = false;
        for (int f : yy) {
          if (f == r) continue;
          boolean good = true;
          for (int j = 0; j < k; j++) { int c = kk.get(j); if (!e[f][c] != ((mask >> j & 1) != 0) || !e[c][f]) good = false; }
          if (good) found = true;
        }
        if (!found) return false;
      }
    }
    for (int u : yy) {
      if (u == r) continue;
      int sum = 0;
      for (int j = 0; j < k; j++) { int c = kk.get(j); if (!e[u][c]) sum += th[j]; if (!e[c][u]) sum += th[j]; }
      if (sum >= 20) return false;
    }
    return true;
  }

  /** The absent arrows among the non-central points match exactly the given list of pairs (index pairs into p). */
  private static boolean absentExactly(boolean[][] e, int[][] arrows) {
    int m = e.length;
    boolean[][] absent = new boolean[m][m];
    for (int[] a : arrows) absent[a[0]][a[1]] = true;
    for (int i = 1; i < m; i++) for (int j = 1; j < m; j++) if (e[i][j] == absent[i][j]) return false;
    return true;
  }

  /**
   * Theorem 131: six points r, q, t, v, w with absent arrows exactly r -> q, q -> r, t -> q, w -> v, one of v -> t or
   * t -> v, and possibly the loop at v.
   */
  static boolean mutualPairMissedFourth(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int r = p[0], q = p[1], t = p[2], v = p[3], w = p[4];
      for (int type = 0; type < 2; type++)
        for (int loop = 0; loop < 2; loop++) {
          int[] fourth = type == 0 ? new int[] {v, t} : new int[] {t, v};
          int[][] a = loop == 0 ? new int[][] {{r, q}, {q, r}, {t, q}, {w, v}, fourth}
              : new int[][] {{r, q}, {q, r}, {t, q}, {w, v}, fourth, {v, v}};
          if (absentExactly(e, a)) return true;
        }
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 132: s, c, t and third points R: s has no loop, c has no arrow to s and every other point has one; c has a
   * loop and s -> c; t has no arrow to c and every point of R has one; s -> t, c -> t; the loop at t is free; every point
   * of R has a loop, all arrows among R and between {s, c} and R are present; the arrows between t and R are free, and
   * some point of R has no arrow to t and receives one from t.
   */
  static boolean seedClassTypedAtT(boolean[][] e) {
    int m = e.length;
    for (int s = 1; s < m; s++)
      for (int c = 1; c < m; c++)
        for (int t = 1; t < m; t++) {
          if (s == c || s == t || c == t) continue;
          if (e[s][s] || e[c][s] || !e[t][s] || !e[c][c] || !e[s][c] || e[t][c] || !e[s][t] || !e[c][t]) continue;
          boolean ok = true, z = false;
          for (int r = 1; r < m && ok; r++) {
            if (r == s || r == c || r == t) continue;
            if (!e[r][s] || !e[r][c] || !e[s][r] || !e[c][r]) ok = false;
            for (int u = 1; u < m; u++) if (u != s && u != c && u != t && !e[r][u]) ok = false;
            if (!e[r][t] && e[t][r]) z = true;
          }
          if (ok && z) return true;
        }
    return false;
  }

  /**
   * Theorem 133: six points s, c, t, u, w with absent arrows exactly the loop at s, c -> s, t -> c, w -> u, one of
   * u -> t or t -> u, and possibly the loop at u.
   */
  static boolean seedThreeLevelChain(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int s = p[0], c = p[1], t = p[2], u = p[3], w = p[4];
      for (int type = 0; type < 2; type++)
        for (int loop = 0; loop < 2; loop++) {
          int[] fifth = type == 0 ? new int[] {u, t} : new int[] {t, u};
          int[][] a = loop == 0 ? new int[][] {{s, s}, {c, s}, {t, c}, {w, u}, fifth}
              : new int[][] {{s, s}, {c, s}, {t, c}, {w, u}, fifth, {u, u}};
          if (absentExactly(e, a)) return true;
        }
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 135: six points r, q, t, w, u with absent arrows exactly r -> q, q -> r, t -> q and either t -> w and
   * r -> u (case I) or w -> t and w -> u (case II).
   */
  static boolean mutualPairPendantMissed(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int r = p[0], q = p[1], t = p[2], w = p[3], u = p[4];
      if (absentExactly(e, new int[][] {{r, q}, {q, r}, {t, q}, {t, w}, {r, u}})) return true;
      if (absentExactly(e, new int[][] {{r, q}, {q, r}, {t, q}, {w, t}, {w, u}})) return true;
    } while (nextPermutation(p));
    return false;
  }

  /** Theorem 136: all loops; the absent arrows are exactly b -> a, b -> c, d -> c, d -> f (a path a <- b -> c <- d -> f). */
  static boolean bipartitePath(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int a = p[0], b = p[1], c = p[2], d = p[3], f = p[4];
      if (absentExactly(e, new int[][] {{b, a}, {b, c}, {d, c}, {d, f}})) return true;
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 138: all loops; the absent arrows are exactly y -> x, w -> y, t -> v and either w -> x and t -> j for one j
   * in {x, y, w} (a triangle), or x -> w and t -> w (a 3-cycle x <- y <- w <- x).
   */
  static boolean coreWithLeaf(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int x = p[0], y = p[1], w = p[2], t = p[3], v = p[4];
      for (int j : new int[] {x, y, w})
        if (absentExactly(e, new int[][] {{y, x}, {w, y}, {t, v}, {w, x}, {t, j}})) return true;
      if (absentExactly(e, new int[][] {{y, x}, {w, y}, {t, v}, {x, w}, {t, w}})) return true;
    } while (nextPermutation(p));
    return false;
  }

  /** Every point other than those in except has an arrow to t. */
  private static boolean allArrowsTo(boolean[][] e, int t, int... except) {
    outer:
    for (int w = 0; w < e.length; w++) {
      for (int x : except) if (w == x) continue outer;
      if (!e[w][t]) return false;
    }
    return true;
  }

  /** h is a host for y: no arrow h -> y, h -> every other point, every point -> h. */
  private static boolean isHostOf(boolean[][] e, int h, int y) {
    if (e[h][y]) return false;
    for (int w = 0; w < e.length; w++) { if (!e[w][h]) return false; if (w != y && !e[h][w]) return false; }
    return true;
  }

  /**
   * Theorem 139: Theorem 107 (anchorSeedSource) with the arrow z -> y also arbitrary: z has arrows to every point
   * except possibly y, and from every point except s and possibly y; s has no loop; h is a host for y; among h, s, c only
   * c -> s and the loop at s are absent; y -> s and y -> c.
   */
  static boolean anchorSeedSourceFree(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int y = p[0], h = p[1], s = p[2], c = p[3], z = p[4];
      if (!isHostOf(e, h, y)) continue;
      boolean ok = true;
      for (int u : new int[] {h, s, c}) for (int w : new int[] {h, s, c}) {
        boolean absent = (u == c && w == s) || (u == s && w == s);
        if (e[u][w] == absent) ok = false;
      }
      if (!ok || !e[y][s] || !e[y][c]) continue;
      for (int w = 0; w < 6; w++) if (w != y && !e[z][w]) ok = false;
      if (!ok || e[s][z] || !allArrowsTo(e, z, s, y)) continue;
      return true;
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 140: points y, h, s, c, z: h a host for y; y has a loop; s has no loop and the points with no arrow to s
   * are s, c, z and possibly y; every point has an arrow to c; every point except y has an arrow to z, and y has none;
   * z has no arrow to y and c has one; the arrow s -> y is arbitrary.
   */
  static boolean anchorSeedSplitClass(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int y = p[0], h = p[1], s = p[2], c = p[3], z = p[4];
      if (!isHostOf(e, h, y) || !e[y][y]) continue;
      if (e[s][s] || e[c][s] || e[z][s]) continue;
      if (!allArrowsTo(e, s, s, c, z, y) || !allArrowsTo(e, c)) continue;
      if (e[y][z] || !allArrowsTo(e, z, y)) continue;
      if (e[z][y] || !e[c][y]) continue;
      return true;
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 141: points r, q, s, h1, h2; r, q have loops, s has none; no arrows between r and q; h1 is a host for q and
   * h2 a host for s; the only further absent arrows are among s -> r, r -> s, s -> q, q -> s, at most one of the first
   * two, and none of the last two if one of the first two is absent.
   */
  static boolean mutualPairSeedHosts(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int r = p[0], q = p[1], s = p[2], h1 = p[3], h2 = p[4];
      if (!e[r][r] || !e[q][q] || e[s][s] || e[r][q] || e[q][r]) continue;
      if (!isHostOf(e, h1, q) || !isHostOf(e, h2, s)) continue;
      int sr = e[s][r] ? 0 : 1, rs = e[r][s] ? 0 : 1, sq = e[s][q] ? 0 : 1, qs = e[q][s] ? 0 : 1;
      if (sr + rs > 1 || (sr + rs == 1 && sq + qs > 0)) continue;
      return true;
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 142: six points y, h, s, c1, c2; h a host for y; s has no loop and the points with no arrow to s are c1,
   * c2 and possibly y; every point other than y has arrows to c1 and c2; and either the anchor tells c1 and c2 apart
   * ((c1 -> y, y -> c1) differs from (c2 -> y, y -> c2)) and iota + rho1 + rho2 <= 2 (iota = 1 if y does not reach s,
   * rho_i = 1 if y does not reach c_i or c1 -> y and c2 -> y agree), or c1 and c2 are twins with y -> c_i and y -> s.
   */
  static boolean anchorSeedTwoParts(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int y = p[0], h = p[1], s = p[2], c1 = p[3], c2 = p[4];
      if (!isHostOf(e, h, y)) continue;
      if (e[s][s] || e[c1][s] || e[c2][s]) continue;
      if (!allArrowsTo(e, s, s, c1, c2, y) || !allArrowsTo(e, c1, y) || !allArrowsTo(e, c2, y)) continue;
      int iota = e[y][s] ? 0 : 1;
      int a1 = e[c1][y] ? 1 : 0, a2 = e[c2][y] ? 1 : 0, b1 = e[y][c1] ? 1 : 0, b2 = e[y][c2] ? 1 : 0;
      if (a1 != a2 || b1 != b2) {
        int rho1 = (b1 == 0 || a1 == a2) ? 1 : 0, rho2 = (b2 == 0 || a1 == a2) ? 1 : 0;
        if (iota + rho1 + rho2 <= 2) return true;
      } else if (b1 == 1 && iota == 0) return true;
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 143: six points K, S, C, P, y; among K, S, C, P exactly S -> S, C -> S, C -> P absent; K -> y absent and
   * every other arrow at K present; exactly one absent arrow between y and {S, C, P}; the loop at y free.
   */
  static boolean thinAnchor215(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int y = p[0], k = p[1], s = p[2], c = p[3], q = p[4];
      if (!isHostOf(e, k, y)) continue;
      boolean ok = true;
      for (int a : new int[] {s, c, q}) for (int b : new int[] {s, c, q}) {
        boolean absent = (a == s && b == s) || (a == c && b == s) || (a == c && b == q);
        if (e[a][b] == absent) ok = false;
      }
      if (!ok) continue;
      int atY = 0;
      for (int a : new int[] {s, c, q}) { if (!e[a][y]) atY++; if (!e[y][a]) atY++; }
      if (atY == 1) return true;
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 145: five non-central points r, q, b, l1, l2; no arrows between r and q; an arrow between q and b absent;
   * b -> l1 and b -> l2 absent; the set of all five points is not excluded by the criterion and all its points are
   * forced; every other proper set is covered (criterionRule != 0). Theorem 106 with the head replaced by a mutual pair.
   */
  static boolean pairTwoLeafTie(boolean[][] e) {
    // the other sets by Theorems 88 and 90 only, as Theorem 145 is stated
    return withLayers(false, false, false, false, () -> pairTwoLeafTie0(e));
  }

  private static boolean pairTwoLeafTie0(boolean[][] e) {
    int m = e.length;
    if (m != 6) return false;
    int s0 = (1 << m) - 2;
    for (int mask = 1; mask < (1 << m) - 1; mask++) if (mask != s0 && criterionRule(e, mask) == 0) return false;
    if (criterionRule(e, 0) == 0) return false;
    boolean[] forced = forcedPoints(e, s0);
    if (forced == null) return false;
    for (int t = 1; t < m; t++) if (!forced[t]) return false;
    for (int r = 1; r < m; r++) for (int q = 1; q < m; q++) {
      if (q == r || e[r][q] || e[q][r]) continue;
      for (int b = 1; b < m; b++) {
        if (b == r || b == q || (e[b][q] && e[q][b])) continue;
        int leaves = 0;
        for (int l = 1; l < m; l++) if (l != r && l != q && l != b && !e[b][l]) leaves++;
        if (leaves == 2) return true;
      }
    }
    return false;
  }

  /**
   * Theorem 146: the hypotheses of Theorem 71 (s without a loop, N_s = {s, c, y}, N_c empty, c -/-> y) and a further
   * point b that receives no arrow from s and none from y, with N_b a subset of {s, c, y} containing s and y.
   */
  static boolean cutOffMissedByAnchor(boolean[][] e) {
    int m = e.length;
    for (int s = 1; s < m; s++) {
      if (e[s][s]) continue;
      for (int c = 1; c < m; c++)
        for (int y = 1; y < m; y++) {
          if (c == s || y == s || c == y) continue;
          if (missers(e, s) != (1 << s | 1 << c | 1 << y) || missers(e, c) != 0 || e[c][y]) continue;
          for (int b = 1; b < m; b++)
            if (b != s && b != c && b != y && !e[s][b] && !e[y][b] && (missers(e, b) & ~(1 << c)) == (1 << s | 1 << y)) return true;
        }
    }
    return false;
  }

  /**
   * Theorem 147: six points y, a, s, c, b with absent arrows exactly a -> y, c -> s, c -> y, s -> s, s -> b, y -> s and
   * any of b -> y, s -> y, y -> y.
   */
  static boolean cutOffReachedByAnchor(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int y = p[0], a = p[1], s = p[2], c = p[3], b = p[4];
      for (int f = 0; f < 8; f++) {
        List<int[]> arrows = new ArrayList<>(List.of(new int[] {a, y}, new int[] {c, s}, new int[] {c, y}, new int[] {s, s},
            new int[] {s, b}, new int[] {y, s}));
        if ((f & 1) != 0) arrows.add(new int[] {b, y});
        if ((f & 2) != 0) arrows.add(new int[] {s, y});
        if ((f & 4) != 0) arrows.add(new int[] {y, y});
        if (absentExactly(e, arrows.toArray(new int[0][]))) return true;
      }
    } while (nextPermutation(p));
    return false;
  }

  /** Theorem 148: points s, c, y, z with N_s = {s, c}, N_c = {y}, N_z = {s, y}, s -> y, c -> y, z -/-> y; others free. */
  static boolean chainSourceAbsent(boolean[][] e) {
    int m = e.length;
    for (int s = 1; s < m; s++) for (int c = 1; c < m; c++) for (int y = 1; y < m; y++) for (int z = 1; z < m; z++) {
      if (s == c || s == y || s == z || c == y || c == z || y == z) continue;
      if (e[s][s] || e[c][s] || !allArrowsTo(e, s, s, c)) continue;
      if (e[y][c] || !allArrowsTo(e, c, y)) continue;
      if (e[s][z] || e[y][z] || !allArrowsTo(e, z, s, y)) continue;
      if (!e[s][y] || !e[c][y] || e[z][y]) continue;
      return true;
    }
    return false;
  }

  /**
   * Theorem 149: six points s, c, y, h, z with N_s = {s, c}, N_c = {y}, h a host for y, s -> y, c -> y, s -/-> z and
   * every point other than s and y -> z, z -> s, c, h, z, and at most one of y -> z, z -> y absent; the loop at y free.
   */
  static boolean chainSourcePresent(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int s = p[0], c = p[1], y = p[2], h = p[3], z = p[4];
      if (e[s][s] || e[c][s] || !allArrowsTo(e, s, s, c)) continue;
      if (e[y][c] || !allArrowsTo(e, c, y)) continue;
      if (!isHostOf(e, h, y) || !e[s][y] || !e[c][y]) continue;
      if (e[s][z] || !allArrowsTo(e, z, s, y)) continue;
      if (!e[z][s] || !e[z][c] || !e[z][h] || !e[z][z]) continue;
      if (!e[y][z] && !e[z][y]) continue;
      return true;
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 150: six points y, h, s, c, z; h a host for y and c a host for s; s without a loop; y -/-> s, z -> s,
   * s -> y, z -/-> y, y -/-> z, z -> z; the loop at y and s -> z free.
   */
  static boolean anchorSetInSeedClass(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int y = p[0], h = p[1], s = p[2], c = p[3], z = p[4];
      if (isHostOf(e, h, y) && isHostOf(e, c, s) && !e[s][s] && !e[y][s] && e[z][s] && e[s][y] && !e[z][y] && !e[y][z] && e[z][z])
        return true;
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 151 (any size): points y, s, z with s without a loop, no arrows between y and s or between y and z,
   * s -/-> z, every point other than y, s with an arrow to y or to s, and every point other than y, s with an arrow to z.
   */
  static boolean missedAnchorAndSeed(boolean[][] e) {
    int m = e.length;
    for (int y = 1; y < m; y++) for (int s = 1; s < m; s++) for (int z = 1; z < m; z++) {
      if (y == s || y == z || s == z) continue;
      if (e[s][s] || e[y][s] || e[s][y] || e[y][z] || e[z][y] || e[s][z]) continue;
      boolean ok = true;
      for (int w = 0; w < m && ok; w++) if (w != y && w != s && ((!e[w][y] && !e[w][s]) || !e[w][z])) ok = false;
      if (ok) return true;
    }
    return false;
  }

  /**
   * Theorem 153: six points whose non-central points can be labelled s, c1, c2, l1, l2 so that the absent arrows among
   * them are exactly s -> s, c1 -> s, c2 -> s, c1 -> l1, c2 -> l2 (class 16121311).
   */
  static boolean seedTwoPartsTwoLeaves(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int s = p[0], c1 = p[1], c2 = p[2], l1 = p[3], l2 = p[4];
      if (absentExactly(e, new int[][] {{s, s}, {c1, s}, {c2, s}, {c1, l1}, {c2, l2}})) return true;
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 155: six points whose non-central points can be labelled r, q, t, w, u so that the absent arrows among them
   * are exactly r -> q, q -> r, t -> q, t -> w, w -> u (class 20904703: frame 40699 with a leaf below its last cluster).
   */
  static boolean pairRegionLeaf(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int r = p[0], q = p[1], t = p[2], w = p[3], u = p[4];
      if (absentExactly(e, new int[][] {{r, q}, {q, r}, {t, q}, {t, w}, {w, u}})) return true;
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 158: six points whose non-central points can be labelled s, c, t, b, v so that the absent arrows among them
   * are exactly s -> s, c -> s, c -> t, b -> t, b -> v (class 16121695).
   */
  static boolean seedClassSharedLeaf(boolean[][] e) {
    if (e.length != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int s = p[0], c = p[1], t = p[2], b = p[3], v = p[4];
      if (absentExactly(e, new int[][] {{s, s}, {c, s}, {c, t}, {b, t}, {b, v}})) return true;
    } while (nextPermutation(p));
    return false;
  }

  /**
   * Theorem 159 (not a status rule; the status stays OSCILLATING): the non-central points are h, y, r, q, t with h a
   * host for y; among h, r, q, t exactly r -> q, q -> r, t -> q absent; y -> r, y -> q, y -> t; t -/-> y, and r -/-> y
   * or q -/-> y; and every set of small points other than {y, r, q, t} excluded or crudely bounded by Theorem 88.
   * Then the upper limit of the probability of a partition is at most 0.0899.
   */
  static boolean limsupBelowOne(boolean[][] e) {
    int m = e.length;
    if (m != 6) return false;
    int[] p = {1, 2, 3, 4, 5};
    do {
      int h = p[0], y = p[1], r = p[2], q = p[3], t = p[4];
      if (!isHostOf(e, h, y)) continue;
      boolean ok = e[y][r] && e[y][q] && e[y][t];
      int[] four = {h, r, q, t};
      for (int a : four) for (int b : four) {
        boolean absent = (a == r && b == q) || (a == q && b == r) || (a == t && b == q);
        if (e[a][b] == absent) ok = false;
      }
      if (!ok || e[t][y] || (e[r][y] && e[q][y])) continue;
      int s0 = (1 << y) | (1 << r) | (1 << q) | (1 << t);
      boolean others = true;
      for (int mask = 0; mask < (1 << m) - 1 && others; mask++) {
        if (mask == s0) continue;
        int rule = criterionRule(e, mask);
        if (rule < 1 || rule > 4) others = false;
      }
      if (others) return true;
    } while (nextPermutation(p));
    return false;
  }

  /** Statuses of quotients with more than six points, computed on demand (not canonical: keyed by the matrix). */
  private static final Map<String, Status> LARGE = new java.util.concurrent.ConcurrentHashMap<>();

  private static final Map<Integer, Map<Integer, Status>> CACHE = new java.util.concurrent.ConcurrentHashMap<>();

  /** Classification of all central frames of size m, keyed by canonical code. Computed once. */
  static Map<Integer, Status> classify(int m) {
    Map<Integer, Status> known = CACHE.get(m);
    if (known != null) return known;
    for (int k = 2; k < m; k++) classify(k);          // the smaller sizes first (for TRANSFER)
    int[] reps = representatives(m);
    Status[] st = new Status[reps.length];
    java.util.stream.IntStream.range(0, reps.length).parallel()
        .forEach(i -> st[i] = status(frame(m, reps[i]), bespoke(m, reps[i])));
    Map<Integer, Status> out = new TreeMap<>();
    for (int i = 0; i < reps.length; i++) out.put(reps[i], st[i]);
    out = java.util.Collections.unmodifiableMap(out);
    CACHE.put(m, out);
    return out;
  }

  /** The smallest code of every class of frames of size m (classes under relabelling the non-central points). */
  static int[] representatives(int m) {
    int k = m - 1, nbits = k * k;
    List<int[]> perms = new ArrayList<>();
    int[] perm = new int[k];
    for (int i = 0; i < k; i++) perm[i] = i;
    do perms.add(perm.clone()); while (nextPermutation(perm));
    java.util.BitSet seen = new java.util.BitSet(1 << nbits);
    List<Integer> reps = new ArrayList<>();
    for (int bits = 0; bits < (1 << nbits); bits++) {
      if (seen.get(bits)) continue;
      reps.add(bits);                                  // codes are visited in increasing order
      for (int[] p : perms) {
        int c = 0;
        for (int i = 0; i < k; i++)
          for (int j = 0; j < k; j++)
            if ((bits >> (i * k + j) & 1) != 0) c |= 1 << (p[i] * k + p[j]);
        seen.set(c);
      }
    }
    int[] out = new int[reps.size()];
    for (int i = 0; i < out.length; i++) out[i] = reps.get(i);
    return out;
  }

  /**
   * Does e map p-morphically onto a smaller absent frame? A p-morphic image is a quotient: a division
   * of the points into blocks such that for any two blocks B, C either every point of B has an arrow
   * into C or none has. So it is enough to go through the divisions of the points into fewer blocks
   * and look up the status of each quotient. (Equivalent to trying all maps onto all smaller absent
   * frames, and much faster.)
   */
  static boolean hasAbsentImage(boolean[][] e) {
    return absentQuotient(e, new int[e.length], 1, 1, Status::absent);
  }

  /**
   * Whether the frame maps p-morphically onto a smaller frame with a central point whose
   * probability of a partition tends to 0 along a set of sizes of density 1 without being absent:
   * an oscillating frame or one that is absent at almost all sizes only. Then the same holds for
   * the frame itself, or it is absent (a partition of the frame gives one of the image, Lemma 9).
   */
  static boolean hasAlmostAbsentImage(boolean[][] e) {
    return absentQuotient(e, new int[e.length], 1, 1, st -> st == Status.OSCILLATING || st == Status.ALMOST_ABSENT);
  }

  /** Whether some proper image of e (a quotient by a proper congruence) has a status in the given set. */
  static boolean hasImageWith(boolean[][] e, java.util.function.Predicate<Status> wanted) {
    return absentQuotient(e, new int[e.length], 1, 1, wanted);
  }

  private static boolean absentQuotient(boolean[][] e, int[] block, int pos, int blocks, java.util.function.Predicate<Status> wanted) {
    int m = e.length;
    if (pos < m) {
      for (int b = 0; b <= blocks && b < m; b++) {
        block[pos] = b;
        if (absentQuotient(e, block, pos + 1, Math.max(blocks, b + 1), wanted)) return true;
      }
      return false;
    }
    if (blocks < 2 || blocks == m) return false;
    boolean[][] g = new boolean[blocks][blocks];
    for (int b = 0; b < blocks; b++)
      for (int c = 0; c < blocks; c++) {
        int some = 0, all = 0;
        for (int u = 0; u < m; u++) {
          if (block[u] != b) continue;
          boolean into = false;
          for (int w = 0; w < m; w++) if (block[w] == c && e[u][w]) into = true;
          all++;
          if (into) some++;
        }
        if (some != 0 && some != all) return false;      // not a quotient
        g[b][c] = some != 0;
      }
    if (blocks <= 6) return wanted.test(classify(blocks).get(canonical(blocks, encode(g))));
    // larger images (frames with 8 or more points, for SampleFrames): classify the image itself
    String key = java.util.Arrays.deepToString(g);
    Status st = LARGE.get(key);
    if (st == null) { st = status(g, false); LARGE.put(key, st); }
    return wanted.test(st);
  }

  /** The arrows among the non-central points, e.g. "12 22 31" (empty: "-"). */
  static String arrows(int m, int bits) {
    boolean[][] e = frame(m, bits);
    StringBuilder sb = new StringBuilder();
    for (int i = 1; i < m; i++)
      for (int j = 1; j < m; j++)
        if (e[i][j]) sb.append(sb.length() > 0 ? " " : "").append(i).append(j);
    return sb.length() == 0 ? "-" : sb.toString();
  }

  /** Does some smaller central frame (any status) receive a p-morphism from e? */
  static boolean hasSmallerCentralImage(boolean[][] e) {
    int m = e.length;
    for (int k = 1; k < m; k++)
      for (int bits = 0; bits < (1 << ((k - 1) * (k - 1))); bits++)
        if (canonical(k, bits) == bits && ontoPMorphism(e, frame(k, bits)) && k > 1) return true;
    return false;
  }

  public static void main(String[] a) {
    int m = a.length > 0 ? Integer.parseInt(a[0]) : 4;
    Map<Integer, Status> cl = classify(m);
    Map<Status, Integer> counts = new EnumMap<>(Status.class);
    for (Status s : cl.values()) counts.merge(s, 1, Integer::sum);
    System.out.println(cl.size() + " classes: " + counts);
    if (a.length > 1 && a[1].equals("open")) {  // the classes that are not settled, with their absent arrows
      for (Map.Entry<Integer, Status> en : cl.entrySet()) {
        if (en.getValue() != Status.OPEN && en.getValue() != Status.ALMOST_ABSENT) continue;
        boolean[][] e = frame(m, en.getKey());
        StringBuilder sb = new StringBuilder();
        for (int i = 1; i < m; i++) for (int j = 1; j < m; j++) if (!e[i][j]) sb.append(' ').append(i).append(j);
        System.out.println(en.getKey() + " " + en.getValue() + sb);
      }
      return;
    }
    if (a.length > 1 && a[1].equals("all")) {   // one line per class: code, status, arrows
      for (Map.Entry<Integer, Status> en : cl.entrySet())
        System.out.println(en.getKey() + " " + en.getValue() + " " + arrows(m, en.getKey()));
      return;
    }
    for (Map.Entry<Integer, Status> en : cl.entrySet()) {
      if (en.getValue() != Status.OPEN && en.getValue() != Status.ANCHOR) continue;
      boolean[][] e = frame(m, en.getKey());
      System.out.printf("%-7s %5d  %-26s %s%n", en.getValue(), en.getKey(), arrows(m, en.getKey()),
          hasSmallerCentralImage(e) ? "" : "(no smaller central image)");
    }
  }
}
