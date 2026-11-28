/**
 * Thesis Frame215Search.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;


import java.util.Locale;
import java.util.Random;


/**
 * Decides exactly whether a given frame has a partition of type 215 (the 4-point frame with the
 * arrows y1->y1, y1->y2, y1->y3, y2->y2, y3->y1, y3->y2 among its non-central points), and
 * estimates by simulation how likely that is in a random frame (p = 1/2).
 *
 * <p>The search uses the structure worked out in Lemma 29 (thesis/statements). In a 215-partition
 * (A, P1, P2, P3):
 *
 * <ul>
 *   <li>P3 is an independent set (no arrows inside, loops included);
 *   <li>P2 is exactly the set of points outside P3 that send no arrow into P3, and every point of
 *       the frame sends an arrow into P2;
 *   <li>P1 is a set of points outside P2 and P3 that receive no arrow from P2, such that every
 *       point outside P2 sends an arrow into P1. The largest such set is tried first; it works
 *       unless the remaining central cluster A is then too small to receive an arrow from every
 *       point, which happens only in small frames. In that case all subsets are tried.
 * </ul>
 *
 * So a partition exists iff some independent set P3 passes these checks, and independent sets of a
 * random frame are few and small. Sets are bit vectors (long[]).
 *
 * Args: "n trials [seed]" prints the fraction of random frames with a partition.
 */
public class Frame215Search {
  final int n, words;
  final long[][] out, in;   // out[v]: successors of v; in[v]: predecessors of v
  final long[] all, loopless;
  long good;                // number of independent sets P3 that give a partition
  boolean stopAtFirst;

  Frame215Search(boolean[][] arrows) {
    n = arrows.length; words = (n + 63) >> 6;
    out = new long[n][words]; in = new long[n][words];
    all = new long[words]; loopless = new long[words];
    for (int i = 0; i < n; i++) {
      all[i >> 6] |= 1L << i;
      if (!arrows[i][i]) loopless[i >> 6] |= 1L << i;
      for (int j = 0; j < n; j++)
        if (arrows[i][j]) { out[i][j >> 6] |= 1L << j; in[j][i >> 6] |= 1L << i; }
    }
  }

  static boolean[][] random(int n, Random rnd) {
    boolean[][] a = new boolean[n][n];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) a[i][j] = rnd.nextBoolean();
    return a;
  }

  private boolean isEmpty(long[] s) { for (long w : s) if (w != 0) return false; return true; }

  private boolean isAll(long[] s) { for (int i = 0; i < words; i++) if (s[i] != all[i]) return false; return true; }

  /** The checks for a given independent set p3, whose set of predecessors is pred. */
  boolean check(long[] p3, long[] pred) {
    long[] c = new long[words];
    for (int i = 0; i < words; i++) c[i] = all[i] & ~pred[i] & ~p3[i];
    if (isEmpty(c)) return false;
    long[] intoC = new long[words], fromC = new long[words];
    for (int w = 0; w < words; w++)
      for (long bits = c[w]; bits != 0; bits &= bits - 1) {
        int v = (w << 6) + Long.numberOfTrailingZeros(bits);
        boolean full = true;
        for (int i = 0; i < words; i++) {
          intoC[i] |= in[v][i]; fromC[i] |= out[v][i];
          if ((fromC[i] | c[i] | p3[i]) != all[i]) full = false;
        }
        if (full) return false;                      // no room for P1
      }
    if (!isAll(intoC)) return false;                 // every point needs a successor in P2
    // The largest possible P1: the points outside P2 and P3 that receive no arrow from P2.
    long[] p1max = new long[words];
    int size = 0;
    for (int i = 0; i < words; i++) { p1max[i] = all[i] & ~c[i] & ~p3[i] & ~fromC[i]; size += Long.bitCount(p1max[i]); }
    if (size == 0) return false;
    if (finish(c, p3, p1max)) return true;
    // Rarely (small frames) the central cluster needs some of these points. Try all subsets.
    if (size > 20) throw new IllegalStateException("more than 20 candidate points for P1; subsets not searched");
    int[] pts = new int[size];
    for (int w = 0, k = 0; w < words; w++)
      for (long bits = p1max[w]; bits != 0; bits &= bits - 1) pts[k++] = (w << 6) + Long.numberOfTrailingZeros(bits);
    for (int mask = 1; mask < (1 << size) - 1; mask++) {
      long[] p1 = new long[words];
      for (int k = 0; k < size; k++) if ((mask >> k & 1) != 0) p1[pts[k] >> 6] |= 1L << pts[k];
      if (finish(c, p3, p1)) return true;
    }
    return false;
  }

  /** Given P2 = c, P3 and a candidate P1 (receiving no arrow from P2): do P1 and the rest A work? */
  private boolean finish(long[] c, long[] p3, long[] p1) {
    long[] a = new long[words], intoP1 = new long[words], intoA = new long[words];
    for (int i = 0; i < words; i++) a[i] = all[i] & ~c[i] & ~p3[i] & ~p1[i];
    if (isEmpty(p1) || isEmpty(a)) return false;
    for (int w = 0; w < words; w++)
      for (long bits = p1[w]; bits != 0; bits &= bits - 1) {
        int v = (w << 6) + Long.numberOfTrailingZeros(bits);
        for (int i = 0; i < words; i++) intoP1[i] |= in[v][i];
      }
    for (int i = 0; i < words; i++) if ((intoP1[i] | c[i]) != all[i]) return false;   // all outside P2 point into P1
    for (int w = 0; w < words; w++)
      for (long bits = a[w]; bits != 0; bits &= bits - 1) {
        int v = (w << 6) + Long.numberOfTrailingZeros(bits);
        boolean full = true;
        for (int i = 0; i < words; i++) { intoA[i] |= in[v][i]; if (intoA[i] != all[i]) full = false; }
        if (full) return true;
      }
    return false;
  }

  /** Depth-first search over independent sets; cand are the points that may still be added. */
  private boolean extend(long[] p3, long[] pred, long[] cand) {
    for (int w = 0; w < words; w++)
      for (long bits = cand[w]; bits != 0; bits &= bits - 1) {
        int v = (w << 6) + Long.numberOfTrailingZeros(bits);
        long[] p = p3.clone(), pr = pred.clone(), cd = new long[words];
        p[v >> 6] |= 1L << v;
        for (int i = 0; i < words; i++) {
          pr[i] |= in[v][i];
          cd[i] = cand[i] & ~out[v][i] & ~in[v][i];
        }
        // only points after v, so that every set is visited once
        for (int i = 0; i < (v >> 6); i++) cd[i] = 0;
        cd[v >> 6] &= (v & 63) == 63 ? 0L : ~((1L << ((v & 63) + 1)) - 1);
        if (check(p, pr)) { good++; if (stopAtFirst) return true; }
        if (extend(p, pr, cd) && stopAtFirst) return true;
      }
    return false;
  }

  /** Number of independent sets P3 that give a partition (or 1 as soon as one is found). */
  long search(boolean stopAtFirst) {
    this.stopAtFirst = stopAtFirst; good = 0;
    extend(new long[words], new long[words], loopless.clone());
    return good;
  }

  static boolean hasPartition(boolean[][] arrows) { return new Frame215Search(arrows).search(true) > 0; }

  /** Brute force over all 4^n assignments, straight from Definition 3.31. For tests, n at most 9. */
  static boolean hasPartitionBruteForce(boolean[][] g) {
    int n = g.length;
    boolean[][] f = CentralFrames.frame(4, 215);
    int[] lab = new int[n];
    long total = 1L << (2 * n);
    for (long code = 0; code < total; code++) {
      int seen = 0;
      for (int i = 0; i < n; i++) { lab[i] = (int) (code >> (2 * i) & 3); seen |= 1 << lab[i]; }
      if (seen != 15) continue;
      boolean ok = true;
      for (int i = 0; i < n && ok; i++) {
        int has = 0;
        for (int j = 0; j < n; j++) if (g[i][j]) has |= 1 << lab[j];
        for (int t = 0; t < 4 && ok; t++) ok = f[lab[i]][t] == ((has >> t & 1) != 0);
      }
      if (ok) return true;
    }
    return false;
  }

  public static void main(String[] a) {
    Locale.setDefault(Locale.ROOT);
    int n = Integer.parseInt(a[0]), trials = Integer.parseInt(a[1]);
    Random rnd = new Random(a.length > 2 ? Long.parseLong(a[2]) : 215);
    int with = 0; long sets = 0;
    boolean count = a.length > 3;
    for (int t = 0; t < trials; t++) {
      long g = new Frame215Search(random(n, rnd)).search(!count);
      if (g > 0) with++;
      sets += g;
    }
    System.out.printf("n=%d trials=%d with a 215-partition: %d (%.3f)%s%n", n, trials, with, with / (double) trials,
        count ? String.format("  mean number of suitable P3: %.3f", sets / (double) trials) : "");
  }
}
