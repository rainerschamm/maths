/**
 * Thesis OpenFrameSearch.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;


import java.util.Locale;
import java.util.Random;


/**
 * Searches a given frame for partitions of the 4-point types 221 and 319, using the structure
 * worked out in thesis/four-point-frames.md, and estimates by simulation (p = 1/2) how often random
 * frames have one. Z(S) denotes the set of points that send no arrow into S.
 *
 * <p><b>Frame 221</b> (arrows 11 13 21 22 31 32): in a partition (A, P1, P2, P3), P3 is an
 * independent set, P2 = Z(P3) \ P3 and P1 = Z(P2). So P3 determines everything, and the search
 * over independent sets is exact.
 *
 * <p><b>Frame 319</b> (arrows 11 12 13 21 22 23 33): P3 = T is a set into which every point sends
 * an arrow, P1 and P2 lie among the points that receive no arrow from T, and every point outside T
 * sends an arrow into P1 and into P2. The search goes through all such T with at most tmax points.
 * With tmax = n it is exact; with a smaller tmax a partition that is found is genuine, but "none
 * found" is not a proof that there is none.
 *
 * Args: "221 n trials [seed]" or "319 n trials tmax [seed]".
 */
public class OpenFrameSearch {
  final int n, words;
  final long[][] out, in;
  final long[] all, loopless;
  long found;
  boolean stopAtFirst = true;

  OpenFrameSearch(boolean[][] arrows) {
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

  private boolean isEmpty(long[] s) { for (long w : s) if (w != 0) return false; return true; }

  private boolean isAll(long[] s) { for (int i = 0; i < words; i++) if (s[i] != all[i]) return false; return true; }

  private boolean disjoint(long[] a, long[] b) { for (int i = 0; i < words; i++) if ((a[i] & b[i]) != 0) return false; return true; }

  /** The set of points that send an arrow into s. */
  private long[] predecessors(long[] s) {
    long[] r = new long[words];
    for (int w = 0; w < words; w++)
      for (long bits = s[w]; bits != 0; bits &= bits - 1) {
        int v = (w << 6) + Long.numberOfTrailingZeros(bits);
        for (int i = 0; i < words; i++) r[i] |= in[v][i];
      }
    return r;
  }

  private long[] minus(long[] a, long[] b) {
    long[] r = new long[words];
    for (int i = 0; i < words; i++) r[i] = a[i] & ~b[i];
    return r;
  }

  private void clearUpTo(long[] s, int v) {
    for (int i = 0; i < (v >> 6); i++) s[i] = 0;
    s[v >> 6] &= (v & 63) == 63 ? 0L : ~((1L << ((v & 63) + 1)) - 1);
  }

  // ---------------------------------------------------------------- frame 221

  /** Is the independent set p3 (with predecessor set pred) the P3 of a 221-partition? */
  private boolean check221(long[] p3, long[] pred) {
    long[] c = new long[words];
    for (int i = 0; i < words; i++) c[i] = all[i] & ~pred[i] & ~p3[i];          // P2 = Z(P3) \ P3
    if (isEmpty(c)) return false;
    long[] q = minus(all, predecessors(c));                                        // P1 = Z(P2)
    if (isEmpty(q) || !disjoint(q, c) || !disjoint(q, p3)) return false;
    if (!isAll(predecessors(q))) return false;                                     // everybody points into P1
    long[] a = new long[words];
    for (int i = 0; i < words; i++) a[i] = all[i] & ~c[i] & ~p3[i] & ~q[i];
    return !isEmpty(a) && isAll(predecessors(a));
  }

  private boolean extend221(long[] p3, long[] pred, long[] cand) {
    for (int w = 0; w < words; w++)
      for (long bits = cand[w]; bits != 0; bits &= bits - 1) {
        int v = (w << 6) + Long.numberOfTrailingZeros(bits);
        long[] p = p3.clone(), pr = pred.clone(), cd = new long[words];
        p[v >> 6] |= 1L << v;
        for (int i = 0; i < words; i++) { pr[i] |= in[v][i]; cd[i] = cand[i] & ~out[v][i] & ~in[v][i]; }
        clearUpTo(cd, v);
        if (check221(p, pr)) { found++; if (stopAtFirst) return true; }
        if (extend221(p, pr, cd) && stopAtFirst) return true;
      }
    return false;
  }

  /** Number of 221-partitions (or 1 as soon as one is found, if stopAtFirst). */
  long search221(boolean stopAtFirst) {
    this.stopAtFirst = stopAtFirst; found = 0;
    extend221(new long[words], new long[words], loopless.clone());
    return found;
  }

  // ---------------------------------------------------------------- frame 319

  /** Given T = P3 into which every point sends an arrow: can the points T misses be split suitably? */
  private boolean check319(long[] t, long[] fromT) {
    long[] d = new long[words];
    int size = 0;
    for (int i = 0; i < words; i++) { d[i] = all[i] & ~t[i] & ~fromT[i]; size += Long.bitCount(d[i]); }
    if (size < 2) return false;
    long[] outside = minus(all, t);
    // every point outside T must point into P1 and into P2, so already into d
    long[] intoD = predecessors(d);
    for (int i = 0; i < words; i++) if ((intoD[i] & outside[i]) != outside[i]) return false;
    int[] pts = new int[size];
    for (int w = 0, k = 0; w < words; w++)
      for (long bits = d[w]; bits != 0; bits &= bits - 1) pts[k++] = (w << 6) + Long.numberOfTrailingZeros(bits);
    long[] rest = minus(outside, d);
    boolean small = size <= 10;                     // then also try leaving points of d in A (matters for tiny frames)
    if (size > 24) throw new IllegalStateException("more than 24 points missed by T; splits not searched");
    long limit = small ? pow3(size) : 1L << size;
    for (long code = 0; code < limit; code++) {
      long[] p1 = new long[words], p2 = new long[words], a = rest.clone();
      long c = code;
      for (int k = 0; k < size; k++) {
        int digit = small ? (int) (c % 3) : (int) (c & 1);
        c = small ? c / 3 : c >> 1;
        long[] target = digit == 0 ? p1 : digit == 1 ? p2 : a;
        target[pts[k] >> 6] |= 1L << pts[k];
      }
      if (isEmpty(p1) || isEmpty(p2) || isEmpty(a)) continue;
      long[] i1 = predecessors(p1), i2 = predecessors(p2);
      boolean ok = true;
      for (int i = 0; i < words && ok; i++) ok = (i1[i] & outside[i]) == outside[i] && (i2[i] & outside[i]) == outside[i];
      if (ok && isAll(predecessors(a))) return true;
    }
    return false;
  }

  private static long pow3(int k) { long r = 1; for (int i = 0; i < k; i++) r *= 3; return r; }

  /**
   * Depth-first search over sets T, generated in increasing order of their points. undominated =
   * points with no arrow into T yet; fromT = points receiving an arrow from T. At the deepest
   * level, if some points are still undominated, the last point is not enumerated: it must be a
   * common successor of all of them (of any index; a set may then be visited more than once).
   */
  private boolean extend319(long[] t, long[] undominated, long[] fromT, int from, int left) {
    if (isEmpty(undominated)) {
      if (check319(t, fromT)) { found++; if (stopAtFirst) return true; }
    }
    if (left == 0) return false;
    long[] cand;
    if (left == 1 && !isEmpty(undominated)) {
      cand = all.clone();
      for (int w = 0; w < words; w++)
        for (long bits = undominated[w]; bits != 0; bits &= bits - 1) {
          int v = (w << 6) + Long.numberOfTrailingZeros(bits);
          boolean any = false;
          for (int i = 0; i < words; i++) { cand[i] &= out[v][i]; any |= cand[i] != 0; }
          if (!any) return false;
        }
      for (int i = 0; i < words; i++) cand[i] &= ~t[i];
    } else {
      cand = minus(all, t);
      if (from >= 0) clearUpTo(cand, from);
    }
    for (int w = 0; w < words; w++)
      for (long bits = cand[w]; bits != 0; bits &= bits - 1) {
        int v = (w << 6) + Long.numberOfTrailingZeros(bits);
        long[] t2 = t.clone(), u2 = new long[words], f2 = new long[words];
        t2[v >> 6] |= 1L << v;
        int missed = 0;
        for (int i = 0; i < words; i++) {
          u2[i] = undominated[i] & ~in[v][i];
          f2[i] = fromT[i] | out[v][i];
          missed += Long.bitCount(all[i] & ~t2[i] & ~f2[i]);
        }
        if (missed < 2) continue;                    // no room for P1 and P2, and it only gets worse
        if (extend319(t2, u2, f2, v, left - 1) && stopAtFirst) return true;
      }
    return false;
  }

  /** Is there a 319-partition whose P3 has at most tmax points? Exact for tmax = n. */
  boolean search319(int tmax) {
    stopAtFirst = true; found = 0;
    return extend319(new long[words], all.clone(), new long[words], -1, Math.min(tmax, n - 3));
  }

  /** Brute force over all 4^n assignments for the 4-point frame with the given code (n at most 9). */
  static boolean bruteForce(boolean[][] g, int code) {
    int n = g.length;
    boolean[][] f = CentralFrames.frame(4, code);
    int[] lab = new int[n];
    long total = 1L << (2 * n);
    for (long c = 0; c < total; c++) {
      int seen = 0;
      for (int i = 0; i < n; i++) { lab[i] = (int) (c >> (2 * i) & 3); seen |= 1 << lab[i]; }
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
    int type = Integer.parseInt(a[0]), n = Integer.parseInt(a[1]), trials = Integer.parseInt(a[2]);
    if (type == 221) {
      Random rnd = new Random(a.length > 3 ? Long.parseLong(a[3]) : 221);
      int with = 0; long total = 0;
      for (int t = 0; t < trials; t++) {
        long c = new OpenFrameSearch(Frame215Search.random(n, rnd)).search221(false);
        if (c > 0) with++;
        total += c;
      }
      System.out.printf("frame 221, n=%d trials=%d: with a partition %d (%.3f), mean number of partitions %.3f%n",
          n, trials, with, with / (double) trials, total / (double) trials);
    } else {
      int tmax = Integer.parseInt(a[3]);
      Random rnd = new Random(a.length > 4 ? Long.parseLong(a[4]) : 319);
      int with = 0;
      for (int t = 0; t < trials; t++) if (new OpenFrameSearch(Frame215Search.random(n, rnd)).search319(tmax)) with++;
      System.out.printf("frame 319, n=%d trials=%d, P3 of at most %d points: partition found in %d (%.3f)%n",
          n, trials, tmax, with, with / (double) trials);
    }
  }
}
