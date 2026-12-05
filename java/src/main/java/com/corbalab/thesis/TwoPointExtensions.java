/*
 * Thesis TwoPointExtensions.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;

import java.util.Map;
import java.util.TreeMap;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicLong;
import java.util.stream.IntStream;

/**
 * Two-point extensions of one frame: two new non-central points w1, w2 with arbitrary arrows to and
 * from the old non-central points, between each other, and arbitrary loops (2^(4k+4) labelled
 * extensions of a frame with k non-central points; the swap of w1 and w2 is used to skip about half).
 * Used for the frames without an axiom one-point extension (Proposition 177).
 *
 * <p>Usage: {@code TwoPointExtensions m code}. Prints the number of labelled extensions by outcome
 * ("absent image", or the status of an extension without an absent proper image; such an extension
 * that is classified absent is an axiom frame, "AXIOM") and, for the extensions without an absent
 * image, their classes with status and absent arrows.
 */
public final class TwoPointExtensions {
  private TwoPointExtensions() {}

  /** The least code over all relabellings of the non-central points: bit (i-1)(n-1)+(j-1) = arrow i -> j absent. */
  static long canonical(boolean[][] e) {
    int n = e.length;
    int[] p = new int[n];
    for (int i = 0; i < n; i++) p[i] = i;
    long[] best = {Long.MAX_VALUE};
    permute(e, p, 1, best);
    return best[0];
  }

  private static void permute(boolean[][] e, int[] p, int pos, long[] best) {
    int n = e.length;
    if (pos == n) {
      long c = 0;
      for (int i = 1; i < n; i++)
        for (int j = 1; j < n; j++) if (!e[p[i]][p[j]]) c |= 1L << ((i - 1) * (n - 1) + (j - 1));
      if (c < best[0]) best[0] = c;
      return;
    }
    for (int i = pos; i < n; i++) {
      int t = p[pos]; p[pos] = p[i]; p[i] = t;
      permute(e, p, pos + 1, best);
      t = p[pos]; p[pos] = p[i]; p[i] = t;
    }
  }

  /** The absent arrows "ij" of a canonical code. */
  static String missing(long c, int n) {
    StringBuilder s = new StringBuilder();
    for (int i = 1; i < n; i++)
      for (int j = 1; j < n; j++) if ((c >> ((i - 1) * (n - 1) + (j - 1)) & 1) == 1) s.append(s.length() > 0 ? " " : "").append(i).append(j);
    return s.toString();
  }

  /** The outcome of the one-point extension of f by (in, out, loop): "image" or its status. */
  static String restriction(boolean[][] f, int in, int out, boolean loop) {
    boolean[][] e = OnePointExtensions.extend(f, in, out, loop);
    return CentralFrames.hasAbsentImage(e) ? "image" : OnePointExtensions.statusOfFrame(e).toString();
  }

  /** The distinct proper images of e with at most 6 points, as "code(size points):STATUS", sorted. */
  static java.util.SortedSet<String> images(boolean[][] e) {
    java.util.SortedSet<String> out = new java.util.TreeSet<>();
    collect(e, new int[e.length], 1, 1, out);
    return out;
  }

  private static void collect(boolean[][] e, int[] block, int pos, int blocks, java.util.SortedSet<String> out) {
    int m = e.length;
    if (pos < m) {
      for (int b = 0; b <= blocks && b < m; b++) {
        block[pos] = b;
        collect(e, block, pos + 1, Math.max(blocks, b + 1), out);
      }
      return;
    }
    if (blocks < 2 || blocks == m) return;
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
        if (some != 0 && some != all) return;
        g[b][c] = some != 0;
      }
    if (blocks > 6) { out.add("(" + blocks + " points):" + CentralFrames.status(g, false)); return; }
    int code = CentralFrames.canonical(blocks, CentralFrames.encode(g));
    out.add(code + "(" + blocks + "):" + CentralFrames.classify(blocks).get(code));
  }

  static boolean hasSink(boolean[][] e) {
    for (int s = 1; s < e.length; s++) {
      boolean all = true;
      for (int i = 1; i < e.length; i++) all &= e[i][s];
      if (all) return true;
    }
    return false;
  }

  public static void main(String[] a) {
    int m = Integer.parseInt(a[0]);
    int code = Integer.parseInt(a[1]);
    int k = m - 1;
    for (int s = 2; s <= 6; s++) CentralFrames.classify(s);
    boolean[][] f = CentralFrames.frame(m, code);
    int one = 1 << (2 * k + 1);                       // labelled one-point extensions (in, out, loop)
    AtomicLong done = new AtomicLong();
    Map<String, AtomicLong> count = new ConcurrentHashMap<>();
    Map<Long, String> survivors = new ConcurrentHashMap<>();
    IntStream.range(0, one).parallel().forEach(p1 -> {
      int in1 = p1 >> (k + 1), out1 = (p1 >> 1) & ((1 << k) - 1);
      boolean loop1 = (p1 & 1) == 1;
      boolean[][] e1 = OnePointExtensions.extend(f, in1, out1, loop1);
      for (int p2 = p1; p2 < one; p2++) {
        int in2 = p2 >> (k + 1), out2 = (p2 >> 1) & ((1 << k) - 1);
        boolean loop2 = (p2 & 1) == 1;
        for (int ab = 0; ab < 4; ab++) {
          // bit k of the masks of w2 is w1: in-miss = w1 has no arrow to w2, out-miss = w2 has none to w1
          int inMask = in2 | ((ab & 1) << k), outMask = out2 | ((ab >> 1) << k);
          boolean[][] e = OnePointExtensions.extend(e1, inMask, outMask, loop2);
          String o;
          if (CentralFrames.hasAbsentImage(e)) o = "absent image";
          else {
            CentralFrames.Status st = OnePointExtensions.statusOfFrame(e);
            o = st.absent() ? "AXIOM (" + st + ")" : st.toString();
            // certified only if every proper image is classified present or oscillating (images with 7 or
            // more points are classified by the rule chain alone and may be open or almost absent)
            if (st.absent() && CentralFrames.hasImageWith(e, s -> s == CentralFrames.Status.OPEN || s == CentralFrames.Status.ALMOST_ABSENT))
              o = "absent, an image unsettled (" + st + ")";
            long c = canonical(e);
            if (!survivors.containsKey(c)) {
              // the two one-point restrictions: F with w1, and F with w2
              String r1 = restriction(f, in1, out1, loop1), r2 = restriction(f, in2, out2, loop2);
              String r = r1.compareTo(r2) <= 0 ? r1 + " | " + r2 : r2 + " | " + r1;
              survivors.putIfAbsent(c, o + "\t" + missing(c, e.length) + "\t" + r + "\t" + (st.absent() && !CentralFrames.hasImageWith(e, s -> true) && !hasSink(e) ? "SIMPLE" : "") + "\t" + (st.absent() && e.length <= 7 ? images(e) : "") + "\tin " + in1 + "," + in2 + " out " + out1 + "," + out2 + " loops " + loop1 + "," + loop2 + " ab " + ab);
            }
          }
          count.computeIfAbsent(o, x -> new AtomicLong()).incrementAndGet();
          if (in1 == (1 << k) - 1 && in2 == (1 << k) - 1)       // no old point sees w1 or w2
            count.computeIfAbsent(o + ", no old point sees w1, w2", x -> new AtomicLong()).incrementAndGet();
        }
      }
      long d = done.incrementAndGet();
      if (d % 256 == 0) System.err.println(d + " of " + one);
    });
    System.out.println(code + " (" + m + " points): labelled two-point extensions with w1 <= w2, by outcome");
    new TreeMap<>(count).forEach((o, n) -> System.out.println("  " + n + " x " + o));
    System.out.println("classes without an absent proper image: " + survivors.size());
    new TreeMap<>(survivors).forEach((c, s) -> System.out.println("  " + c + "\t" + s));
  }
}
