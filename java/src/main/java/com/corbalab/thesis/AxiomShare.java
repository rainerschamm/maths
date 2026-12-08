/*
 * Thesis AxiomShare.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;

import java.util.EnumMap;
import java.util.Map;
import java.util.Random;

/**
 * The share of the axiom frames among uniformly random labelled frames with m points (the central
 * point and m - 1 non-central points; every arrow among the non-central points, loops included,
 * present with probability 1/2). Each frame is classified with {@link CentralFrames#status}
 * (p = 1/2) and counted as an axiom frame if it is absent and its status is not KERNEL or TRANSFER,
 * that is, no smaller p-morphic image is absent (as in {@link Axioms}).
 *
 * <p>This is a sample, not a proof. The classifier is documented for up to ten points; a frame
 * with more than seven points may have an image among the open seven-point classes, and such a
 * frame may be counted as an axiom frame wrongly.
 *
 * <p>One line of output: the counts and the statuses. Usage: AxiomShare m samples [seed = 1]
 */
public final class AxiomShare {
  private AxiomShare() {}

  /** The counts {axiom, absent but not minimal, not absent, open} for a sample, and the statuses seen. */
  static long[] sample(int m, long samples, long seed, Map<CentralFrames.Status, Integer> statuses) {
    Random rnd = new Random(seed);
    for (long s = 0; s < samples; s++) {
      boolean[][] e = new boolean[m][m];
      for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) e[i][j] = i == 0 || j == 0 || rnd.nextBoolean();
      statuses.merge(CentralFrames.status(e, false), 1, Integer::sum);
    }
    long[] cnt = new long[4];
    for (Map.Entry<CentralFrames.Status, Integer> en : statuses.entrySet()) {
      CentralFrames.Status st = en.getKey();
      int group = st == CentralFrames.Status.OPEN ? 3 : !st.absent() ? 2
          : st == CentralFrames.Status.TRANSFER || (st == CentralFrames.Status.KERNEL && m > 2) ? 1 : 0;
      cnt[group] += en.getValue();
    }
    return cnt;
  }

  public static void main(String[] a) {
    int m = Integer.parseInt(a[0]);
    long samples = Long.parseLong(a[1]);
    long seed = a.length > 2 ? Long.parseLong(a[2]) : 1;
    Map<CentralFrames.Status, Integer> statuses = new EnumMap<>(CentralFrames.Status.class);
    long t0 = System.currentTimeMillis();
    long[] cnt = sample(m, samples, seed, statuses);
    System.out.printf(java.util.Locale.ROOT, "m=%d k=%d samples=%d seed=%d: axiom %d, absent but not minimal %d, not absent %d, open %d; %s; %.0f s%n",
        m, m - 1, samples, seed, cnt[0], cnt[1], cnt[2], cnt[3], statuses, (System.currentTimeMillis() - t0) / 1000.0);
  }
}
