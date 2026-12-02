package com.corbalab.thesis;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Random;

/**
 * A stratified random sample of the central frames with m points, for sizes at which all classes
 * cannot be listed (m = 7 to 10; for m >= 8 the images with more than six points are classified on
 * the fly, so a run takes longer). For each number f of missing arrows among the m - 1 non-central
 * points, it draws frames with exactly f missing arrows uniformly at random (labelled frames, not
 * classes) and classifies each with {@link CentralFrames#status}. The last line weights the strata
 * by the number of labelled frames.
 *
 * <p>Usage: SampleFrames m [frames per stratum = 300] [seed = 11]
 */
public final class SampleFrames {
  private SampleFrames() {}

  /** With -Dsample.dump=true every unsettled frame of the sample is written to standard error (missing arrows, tab, list). */
  private static final boolean DUMP = Boolean.getBoolean("sample.dump");

  public static void main(String[] a) {
    int m = Integer.parseInt(a[0]);
    int per = a.length > 1 ? Integer.parseInt(a[1]) : 300;
    long seed = a.length > 2 ? Long.parseLong(a[2]) : 11;
    int nb = (m - 1) * (m - 1);
    Random rnd = new Random(seed);
    double[] total = new double[4];
    double all = 0;
    List<String> examples = new ArrayList<>();
    System.out.println(" f  frames   absent  present  oscill.  unsettled | kernel transfer sparse other-absent | Thm 82/83  osc. (Thm 83)  Thm 71 only");
    for (int f = 0; f <= nb; f++) {
      double weight = 1;
      for (int i = 0; i < f; i++) weight = weight * (nb - i) / (i + 1);
      int n = (int) Math.min(per, weight);
      int[] cnt = new int[4];
      int[] how = new int[7];
      for (int t = 0; t < n; t++) {
        boolean[][] e = new boolean[m][m];
        for (boolean[] row : e) Arrays.fill(row, true);
        List<Integer> pos = new ArrayList<>();
        for (int i = 0; i < nb; i++) pos.add(i);
        Collections.shuffle(pos, rnd);
        for (int i = 0; i < f; i++) e[1 + pos.get(i) / (m - 1)][1 + pos.get(i) % (m - 1)] = false;
        CentralFrames.Status st = CentralFrames.status(e, false);
        int group;
        switch (st) {
          case KERNEL: group = 0; how[0]++; break;
          case TRANSFER: group = 0; how[1]++; break;
          case SPARSE: group = 0; how[2]++; break;
          case MERGED: case CYCLE: case CUTOFF: case BESPOKE: case CRITERION: case LEAVES: case TIE: group = 0; how[3]++; break;
          case OSCILLATING: group = 2; how[5]++; break;
          case ALMOST_ABSENT: group = 2; how[6]++; break;
          case OPEN: group = 3; if (examples.size() < 10 && t % 7 == 0) examples.add(f + " missing; absent: " + absentArrows(e));
            if (DUMP) System.err.println(f + "\t" + absentArrows(e)); break;
          default:
            if (st.absent()) throw new IllegalStateException("absent status not grouped: " + st);
            group = 1;
            if ((st == CentralFrames.Status.MOMENT && !CentralFrames.secondMoment(e)) || st == CentralFrames.Status.CHAIN) how[4]++;
        }
        cnt[group]++;
      }
      for (int i = 0; i < 4; i++) total[i] += weight * cnt[i] / n;
      all += weight;
      System.out.printf("%2d %6d  %6.1f%%  %6.1f%%  %6.1f%%  %6.1f%%   | %5d %7d %6d %11d  | %6d %10d %12d%n", f, n,
          100.0 * cnt[0] / n, 100.0 * cnt[1] / n, 100.0 * cnt[2] / n, 100.0 * cnt[3] / n, how[0], how[1], how[2], how[3], how[4], how[5], how[6]);
    }
    System.out.printf("all labelled frames, weighted: absent %.3f%%, present %.3f%%, oscillating or Theorem 71 only %.3f%%, unsettled %.3f%%%n",
        100 * total[0] / all, 100 * total[1] / all, 100 * total[2] / all, 100 * total[3] / all);
    System.out.println("some unsettled frames:");
    for (String s : examples) System.out.println("  " + s);
  }

  private static String absentArrows(boolean[][] e) {
    StringBuilder sb = new StringBuilder();
    for (int i = 1; i < e.length; i++) for (int j = 1; j < e.length; j++) if (!e[i][j]) sb.append(sb.length() > 0 ? " " : "").append(i).append(j);
    return sb.toString();
  }
}
