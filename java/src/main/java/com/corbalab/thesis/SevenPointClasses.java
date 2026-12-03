package com.corbalab.thesis;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicLong;
import java.util.stream.IntStream;

/**
 * All isomorphism classes of the seven-point central frames with a given number f of missing arrows
 * among the six non-central points, each classified with {@link CentralFrames#status}. A frame is
 * coded by its 36-bit presence code (bit 6(i-1)+(j-1) set if the arrow i -> j is present, for
 * 1 <= i, j <= 6); the representative of a class is the frame whose code is the smallest under the
 * 720 relabellings of the non-central points. Every f-subset of the 36 positions is tested, so a
 * run for f near 18 takes hours.
 *
 * <p>Usage: SevenPointClasses f... Standard output: one line per class that is not absent or
 * present (f, status, presence code, missing arrows ij); standard error: for each f the number of
 * classes and the count of each status.
 */
public final class SevenPointClasses {
  private SevenPointClasses() {}

  private static final int[][] PERMS;

  static {
    List<int[]> ps = new ArrayList<>();
    int[] p = {0, 1, 2, 3, 4, 5};
    do ps.add(p.clone()); while (CentralFrames.nextPermutation(p));
    PERMS = ps.toArray(new int[0][]);
  }

  /** True if no relabelling of the non-central points gives a smaller presence code. */
  static boolean isCanonical(long present) {
    for (int[] p : PERMS) {
      long c = 0;
      for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) if ((present >> (p[i] * 6 + p[j]) & 1) != 0) c |= 1L << (i * 6 + j);
      if (c < present) return false;
    }
    return true;
  }

  /** The frame (central point 0) with the given presence code. */
  static boolean[][] frame(long present) {
    boolean[][] e = new boolean[7][7];
    for (int i = 0; i < 7; i++) { e[0][i] = true; e[i][0] = true; }
    for (int i = 1; i < 7; i++) for (int j = 1; j < 7; j++) e[i][j] = (present >> ((i - 1) * 6 + (j - 1)) & 1) != 0;
    return e;
  }

  /** The representatives of all classes with exactly f missing arrows. */
  static List<Long> classes(int f) {
    long full = (1L << 36) - 1;
    List<Long> reps = Collections.synchronizedList(new ArrayList<>());
    if (f == 0) { reps.add(full); return reps; }
    IntStream.range(0, 36).parallel().forEach(first -> {
      int[] c = new int[f];
      c[0] = first;
      for (int i = 1; i < f; i++) c[i] = first + i;
      if (c[f - 1] >= 36) return;
      while (true) {
        long abs = 0;
        for (int x : c) abs |= 1L << x;
        long pres = full & ~abs;
        if (isCanonical(pres)) reps.add(pres);
        int i = f - 1;
        while (i >= 1 && c[i] == 36 - f + i) i--;
        if (i < 1) break;
        c[i]++;
        for (int j = i + 1; j < f; j++) c[j] = c[j - 1] + 1;
      }
    });
    return reps;
  }

  public static void main(String[] a) {
    for (int k = 2; k <= 6; k++) CentralFrames.classify(k);
    for (String fa : a) {
      int f = Integer.parseInt(fa);
      List<Long> reps = classes(f);
      Map<CentralFrames.Status, AtomicLong> cnt = new ConcurrentHashMap<>();
      List<String> lines = Collections.synchronizedList(new ArrayList<>());
      reps.parallelStream().forEach(pres -> {
        boolean[][] e = frame(pres);
        CentralFrames.Status st = CentralFrames.status(e, false);
        cnt.computeIfAbsent(st, x -> new AtomicLong()).incrementAndGet();
        if (st == CentralFrames.Status.OPEN || st == CentralFrames.Status.ALMOST_ABSENT || st == CentralFrames.Status.OSCILLATING) {
          StringBuilder sb = new StringBuilder();
          for (int i = 1; i < 7; i++) for (int j = 1; j < 7; j++) if (!e[i][j]) sb.append(sb.length() > 0 ? " " : "").append(i).append(j);
          lines.add(f + "\t" + st + "\t" + pres + "\t" + sb);
        }
      });
      System.err.println("f=" + f + " classes " + reps.size() + " " + new TreeMap<>(cnt));
      Collections.sort(lines);
      for (String s : lines) System.out.println(s);
      System.out.flush();
    }
  }
}
