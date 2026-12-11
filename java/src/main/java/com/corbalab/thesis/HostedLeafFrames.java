/*
 * Thesis HostedLeafFrames.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;

import java.util.ArrayList;
import java.util.List;

/**
 * Theorem 178 (p = 1/2): the two seven-point frames F_A and F_C, the axiom frames 16241663 and 18841591 with a
 * host w for one of their two leaves, are present; hence so is every p-morphic image of them. The rule
 * {@link #imageOfHostedLeafFrame} holds for the frames isomorphic to F_A, F_C or one of their quotients by a
 * congruence, computed once from the definitions.
 */
public final class HostedLeafFrames {
  private HostedLeafFrames() {}

  static final int POINTS = 7;

  /** F_A: 0 x, 1 s, 2 c, 3 b, 4 l1, 5 l2, 6 w; all arrows except s-/->s, c-/->s, b-/->c, b-/->l1, b-/->l2, w-/->l1. */
  static boolean[][] frameA() {
    return frame(new int[][] {{1, 1}, {2, 1}, {3, 2}, {3, 4}, {3, 5}, {6, 4}});
  }

  /** F_C: 0 x, 1 r, 2 q, 3 b, 4 l1, 5 l2, 6 w; all arrows except r-/->q, q-/->r, b-/->q, b-/->l1, b-/->l2, w-/->l1. */
  static boolean[][] frameC() {
    return frame(new int[][] {{1, 2}, {2, 1}, {3, 2}, {3, 4}, {3, 5}, {6, 4}});
  }

  private static boolean[][] frame(int[][] absent) {
    boolean[][] e = new boolean[POINTS][POINTS];
    for (boolean[] row : e) java.util.Arrays.fill(row, true);
    for (int[] a : absent) e[a[0]][a[1]] = false;
    return e;
  }

  private static final class Holder {
    static final List<List<boolean[][]>> IMAGES = computeImages();
  }

  private static List<List<boolean[][]>> computeImages() {
    List<List<boolean[][]>> out = new ArrayList<>();
    for (int m = 0; m <= POINTS; m++) out.add(new ArrayList<>());
    for (boolean[][] f : List.of(frameA(), frameC())) {
      IndependentSetFrames.quotients(f, new int[POINTS], 1, 1, out);
      boolean known = false;
      for (boolean[][] q : out.get(POINTS)) known |= IndependentSetFrames.isomorphic(q, f);
      if (!known) out.get(POINTS).add(f);
    }
    return out;
  }

  /** The classes of p-morphic images with m points of F_A and F_C (the frames themselves for m = 7). */
  static List<boolean[][]> images(int m) {
    return m < 2 || m > POINTS ? List.of() : Holder.IMAGES.get(m);
  }

  /** True if e (central point 0) is isomorphic to F_A, F_C or a quotient of one of them by a congruence. */
  static boolean imageOfHostedLeafFrame(boolean[][] e) {
    for (boolean[][] q : images(e.length)) if (IndependentSetFrames.isomorphic(e, q)) return true;
    return false;
  }

  /** Reads a list of seven-point classes (seven-point-unsettled.txt) and prints the OPEN ones the rule settles. */
  public static void main(String[] args) throws java.io.IOException {
    for (int m = 2; m <= POINTS; m++) System.out.println("images with " + m + " points: " + images(m).size());
    for (String line : java.nio.file.Files.readAllLines(java.nio.file.Path.of(args[0]))) {
      if (line.startsWith("#")) continue;
      String[] t = line.split("\t");
      if (t.length < 4) continue;
      boolean[][] e = new boolean[POINTS][POINTS];
      for (boolean[] row : e) java.util.Arrays.fill(row, true);
      for (String a : t[2].trim().split(" ")) e[a.charAt(0) - '0'][a.charAt(1) - '0'] = false;
      if (imageOfHostedLeafFrame(e)) System.out.println(t[1] + "\t" + t[3] + "\t" + t[2] + "\tstatus " + CentralFrames.status(e, false));
    }
  }
}
