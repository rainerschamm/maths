/*
 * Thesis IndependentSetFrames.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;

import java.util.ArrayList;
import java.util.List;

/**
 * Theorem 208 (p = 1/2): the frame F_t with ten non-central points is present, through an independent
 * set S of about log n points and a point w of S that is a cluster on its own (every successor of w has
 * an arrow into S); hence every p-morphic image of F_t is present. The rule {@link #imageOfFt} holds for
 * the frames that are isomorphic to F_t or to one of its quotients by a congruence; the quotients are
 * computed once from the definition of F_t.
 *
 * Theorem 210: the same for sixteen frames F(E, lw, a, g), of which F_t is F(x00, 0, 0, 0): the block E
 * (x00 or x10) that no point may lie in, a loop at w, the arrow j -> w, the arrow w -> j. The rule
 * {@link #imageOfVariant} holds for the frames isomorphic to one of them or to one of their quotients.
 */
public final class IndependentSetFrames {
  private IndependentSetFrames() {}

  /** The points of F_t: 0 x (the central point), 1 w, 2 j, 3 u1, 4 u0, 5 x10, 6 x01, 7 y11, 8 y10, 9 y01, 10 y00. */
  static final int POINTS = 11;

  /** The frame F_t of Theorem 208: all arrows except 19 among the non-central points. */
  static boolean[][] frameFt() {
    boolean[][] e = new boolean[POINTS][POINTS];
    for (boolean[] row : e) java.util.Arrays.fill(row, true);
    for (int v = 1; v < POINTS; v++) if (v != 5 && v != 6) e[1][v] = false;      // w has arrows only to x10, x01 (and x)
    for (int v = 1; v <= 4; v++) e[2][v] = false;                                // j has no arrow to w, j, u1, u0
    for (int v : new int[] {4, 6, 9, 10}) e[v][1] = false;                       // u0, x01, y01, y00 have no arrow to w
    for (int v : new int[] {5, 8, 10}) e[v][2] = false;                          // x10, y10, y00 have no arrow to j
    return e;
  }

  private static final class Holder {
    static final List<List<boolean[][]>> IMAGES = computeImages();
  }

  /** The classes of p-morphic images of F_t with m points (F_t itself for m = 11), one frame for each class. */
  static List<boolean[][]> images(int m) {
    return m < 2 || m > POINTS ? List.of() : Holder.IMAGES.get(m);
  }

  /** True if e (central point 0) is isomorphic to F_t or to a quotient of F_t by a congruence. */
  static boolean imageOfFt(boolean[][] e) {
    for (boolean[][] q : images(e.length)) if (isomorphic(e, q)) return true;
    return false;
  }

  private static List<List<boolean[][]>> computeImages() {
    List<List<boolean[][]>> out = new ArrayList<>();
    for (int m = 0; m <= POINTS; m++) out.add(new ArrayList<>());
    boolean[][] f = frameFt();
    quotients(f, new int[POINTS], 1, 1, out);
    return out;
  }

  private static final String[] BLOCKS = {"x", "w", "j", "u1", "u0", "x10", "x01", "x00", "y11", "y10", "y01", "y00"};

  /** The frame F(E, lw, a, g) of Theorem 210: e is "x00" or "x10"; a loop at w; the arrow j -> w; the arrow w -> j. */
  static boolean[][] variant(String e, boolean loopW, boolean jToW, boolean wToJ) {
    List<String> names = new ArrayList<>();
    for (String b : BLOCKS) if (!b.equals(e)) names.add(b);
    int n = names.size(), w = names.indexOf("w"), j = names.indexOf("j");
    boolean[][] f = new boolean[n][n];
    for (boolean[] row : f) java.util.Arrays.fill(row, true);
    for (int v = 1; v < n; v++) f[w][v] = names.get(v).startsWith("x");          // w has arrows only to the blocks x..
    f[w][w] = loopW;
    f[w][j] = wToJ;
    f[j][w] = jToW;
    f[j][j] = false; f[j][names.indexOf("u1")] = false; f[j][names.indexOf("u0")] = false;
    for (int v = 1; v < n; v++) {
      String b = names.get(v);
      if (b.equals("u0") || (b.length() == 3 && b.charAt(1) == '0')) f[v][w] = false;   // first index 0: no arrow to w
      if (b.length() == 3 && b.charAt(2) == '0') f[v][j] = false;                       // second index 0: no arrow to j
    }
    return f;
  }

  private static final class VariantHolder {
    static final List<List<boolean[][]>> IMAGES = computeVariantImages();
  }

  /** The classes of p-morphic images with m points of the sixteen frames of Theorem 210 (the frames themselves for m = 11). */
  static List<boolean[][]> variantImages(int m) {
    return m < 2 || m > POINTS ? List.of() : VariantHolder.IMAGES.get(m);
  }

  /** True if e (central point 0) is isomorphic to one of the sixteen frames of Theorem 210 or to a quotient of one. */
  static boolean imageOfVariant(boolean[][] e) {
    for (boolean[][] q : variantImages(e.length)) if (isomorphic(e, q)) return true;
    return false;
  }

  private static List<List<boolean[][]>> computeVariantImages() {
    List<List<boolean[][]>> out = new ArrayList<>();
    for (int m = 0; m <= POINTS; m++) out.add(new ArrayList<>());
    for (String e : new String[] {"x00", "x10"})
      for (int bits = 0; bits < 8; bits++)
        quotients(variant(e, (bits & 4) != 0, (bits & 2) != 0, (bits & 1) != 0), new int[POINTS], 1, 1, out);
    return out;
  }

  /** All divisions of the points with point 0 in block 0 (blocks numbered in order of their first point). */
  private static void quotients(boolean[][] f, int[] block, int pos, int blocks, List<List<boolean[][]>> out) {
    int n = f.length;
    if (pos == n) {
      if (blocks < 2) return;
      boolean[][] q = new boolean[blocks][blocks];
      for (int b = 0; b < blocks; b++)
        for (int c = 0; c < blocks; c++) {
          boolean any = false, all = true;
          for (int v = 0; v < n; v++) {
            if (block[v] != b) continue;
            boolean sees = false;
            for (int y = 0; y < n && !sees; y++) sees = block[y] == c && f[v][y];
            if (sees) any = true; else all = false;
          }
          if (any != all) return;                    // not a congruence: the block b is not uniform towards c
          q[b][c] = any;
        }
      for (boolean[][] known : out.get(blocks)) if (isomorphic(q, known)) return;
      out.get(blocks).add(q);
      return;
    }
    for (int b = 0; b <= blocks; b++) {
      block[pos] = b;
      quotients(f, block, pos + 1, Math.max(blocks, b + 1), out);
    }
  }

  /** Isomorphism of two frames with central point 0 (the central points correspond). */
  static boolean isomorphic(boolean[][] a, boolean[][] b) {
    int m = a.length;
    if (b.length != m) return false;
    int[] ka = keys(a), kb = keys(b);
    int[] sa = ka.clone(), sb = kb.clone();
    java.util.Arrays.sort(sa); java.util.Arrays.sort(sb);
    if (!java.util.Arrays.equals(sa, sb)) return false;
    int[] map = new int[m];
    boolean[] used = new boolean[m];
    used[0] = true;
    return extend(a, b, ka, kb, map, used, 1);
  }

  /** An invariant of each point: loop, number of arrows out, number of arrows in. */
  private static int[] keys(boolean[][] e) {
    int m = e.length;
    int[] k = new int[m];
    for (int i = 0; i < m; i++) {
      int out = 0, in = 0;
      for (int j = 0; j < m; j++) { if (e[i][j]) out++; if (e[j][i]) in++; }
      k[i] = (e[i][i] ? 1 : 0) + 2 * out + 2 * 64 * in + (i == 0 ? 1 << 20 : 0);
    }
    return k;
  }

  private static boolean extend(boolean[][] a, boolean[][] b, int[] ka, int[] kb, int[] map, boolean[] used, int pos) {
    int m = a.length;
    if (pos == m) return true;
    for (int t = 1; t < m; t++) {
      if (used[t] || ka[pos] != kb[t]) continue;
      boolean ok = a[pos][pos] == b[t][t];
      for (int i = 0; i < pos && ok; i++) ok = a[pos][i] == b[t][map[i]] && a[i][pos] == b[map[i]][t];
      if (!ok) continue;
      map[pos] = t; used[t] = true;
      if (extend(a, b, ka, kb, map, used, pos + 1)) return true;
      used[t] = false;
    }
    return false;
  }
}
