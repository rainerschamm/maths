/*
 * Thesis OnePointExtensions.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.concurrent.atomic.AtomicInteger;

/**
 * One-point extensions of the irredundant axiom frames (Theorem 176, Proposition 177). A one-point
 * extension adds a non-central point w with arbitrary arrows to and from the old non-central points
 * and an arbitrary loop (2^(2k+1) labelled extensions of a frame with k non-central points).
 *
 * <p>Usage:
 *
 * <ul>
 *   <li>{@code OnePointExtensions m}: for every axiom class of size m (m &lt;= 6), looks for an
 *       extension that is certified to be an axiom frame (classified absent, no absent proper
 *       image); prints the classes for which there is none, with the count of extensions by
 *       outcome.
 *   <li>{@code OnePointExtensions m code}: for one class, every class of extensions (m &lt;= 5) with
 *       its status, or for those with an absent image the smallest such image, its status and the
 *       statement that proves its absence.
 * </ul>
 */
public final class OnePointExtensions {
  private OnePointExtensions() {}

  /** The extension of f by w with in-misses I, out-misses O (bit i-1 for y_i) and the given loop. */
  static boolean[][] extend(boolean[][] f, int in, int out, boolean loop) {
    int m = f.length;
    boolean[][] e = new boolean[m + 1][m + 1];
    for (int i = 0; i < m; i++) System.arraycopy(f[i], 0, e[i], 0, m);
    e[0][m] = e[m][0] = true;
    e[m][m] = loop;
    for (int i = 1; i < m; i++) {
      e[i][m] = (in >> (i - 1) & 1) == 0;
      e[m][i] = (out >> (i - 1) & 1) == 0;
    }
    return e;
  }

  /** "AXIOM", "absent image", or the status of an extension that has no absent image and is not absent. */
  static String outcome(boolean[][] e) {
    if (CentralFrames.hasAbsentImage(e)) return "absent image";
    CentralFrames.Status st = statusOfFrame(e);
    return st.absent() ? "AXIOM" : st.toString();
  }

  static CentralFrames.Status statusOfFrame(boolean[][] e) {
    int m = e.length;
    return m <= 6 ? CentralFrames.classify(m).get(CentralFrames.canonical(m, CentralFrames.encode(e))) : CentralFrames.status(e, false);
  }

  /** The smallest absent proper image of e (as "code (size points, status, Thm n)"), or null. */
  static String smallestAbsentImage(boolean[][] e) {
    int m = e.length;
    for (int target = 2; target < m; target++) {
      String s = search(e, new int[m], 1, 1, target);
      if (s != null) return s;
    }
    return null;
  }

  private static String search(boolean[][] e, int[] block, int pos, int blocks, int target) {
    int m = e.length;
    if (pos < m) {
      for (int b = 0; b <= blocks && b < target; b++) {
        block[pos] = b;
        String s = search(e, block, pos + 1, Math.max(blocks, b + 1), target);
        if (s != null) return s;
      }
      return null;
    }
    if (blocks != target) return null;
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
        if (some != 0 && some != all) return null;
        g[b][c] = some != 0;
      }
    int code = CentralFrames.canonical(blocks, CentralFrames.encode(g));
    CentralFrames.Status st = CentralFrames.classify(blocks).get(code);
    return st.absent() ? code + " (" + blocks + " points, " + st + ", Thm " + Axioms.reason(g, st) + ")" : null;
  }

  public static void main(String[] a) {
    int m = Integer.parseInt(a[0]);
    int k = m - 1;
    for (int s = 2; s <= Math.min(6, m + 1); s++) CentralFrames.classify(s);
    if (a.length > 1) {
      int code = Integer.parseInt(a[1]);
      boolean[][] f = CentralFrames.frame(m, code);
      Map<Integer, String> byClass = new TreeMap<>();
      for (int in = 0; in < (1 << k); in++)
        for (int out = 0; out < (1 << k); out++)
          for (int loop = 0; loop < 2; loop++) {
            boolean[][] e = extend(f, in, out, loop == 1);
            int c = CentralFrames.canonical(m + 1, CentralFrames.encode(e));
            if (byClass.containsKey(c)) continue;
            String img = smallestAbsentImage(e);
            byClass.put(c, img != null ? "absent image " + img : statusOfFrame(e) + " (no absent image)");
          }
      Map<String, Integer> summary = new TreeMap<>();
      for (Map.Entry<Integer, String> en : byClass.entrySet()) {
        String v = en.getValue();
        summary.merge(v.startsWith("absent image") ? v : v + ": " + en.getKey() + " " + CentralFrames.arrows(m + 1, en.getKey()), 1, Integer::sum);
      }
      System.out.println(code + ": " + byClass.size() + " classes of one-point extensions");
      summary.forEach((s, n) -> System.out.println("  " + n + " x " + s));
      return;
    }
    List<Integer> axioms = Axioms.minimalAbsent(m);
    List<String> none = Collections.synchronizedList(new ArrayList<>());
    AtomicInteger certified = new AtomicInteger();
    axioms.parallelStream().forEach(code -> {
      boolean[][] f = CentralFrames.frame(m, code);
      int full = (1 << k) - 1;
      for (int in = full; in >= 0; in--)         // all old points missing w first (Theorem 176)
        for (int out = 0; out < (1 << k); out++)
          for (int loop = 1; loop >= 0; loop--)
            if (outcome(extend(f, in, out, loop == 1)).equals("AXIOM")) { certified.incrementAndGet(); return; }
      Map<String, Integer> count = new TreeMap<>();
      for (int in = 0; in <= full; in++)
        for (int out = 0; out <= full; out++)
          for (int loop = 0; loop < 2; loop++) count.merge(outcome(extend(f, in, out, loop == 1)), 1, Integer::sum);
      none.add(code + "\t" + CentralFrames.arrows(m, code) + "\t" + count);
    });
    System.out.println("size " + m + ": " + axioms.size() + " axiom classes, " + certified + " with an extension certified to be an axiom frame; the others"
        + " (code, arrows, labelled extensions by outcome):");
    Collections.sort(none);
    for (String s : none) System.out.println("  " + s);
  }
}
