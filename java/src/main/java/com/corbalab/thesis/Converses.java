package com.corbalab.thesis;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.concurrent.ConcurrentHashMap;
import java.util.stream.LongStream;

/**
 * Converses of frames (all arrows among the non-central points reversed), behind section 3 of
 * thesis/axiom-patterns.md. Observations, not theorems.
 *
 * <p>A <i>collapse image</i> of a frame is its restriction to a proper non-empty set C of non-central points such
 * that every non-central point outside C has an arrow to every point of C (the points outside C are sent to the
 * central point, as in the proof of Theorem 102).
 *
 * <ul>
 *   <li>{@code Converses m} (m = 3..6 points): the axiom classes by what makes their converse absent, and the
 *       classes that are not absent by whether their converse is absent and has an absent collapse image.
 *   <li>{@code Converses 7 axioms}: the seven-point classes with a source in which every terminal component of the
 *       absent graph is a single source (the ones the corollary of Theorem 102 does not cover), the certified
 *       axiom classes among them, and the status of their converses. About ten minutes on all cores.
 *   <li>{@code Converses 7 collapse}: the seven-point classes that pass Theorem 102 in both directions and are not
 *       absent, by whether their converse is absent and has an absent collapse image.
 * </ul>
 */
public final class Converses {
  private Converses() {}

  static boolean[][] converse(boolean[][] e) {
    int m = e.length;
    boolean[][] c = new boolean[m][m];
    for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) c[i][j] = i == 0 || j == 0 || e[j][i];
    return c;
  }

  static boolean[][] restrict(boolean[][] e, int mask) {
    List<Integer> keep = new ArrayList<>();
    keep.add(0);
    for (int i = 1; i < e.length; i++) if ((mask >> i & 1) != 0) keep.add(i);
    boolean[][] c = new boolean[keep.size()][keep.size()];
    for (int a = 0; a < keep.size(); a++) for (int b = 0; b < keep.size(); b++) c[a][b] = e[keep.get(a)][keep.get(b)];
    return c;
  }

  /** Status of a frame with at most six points from the full classification (the smaller sizes must be classified). */
  static CentralFrames.Status small(boolean[][] g) {
    int m = g.length;
    if (m == 2) return g[1][1] ? CentralFrames.Status.ANCHOR : CentralFrames.Status.KERNEL;
    return CentralFrames.classify(m).get(CentralFrames.canonical(m, CentralFrames.encode(g)));
  }

  /** Theorem 102 applies: some initial strong component of the absent graph is not a single sink. */
  static boolean theorem102(boolean[][] e) {
    int m = e.length;
    boolean[][] r = new boolean[m][m];
    for (int i = 1; i < m; i++) for (int j = 1; j < m; j++) r[i][j] = i == j || !e[i][j];
    for (int t = 1; t < m; t++) for (int i = 1; i < m; i++) for (int j = 1; j < m; j++) if (r[i][t] && r[t][j]) r[i][j] = true;
    for (int i = 1; i < m; i++) {
      boolean initial = true;
      for (int j = 1; j < m; j++) if (r[j][i] && !r[i][j]) initial = false;
      if (!initial) continue;
      int size = 0;
      boolean sink = true;
      for (int j = 1; j < m; j++) {
        if (r[i][j] && r[j][i]) size++;
        if (!e[j][i]) sink = false;
      }
      if (size != 1 || !sink) return true;
    }
    return false;
  }

  /** The least number of points of an absent collapse image of f (a frame with at most seven points), or 0. */
  static int absentCollapseImage(boolean[][] f) {
    int m = f.length, best = 0;
    for (int mask = 2; mask < (1 << m) - 2; mask += 2) {
      boolean ok = true;
      for (int u = 1; u < m && ok; u++)
        if ((mask >> u & 1) == 0)
          for (int c = 1; c < m; c++) if ((mask >> c & 1) != 0 && !f[u][c]) ok = false;
      if (!ok) continue;
      int size = Integer.bitCount(mask);
      if ((best == 0 || size < best) && small(restrict(f, mask)).absent()) best = size;
    }
    return best;
  }

  static boolean unsettled(CentralFrames.Status s) {
    return s == CentralFrames.Status.OPEN || s == CentralFrames.Status.ALMOST_ABSENT;
  }

  static void smallSizes(int m) {
    for (int s = 3; s <= m; s++) CentralFrames.classify(s);
    Map<Integer, CentralFrames.Status> all = CentralFrames.classify(m);
    Map<String, Integer> axioms = new TreeMap<>(), others = new TreeMap<>();
    for (int code : Axioms.minimalAbsent(m)) {
      boolean[][] f = CentralFrames.frame(m, code), g = converse(f);
      CentralFrames.Status sg = small(g);
      String key = !sg.absent() ? "converse NOT absent"
          : theorem102(g) ? "converse absent by Theorem 102" : "converse absent, not by Theorem 102 (" + sg + ")";
      axioms.merge(key, 1, Integer::sum);
    }
    for (Map.Entry<Integer, CentralFrames.Status> en : all.entrySet()) {
      if (en.getValue().absent()) continue;
      boolean[][] f = converse(CentralFrames.frame(m, en.getKey()));
      CentralFrames.Status sf = small(f);
      String key;
      if (!sf.absent()) key = "converse not absent";
      else {
        int size = absentCollapseImage(f);
        key = size == 0 ? "converse absent, NO absent collapse image"
            : "converse absent, least absent collapse image has " + size + " points" + (theorem102(f) ? "" : " (not by Theorem 102)");
      }
      others.merge(key, 1, Integer::sum);
    }
    System.out.println(m + " points. Axiom classes:");
    axioms.forEach((k, v) -> System.out.println("  " + v + "\t" + k));
    System.out.println("Classes that are not absent:");
    others.forEach((k, v) -> System.out.println("  " + v + "\t" + k));
  }

  // Seven points: the six non-central points are 0..5, bit 6i+j is the arrow i -> j.
  private static final int[][] PERMS;
  static {
    List<int[]> ps = new ArrayList<>();
    int[] p = {0, 1, 2, 3, 4, 5};
    do ps.add(p.clone()); while (CentralFrames.nextPermutation(p));
    PERMS = ps.toArray(new int[0][]);
  }

  static long canon(long present) {
    long best = present;
    for (int[] p : PERMS) {
      long c = 0;
      for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) if ((present >> (p[i] * 6 + p[j]) & 1) != 0) c |= 1L << (i * 6 + j);
      if (c < best) best = c;
    }
    return best;
  }

  static long converse(long present) {
    long c = 0;
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) if ((present >> (i * 6 + j) & 1) != 0) c |= 1L << (j * 6 + i);
    return c;
  }

  /** Every terminal strong component of the absent graph is a single source (so Theorem 102 says nothing about the converse). */
  static boolean terminalComponentsAreSources(long present) {
    int[] out = new int[6], r = new int[6];
    for (int i = 0; i < 6; i++) {
      out[i] = (int) (present >> (i * 6) & 63);
      r[i] = (~out[i] & 63) | (1 << i);
    }
    for (int t = 0; t < 6; t++) for (int i = 0; i < 6; i++) if ((r[i] >> t & 1) != 0) r[i] |= r[t];
    for (int i = 0; i < 6; i++) {
      boolean terminal = true;
      for (int j = 0; j < 6; j++) if ((r[i] >> j & 1) != 0 && (r[j] >> i & 1) == 0) terminal = false;
      if (terminal && (r[i] != (1 << i) || out[i] != 63)) return false;
    }
    return true;
  }

  static void sevenAxioms() {
    Set<Long> seen = ConcurrentHashMap.newKeySet();
    LongStream.range(0, 1L << 30).parallel().forEach(bits -> {
      long present = 63L | (bits << 6);                                  // point 0 is a source
      if (terminalComponentsAreSources(present)) seen.add(canon(present));
    });
    System.out.println("classes with a source in which every terminal component is a single source: " + seen.size());
    Map<String, Integer> tally = new ConcurrentHashMap<>();
    seen.parallelStream().forEach(c -> {
      boolean[][] e = SevenPointClasses.frame(c);
      CentralFrames.Status st = CentralFrames.status(e, false);
      String key;
      if (!st.absent()) key = unsettled(st) ? "unsettled" : "present or oscillating";
      else if (st == CentralFrames.Status.KERNEL || st == CentralFrames.Status.TRANSFER) key = "absent, not minimal";
      else if (CentralFrames.hasImageWith(e, Converses::unsettled)) key = "absent, an image unsettled";
      else {
        CentralFrames.Status sc = CentralFrames.status(SevenPointClasses.frame(converse(c)), false);
        key = "certified axiom class, converse " + (sc.absent() ? "absent" : "NOT absent (" + sc + ")");
      }
      tally.merge(key, 1, Integer::sum);
    });
    new TreeMap<>(tally).forEach((k, v) -> System.out.println("  " + v + "\t" + k));
  }

  static void sevenCollapse() {
    Set<Long> seen = ConcurrentHashMap.newKeySet();
    LongStream.range(0, 1L << 30).parallel().forEach(bits -> {
      long g = 0;
      for (int i = 0; i < 6; i++) g |= (1L | ((bits >> (5 * i) & 31) << 1)) << (6 * i);   // point 0 is a sink
      if (terminalComponentsAreSources(g) && terminalComponentsAreSources(converse(g))) seen.add(canon(g));
    });
    System.out.println("classes that pass Theorem 102 in both directions: " + seen.size());
    Map<String, Integer> tally = new ConcurrentHashMap<>();
    List<String> examples = Collections.synchronizedList(new ArrayList<>());
    seen.parallelStream().forEach(c -> {
      CentralFrames.Status st = CentralFrames.status(SevenPointClasses.frame(c), false);
      if (st.absent()) { tally.merge("absent", 1, Integer::sum); return; }
      String kind = unsettled(st) ? "unsettled" : "present or oscillating";
      boolean[][] f = SevenPointClasses.frame(converse(c));
      CentralFrames.Status sf = CentralFrames.status(f, false);
      String key;
      if (!sf.absent()) key = "converse " + (unsettled(sf) ? "unsettled" : "present or oscillating");
      else if (absentCollapseImage(f) > 0) key = "converse absent, with an absent collapse image";
      else {
        key = "converse absent, NO absent collapse image";
        if (examples.size() < 40) examples.add(c + "\t" + st + "\tconverse " + sf);
      }
      tally.merge(kind + ": " + key, 1, Integer::sum);
    });
    new TreeMap<>(tally).forEach((k, v) -> System.out.println("  " + v + "\t" + k));
    Collections.sort(examples);
    examples.forEach(s -> System.out.println("  " + s));
  }

  public static void main(String[] a) {
    int m = Integer.parseInt(a[0]);
    if (m < 7) { smallSizes(m); return; }
    for (int s = 3; s <= 6; s++) CentralFrames.classify(s);
    if (a.length > 1 && a[1].equals("collapse")) sevenCollapse(); else sevenAxioms();
  }
}
