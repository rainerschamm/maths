/*
 * Thesis CriticalTypes.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;

import java.util.BitSet;

/**
 * 3-types with one variable (Proposition 206) on a finite frame, and the rule of Theorem 209 (p = 1/2):
 * a frame on which some point has the type T_2 under some valuation has a partition with a probability
 * that tends to 0 outside a set of sizes of density 0 (a random frame with a partition onto the frame
 * realises T_2, since types are preserved by p-morphisms). So such a frame is not present; the
 * classifier gives it the status ALMOST_ABSENT if no other rule applies.
 * Theorem 215: a frame that realises the 3-type tau* is absent ({@link #realisesTauStar}).
 *
 * <p>A 1-type is coded as colour + 2 * (1 if the point sees colour 0) + 4 * (1 if it sees colour 1);
 * a 2-type as colour + 2 * (set of the 1-types of the successors, as a bit mask); a 3-type is a
 * colour and a set of 2-types.
 */
public final class CriticalTypes {
  private CriticalTypes() {}

  static final int G0 = 6, G1 = 7, D1 = 3, E0 = 2;
  static final int A = 2 * ((1 << G0) | (1 << G1) | (1 << D1));            // (0, {g0, g1, d1})
  static final int B = 1 + 2 * ((1 << G0) | (1 << G1));                    // (1, {g0, g1})
  static final int C = 1 + 2 * (1 << G0);                                  // (1, {g0})
  static final int BP = 1 + 2 * ((1 << G0) | (1 << D1));                    // (1, {g0, d1})
  static final int A4 = 2 * ((1 << G0) | (1 << G1) | (1 << E0));           // (0, {g0, g1, e0})
  static final int C4 = 2 * (1 << G0);                                     // (0, {g0})

  /** The 2-types of all points under the valuation (bit v of valuation: the colour of v). */
  static int[] twoTypes(boolean[][] e, int valuation) {
    int n = e.length;
    int[] t1 = new int[n], t2 = new int[n];
    for (int u = 0; u < n; u++) {
      int t = valuation >> u & 1;
      for (int v = 0; v < n; v++) if (e[u][v]) t |= (valuation >> v & 1) != 0 ? 4 : 2;
      t1[u] = t;
    }
    for (int u = 0; u < n; u++) {
      int mask = 0;
      for (int v = 0; v < n; v++) if (e[u][v]) mask |= 1 << t1[v];
      t2[u] = (valuation >> u & 1) + 2 * mask;
    }
    return t2;
  }

  /** True if under some valuation some point of the given colour has exactly the given 2-types among its successors. */
  static boolean realises(boolean[][] e, int colour, int... twoTypes) {
    int n = e.length;
    BitSet want = new BitSet();
    for (int t : twoTypes) want.set(t);
    for (int valuation = 0; valuation < 1 << n; valuation++) {
      int[] t2 = twoTypes(e, valuation);
      for (int u = 0; u < n; u++) {
        if ((valuation >> u & 1) != colour) continue;
        BitSet have = new BitSet();
        boolean ok = true;
        for (int v = 0; v < n && ok; v++) if (e[u][v]) { ok = want.get(t2[v]); have.set(t2[v]); }
        if (ok && have.equals(want)) return true;
      }
    }
    return false;
  }

  /** Theorem 209: some point has the type T_2 = (1, {A, B}) under some valuation (the valuations include the exchange of the colours). */
  static boolean realisesT2(boolean[][] e) { return realises(e, 1, A, B); }

  /**
   * Theorem 215: some point has the type tau* = (1, {A, B'}) under some valuation. Random frames almost surely do not
   * realise tau*, so a frame with a central point that realises it is absent. (Not a rule of the classifier: every such
   * class with at most six points is absent by an older rule, and no unsettled seven-point class realises tau*.)
   */
  static boolean realisesTauStar(boolean[][] e) { return realises(e, 1, A, BP); }

  /** The type t of Proposition 206(d): (1, {A}). */
  static boolean realisesT(boolean[][] e) { return realises(e, 1, A); }

  /** The types of Theorem 211: T_3 = (0, {A, B, C}) and T_4 = (0, {A', B, C'}). */
  static boolean realisesT3(boolean[][] e) { return realises(e, 0, A, B, C); }
  static boolean realisesT4(boolean[][] e) { return realises(e, 0, A4, B, C4); }
}
