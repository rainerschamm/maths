/*
 * Thesis Axioms.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;

/**
 * Lists the irredundant axiom candidates of each size: the frames with a central point that are
 * absent (p = 1/2, by the rules of {@link CentralFrames}) and have no smaller absent p-morphic
 * image. By Corollary 12 their formulae chi_F are exactly the ones that do not follow from the
 * others. In {@link CentralFrames} these are the absent classes whose status is not KERNEL or
 * TRANSFER (the kernel frame with one non-central point excepted, which is minimal itself).
 *
 * <p>One line per class, in increasing order of the canonical code: the code, the absent arrows
 * among the non-central points, the status and the statement that proves absence. With the extra
 * argument "formula", also the formula delta_F of chi_F = not BoxBox delta_F, with the variables
 * p0 (central point), p1, ..., p(m-1).
 *
 * <p>Usage: Axioms m [formula]
 */
public final class Axioms {
  private Axioms() {}

  /** The irredundant absent classes of size m, in increasing order of code. */
  static List<Integer> minimalAbsent(int m) {
    List<Integer> out = new ArrayList<>();
    for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet()) {
      CentralFrames.Status st = en.getValue();
      if (!st.absent()) continue;
      if (st == CentralFrames.Status.TRANSFER) continue;
      if (st == CentralFrames.Status.KERNEL && m > 2) continue;
      out.add(en.getKey());
    }
    return out;
  }

  /** The statement number that proves absence for a class with this status. */
  static String reason(boolean[][] e, CentralFrames.Status st) {
    switch (st) {
      case KERNEL: return "3";
      case BESPOKE: return e[1][1] && e[2][2] ? "7" : "5";
      case SPARSE: return CentralFrames.sparse(e) ? "17" : "50";
      case MERGED: return "25";
      case CYCLE: return "27";
      case CUTOFF: return CentralFrames.cutOff(e) > 0 ? new String[] {"", "66", "67", "68", "69", "70", "75", "76"}[CentralFrames.cutOff(e)]
          : CentralFrames.cutOffMissedByAnchor(e) ? "146" : CentralFrames.chainSourceAbsent(e) ? "148" : "151";
      case CRITERION: return "88";
      case LEAVES: return !CentralFrames.criterionWithoutPinFamily(e) ? "144" : CentralFrames.criterionWithoutJoint(e) ? "90" : CentralFrames.criterionWithoutPairs(e) ? "108"
          : CentralFrames.criterionWithoutPinned(e) ? "109" : "110";
      case TIE: return CentralFrames.chainTie(e) ? "91" : CentralFrames.twoLeafTie(e) ? "106" : CentralFrames.seedTie(e) ? "111" : "145";
      default: return "?";
    }
  }

  /** delta_F: the formula such that chi_F = not BoxBox delta_F (Definition 3.24 of the thesis, A read as BoxBox). */
  static String delta(boolean[][] e) {
    int m = e.length;
    List<String> parts = new ArrayList<>();
    StringBuilder some = new StringBuilder();
    for (int i = 0; i < m; i++) some.append(i > 0 ? " & " : "").append("<><>p").append(i);
    parts.add(some.toString());
    StringBuilder or = new StringBuilder("(");
    for (int i = 0; i < m; i++) or.append(i > 0 ? " | " : "").append("p").append(i);
    parts.add(or.append(")").toString());
    for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) parts.add("~(p" + i + " & p" + j + ")");
    for (int i = 0; i < m; i++) {
      StringBuilder sb = new StringBuilder("(p" + i + " -> ");
      for (int j = 0; j < m; j++) sb.append(j > 0 ? " & " : "").append(e[i][j] ? "" : "~").append("<>p").append(j);
      parts.add(sb.append(")").toString());
    }
    return String.join(" & ", parts);
  }

  public static void main(String[] a) {
    int m = Integer.parseInt(a[0]);
    boolean formula = a.length > 1 && a[1].equals("formula");
    Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(m);
    for (int code : minimalAbsent(m)) {
      boolean[][] e = CentralFrames.frame(m, code);
      StringBuilder absent = new StringBuilder();
      for (int i = 1; i < m; i++) for (int j = 1; j < m; j++) if (!e[i][j]) absent.append(absent.length() > 0 ? " " : "").append(i).append(j);
      CentralFrames.Status st = cl.get(code);
      System.out.println(code + "\t" + absent + "\t" + st + "\t" + reason(e, st) + (formula ? "\t" + delta(e) : ""));
    }
  }
}
