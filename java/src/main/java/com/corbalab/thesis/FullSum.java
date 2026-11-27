/**
 * Thesis FullSum.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;


import java.util.Locale;
import java.util.Map;


/**
 * log of the sum of Psi_F over ALL compositions k_0 + ... + k_{m-1} = n into positive parts, with
 * p = 1/2, in log space. Unlike LargeN it does not truncate any cluster, so it is valid for every
 * frame (including those where several clusters are large), at the cost of C(n-1, m-1) terms.
 *
 * It also records the composition with the largest term, which shows which clusters are large.
 *
 * Args: "open [n1 n2 ...]" prints log10 of the sum for every OPEN and ANCHOR 4-point frame of
 * CentralFrames; "frame m bits [n1 n2 ...]" for a single frame.
 */
public class FullSum {
  static final double LN2 = Math.log(2.0);

  final boolean[][] e; final int m, n;
  final double[] lf, l1m;
  final int[] ks, arg;
  double max = Double.NEGATIVE_INFINITY, scaled = 0; // sum = exp(max) * scaled

  FullSum(boolean[][] e, int n) {
    this.e = e; this.m = e.length; this.n = n;
    lf = new double[n + 1];
    l1m = new double[n + 1];
    for (int k = 1; k <= n; k++) { lf[k] = lf[k - 1] + Math.log(k); l1m[k] = Math.log1p(-Math.pow(2.0, -k)); }
    ks = new int[m]; arg = new int[m];
  }

  double logTerm() {
    double t = lf[n];
    for (int i = 0; i < m; i++) t -= lf[ks[i]];
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++)
        t += e[i][j] ? ks[i] * l1m[ks[j]] : -(double) ks[i] * ks[j] * LN2;
    return t;
  }

  void add(double t) {
    if (t > max) { scaled = scaled * Math.exp(max - t) + 1; max = t; System.arraycopy(ks, 0, arg, 0, m); }
    else scaled += Math.exp(t - max);
  }

  void rec(int idx, int room) {
    if (idx == m) { ks[0] = room; add(logTerm()); return; }
    for (int k = 1; k <= room - (m - idx); k++) { ks[idx] = k; rec(idx + 1, room - k); }
  }

  /** Natural log of the sum. */
  double logSum() { return max + Math.log(scaled); }

  static FullSum run(boolean[][] e, int n) { FullSum s = new FullSum(e, n); s.rec(1, n); return s; }

  static String row(boolean[][] e, int[] ns) {
    StringBuilder sb = new StringBuilder();
    for (int n : ns) {
      FullSum s = run(e, n);
      StringBuilder a = new StringBuilder();
      for (int i = 0; i < s.m; i++) a.append(i > 0 ? "," : "").append(s.arg[i]);
      sb.append(String.format("  %9.3f [%s]", s.logSum() / Math.log(10), a));
    }
    return sb.toString();
  }

  public static void main(String[] a) {
    Locale.setDefault(Locale.ROOT);
    if (a[0].equals("frame")) {
      int m = Integer.parseInt(a[1]), bits = Integer.parseInt(a[2]);
      int[] ns = new int[a.length - 3];
      for (int i = 3; i < a.length; i++) ns[i - 3] = Integer.parseInt(a[i]);
      System.out.println(CentralFrames.arrows(m, bits) + row(CentralFrames.frame(m, bits), ns));
      return;
    }
    int[] ns = a.length > 1 ? new int[a.length - 1] : new int[]{50, 100, 200, 400};
    for (int i = 1; i < a.length; i++) ns[i - 1] = Integer.parseInt(a[i]);
    System.out.print("status   code  arrows among y          ");
    for (int n : ns) System.out.printf("  log10 E(n=%d) [argmax k0,k1,k2,k3]", n);
    System.out.println();
    for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(4).entrySet()) {
      if (en.getValue() != CentralFrames.Status.OPEN && en.getValue() != CentralFrames.Status.ANCHOR
          && en.getValue() != CentralFrames.Status.SPARSE && en.getValue() != CentralFrames.Status.MERGED
          && en.getValue() != CentralFrames.Status.CYCLE) continue;
      int c = en.getKey();
      System.out.printf("%-7s %5d  %-22s%s%n", en.getValue(), c, CentralFrames.arrows(4, c), row(CentralFrames.frame(4, c), ns));
    }
  }
}
