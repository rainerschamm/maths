/**
 * Thesis TruncatedSum.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;


import java.util.Locale;


/**
 * Log-space version of LargeN for any number of clusters: the sum of Psi_F (p = 1/2) over cluster
 * sizes where clusters 1..m-1 have at most K = 2 log2(n) + 20 points and the central cluster 0
 * takes the rest. Works for real n up to about 10^300 without underflow, at O(1) cost per term.
 *
 * Valid only when the dominant terms have all non-central clusters small; FullSum (which
 * enumerates everything, for n up to a few thousand) shows whether that is the case.
 *
 * Args: "m bits exp1 exp2 ..." prints log10 of the sum for n = 10^exp.
 */
public class TruncatedSum {
  static final double LN2 = Math.log(2.0);

  final boolean[][] e; final int m, K; final double n;
  final double[] fall, lf, l1m; // fall[t] = log n(n-1)...(n-t+1)
  final int[] ks, arg;
  double max = Double.NEGATIVE_INFINITY, scaled = 0;

  TruncatedSum(boolean[][] e, double n) {
    this.e = e; this.m = e.length; this.n = n;
    K = (int) Math.min(Math.floor((n - 1) / (m - 1)), Math.ceil(2 * Math.log(n) / LN2) + 20);
    fall = new double[(m - 1) * K + 1];
    for (int t = 1; t < fall.length; t++) fall[t] = fall[t - 1] + Math.log(n - (t - 1));
    lf = new double[K + 1];
    l1m = new double[K + 1];
    for (int k = 1; k <= K; k++) { lf[k] = lf[k - 1] + Math.log(k); l1m[k] = Math.log1p(-Math.pow(2.0, -k)); }
    ks = new int[m]; arg = new int[m];
  }

  /** log(1 - 2^-k) for the (large, real) central cluster size. */
  static double l1mBig(double k) { return k > 1100 ? 0.0 : Math.log1p(-Math.pow(2.0, -k)); }

  double logTerm() {
    int rest = 0;
    for (int i = 1; i < m; i++) rest += ks[i];
    double k0 = n - rest, t = fall[rest];
    for (int i = 1; i < m; i++) t -= lf[ks[i]];
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++) {
        double ki = i == 0 ? k0 : ks[i];
        double lj = j == 0 ? l1mBig(k0) : l1m[ks[j]];
        double kj = j == 0 ? k0 : ks[j];
        t += e[i][j] ? ki * lj : -ki * kj * LN2;
      }
    return t;
  }

  void rec(int idx) {
    if (idx == m) {
      double t = logTerm();
      if (t > max) { scaled = scaled * Math.exp(max - t) + 1; max = t; System.arraycopy(ks, 0, arg, 0, m); }
      else scaled += Math.exp(t - max);
      return;
    }
    for (int k = 1; k <= K; k++) { ks[idx] = k; rec(idx + 1); }
  }

  double log10Sum() { return (max + Math.log(scaled)) / Math.log(10); }

  static TruncatedSum run(boolean[][] e, double n) { TruncatedSum s = new TruncatedSum(e, n); s.rec(1); return s; }

  public static void main(String[] a) {
    Locale.setDefault(Locale.ROOT);
    int m = Integer.parseInt(a[0]), bits = Integer.parseInt(a[1]);
    boolean[][] e = CentralFrames.frame(m, bits);
    System.out.print(CentralFrames.arrows(m, bits));
    for (int i = 2; i < a.length; i++) {
      TruncatedSum s = run(e, Math.pow(10, Double.parseDouble(a[i])));
      System.out.printf("  %.3f", s.log10Sum());
    }
    System.out.println();
  }
}
