/**
 * Thesis LargeN.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;


import java.util.Locale;


/**
 * Log-space evaluation of the sum of Psi_F over all cluster sizes, for frames F whose point 0 is
 * central, for very large n (up to about 10^300).
 *
 * GeneralMorphismFrame evaluates the same sum directly and is the reference; this class agrees
 * with it to about 13 digits where both can run. It differs in three ways: every term is computed
 * as a logarithm, log C(n,k) is summed factor by factor so nothing cancels, and only clusters
 * 1..m-1 of size at most log2(n)+40 are enumerated (the central cluster takes the rest). The
 * omitted terms are negligible for frames where some arrow among the non-central points is
 * missing; do not use it for the complete frame.
 *
 * Modes: "check" | "table" | "scan from to step" (log2 n range).
 */
public class LargeN {
  static final double LN2 = Math.log(2.0);

  /** log C(n,k) for real n >= k, small integer k: no cancellation. */
  static double logBinom(double n, int k) {
    double s = 0;
    for (int i = 0; i < k; i++) s += Math.log((n - i) / (i + 1.0));
    return s;
  }
  /** log(1 - 2^-k) */
  static double l1m(double k) { return k > 1100 ? 0.0 : Math.log1p(-Math.pow(2.0, -k)); }

  final boolean[][] e; final int m; final double n; final int K;
  double sum, comp, maxTerm; int[] arg; final int[] ks;
  LargeN(boolean[][] e, double n, int K) { this.e = e; this.m = e.length; this.n = n; this.K = K; ks = new int[m]; arg = new int[m]; }

  /** log Psi for cluster sizes k[1..m-1] (small) and k0 = n - rest. */
  double logPsi() {
    double rest = 0; for (int i = 1; i < m; i++) rest += ks[i];
    double k0 = n - rest;
    double lt = 0, left = n;
    for (int i = 1; i < m; i++) { lt += logBinom(left, ks[i]); left -= ks[i]; }
    for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) {
      double ki = i == 0 ? k0 : ks[i], kj = j == 0 ? k0 : ks[j];
      lt += e[i][j] ? ki * l1m(kj) : -ki * kj * LN2;
    }
    return lt;
  }
  void rec(int idx, double room) {
    if (idx == m) {
      double t = Math.exp(logPsi());
      double y = t - comp, u = sum + y; comp = (u - sum) - y; sum = u;
      if (t > maxTerm) { maxTerm = t; System.arraycopy(ks, 0, arg, 0, m); }
      return;
    }
    // leave at least 1 point for each remaining cluster and for k0
    double lim = Math.min(K, room - (m - idx));
    for (int k = 1; k <= lim; k++) { ks[idx] = k; rec(idx + 1, room - k); }
  }
  static LargeN run(boolean[][] e, double n) {
    int K = (int) Math.min(n, Math.ceil(Math.log(n) / LN2) + 40);
    LargeN r = new LargeN(e, n, K); r.rec(1, n); return r;
  }
  static boolean[][] pattern3(int k) {
    boolean[][] e = new boolean[3][3];
    for (int i = 0; i < 3; i++) { e[0][i] = true; e[i][0] = true; }
    int bit = 1;
    for (int i = 1; i < 3; i++) for (int j = 1; j < 3; j++) { if ((k & bit) != 0) e[i][j] = true; bit <<= 1; }
    return e;
  }
  /** 2-point frame: x central, y with or without loop. */
  static boolean[][] pattern2(boolean loop) { return new boolean[][]{{true, true}, {true, loop}}; }

  public static void main(String[] a) {
    Locale.setDefault(Locale.ROOT);
    if (a[0].equals("check")) {
      for (double n : new double[]{50, 1000, 10000, 30000, 1e6, 1e12})
        for (int p : new int[]{0, 2, 1, 6, 9}) System.out.printf("%.0f %d %.15g%n", n, p, run(pattern3(p), n).sum);
    } else if (a[0].equals("table")) {
      System.out.println("log10n  k*  S6  S9  S9/S6  kernel(F2)  kernel^2/S6  S6*2pi*k*  S1  S0");
      for (int ex : new int[]{2, 3, 4, 6, 9, 12, 15, 18, 24, 30, 50, 75, 100, 150, 200, 300}) {
        double n = Math.pow(10, ex);
        LargeN s6 = run(pattern3(6), n), s9 = run(pattern3(9), n), kf = run(pattern2(false), n);
        System.out.printf("%d %d %.5g %.5g %.4f %.5g %.4f %.3f %.3g %.3g%n", ex, s6.arg[1], s6.sum, s9.sum, s9.sum / s6.sum, kf.sum,
            kf.sum * kf.sum / s6.sum, s6.sum * 2 * Math.PI * s6.arg[1], run(pattern3(1), n).sum, run(pattern3(0), n).sum);
      }
    } else { // scan: L = log2 n from a[1] to a[2] step a[3]
      for (double L = Double.parseDouble(a[1]); L <= Double.parseDouble(a[2]) + 1e-9; L += Double.parseDouble(a[3])) {
        double n = Math.pow(2, L); if (n < 9e15) n = Math.rint(n);
        LargeN s6 = run(pattern3(6), n), s9 = run(pattern3(9), n);
        System.out.printf("%.3f %.6g %.6g %d%n", L, s6.sum, s9.sum, s6.arg[1]);
      }
    }
  }
}
