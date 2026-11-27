/**
 * Thesis HybridSum.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;


import java.util.Locale;


/**
 * The sum of Psi_F (p = 1/2) for frames where, in the dominant terms, the central cluster 0 AND
 * one other cluster b are large while the remaining clusters are small. Clusters other than 0 and
 * b range over 1..K with K = 2 log2(n) + 20 (as in TruncatedSum); cluster b ranges over ALL sizes
 * and cluster 0 takes the rest.
 *
 * <p>For fixed small sizes the term is a log-concave function of k_b (a binomial coefficient times
 * factors that are linear in k_b, up to corrections of order 2^-k), so the sum over k_b is done
 * exactly for the 2000 values at each end and by the trapezoid rule around the single interior
 * peak, with step sigma/16 and over +-40 sigma, where sigma = (-g'')^(-1/2) at the peak. The
 * omitted interior tails are bounded and reported as a relative error estimate.
 *
 * <p>Double precision limits it to about n = 10^13: the logarithms of individual factors are of
 * order n and cancel to O(log n).
 *
 * Args: "m code b exp1 exp2 ..." prints log10 of the sum for n = 10^exp (fractional allowed).
 */
public class HybridSum {
  static final double LN2 = Math.log(2.0);
  static final int EDGE = 2000;

  final boolean[][] e; final int m, b, K; final double n;
  final double[] lf, l1m;
  final int[] ks;
  double max = Double.NEGATIVE_INFINITY, scaled = 0, tailBound = Double.NEGATIVE_INFINITY;
  final double[] arg;

  HybridSum(boolean[][] e, int b, double n) {
    this.e = e; this.m = e.length; this.b = b; this.n = n;
    K = (int) Math.min(Math.floor((n - 2) / (m - 1)), Math.ceil(2 * Math.log(n) / LN2) + 20);
    lf = new double[K + 1];
    l1m = new double[K + 1];
    for (int k = 1; k <= K; k++) { lf[k] = lf[k - 1] + Math.log(k); l1m[k] = Math.log1p(-Math.pow(2.0, -k)); }
    ks = new int[m];
    arg = new double[m];
  }

  /** log(1 - 2^-k) for real k >= 1. */
  static double l1mReal(double k) { return k > 1100 ? 0.0 : Math.log1p(-Math.pow(2.0, -k)); }

  /** log C(N, k) for real N, real 0 <= k <= N; exact product when one side is small. */
  static double logBinom(double N, double k) {
    double s = Math.min(k, N - k);
    if (s < 30 && s == Math.rint(s)) {
      double t = 0;
      for (int i = 0; i < s; i++) t += Math.log((N - i) / (i + 1.0));
      return t;
    }
    double r = N - k;
    return k * Math.log(N / k) + r * Math.log1p(k / r) - 0.5 * Math.log(2 * Math.PI * k * r / N)
        + 1.0 / (12 * N) - 1.0 / (12 * k) - 1.0 / (12 * r) - 1.0 / (360 * N * N * N)
        + 1.0 / (360 * k * k * k) + 1.0 / (360 * r * r * r);
  }

  /** log C(n; k_0, ..., k_{m-1}) - [part depending on k_b] is split as: small falling factorial + binomial. */
  double logTerm(double kb, int small, double logSmall) {
    double N = n - small;              // points for clusters 0 and b
    double k0 = N - kb;
    double t = logSmall + logBinom(N, kb);
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++) {
        double ki = i == 0 ? k0 : i == b ? kb : ks[i];
        double kj = j == 0 ? k0 : j == b ? kb : ks[j];
        double lj = j == 0 || j == b ? l1mReal(kj) : l1m[ks[j]];
        t += e[i][j] ? ki * lj : -ki * kj * LN2;
      }
    return t;
  }

  void add(double t, double weight, double kb) {
    if (weight <= 0) return;
    t += Math.log(weight);
    if (t > max) {
      scaled = scaled * Math.exp(max - t) + 1; max = t;
      for (int i = 0; i < m; i++) arg[i] = ks[i];
      arg[b] = kb; arg[0] = n - kb; for (int i = 1; i < m; i++) if (i != b) arg[0] -= ks[i];
    } else scaled += Math.exp(t - max);
  }

  /** Sum over k_b for the current small sizes. */
  void sumOverBig() {
    int small = 0;
    for (int i = 1; i < m; i++) if (i != b) small += ks[i];
    double N = n - small;
    // log of n! / ((n-small)! prod k_i!) for the small clusters
    double logSmall = 0;
    for (int t = 0; t < small; t++) logSmall += Math.log(n - t);
    for (int i = 1; i < m; i++) if (i != b) logSmall -= lf[ks[i]];
    double lo = 1, hi = N - 1;          // k_b and k_0 both >= 1
    if (hi - lo + 1 <= 2 * EDGE + 2) {
      for (double k = lo; k <= hi; k++) add(logTerm(k, small, logSmall), 1, k);
      return;
    }
    for (int i = 0; i < EDGE; i++) {
      add(logTerm(lo + i, small, logSmall), 1, lo + i);
      add(logTerm(hi - i, small, logSmall), 1, hi - i);
    }
    double a = lo + EDGE, z = hi - EDGE;  // interior [a, z]
    // golden-section search for the peak of the concave function on [a, z]
    double g = (Math.sqrt(5) - 1) / 2, x1 = z - g * (z - a), x2 = a + g * (z - a);
    double f1 = logTerm(x1, small, logSmall), f2 = logTerm(x2, small, logSmall);
    double l = a, r = z;
    for (int it = 0; it < 200 && r - l > 1; it++) {
      if (f1 < f2) { l = x1; x1 = x2; f1 = f2; x2 = l + g * (r - l); f2 = logTerm(x2, small, logSmall); }
      else { r = x2; x2 = x1; f2 = f1; x1 = r - g * (r - l); f1 = logTerm(x1, small, logSmall); }
    }
    double peak = Math.rint((l + r) / 2);
    double h0 = Math.max(1, Math.sqrt(peak) / 100);
    double d2 = (logTerm(peak + h0, small, logSmall) - 2 * logTerm(peak, small, logSmall) + logTerm(peak - h0, small, logSmall)) / (h0 * h0);
    double sigma = d2 < 0 ? 1 / Math.sqrt(-d2) : Math.sqrt(N);
    double h = Math.max(1, Math.floor(sigma / 16));
    double from = Math.max(a, peak - 40 * sigma), to = Math.min(z, peak + 40 * sigma);
    from = a + Math.ceil((from - a) / h) * h;         // align the grid
    for (double k = from; k <= to; k += h) {
      double w = (k == from || k + h > to) && h > 1 ? h / 2 : h;
      add(logTerm(k, small, logSmall), w, k);
    }
    // the omitted interior tails: at most (count) * (largest value at the cut), by concavity
    double cut = Math.max(from > a ? logTerm(from, small, logSmall) : Double.NEGATIVE_INFINITY,
        to < z ? logTerm(to, small, logSmall) : Double.NEGATIVE_INFINITY);
    if (cut > Double.NEGATIVE_INFINITY) tailBound = Math.max(tailBound, cut + Math.log(z - a));
  }

  void rec(int idx) {
    if (idx == m) { sumOverBig(); return; }
    if (idx == b) { rec(idx + 1); return; }
    for (int k = 1; k <= K; k++) { ks[idx] = k; rec(idx + 1); }
  }

  double log10Sum() { return (max + Math.log(scaled)) / Math.log(10); }

  /** Upper bound on the omitted tails relative to the sum (log10). */
  double log10TailRatio() { return (tailBound - max - Math.log(scaled)) / Math.log(10); }

  static HybridSum run(boolean[][] e, int b, double n) { HybridSum s = new HybridSum(e, b, n); s.rec(1); return s; }

  public static void main(String[] a) {
    Locale.setDefault(Locale.ROOT);
    int m = Integer.parseInt(a[0]), code = Integer.parseInt(a[1]), b = Integer.parseInt(a[2]);
    boolean[][] e = CentralFrames.frame(m, code);
    System.out.println(CentralFrames.arrows(m, code) + "   (big clusters: 0 and " + b + ")");
    System.out.println("log10 n   log10 E    argmax sizes                    log10(tail/sum)");
    for (int i = 3; i < a.length; i++) {
      double x = Double.parseDouble(a[i]), n = Math.rint(Math.pow(10, x));
      HybridSum s = run(e, b, n);
      StringBuilder sb = new StringBuilder();
      for (int j = 0; j < m; j++) sb.append(j > 0 ? "," : "").append(String.format("%.0f", s.arg[j]));
      System.out.printf("%6.2f  %9.4f    [%s]   %.1f%n", x, s.log10Sum(), sb, s.log10TailRatio());
    }
  }
}
