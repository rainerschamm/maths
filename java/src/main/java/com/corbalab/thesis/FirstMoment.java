package com.corbalab.thesis;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;

/**
 * A first-moment bound for any frame with a central point, p = 1/2.
 *
 * <p>In a partition, call a cluster small if it has at most B points and large otherwise. For a
 * choice of the set of large clusters (the central cluster is always large), and of the small
 * clusters as sets of given sizes k_t, the probability that these sets are the small clusters of a
 * partition is at most
 *
 * <pre>   prod over small c, t of ( (1 - 2^-k_t)^k_c  or  2^-(k_c k_t) )  *  W^N,</pre>
 *
 * where N is the number of the other points and W is the probability that one of them fits some
 * large cluster: the sum, over the distinct patterns of arrows from large clusters to the small
 * ones, of prod_t ( 1 - 2^-k_t or 2^-k_t ). Summing over the choices of the small sets gives a bound
 * for the probability of a partition with that set of large clusters. A choice of large clusters is
 * possible only if all arrows among them, and from the small clusters to them, are present (the
 * program treats the other cases as impossible, which is accurate up to factors 2^-B). The bound
 * also includes the probability (by Chernoff's bound, and negative association of the counts) that
 * enough of the other points have the pattern of each large cluster for it to have more than B points.
 *
 * <p>Unlike the expected number of partitions, this does not count the ways of dividing the
 * remaining points among large clusters with the same pattern. It can still overcount for other
 * reasons, so a small value is evidence of absence and a large value is not evidence of presence.
 *
 * <p>Usage: FirstMoment m code [L ...]       (log2 n = L; default 14 18 22 26)
 *        FirstMoment m open [L ...]       (all classes of size m that are not settled; default 12 16 20 24)
 */
public final class FirstMoment {
  private FirstMoment() {}

  /** log10 of the bound, and the set of large clusters (bit mask) that contributes most. */
  static double[] bound(boolean[][] e, double L) {
    int m = e.length;
    double n = Math.pow(2, L), ln2 = Math.log(2), lnN = L * ln2;
    int B = (int) Math.ceil(1.3 * L) + 6;
    double[] lf = new double[B + 2];
    for (int i = 1; i < lf.length; i++) lf[i] = lf[i - 1] + Math.log(i);
    double[] q = new double[B + 1], l1 = new double[B + 1];
    for (int k = 0; k <= B; k++) { q[k] = Math.pow(0.5, k); l1[k] = k == 0 ? Double.NEGATIVE_INFINITY : Math.log1p(-q[k]); }
    double best = Double.NEGATIVE_INFINITY, total = Double.NEGATIVE_INFINITY;
    int bestMask = 0;
    for (int mask = 0; mask < (1 << (m - 1)); mask++) {          // bit i-1: point i is large
      List<Integer> small = new ArrayList<>(), large = new ArrayList<>();
      large.add(0);
      for (int i = 1; i < m; i++) if ((mask >> (i - 1) & 1) != 0) large.add(i); else small.add(i);
      boolean ok = true;
      for (int a : large) { for (int b : large) if (!e[a][b]) ok = false; for (int c : small) if (!e[c][a]) ok = false; }
      if (!ok) continue;
      int s = small.size();
      int[] sm = new int[s];
      for (int i = 0; i < s; i++) sm[i] = small.get(i);
      java.util.Map<Integer, Integer> pats = new java.util.TreeMap<>();
      for (int a : large) { int pat = 0; for (int i = 0; i < s; i++) if (e[a][sm[i]]) pat |= 1 << i; pats.merge(pat, 1, Integer::sum); }
      int[] pat = pats.keySet().stream().mapToInt(Integer::intValue).toArray();
      int[] need = new int[pat.length];
      for (int i = 0; i < pat.length; i++) need[i] = pats.get(pat[i]) * (B + 1);
      int[] k = new int[s];
      double sum = Double.NEGATIVE_INFINITY;
      if (s == 0) sum = 0;
      else {
        java.util.Arrays.fill(k, 1);
        while (true) {
          double t = 0; int tot = 0;
          for (int i = 0; i < s; i++) { t += k[i] * lnN - lf[k[i]]; tot += k[i]; }
          for (int i = 0; i < s && t > -1e300; i++)
            for (int j = 0; j < s; j++)
              t += e[sm[i]][sm[j]] ? k[i] * l1[k[j]] : -k[i] * (double) k[j] * ln2;
          double w = 0;
          double[] om = new double[pat.length];
          for (int pi = 0; pi < pat.length; pi++) { double x = 1; for (int j = 0; j < s; j++) x *= (pat[pi] >> j & 1) != 0 ? 1 - q[k[j]] : q[k[j]]; om[pi] = x; w += x; }
          w = Math.min(1.0, w);
          t += (n - tot) * Math.log(w);
          for (int pi = 0; pi < pat.length; pi++) {       // the clusters with this pattern need more than B points each
            double mu = (n - tot) * om[pi] / w;
            if (mu < need[pi]) t += need[pi] - mu + need[pi] * Math.log(mu / need[pi]);
          }
          if (t > sum - 60) sum = sum == Double.NEGATIVE_INFINITY ? t : Math.max(sum, t) + Math.log1p(Math.exp(-Math.abs(sum - t)));
          int i = 0;
          while (i < s && k[i] == B) { k[i] = 1; i++; }
          if (i == s) break;
          k[i]++;
        }
      }
      if (sum > best) { best = sum; bestMask = mask; }
      total = total == Double.NEGATIVE_INFINITY ? sum : Math.max(total, sum) + Math.log1p(Math.exp(-Math.abs(total - sum)));
    }
    return new double[] {total / Math.log(10), bestMask};
  }

  public static void main(String[] a) {
    if (a.length > 1 && a[1].equals("open")) { open(Integer.parseInt(a[0]), java.util.Arrays.stream(a, 2, a.length).mapToDouble(Double::parseDouble).toArray()); return; }
    int m = Integer.parseInt(a[0]), code = Integer.parseInt(a[1]);
    boolean[][] e = CentralFrames.frame(m, code);
    Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(m);
    System.out.println("frame " + code + " (" + cl.get(CentralFrames.canonical(m, code)) + "), arrows present: " + CentralFrames.arrows(m, code));
    double[] Ls = a.length > 2 ? java.util.Arrays.stream(a, 2, a.length).mapToDouble(Double::parseDouble).toArray() : new double[] {14, 18, 22, 26};
    for (double L : Ls) {
      double[] r = bound(e, L);
      StringBuilder lg = new StringBuilder();
      for (int i = 1; i < m; i++) if (((int) r[1] >> (i - 1) & 1) != 0) lg.append(i);
      System.out.printf("  log2 n = %5.1f: log10 of the bound = %8.2f   (main contribution: large clusters {%s})%n", L, r[0], lg);
    }
  }

  /** One line for every class of size m that is not settled: code, status, log10 of the bound for each L, absent arrows. */
  static void open(int m, double[] ls) {
    double[] Ls = ls.length > 0 ? ls : new double[] {12, 16, 20, 24};
    List<Map.Entry<Integer, CentralFrames.Status>> list = new ArrayList<>();
    for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet())
      if (en.getValue() == CentralFrames.Status.OPEN || en.getValue() == CentralFrames.Status.ALMOST_ABSENT) list.add(en);
    String[] out = new String[list.size()];
    java.util.stream.IntStream.range(0, list.size()).parallel().forEach(i -> {
      boolean[][] e = CentralFrames.frame(m, list.get(i).getKey());
      StringBuilder sb = new StringBuilder(list.get(i).getKey() + " " + list.get(i).getValue());
      for (double L : Ls) sb.append(String.format(java.util.Locale.US, " %.2f", bound(e, L)[0]));
      sb.append(" |");
      for (int u = 1; u < m; u++) for (int w = 1; w < m; w++) if (!e[u][w]) sb.append(' ').append(u).append(w);
      out[i] = sb.toString();
    });
    System.out.println("# code status log10(bound) at log2 n = " + java.util.Arrays.toString(Ls) + " | absent arrows");
    for (String line : out) System.out.println(line);
  }
}
