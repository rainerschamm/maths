/*
 * Thesis DeterminedSchemes.java (added 2026, not part of the original 2001-2002 sources)
 */
package com.corbalab.thesis;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.TreeSet;

/**
 * Theorems 184 to 187 (p = 1/2): presence of frames with a determined scheme (one independent seed,
 * every other small cluster derived from the Z-set or D-set of an earlier one), with leaf groups, or with one
 * chosen cluster, or with one tiny hosted point. A port of {@code thesis/scripts/thm184_check.py} (with leaf groups) and
 * {@code thm186_check.py} and {@code thm187_check.py}: the same scheme search, window search, exact minimum of the exponents over the
 * positions of n, and exact (rational) linear-programming certificate of the overlap constant, which is
 * verified independently of the solver.
 */
public final class DeterminedSchemes {
  private DeterminedSchemes() {}

  // ------------------------------------------------------------------ exact rationals
  /** A non-negative or negative rational number, always reduced, denominator positive. */
  static final class Q implements Comparable<Q> {
    final BigInteger n, d;
    static final Q ZERO = new Q(BigInteger.ZERO, BigInteger.ONE), ONE = new Q(BigInteger.ONE, BigInteger.ONE);

    Q(BigInteger n, BigInteger d) {
      if (d.signum() < 0) { n = n.negate(); d = d.negate(); }
      BigInteger g = n.gcd(d);
      if (g.signum() != 0 && !g.equals(BigInteger.ONE)) { n = n.divide(g); d = d.divide(g); }
      this.n = n; this.d = d;
    }

    static Q of(long a, long b) { return new Q(BigInteger.valueOf(a), BigInteger.valueOf(b)); }
    static Q of(long a) { return of(a, 1); }
    Q add(Q o) { return new Q(n.multiply(o.d).add(o.n.multiply(d)), d.multiply(o.d)); }
    Q sub(Q o) { return new Q(n.multiply(o.d).subtract(o.n.multiply(d)), d.multiply(o.d)); }
    Q mul(Q o) { return new Q(n.multiply(o.n), d.multiply(o.d)); }
    Q div(Q o) { return new Q(n.multiply(o.d), d.multiply(o.n)); }
    int signum() { return n.signum(); }
    @Override public int compareTo(Q o) { return n.multiply(o.d).compareTo(o.n.multiply(d)); }
    @Override public boolean equals(Object o) { return o instanceof Q q && compareTo(q) == 0; }
    @Override public int hashCode() { return n.hashCode() * 31 + d.hashCode(); }
    @Override public String toString() { return d.equals(BigInteger.ONE) ? n.toString() : n + "/" + d; }
    double doubleValue() { return new java.math.BigDecimal(n).divide(new java.math.BigDecimal(d), java.math.MathContext.DECIMAL64).doubleValue(); }
  }

  /** min c.x subject to A x <= b, x >= 0, with b >= 0 (the origin is feasible); Bland's rule. */
  static Q[] simplexMin(Q[] c, Q[][] a, Q[] b) {
    int m = a.length, nv = c.length, w = nv + m + 1;
    Q[][] t = new Q[m][w];
    for (int i = 0; i < m; i++) {
      for (int j = 0; j < nv; j++) t[i][j] = a[i][j];
      for (int j = 0; j < m; j++) t[i][nv + j] = j == i ? Q.ONE : Q.ZERO;
      t[i][w - 1] = b[i];
    }
    Q[] obj = new Q[w];
    for (int j = 0; j < w; j++) obj[j] = j < nv ? c[j] : Q.ZERO;
    int[] basis = new int[m];
    for (int i = 0; i < m; i++) basis[i] = nv + i;
    while (true) {
      int e = -1;
      for (int j = 0; j < nv + m; j++) if (obj[j].signum() < 0) { e = j; break; }
      if (e < 0) break;
      int r = -1; Q best = null;
      for (int i = 0; i < m; i++) {
        if (t[i][e].signum() > 0) {
          Q q = t[i][w - 1].div(t[i][e]);
          if (r < 0 || q.compareTo(best) < 0 || (q.compareTo(best) == 0 && basis[i] < basis[r])) { best = q; r = i; }
        }
      }
      if (r < 0) throw new IllegalStateException("unbounded");
      Q piv = t[r][e];
      for (int j = 0; j < w; j++) t[r][j] = t[r][j].div(piv);
      for (int i = 0; i < m; i++) {
        if (i != r && t[i][e].signum() != 0) {
          Q f = t[i][e];
          for (int j = 0; j < w; j++) t[i][j] = t[i][j].sub(f.mul(t[r][j]));
        }
      }
      Q f = obj[e];
      for (int j = 0; j < w; j++) obj[j] = obj[j].sub(f.mul(t[r][j]));
      basis[r] = e;
    }
    Q[] x = new Q[nv + m];
    Arrays.fill(x, Q.ZERO);
    for (int i = 0; i < m; i++) x[basis[i]] = t[i][w - 1];
    return Arrays.copyOf(x, nv);
  }

  /**
   * The overlap certificate (grouped charges). Clusters 0..K-1 with sizes (in units of L), absent pairs F,
   * seed index s. Returns t with Lambda_0 <= t * Sigma, verified exactly, or null.
   */
  static Q certificate(int nK, List<int[]> fPairs, Q[] size, int s) { return certificate(nK, fPairs, size, s, -1); }

  /** The same with a second root s2 (Theorem 191; -1 if none): the cells (x, y) with both x and y roots are left out. */
  static Q certificate(int nK, List<int[]> fPairs, Q[] size, int s, int s2) {
    List<int[]> cells = new ArrayList<>();
    Map<Long, Integer> cellIdx = new HashMap<>();
    for (int x = 0; x < nK; x++) for (int y = 0; y < nK; y++) {
      if ((x == s || x == s2) && (y == s || y == s2)) continue;
      cellIdx.put((long) x * 64 + y, cells.size());
      cells.add(new int[] {x, y});
    }
    List<int[]> prods = new ArrayList<>();   // {cellA, cellB, Xa, Xpa, Yb, Ypb}
    for (int[] f1 : fPairs) for (int[] f2 : fPairs) {
      Integer ca = cellIdx.get((long) f1[0] * 64 + f2[0]), cb = cellIdx.get((long) f1[1] * 64 + f2[1]);
      if (ca == null || cb == null) continue;
      prods.add(new int[] {ca, cb, f1[0], f2[0], f1[1], f2[1]});
    }
    // groups: key (way, charged cell, label) -> (size, product indices)
    Map<String, Integer> gIdx = new LinkedHashMap<>();
    List<Q> gSize = new ArrayList<>();
    List<Integer> gWay = new ArrayList<>(), gCell = new ArrayList<>();
    List<List<Integer>> gProds = new ArrayList<>();
    for (int j = 0; j < prods.size(); j++) {
      int[] p = prods.get(j);
      int[][] ways = {{p[0], 0, p[4]}, {p[0], 1, p[5]}, {p[1], 0, p[2]}, {p[1], 1, p[3]}};   // cell, row/col, point
      for (int way = 0; way < 4; way++) {
        String key = way + ":" + ways[way][0] + ":" + ways[way][1] + ":" + ways[way][2];
        Integer gi = gIdx.get(key);
        if (gi == null) {
          gi = gSize.size(); gIdx.put(key, gi);
          gSize.add(size[ways[way][2]]); gWay.add(way); gCell.add(ways[way][0]); gProds.add(new ArrayList<>());
        }
        gProds.get(gi).add(j);
      }
    }
    int nP = prods.size(), nG = gSize.size();
    if (nP == 0) return Q.ZERO;
    int nv = 4 * nP + nG + 1;
    Map<Integer, List<Integer>> perCell = new LinkedHashMap<>();
    for (int gi = 0; gi < nG; gi++) perCell.computeIfAbsent(gCell.get(gi), k -> new ArrayList<>()).add(gi);
    Q smax = Q.ZERO;
    for (List<Integer> gl : perCell.values()) {
      Q sum = Q.ZERO;
      for (int gi : gl) sum = sum.add(gSize.get(gi));
      if (sum.compareTo(smax) > 0) smax = sum;
    }
    List<Q[]> rows = new ArrayList<>();
    List<Q> rhs = new ArrayList<>();
    for (List<Integer> gl : perCell.values()) {
      Q[] row = zeros(nv);
      for (int gi : gl) row[4 * nP + gi] = gSize.get(gi);
      row[nv - 1] = Q.ONE;
      rows.add(row); rhs.add(smax);
    }
    for (int gi = 0; gi < nG; gi++) {
      for (int j : gProds.get(gi)) {
        Q[] row = zeros(nv);
        row[4 * j + gWay.get(gi)] = Q.ONE;
        row[4 * nP + gi] = Q.of(-1);
        rows.add(row); rhs.add(Q.ZERO);
      }
    }
    for (int j = 0; j < nP; j++) {
      Q[] row = zeros(nv);
      for (int way = 0; way < 4; way++) row[4 * j + way] = Q.ONE;
      rows.add(row); rhs.add(Q.ONE);
    }
    Q[] c = zeros(nv);
    for (int j = 0; j < nP; j++) for (int way = 0; way < 4; way++) c[4 * j + way] = Q.of(-1000);
    c[nv - 1] = Q.of(-1);
    Q[] x = simplexMin(c, rows.toArray(new Q[0][]), rhs.toArray(new Q[0]));
    // verify: weights >= 0 summing to 1, g >= weights; t = max charge
    for (int j = 0; j < nP; j++) {
      Q sum = Q.ZERO;
      for (int way = 0; way < 4; way++) { if (x[4 * j + way].signum() < 0) return null; sum = sum.add(x[4 * j + way]); }
      if (!sum.equals(Q.ONE)) return null;
    }
    for (int gi = 0; gi < nG; gi++)
      for (int j : gProds.get(gi)) if (x[4 * j + gWay.get(gi)].compareTo(x[4 * nP + gi]) > 0) return null;
    Q t = Q.ZERO;
    for (List<Integer> gl : perCell.values()) {
      Q charge = Q.ZERO;
      for (int gi : gl) charge = charge.add(x[4 * nP + gi].mul(gSize.get(gi)));
      if (charge.compareTo(t) > 0) t = charge;
    }
    return t;
  }

  private static Q[] zeros(int n) { Q[] z = new Q[n]; Arrays.fill(z, Q.ZERO); return z; }

  // ------------------------------------------------------------------ schemes
  static final int SEED = 0, ZK = 1, DK = 2;

  /** A scheme: small points K (non-central indices), kind and source of each. */
  record Scheme(int[] small, int[] kind, int[] src) {
    int seed() { for (int t : small) if (kind[t] == SEED) return t; return -1; }
    boolean hasKids(int t) { for (int u : small) if (kind[u] != SEED && src[u] == t) return true; return false; }
    boolean critical(int t) { return kind[t] == SEED || hasKids(t); }
    boolean hasZChild(int t) { for (int u : small) if (kind[u] == ZK && src[u] == t) return true; return false; }
    int groupSize(int t) { int c = 0; for (int u : small) if (kind[u] == kind[t] && src[u] == src[t]) c++; return c; }
  }

  /** All schemes with leaf groups (relaxed (S3)); allowChoice: also one critical child among leaves. */
  static List<Scheme> schemes(boolean[][] a, boolean allowChoice) {
    int k = a.length - 1;
    List<Scheme> out = new ArrayList<>();
    for (int mask = 1; mask < (1 << k); mask++) {
      int[] small = new int[Integer.bitCount(mask)];
      int idx = 0;
      for (int t = 1; t <= k; t++) if ((mask >> (t - 1) & 1) != 0) small[idx++] = t;
      // order of subsets as in Python: by size, then lexicographic; collect then sort later
      boolean ok = true;
      for (int g = 1; g <= k && ok; g++) {
        if ((mask >> (g - 1) & 1) != 0) continue;
        for (int h = 1; h <= k && ok; h++) {
          if ((mask >> (h - 1) & 1) == 0) { if (!a[g][h]) ok = false; }
          else if (!(a[g][h] && a[h][g])) ok = false;
        }
      }
      if (!ok) continue;
      int seeds = 0, s = -1;
      for (int t : small) if (!a[t][t]) { seeds++; s = t; }
      if (seeds != 1) continue;
      int[][] opts = new int[small.length][];
      for (int i = 0; i < small.length; i++) {
        int t = small[i];
        if (t == s) { opts[i] = new int[] {SEED * 100}; continue; }
        List<Integer> o = new ArrayList<>();
        for (int y : small) {
          if (y == t) continue;
          if (!a[t][y]) o.add(ZK * 100 + y);
          if (!a[y][t]) o.add(DK * 100 + y);
        }
        opts[i] = o.stream().mapToInt(Integer::intValue).toArray();
        if (opts[i].length == 0) { ok = false; break; }
      }
      if (!ok) continue;
      int[] choice = new int[small.length];
      while (true) {
        int[] kind = new int[k + 1], src = new int[k + 1];
        for (int i = 0; i < small.length; i++) { kind[small[i]] = opts[i][choice[i]] / 100; src[small[i]] = opts[i][choice[i]] % 100; }
        Scheme sc = new Scheme(small, kind, src);
        if (valid(a, sc, s, allowChoice)) out.add(sc);
        int i = small.length - 1;
        while (i >= 0 && ++choice[i] == opts[i].length) { choice[i] = 0; i--; }
        if (i < 0) break;
      }
    }
    out.sort((x, y) -> x.small.length != y.small.length ? Integer.compare(x.small.length, y.small.length) : Arrays.compare(x.small, y.small));
    return out;
  }

  private static boolean valid(boolean[][] a, Scheme sc, int s, boolean allowChoice) {
    // tree rooted at s
    for (int t : sc.small) {
      int v = t, steps = 0;
      while (sc.kind[v] != SEED) { v = sc.src[v]; if (++steps > sc.small.length) return false; }
    }
    // explanation of absent arrows
    for (int x : sc.small) for (int y : sc.small) {
      if (a[x][y]) continue;
      if (x == y && x == s) continue;
      if (sc.kind[y] == DK && sc.src[y] == x) continue;
      if (sc.kind[x] == ZK && sc.src[x] == y) continue;
      return false;
    }
    // sources with several children: all leaves (group), or, with allowChoice, exactly one critical child
    int choices = 0;
    for (int t : sc.small) for (int kd = ZK; kd <= DK; kd++) {
      int n = 0, crit = 0;
      for (int u : sc.small) if (sc.kind[u] == kd && sc.src[u] == t) { n++; if (sc.hasKids(u)) crit++; }
      if (n <= 1 || crit == 0) continue;
      if (!allowChoice || crit > 1) return false;
      choices++;
    }
    return choices <= (allowChoice ? 1 : 0);
  }

  // ------------------------------------------------------------------ exponents and windows
  static double phi(Scheme sc, Map<Integer, Double> b) {
    double v = 0;
    java.util.Set<Long> done = new java.util.HashSet<>();
    for (int t : sc.small) {
      boolean crit = sc.critical(t);
      if (sc.kind[t] == SEED) v += 1 + Math.log(b.get(t));
      else if (crit) { double by = b.get(sc.src[t]); v += 1 + Math.log(by) - by; }
      else if (done.add((long) sc.kind[t] * 100 + sc.src[t])) {
        int r = sc.groupSize(t); double by = b.get(sc.src[t]);
        v += by < r ? r * (1 + Math.log(by / r)) - by : 0.0;
      }
      if (crit && !sc.hasZChild(t)) v -= b.get(t);
    }
    return v;
  }

  static Map<Integer, Double> betas(int[] crit, double[] a, double x) {
    Map<Integer, Double> b = new HashMap<>();
    for (int i = 0; i < crit.length; i++) b.put(crit[i], Math.pow(2, x + Math.floor(a[i] - x) + 1));
    return b;
  }

  /** Positions just inside each piece between breakpoints (as in the scripts). */
  static double[] positions(double[] a) {
    TreeSet<Double> bps = new TreeSet<>();
    bps.add(0.0); bps.add(1.0);
    for (double at : a) bps.add(at - Math.floor(at));
    List<Double> xs = new ArrayList<>();
    Double prev = null;
    for (double bp : bps) {
      if (prev != null && bp - prev > 2e-9) { xs.add(prev + 1e-9); xs.add(bp - 1e-9); }
      prev = bp;
    }
    return xs.stream().mapToDouble(Double::doubleValue).toArray();
  }

  static int[] criticalPoints(Scheme sc) {
    return Arrays.stream(sc.small).filter(sc::critical).toArray();
  }

  /** Theorems 184, 185: best worst exponent with its windows. */
  static double[] windows(Scheme sc, int[] crit, double[] outA) {
    double best = -1e18; double[] besta = null;
    for (double start : new double[] {0.0, -1.0, 1.0, 0.5, -0.5}) {
      double[] a = new double[crit.length];
      Arrays.fill(a, start);
      double cur = exactMin(sc, crit, a);
      boolean improved = true;
      while (improved) {
        improved = false;
        for (int i = 0; i < crit.length; i++) {
          for (int st = -32; st < 24; st++) {
            double[] a2 = a.clone(); a2[i] = st / 8.0;
            double v = exactMin(sc, crit, a2);
            if (v > cur + 1e-12) { a = a2; cur = v; improved = true; }
          }
        }
      }
      if (cur > best) { best = cur; besta = a; }
    }
    System.arraycopy(besta, 0, outA, 0, crit.length);
    return new double[] {best};
  }

  static double exactMin(Scheme sc, int[] crit, double[] a) {
    double m = Double.POSITIVE_INFINITY;
    for (double x : positions(a)) m = Math.min(m, phi(sc, betas(crit, a, x)));
    return m;
  }

  static Q roundUp64(double v) { return Q.of((long) Math.ceil(v * 64), 64); }

  /** Theorem 185 (with leaf groups; Theorem 184 if there are none): satisfied by some scheme? */
  static boolean theorem185(boolean[][] a) { return theorem185(a, null); }

  static boolean theorem185(boolean[][] a, Tiny cons) {
    for (Scheme sc : schemes(a, false)) {
      if (cons != null && !cons.ok(sc, -1)) continue;
      int[] crit = criticalPoints(sc);
      double[] aw = new double[crit.length];
      double val = windows(sc, crit, aw)[0];
      if (!(val > 0)) continue;
      Map<Integer, Double> win = new HashMap<>();
      for (int i = 0; i < crit.length; i++) win.put(crit[i], aw[i]);
      // merge each leaf group into its smallest leaf; sizes in units of L
      Map<Integer, Integer> rep = new HashMap<>();
      for (int u : sc.small) {
        if (win.containsKey(u)) rep.put(u, u);
        else { int first = Integer.MAX_VALUE; for (int v : sc.small) if (!win.containsKey(v) && sc.kind[v] == sc.kind[u] && sc.src[v] == sc.src[u]) first = Math.min(first, v); rep.put(u, first); }
      }
      Q t = overlap(a, sc, rep, win, -1, 0, 0.0, -1);
      if (t != null && t.compareTo(Q.ONE) < 0 && (cons == null || cons.leafOk(sc, win))) return true;
    }
    return false;
  }

  /** Build the merged clusters and run the certificate; remainderOf / xi for Theorem 186 (Q if r = 0). */
  private static Q overlap(boolean[][] a, Scheme sc, Map<Integer, Integer> rep, Map<Integer, Double> win,
                           int choiceSrcKind, int choiceSrc, double xi, int r) {
    return overlap(a, sc, rep, win, choiceSrcKind, choiceSrc, xi, r, -1);
  }

  /** root2: the second root of a pair root (Theorem 191), or -1. */
  private static Q overlap(boolean[][] a, Scheme sc, Map<Integer, Integer> rep, Map<Integer, Double> win,
                           int choiceSrcKind, int choiceSrc, double xi, int r, int root2) {
    List<Integer> reps = new ArrayList<>(new TreeSet<>(rep.values()));
    Map<Integer, Integer> pos = new HashMap<>();
    for (int i = 0; i < reps.size(); i++) pos.put(reps.get(i), i);
    int extra = (choiceSrcKind >= 0 && r == 0) ? 1 : 0;
    Q[] size = new Q[reps.size() + extra];
    for (int i = 0; i < reps.size(); i++) {
      int u = reps.get(i);
      if (win.containsKey(u)) size[i] = Q.ONE;
      else if (choiceSrcKind >= 0 && sc.kind[u] == choiceSrcKind && sc.src[u] == choiceSrc) size[i] = roundUp64(xi - 1);
      else {
        int g = sc.groupSize(u);
        Q s2 = roundUp64(Math.pow(2, win.get(sc.src[u]) + 1));
        size[i] = s2.compareTo(Q.of(g)) > 0 ? s2 : Q.of(g);
      }
    }
    TreeSet<Long> pairs = new TreeSet<>();
    for (int x : sc.small) for (int y : sc.small) if (!a[x][y]) pairs.add((long) pos.get(rep.get(x)) * 64 + pos.get(rep.get(y)));
    List<int[]> f = new ArrayList<>();
    for (long p : pairs) f.add(new int[] {(int) (p / 64), (int) (p % 64)});
    if (extra == 1) { size[reps.size()] = roundUp64(xi - 1); f.add(new int[] {pos.get(choiceSrc), reps.size()}); }
    return certificate(size.length, f, size, pos.get(rep.get(sc.seed())), root2 < 0 ? -1 : pos.get(rep.get(root2)));
  }

  // ------------------------------------------------------------------ Theorem 186
  /** The choice node of a scheme: {kind, source Y, chosen point c, r} (several candidates if none forced). */
  static List<int[]> choiceNodes(Scheme sc) {
    List<int[]> forced = new ArrayList<>();
    for (int t : sc.small) for (int kd = ZK; kd <= DK; kd++) {
      List<Integer> ch = new ArrayList<>(), crit = new ArrayList<>();
      for (int u : sc.small) if (sc.kind[u] == kd && sc.src[u] == t) { ch.add(u); if (sc.hasKids(u)) crit.add(u); }
      if (ch.size() > 1 && crit.size() == 1) forced.add(new int[] {kd, t, crit.get(0), ch.size() - 1});
    }
    List<int[]> found = new ArrayList<>();
    if (!forced.isEmpty()) found.add(forced.get(0));
    else for (int t : sc.small) {
      List<Integer> ch = new ArrayList<>();
      for (int u : sc.small) if (sc.kind[u] == DK && sc.src[u] == t) ch.add(u);
      if (ch.size() == 1 && sc.hasKids(ch.get(0))) found.add(new int[] {DK, t, ch.get(0), 0});
    }
    List<int[]> out = new ArrayList<>();
    for (int[] c : found) {
      boolean leaves = true;
      for (int u : sc.small) if (sc.kind[u] != SEED && sc.src[u] == c[2] && sc.hasKids(u)) leaves = false;
      if (leaves) out.add(c);
    }
    return out;
  }

  private static boolean inSubtree(Scheme sc, int c, int t) {
    int v = t;
    while (true) { if (v == c) return true; if (sc.kind[v] == SEED) return false; v = sc.src[v]; }
  }

  /** {Phi_det, Phi_sub, H}. */
  static double[] parts(Scheme sc, int[] ch, Map<Integer, Double> b, double xi) {
    int kd = ch[0], y = ch[1], c = ch[2];
    double det = 0, sub = 0;
    java.util.Set<Long> done = new java.util.HashSet<>();
    for (int t : sc.small) {
      boolean crit = sc.critical(t);
      double v = 0;
      if (sc.kind[t] == SEED) v += 1 + Math.log(b.get(t));
      else if (t == c) { }
      else if (sc.kind[t] == kd && sc.src[t] == y && !crit) { }
      else if (crit) { double by = b.get(sc.src[t]); v += 1 + Math.log(by) - by; }
      else if (done.add((long) sc.kind[t] * 100 + sc.src[t])) {
        int r = sc.groupSize(t); double by = b.get(sc.src[t]);
        v += by < r ? r * (1 + Math.log(by / r)) - by : 0.0;
      }
      if (crit && !sc.hasZChild(t)) v -= b.get(t);
      if (inSubtree(sc, c, t)) sub += v; else det += v;
    }
    double by = b.get(y);
    det += xi * (1 + Math.log(by / xi)) - by;
    double h = xi > 1 ? xi * Math.log(xi) - (xi - 1) * Math.log(xi - 1) : 0.0;
    return new double[] {det, sub, h};
  }

  /** {score, xi, windows...}: best min of the three margins. */
  static double[] evaluate(Scheme sc, int[] ch, int[] crit) {
    int r = ch[3];
    double bestScore = -1e9, bestXi = 0; double[] bestA = null;
    for (int i = 0; i < 60; i += 3) {
      double xi = Math.max(1.05, r + 1 + 0.05) + 0.05 * i;
      double[] a = new double[crit.length];
      double cur = score(sc, ch, crit, a, xi);
      boolean improved = true;
      while (improved) {
        improved = false;
        for (int j = 0; j < crit.length; j++) {
          for (int st = -24; st < 20; st++) {
            double[] a2 = a.clone(); a2[j] = st / 8.0;
            double v = score(sc, ch, crit, a2, xi);
            if (v > cur + 1e-12) { a = a2; cur = v; improved = true; }
          }
        }
      }
      if (cur > bestScore) { bestScore = cur; bestXi = xi; bestA = a; }
    }
    double[] out = new double[2 + crit.length];
    out[0] = bestScore; out[1] = bestXi;
    System.arraycopy(bestA, 0, out, 2, crit.length);
    return out;
  }

  private static double score(Scheme sc, int[] ch, int[] crit, double[] a, double xi) {
    double w0 = 1e9, w1 = 1e9, w2 = 1e9;
    for (double x : positions(a)) {
      double[] p = parts(sc, ch, betas(crit, a, x), xi);
      w0 = Math.min(w0, p[0]); w1 = Math.min(w1, p[2] + p[1]); w2 = Math.min(w2, p[0] + p[1] + Math.log(2));
    }
    return Math.min(w0, Math.min(w1, w2));
  }

  /** Theorem 186: satisfied by some scheme with one choice? */
  static boolean theorem186(boolean[][] a) { return theorem186(a, null); }

  static boolean theorem186(boolean[][] a, Tiny cons) {
    for (Scheme sc : schemes(a, true)) {
      for (int[] ch : choiceNodes(sc)) {
        if (cons != null && !cons.ok(sc, ch[2])) continue;
        int[] crit = criticalPoints(sc);
        double[] ev = evaluate(sc, ch, crit);
        if (!(ev[0] > 0)) continue;
        Map<Integer, Double> win = new HashMap<>();
        for (int i = 0; i < crit.length; i++) win.put(crit[i], ev[2 + i]);
        Map<Integer, Integer> rep = new HashMap<>();
        for (int u : sc.small) {
          if (win.containsKey(u)) rep.put(u, u);
          else { int first = Integer.MAX_VALUE; for (int v : sc.small) if (!win.containsKey(v) && sc.kind[v] == sc.kind[u] && sc.src[v] == sc.src[u]) first = Math.min(first, v); rep.put(u, first); }
        }
        Q t = overlap(a, sc, rep, win, ch[0], ch[1], ev[1], ch[3]);
        if (t != null && t.compareTo(Q.ONE) < 0) return true;
      }
    }
    return false;
  }

  /** The classifier rule: Theorem 184, 185 or 186 applies (p = 1/2). */
  // ------------------------------------------------------------------ Theorem 187
  /** Compatibility of a scheme of the reduced frame with a deleted tiny-hosted point (indices of the reduced frame). */
  record Tiny(int[] hosts, int y) {
    /** Hosts large; Y small without a Z-child, not the chosen point, critical or a single leaf (Theorem 185 only). */
    boolean ok(Scheme sc, int chosen) {
      java.util.Set<Integer> small = new java.util.HashSet<>();
      for (int u : sc.small) small.add(u);
      for (int h : hosts) if (small.contains(h)) return false;
      if (y < 0) return true;
      if (!small.contains(y) || sc.hasZChild(y) || y == chosen) return false;
      if (!sc.critical(y) && (chosen >= 0 || sc.groupSize(y) > 1)) return false;
      return true;
    }
    /** A leaf Y must have ceil(L) points: its source's window start at most -1. */
    boolean leafOk(Scheme sc, Map<Integer, Double> win) {
      return y < 0 || sc.critical(y) || win.get(sc.src[y]) <= -1;
    }
  }

  /** The tiny-hosted points of a frame: {t, Y or -1, hosts...}. */
  static List<int[]> tinyCandidates(boolean[][] a) {
    int k = a.length - 1;
    List<int[]> out = new ArrayList<>();
    for (int t = 1; t <= k; t++) {
      List<Integer> hosts = new ArrayList<>();
      for (int h = 1; h <= k; h++) {
        if (h == t || a[h][t]) continue;
        boolean host = true;
        for (int u = 1; u <= k; u++) { if (u != t && !a[h][u]) host = false; if (!a[u][h]) host = false; }
        if (host) hosts.add(h);
      }
      if (hosts.isEmpty()) continue;
      boolean ok = true;
      for (int u = 1; u <= k; u++) if (u != t && !a[u][t] && !hosts.contains(u)) ok = false;
      if (!ok) continue;
      List<Integer> outm = new ArrayList<>();
      for (int u = 1; u <= k; u++) if (u != t && !a[t][u]) outm.add(u);
      if (outm.size() > 1) continue;
      int[] c = new int[2 + hosts.size()];
      c[0] = t; c[1] = outm.isEmpty() ? -1 : outm.get(0);
      for (int i = 0; i < hosts.size(); i++) c[2 + i] = hosts.get(i);
      out.add(c);
    }
    return out;
  }

  /** Theorem 187: one tiny-hosted point t, deleted; the rest satisfies Theorem 185 or 186 compatibly. */
  static boolean theorem187(boolean[][] a) {
    int k = a.length - 1;
    for (int[] c : tinyCandidates(a)) {
      int t = c[0];
      boolean bad = false;
      for (int i = 2; i < c.length; i++) if (c[i] == t) bad = true;
      if (bad || c[1] == t) continue;
      // the reduced frame without t; new index of an old point u
      int[] idx = new int[k + 1];
      boolean[][] b = new boolean[k][k];
      for (int u = 0, nu = 0; u <= k; u++) { if (u == t) continue; idx[u] = nu++; }
      for (int u = 0; u <= k; u++) for (int v = 0; v <= k; v++) if (u != t && v != t) b[idx[u]][idx[v]] = a[u][v];
      int[] hosts = new int[c.length - 2];
      for (int i = 2; i < c.length; i++) hosts[i - 2] = idx[c[i]];
      Tiny cons = new Tiny(hosts, c[1] < 0 ? -1 : idx[c[1]]);
      if (theorem185(b, cons) || theorem186(b, cons)) return true;
    }
    return false;
  }

  // ------------------------------------------------------------------ Theorem 191
  /**
   * The schemes with a pair root: every small point has a loop, the two roots (kind SEED) miss each other, every
   * other absent arrow among the small points is an own pair; leaf groups allowed, no choice.
   */
  static List<Scheme> pairSchemes(boolean[][] a) {
    int k = a.length - 1;
    List<Scheme> out = new ArrayList<>();
    for (int mask = 1; mask < (1 << k); mask++) {
      if (Integer.bitCount(mask) < 2) continue;
      int[] small = new int[Integer.bitCount(mask)];
      int idx = 0;
      for (int t = 1; t <= k; t++) if ((mask >> (t - 1) & 1) != 0) small[idx++] = t;
      boolean ok = true;
      for (int g = 1; g <= k && ok; g++) {
        if ((mask >> (g - 1) & 1) != 0) { if (!a[g][g]) ok = false; continue; }
        for (int h = 1; h <= k && ok; h++) {
          if ((mask >> (h - 1) & 1) == 0) { if (!a[g][h]) ok = false; }
          else if (!(a[g][h] && a[h][g])) ok = false;
        }
      }
      if (!ok) continue;
      for (int i1 = 0; i1 < small.length; i1++) for (int i2 = i1 + 1; i2 < small.length; i2++) {
        int s1 = small[i1], s2 = small[i2];
        if (a[s1][s2] || a[s2][s1]) continue;
        int[][] opts = new int[small.length][];
        boolean possible = true;
        for (int i = 0; i < small.length && possible; i++) {
          int t = small[i];
          if (t == s1 || t == s2) { opts[i] = new int[] {SEED * 100}; continue; }
          List<Integer> o = new ArrayList<>();
          for (int y : small) {
            if (y == t) continue;
            if (!a[t][y]) o.add(ZK * 100 + y);
            if (!a[y][t]) o.add(DK * 100 + y);
          }
          opts[i] = o.stream().mapToInt(Integer::intValue).toArray();
          if (opts[i].length == 0) possible = false;
        }
        if (!possible) continue;
        int[] choice = new int[small.length];
        while (true) {
          int[] kind = new int[k + 1], src = new int[k + 1];
          for (int i = 0; i < small.length; i++) { kind[small[i]] = opts[i][choice[i]] / 100; src[small[i]] = opts[i][choice[i]] % 100; }
          Scheme sc = new Scheme(small, kind, src);
          if (validPair(a, sc, s1, s2)) out.add(sc);
          int i = small.length - 1;
          while (i >= 0 && ++choice[i] == opts[i].length) { choice[i] = 0; i--; }
          if (i < 0) break;
        }
      }
    }
    return out;
  }

  private static boolean validPair(boolean[][] a, Scheme sc, int s1, int s2) {
    for (int t : sc.small) {
      int v = t, steps = 0;
      while (sc.kind[v] != SEED) { v = sc.src[v]; if (++steps > sc.small.length) return false; }
    }
    for (int x : sc.small) for (int y : sc.small) {
      if (a[x][y]) continue;
      if ((x == s1 && y == s2) || (x == s2 && y == s1)) continue;
      if (sc.kind[y] == DK && sc.src[y] == x) continue;
      if (sc.kind[x] == ZK && sc.src[x] == y) continue;
      return false;
    }
    for (int t : sc.small) for (int kd = ZK; kd <= DK; kd++) {
      int n = 0, crit = 0;
      for (int u : sc.small) if (sc.kind[u] == kd && sc.src[u] == t) { n++; if (sc.hasKids(u)) crit++; }
      if (n > 1 && crit > 0) return false;
    }
    return true;
  }

  /** Theorem 191: some scheme with a pair root has a positive worst exponent and a certified overlap constant below 1. */
  static boolean theorem191(boolean[][] a) {
    for (Scheme sc : pairSchemes(a)) {
      int[] crit = criticalPoints(sc);
      double[] aw = new double[crit.length];
      double val = windows(sc, crit, aw)[0];
      if (!(val > 0)) continue;
      Map<Integer, Double> win = new HashMap<>();
      for (int i = 0; i < crit.length; i++) win.put(crit[i], aw[i]);
      Map<Integer, Integer> rep = new HashMap<>();
      for (int u : sc.small) {
        if (win.containsKey(u)) rep.put(u, u);
        else { int first = Integer.MAX_VALUE; for (int v : sc.small) if (!win.containsKey(v) && sc.kind[v] == sc.kind[u] && sc.src[v] == sc.src[u]) first = Math.min(first, v); rep.put(u, first); }
      }
      int root2 = -1;
      for (int t : sc.small) if (sc.kind[t] == SEED && t != sc.seed()) root2 = t;
      Q t = overlap(a, sc, rep, win, -1, 0, 0.0, -1, root2);
      if (t != null && t.compareTo(Q.ONE) < 0) return true;
    }
    return false;
  }

  /** The classifier rule: Theorem 184, 185, 186 or 187 applies (p = 1/2). */
  static boolean present(boolean[][] e) {
    return theorem185(e) || theorem186(e) || theorem187(e);
  }

  /**
   * Usage: {@code DeterminedSchemes code...} (seven-point presence codes, e.g. from seven-point-unsettled.txt);
   * {@code DeterminedSchemes check m}: every class with m points (all statuses), counted by status where the rule
   * applies (no absent or oscillating class may appear).
   */
  public static void main(String[] args) {
    if (args.length == 2 && args[0].equals("check")) {
      int m = Integer.parseInt(args[1]);
      Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(m);
      Map<CentralFrames.Status, Integer> c = new java.util.concurrent.ConcurrentHashMap<>();
      cl.entrySet().parallelStream().forEach(en -> {
        if (present(CentralFrames.frame(m, en.getKey()))) c.merge(en.getValue(), 1, Integer::sum);
      });
      System.out.println(m + " points, " + cl.size() + " classes; the rule applies to: " + new java.util.TreeMap<>(c));
      return;
    }
    for (String s : args) {
      boolean[][] e = SevenPointClasses.frame(Long.parseLong(s));
      System.out.println(s + "\t" + (theorem185(e) ? "Theorem 185" : theorem186(e) ? "Theorem 186" : theorem187(e) ? "Theorem 187" : theorem191(e) ? "Theorem 191" : "-"));
    }
  }
}
