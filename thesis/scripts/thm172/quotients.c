/*
 * Congruences (Proposition 167) of frames with a central point, and the status of their quotients.
 *
 * A frame: point 0 is the central point x (all arrows, loop), points 1..k are non-central.
 * out[u] is the bit set of successors of u.  A congruence is a division into blocks, x in block 0,
 * such that for any blocks B, C either every point of B has an arrow into C or none has.
 *
 * For each frame we enumerate all proper congruences (at least two blocks, fewer blocks than points)
 * by backtracking over restricted growth strings, with the pruning rule: "seeing a block" is monotone
 * as the block grows, so if u in B already sees C while u' in B does not and u' has no arrow to any
 * unassigned point, the branch is dead.  For each quotient we record whether it has a sink
 * (Theorem 99) and whether it is an anchor frame (Lemma 10, (A1),(A2) for some S).
 *
 * Usage:
 *   quotients sample k samples seed [loops]   loops=1 (default): all loops present; 0: loops random
 *   quotients exhaust k [loops]               all labelled frames (k<=4), counted also by classes
 *   quotients zk k                            the frame Z_k of Theorem 168
 *   quotients check k samples seed            compare pruned enumeration / restricted anchor test
 *                                             with brute force (small k)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 17
static int N, K;               /* N = K+1 points */
static unsigned out[MAXN];
static int blk[MAXN];
static unsigned mask[MAXN];
static int nb;

/* per frame results */
static long ncong;             /* proper congruences */
static int anyNonAnchor, anySinkless, anyNonComplete;
static int fullAnchorTest;     /* 1: try all S (validation) */
static int stopEarly;          /* stop once a sinkless quotient is found */
static int done;

static unsigned long long rs;
static unsigned long long rnd(void) { rs ^= rs >> 12; rs ^= rs << 25; rs ^= rs >> 27; return rs * 2685821657736338717ULL; }

static int popc(unsigned x) { return __builtin_popcount(x); }

/* quotient q[b] = set of blocks c with b -> c, nq blocks, block 0 central */
static int isAnchor(const unsigned *q, int nq) {
  unsigned nonc = ((1u << nq) - 1) & ~1u;
  /* enumerate S subset of nonc */
  for (unsigned S = 0;; S = (S - nonc) & nonc) {   /* all subsets of nonc */
    int r = popc(S);
    int nB = nq - r;
    if (fullAnchorTest || (1 << r) <= nB) {
      int ok = 1;
      unsigned Bset = ((1u << nq) - 1) & ~S;
      for (int b = 0; b < nq && ok; b++)
        if ((Bset >> b & 1) && (q[b] & Bset) != Bset) ok = 0;
      if (ok) {
        /* covering points */
        static unsigned char seen[1 << 16];
        int cnt = 0;
        int sidx[MAXN], ns = 0;
        for (int s = 0; s < nq; s++) if (S >> s & 1) sidx[ns++] = s;
        memset(seen, 0, 1u << r);
        for (int b = 0; b < nq; b++) {
          if (!(Bset >> b & 1)) continue;
          int cov = 1; unsigned v = 0;
          for (int i = 0; i < ns; i++) {
            int s = sidx[i];
            if (q[b] >> s & 1) v |= 1u << i;
            if (!(q[s] >> b & 1)) cov = 0;
          }
          if (cov && !seen[v]) { seen[v] = 1; cnt++; }
        }
        if (cnt == (1 << r)) return 1;
      }
    }
    if (S == nonc) break;
  }
  return 0;
}

static int hasSink(const unsigned *q, int nq) {
  unsigned nonc = ((1u << nq) - 1) & ~1u;
  for (int c = 1; c < nq; c++) {
    int all = 1;
    for (int b = 1; b < nq && all; b++) if (!(q[b] >> c & 1)) all = 0;
    if (all) return 1;
  }
  (void)nonc;
  return 0;
}

/* Theorem 102: some initial strong component of the absent graph (non-central blocks) is not a single sink */
static int thm102(const unsigned *q, int nq) {
  unsigned reach[MAXN];
  for (int v = 1; v < nq; v++) {          /* absent arcs v -> u, u != v */
    unsigned a = 0;
    for (int u = 1; u < nq; u++) if (u != v && !(q[v] >> u & 1)) a |= 1u << u;
    reach[v] = a | (1u << v);
  }
  for (int it = 0; it < nq; it++)
    for (int v = 1; v < nq; v++) {
      unsigned r = reach[v];
      for (int u = 1; u < nq; u++) if (r >> u & 1) r |= reach[u];
      reach[v] = r;
    }
  for (int v = 1; v < nq; v++) {
    unsigned comp = 0;
    for (int u = 1; u < nq; u++) if ((reach[v] >> u & 1) && (reach[u] >> v & 1)) comp |= 1u << u;
    int initial = 1;
    for (int u = 1; u < nq && initial; u++) if (!(comp >> u & 1) && (reach[u] & comp)) initial = 0;
    if (!initial) continue;
    if (popc(comp) >= 2) return 1;
    if (!(q[v] >> v & 1)) return 1;      /* single point without loop: a kernel */
  }
  return 0;
}

static int anyT102;
static int minSinklessBlocks;
static void leaf(void) {
  if (nb < 2 || nb == N) return;
  ncong++;
  unsigned q[MAXN];
  for (int b = 0; b < nb; b++) {
    int rep = -1;
    for (int u = 0; u < N; u++) if (blk[u] == b) { rep = u; break; }
    q[b] = 0;
    for (int c = 0; c < nb; c++) if (out[rep] & mask[c]) q[b] |= 1u << c;
  }
  unsigned all = (1u << nb) - 1;
  int complete = 1;
  for (int b = 0; b < nb; b++) if (q[b] != all) complete = 0;
  if (!complete) anyNonComplete = 1;
  if (!complete && !anyNonAnchor) {
    if (!isAnchor(q, nb)) anyNonAnchor = 1;
  }
  if (!hasSink(q, nb)) { if (nb - 1 < minSinklessBlocks) minSinklessBlocks = nb - 1; anySinkless = 1; anyNonAnchor = 1; if (stopEarly) done = 1; }
  if (!complete && !anyT102 && thm102(q, nb)) { anyT102 = 1; anyNonAnchor = 1; }
}

static int dead(int pos) {
  unsigned un = 0;
  for (int u = pos + 1; u < N; u++) un |= 1u << u;
  for (int b = 0; b < nb; b++) {
    if (popc(mask[b]) < 2) continue;
    for (int c = 0; c < nb; c++) {
      int someSee = 0, stuck = 0;
      for (int u = 0; u < N; u++) {
        if (!(mask[b] >> u & 1)) continue;
        if (out[u] & mask[c]) someSee = 1;
        else if (!(out[u] & un)) stuck = 1;
      }
      if (someSee && stuck) return 1;
    }
  }
  return 0;
}

static void rec(int pos) {
  if (done) return;
  if (pos == N) { leaf(); return; }
  for (int b = 0; b <= nb && b < N; b++) {
    blk[pos] = b;
    int nbOld = nb;
    if (b == nb) { mask[nb] = 0; nb++; }
    mask[b] |= 1u << pos;
    if (!dead(pos)) rec(pos + 1);
    mask[b] &= ~(1u << pos);
    nb = nbOld;
    if (done) return;
  }
}

/* brute force over all restricted growth strings, no pruning, full leaf check */
static long bruteCong;
static int bruteNonAnchor;
static void brec(int pos) {
  if (pos == N) {
    if (nb < 2 || nb == N) return;
    for (int b = 0; b < nb; b++)
      for (int c = 0; c < nb; c++) {
        int s = 0, n = 0;
        for (int u = 0; u < N; u++) if (mask[b] >> u & 1) { n++; if (out[u] & mask[c]) s++; }
        if (s != 0 && s != n) return;
      }
    bruteCong++;
    unsigned q[MAXN];
    for (int b = 0; b < nb; b++) {
      int rep = __builtin_ctz(mask[b]);
      q[b] = 0;
      for (int c = 0; c < nb; c++) if (out[rep] & mask[c]) q[b] |= 1u << c;
    }
    int save = fullAnchorTest; fullAnchorTest = 1;
    if (!isAnchor(q, nb)) bruteNonAnchor = 1;
    fullAnchorTest = save;
    return;
  }
  for (int b = 0; b <= nb && b < N; b++) {
    blk[pos] = b;
    int nbOld = nb;
    if (b == nb) { mask[nb] = 0; nb++; }
    mask[b] |= 1u << pos;
    brec(pos + 1);
    mask[b] &= ~(1u << pos);
    nb = nbOld;
  }
}

static void analyse(void) {
  ncong = 0; anyNonAnchor = anySinkless = anyNonComplete = anyT102 = 0; done = 0; minSinklessBlocks = 99;
  blk[0] = 0; mask[0] = 1; nb = 1;
  rec(1);
}

static int frameHasSink(void) {
  for (int c = 1; c < N; c++) {
    int all = 1;
    for (int b = 1; b < N; b++) if (!(out[b] >> c & 1)) all = 0;
    if (all) return 1;
  }
  return 0;
}

static void randomFrame(int loops) {
  unsigned allp = (1u << N) - 1;
  out[0] = allp;
  for (int u = 1; u < N; u++) {
    out[u] = 1u;   /* arrow to x */
    for (int v = 1; v < N; v++) {
      if (u == v && loops) out[u] |= 1u << v;
      else if (rnd() >> 63) out[u] |= 1u << v;
    }
  }
}

static void setFrameBits(unsigned long long bits) {  /* bit (i-1)k+(j-1): y_i -> y_j */
  out[0] = (1u << N) - 1;
  for (int i = 1; i < N; i++) {
    out[i] = 1u;
    for (int j = 1; j < N; j++) if (bits >> ((i - 1) * K + (j - 1)) & 1) out[i] |= 1u << j;
  }
}

static unsigned long long canon(unsigned long long bits) {
  int p[MAXN];
  for (int i = 0; i < K; i++) p[i] = i;
  unsigned long long best = ~0ULL;
  /* iterate permutations (Heap) */
  int c[MAXN]; memset(c, 0, sizeof c);
  for (int it = 0;;) {
    unsigned long long b2 = 0;
    for (int i = 0; i < K; i++) for (int j = 0; j < K; j++)
      if (bits >> (i * K + j) & 1) b2 |= 1ULL << (p[i] * K + p[j]);
    if (b2 < best) best = b2;
    while (it < K && c[it] >= it) { c[it] = 0; it++; }
    if (it >= K) break;
    int sw = (it % 2 == 0) ? 0 : c[it];
    int t = p[sw]; p[sw] = p[it]; p[it] = t;
    c[it]++; it = 0;
  }
  return best;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage, see source\n"); return 1; }
  K = atoi(argv[2]); N = K + 1;
  if (!strcmp(argv[1], "zk")) {
    out[0] = (1u << N) - 1;
    for (int i = 1; i < N; i++) {
      out[i] = (1u << N) - 1;
      int nxt = i % K + 1;
      out[i] &= ~(1u << nxt);
    }
    analyse();
    printf("Z_%d: proper congruences %ld, nonComplete %d, nonAnchor %d, sinkless quotient %d\n", K, ncong, anyNonComplete, anyNonAnchor, anySinkless);
    return 0;
  }
  if (!strcmp(argv[1], "check")) {
    long S = atol(argv[3]); rs = strtoull(argv[4], 0, 10) * 0x9E3779B97F4A7C15ULL + 1;
    long bad = 0;
    for (long s = 0; s < S; s++) {
      randomFrame(rnd() & 1);
      fullAnchorTest = 0; stopEarly = 0; analyse();
      long c1 = ncong; int a1 = anyNonAnchor;
      fullAnchorTest = 1; analyse();
      int a2 = anyNonAnchor;
      bruteCong = 0; bruteNonAnchor = 0; blk[0] = 0; mask[0] = 1; nb = 1; brec(1);
      if (c1 != bruteCong || a1 != bruteNonAnchor || a2 != a1) { bad++; printf("mismatch %ld: %ld %ld %d %d %d\n", s, c1, bruteCong, a1, a2, bruteNonAnchor); }
    }
    printf("check k=%d: %ld frames, %ld mismatches\n", K, S, bad);
    return 0;
  }
  if (!strcmp(argv[1], "exhaust")) {
    int loops = argc > 3 ? atoi(argv[3]) : 1;
    unsigned long long total = 1ULL << (K * K);
    long lab[4] = {0}, cls[4] = {0};  /* 0: all frames considered, 1: no sink, 2: no sink & all quotients anchor, 3: no sink & sinkless quotient */
    char *seenc = calloc(total, 1);
    for (unsigned long long b = 0; b < total; b++) {
      int lp = 1;
      for (int i = 0; i < K; i++) if (!(b >> (i * K + i) & 1)) lp = 0;
      if (loops && !lp) continue;
      setFrameBits(b);
      int sink = frameHasSink();
      int r[4] = {1, !sink, 0, 0};
      if (!sink) { stopEarly = 0; fullAnchorTest = 0; analyse(); r[2] = !anyNonAnchor; r[3] = anySinkless; }
      unsigned long long cb = canon(b);
      int newc = !seenc[cb]; seenc[cb] = 1;
      for (int t = 0; t < 4; t++) if (r[t]) { lab[t]++; if (newc) cls[t]++; }
    }
    printf("k=%d loops=%s: frames %ld (classes %ld); no sink %ld (%ld); no sink & all proper quotients anchor %ld (%ld); no sink & a sinkless proper quotient %ld (%ld)\n",
           K, loops ? "all" : "any", lab[0], cls[0], lab[1], cls[1], lab[2], cls[2], lab[3], cls[3]);
    return 0;
  }
  if (!strcmp(argv[1], "sample")) {
    long S = atol(argv[3]);
    rs = strtoull(argv[4], 0, 10) * 0x9E3779B97F4A7C15ULL + 1;
    int loops = argc > 5 ? atoi(argv[5]) : 1;
    long t102 = 0; long hist[MAXN] = {0};
    long nosink = 0, axiomCert = 0, sinkless = 0, undet = 0, sumCong = 0, noCong = 0, allComplete = 0;
    clock_t t0 = clock();
    for (long s = 0; s < S; s++) {
      randomFrame(loops);
      if (frameHasSink()) continue;
      nosink++;
      stopEarly = 0; fullAnchorTest = 0; analyse();
      sumCong += ncong;
      if (ncong == 0) noCong++;
      if (!anyNonComplete) allComplete++;
      if (!anyNonAnchor) axiomCert++;
      else if (anySinkless) { sinkless++; hist[minSinklessBlocks]++; }
      else if (anyT102) t102++;
      else undet++;
    }
    double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("k=%2d loops=%s samples=%ld: no sink %ld (%.4f); of these: all proper quotients anchor %ld (%.4f), "
           "some proper quotient sinkless %ld (%.4f), else one absent by Thm 102 %ld (%.4f), other %ld (%.4f); mean proper congruences %.1f; "
           "none %ld; all quotients complete %ld; %.1fs\n",
           K, loops ? "all" : "any", S, nosink, (double)nosink / S, axiomCert, (double)axiomCert / nosink,
           sinkless, (double)sinkless / nosink, t102, (double)t102 / nosink, undet, (double)undet / nosink, (double)sumCong / nosink,
           noCong, allComplete, secs);
    printf("  smallest sinkless quotient (non-central blocks):");
    for (int i = 0; i < MAXN; i++) if (hist[i]) printf(" %d:%ld", i, hist[i]);
    printf("\n");
    return 0;
  }
  return 1;
}
