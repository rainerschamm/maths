package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.EnumMap;
import java.util.Map;
import java.util.Set;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

class CentralFramesTest {

    private static Map<CentralFrames.Status, Integer> counts(int m) {
        Map<CentralFrames.Status, Integer> c = new EnumMap<>(CentralFrames.Status.class);
        for (CentralFrames.Status s : CentralFrames.classify(m).values()) c.merge(s, 1, Integer::sum);
        return c;
    }

    /** The sixteen 3-point frames: 10 classes, matching the status table in thesis/three-point-frames.md. */
    @Test
    void threePointClassification() {
        Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(3);
        assertEquals(10, cl.size());
        for (int p = 0; p < 16; p++) {
            CentralFrames.Status s = cl.get(CentralFrames.canonical(3, p));
            if (Set.of(0, 2, 3, 4, 6, 7, 12, 14).contains(p)) assertEquals(CentralFrames.Status.KERNEL, s, "pattern " + p);
            else if (Set.of(1, 8, 9).contains(p)) assertEquals(CentralFrames.Status.BESPOKE, s, "pattern " + p);
            else assertEquals(CentralFrames.Status.ANCHOR, s, "pattern " + p);
        }
    }

    @Test
    void fourPointCounts() {
        Map<CentralFrames.Status, Integer> c = counts(4);
        assertEquals(47, c.get(CentralFrames.Status.KERNEL));
        assertEquals(23, c.get(CentralFrames.Status.TRANSFER));
        assertEquals(18, c.get(CentralFrames.Status.SPARSE));
        assertEquals(2, c.get(CentralFrames.Status.MERGED));
        assertEquals(2, c.get(CentralFrames.Status.CYCLE));
        assertEquals(9, c.get(CentralFrames.Status.ANCHOR));
        assertEquals(2, c.get(CentralFrames.Status.SEED));   // frames 221 and 319
        assertEquals(1, c.get(CentralFrames.Status.MOMENT));   // frame 215, Theorem 45
        assertFalse(c.containsKey(CentralFrames.Status.OPEN)); // four points: nothing open
    }

    /** Theorem 27: frames 311 and 371 have a critical cycle; 215, 221 and 319 do not. */
    @Test
    void criticalCycleSettles311And371() {
        Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(4);
        for (int code : new int[]{311, 371}) {
            assertEquals(0b1110, CentralFrames.criticalCycle(CentralFrames.frame(4, code)), "code " + code);
            assertEquals(CentralFrames.Status.CYCLE, cl.get(code));
        }
        for (int code : new int[]{215, 221, 319}) {
            assertEquals(-1, CentralFrames.criticalCycle(CentralFrames.frame(4, code)), "code " + code);
            assertEquals(code == 215 ? CentralFrames.Status.MOMENT : CentralFrames.Status.SEED, cl.get(code));
        }
        assertFalse(CentralFrames.hasHostFor(CentralFrames.frame(4, 215), 1));
        assertTrue(CentralFrames.hasHostFor(CentralFrames.frame(4, 93), 2));   // y1 hosts y2
        assertTrue(CentralFrames.hasHostFor(CentralFrames.frame(4, 107), 3));  // y1 hosts y3
    }

    /** The seed theorems: frame 221 is covered by Theorem 39, frame 319 by Theorem 41, frame 215 by neither. */
    @Test
    void seedTheoremsCoverTheKnownCases() {
        assertEquals(1, CentralFrames.seed(CentralFrames.frame(4, 221)));
        assertEquals(2, CentralFrames.seed(CentralFrames.frame(4, 319)));
        assertEquals(0, CentralFrames.seed(CentralFrames.frame(4, 215)));
        assertEquals(1, CentralFrames.seed(CentralFrames.frame(3, 10)));   // y1 seed without loop, y2 its class
        assertEquals(1, CentralFrames.seed(CentralFrames.frame(3, 11)));
        assertEquals(0, CentralFrames.seed(CentralFrames.frame(3, 9)));
    }

    /** The subset version of the sparse theorem: contains the original one, and never meets a presence rule. */
    @ParameterizedTest
    @ValueSource(ints = {2, 3, 4, 5})
    void sparseSubsetVersion(int m) {
        for (int bits = 0; bits < (1 << ((m - 1) * (m - 1))); bits++) {
            if (CentralFrames.canonical(m, bits) != bits) continue;
            boolean[][] e = CentralFrames.frame(m, bits);
            if (CentralFrames.sparse(e)) assertTrue(CentralFrames.sparseSubset(e) >= 0, "m=" + m + " code=" + bits);
            if (CentralFrames.sparseSubset(e) >= 0) {
                assertEquals(-1, CentralFrames.anchors(e), "anchor, m=" + m + " code=" + bits);
                assertEquals(0, CentralFrames.seed(e), "seed, m=" + m + " code=" + bits);
            }
        }
        if (m == 5) {
            assertEquals(0b11000, CentralFrames.sparseSubset(CentralFrames.frame(5, 14173)));   // y3, y4
            assertEquals(-1, CentralFrames.sparseSubset(CentralFrames.frame(5, 15799)));
        }
        if (m == 4) for (int code : new int[]{93, 107, 215, 221, 311, 319, 371}) assertEquals(-1, CentralFrames.sparseSubset(CentralFrames.frame(4, code)), "code " + code);
    }

    /** Theorems 42 and 44: the forest conditions on the five-point frames they settle. */
    @Test
    void forestTheorems() {
        for (int code : new int[]{48637, 30587, 30685}) assertEquals(3, CentralFrames.forest(CentralFrames.frame(5, code)), "code " + code);
        assertEquals(4, CentralFrames.forest(CentralFrames.frame(5, 48623)));
        assertEquals(0, CentralFrames.forest(CentralFrames.frame(5, 30653)));    // chain with a root without loop
        assertEquals(0, CentralFrames.forest(CentralFrames.frame(4, 215)));      // y2 misses two points
        assertEquals(0, CentralFrames.forest(CentralFrames.frame(4, 319)));
        assertEquals(0, CentralFrames.forest(CentralFrames.frame(3, 0)));        // kernel frames are not forests of this kind
        assertEquals(0, CentralFrames.forest(CentralFrames.frame(3, 9)));
        Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(5);
        for (int code : new int[]{48637, 30587, 30685, 48623}) assertEquals(CentralFrames.Status.SEED, cl.get(code), "code " + code);
    }

    /**
     * The seed theorems say "present". They must never apply to a frame that one of the absence
     * results covers. Checked for every class with up to 5 points.
     */
    @ParameterizedTest
    @ValueSource(ints = {2, 3, 4, 5})
    void seedTheoremsNeverContradictAbsence(int m) {
        for (int bits = 0; bits < (1 << ((m - 1) * (m - 1))); bits++) {
            if (CentralFrames.canonical(m, bits) != bits) continue;
            boolean[][] e = CentralFrames.frame(m, bits);
            if (CentralFrames.seed(e) == 0) continue;
            assertFalse(CentralFrames.hasKernel(e), "kernel, m=" + m + " code=" + bits);
            assertFalse(CentralFrames.sparse(e), "sparse, m=" + m + " code=" + bits);
            assertEquals(0, CentralFrames.merged(e), "merged, m=" + m + " code=" + bits);
            assertEquals(-1, CentralFrames.criticalCycle(e), "cycle, m=" + m + " code=" + bits);
        }
        for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet())
            if (en.getValue().absent()) assertEquals(0, CentralFrames.seed(CentralFrames.frame(m, en.getKey())), "m=" + m + " code=" + en.getKey());
    }

    /** The critical-cycle theorem says "absent" and the anchor lemma says "present": never both. */
    @ParameterizedTest
    @ValueSource(ints = {2, 3, 4, 5})
    void criticalCycleAndAnchorNeverBothApply(int m) {
        for (int bits = 0; bits < (1 << ((m - 1) * (m - 1))); bits++) {
            if (CentralFrames.canonical(m, bits) != bits) continue;
            boolean[][] e = CentralFrames.frame(m, bits);
            if (CentralFrames.criticalCycle(e) >= 0) assertEquals(-1, CentralFrames.anchors(e), "m=" + m + " code=" + bits);
        }
    }

    /** Theorem 25: frame 93 is of type 1 (K5 conditions), frame 107 of type 3 (nested kernel). */
    @Test
    void mergedRuleSettlesTheHostFrames() {
        assertEquals(1, CentralFrames.merged(CentralFrames.frame(4, 93)));
        assertEquals(3, CentralFrames.merged(CentralFrames.frame(4, 107)));
        assertEquals(1, CentralFrames.merged(CentralFrames.frame(3, 1)));   // K5
        assertEquals(2, CentralFrames.merged(CentralFrames.frame(3, 9)));   // K9
        assertEquals(3, CentralFrames.merged(CentralFrames.frame(3, 2)));   // K4
        for (int code : new int[]{215, 221, 311, 319, 371}) assertEquals(0, CentralFrames.merged(CentralFrames.frame(4, code)), "code " + code);
        Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(4);
        assertEquals(CentralFrames.Status.MERGED, cl.get(93));
        assertEquals(CentralFrames.Status.MERGED, cl.get(107));
    }

    /** The merged rule says "absent" and the anchor lemma says "present": never both, up to 5 points. */
    @ParameterizedTest
    @ValueSource(ints = {2, 3, 4, 5})
    void mergedAndAnchorNeverBothApply(int m) {
        for (int bits = 0; bits < (1 << ((m - 1) * (m - 1))); bits++) {
            if (CentralFrames.canonical(m, bits) != bits) continue;
            boolean[][] e = CentralFrames.frame(m, bits);
            if (CentralFrames.merged(e) > 0) assertEquals(-1, CentralFrames.anchors(e), "m=" + m + " code=" + bits);
        }
    }

    /**
     * The sparse-frame theorem (Theorem 17) covers exactly the 18 four-point frames
     * whose first-moment sums decay fast, and none of the seven with slow decay or growth.
     */
    @Test
    void sparseTheoremCoversExactlyTheFastDecayers() {
        Set<Integer> fast = Set.of(20, 21, 28, 29, 73, 82, 83, 89, 98, 99, 105, 113, 115, 121, 211, 214, 285, 309);
        Set<Integer> stillOpen = Set.of();
        for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(4).entrySet()) {
            if (fast.contains(en.getKey())) assertEquals(CentralFrames.Status.SPARSE, en.getValue(), "code " + en.getKey());
            else if (stillOpen.contains(en.getKey())) assertEquals(CentralFrames.Status.OPEN, en.getValue(), "code " + en.getKey());
            else if (en.getKey() == 93 || en.getKey() == 107) assertEquals(CentralFrames.Status.MERGED, en.getValue(), "code " + en.getKey());
            else if (en.getKey() == 311 || en.getKey() == 371) assertEquals(CentralFrames.Status.CYCLE, en.getValue(), "code " + en.getKey());
            else if (en.getKey() == 319 || en.getKey() == 221) assertEquals(CentralFrames.Status.SEED, en.getValue());
            else if (en.getKey() == 215) assertEquals(CentralFrames.Status.MOMENT, en.getValue());
            else assertFalse(en.getValue() == CentralFrames.Status.SPARSE || en.getValue() == CentralFrames.Status.OPEN, "code " + en.getKey());
        }
    }

    /** Three-point frames satisfying the sparse hypotheses: K3, K5 and K4; and the 5-point counts. */
    @Test
    void sparseHypothesesOnSmallFrames() {
        for (int p3 = 0; p3 < 16; p3++) {
            boolean expected = Set.of(0, 1, 2, 4, 8).contains(p3);
            assertEquals(expected, CentralFrames.sparse(CentralFrames.frame(3, p3)), "pattern " + p3);
        }
        assertFalse(CentralFrames.sparse(LargeN.pattern2(false)));
        assertFalse(CentralFrames.sparse(LargeN.pattern2(true)));
        Map<CentralFrames.Status, Integer> c = counts(5);
        assertEquals(370, c.get(CentralFrames.Status.SPARSE));   // 361 by the original theorem, 9 by the subset version
        assertEquals(11, c.get(CentralFrames.Status.MERGED));
        assertEquals(4, c.get(CentralFrames.Status.CYCLE));
        assertEquals(21, c.get(CentralFrames.Status.ANCHOR));
        assertEquals(11, c.get(CentralFrames.Status.SEED));      // ten by Theorems 39, 41, 42 and 44, and 40703 by Theorem 61
        assertEquals(11, c.get(CentralFrames.Status.MOMENT));    // 30207 (Theorem 52), 30639 and 16239 (Theorem 62), five by Theorem 64, 30191 (Theorem 77), 46973 and 40699 (Theorem 79)
        assertEquals(26, c.get(CentralFrames.Status.ANCHORED));  // Theorem 58
        assertEquals(5, c.get(CentralFrames.Status.CHAIN));      // Theorem 59: 15831, 16253, 30139, 30203 and 30653
        assertEquals(23, c.get(CentralFrames.Status.CUTOFF));    // Theorems 66 to 68 (11), 69 (4), 70 (6), 75 (1) and 76 (1)
        assertEquals(4, c.get(CentralFrames.Status.OSCILLATING));  // Theorems 71 and 73: 13111, 14139, 15159, 30077
        assertNull(c.get(CentralFrames.Status.ALMOST_ABSENT));
        assertNull(c.get(CentralFrames.Status.OPEN));               // every five-point class is classified
    }

    /** Theorems 58 and 59: no frame classified absent satisfies them. */
    @Test
    void anchoredAndChainFrames() {
        for (int m = 3; m <= 5; m++) {
            int g = 0, h = 0;
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet()) {
                boolean[][] e = CentralFrames.frame(m, en.getKey());
                boolean isG = CentralFrames.anchoredOutSeed(e) > 0, isH = CentralFrames.chainSeed(e);
                if (isG) g++;
                if (isH) h++;
                if (isG || isH) assertFalse(en.getValue().absent(), "m " + m + " code " + en.getKey());
            }
            assertEquals(m == 5 ? 31 : 0, g, "Theorem 58, m=" + m);   // 26 new and 5 that the seed theorems cover too
            assertEquals(m == 5 ? 3 : 0, h, "Theorem 59, m=" + m);
        }
        Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(5);
        for (int code : new int[]{40955, 48503, 5495, 14203, 40445}) assertEquals(CentralFrames.Status.ANCHORED, cl.get(code), "code " + code);
        assertEquals(CentralFrames.Status.CHAIN, cl.get(30203));
        assertEquals(CentralFrames.Status.CHAIN, cl.get(30653));
        assertEquals(CentralFrames.Status.CHAIN, cl.get(16253));
    }

    /** Theorems 66 to 68: which frames they settle, and that no present frame satisfies them. */
    @Test
    void cutOffFrames() {
        Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(5);
        int[][] expected = {{4919, 1}, {5591, 1}, {7095, 1}, {13627, 1}, {13691, 1}, {30011, 1}, {30075, 1},
                            {15677, 2}, {15741, 2}, {16189, 2}, {30171, 3},
                            {7607, 4}, {40375, 4}, {15671, 4}, {38845, 4},
                            {15739, 5}, {15675, 5}, {13655, 5}, {13783, 5}, {14715, 5}, {30141, 5},
                            {15799, 6}, {29951, 7}};
        for (int[] x : expected) {
            assertEquals(CentralFrames.Status.CUTOFF, cl.get(x[0]), "code " + x[0]);
            assertEquals(x[1], CentralFrames.cutOff(CentralFrames.frame(5, x[0])), "code " + x[0]);
        }
        assertEquals(CentralFrames.Status.CHAIN, cl.get(30139));
        assertEquals(CentralFrames.Status.CHAIN, cl.get(15831));
        for (int code : new int[]{13111, 14139, 15159, 30077}) {
            assertEquals(CentralFrames.Status.OSCILLATING, cl.get(code), "code " + code);
            assertFalse(cl.get(code).absent());
            // the hypotheses of Theorem 73 imply those of Theorem 71
            assertTrue(CentralFrames.almostAbsent(CentralFrames.frame(5, code)), "code " + code);
        }
        assertEquals(CentralFrames.Status.MOMENT, cl.get(30191));
        for (int code : new int[]{40699, 46973})
            assertEquals(CentralFrames.Status.MOMENT, cl.get(code), "code " + code);
        assertFalse(cl.containsValue(CentralFrames.Status.OPEN));
        for (int m = 3; m <= 4; m++)
{
            assertFalse(CentralFrames.classify(m).containsValue(CentralFrames.Status.ALMOST_ABSENT));
            assertFalse(CentralFrames.classify(m).containsValue(CentralFrames.Status.OSCILLATING));
        }
        // Theorem 73 applies to exactly four 5-point classes, whatever the other rules say
        int osc = 0;
        for (int code : cl.keySet()) if (CentralFrames.oscillating(CentralFrames.frame(5, code))) osc++;
        assertEquals(4, osc);
        for (int m = 3; m <= 5; m++)
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet())
                if (CentralFrames.cutOff(CentralFrames.frame(m, en.getKey())) > 0)
                    assertTrue(en.getValue().absent(), "m " + m + " code " + en.getKey());
    }

    /** Theorems 64, 61 and 62: the frames they cover, and none that is classified absent. */
    @Test
    void eightFrames() {
        Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(5);
        int i = 0, j = 0, k = 0;
        for (Map.Entry<Integer, CentralFrames.Status> en : cl.entrySet()) {
            boolean[][] e = CentralFrames.frame(5, en.getKey());
            boolean isI = CentralFrames.anchorSeed(e), isJ = CentralFrames.outTree(e), isK = CentralFrames.determinedChain(e);
            if (isI) i++;
            if (isJ) j++;
            if (isK) k++;
            if (isI || isJ || isK) assertFalse(en.getValue().absent(), "code " + en.getKey());
        }
        assertEquals(1, j);
        assertEquals(2, k);
        assertEquals(CentralFrames.Status.SEED, cl.get(40703));
        for (int code : new int[]{30639, 16239, 15163, 15227, 16187, 30167, 30205})
            assertEquals(CentralFrames.Status.MOMENT, cl.get(code), "code " + code);
        assertTrue(i >= 5);
        for (int m = 3; m <= 4; m++)
            for (int code : CentralFrames.classify(m).keySet()) {
                boolean[][] e = CentralFrames.frame(m, code);
                assertFalse(CentralFrames.anchorSeed(e) || CentralFrames.outTree(e) || CentralFrames.determinedChain(e));
            }
    }

    /** Theorem 52: frame 215 and its extensions by points with all arrows. */
    @Test
    void secondMomentFamily() {
        assertTrue(CentralFrames.secondMoment(CentralFrames.frame(4, 215)));
        assertEquals(CentralFrames.Status.MOMENT, CentralFrames.classify(5).get(30207));
        for (int m = 3; m <= 5; m++) {
            int found = 0;
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet())
                if (CentralFrames.secondMoment(CentralFrames.frame(m, en.getKey()))) {
                    found++;
                    assertEquals(CentralFrames.Status.MOMENT, en.getValue(), "m " + m + " code " + en.getKey());
                }
            assertEquals(m == 3 ? 0 : 1, found);
        }
        // two looped targets (29951) and a chain of two links (30191) are not covered
        assertFalse(CentralFrames.secondMoment(CentralFrames.frame(5, 29951)));
        assertFalse(CentralFrames.secondMoment(CentralFrames.frame(5, 30191)));
    }

    /**
     * The sparse theorem says "absent" and the anchor lemma says "present", so no frame may satisfy
     * both. Checked for every class with up to 5 points, whatever its status.
     */
    @ParameterizedTest
    @ValueSource(ints = {2, 3, 4, 5})
    void sparseAndAnchorNeverBothApply(int m) {
        for (int bits = 0; bits < (1 << ((m - 1) * (m - 1))); bits++) {
            if (CentralFrames.canonical(m, bits) != bits) continue;
            boolean[][] e = CentralFrames.frame(m, bits);
            if (CentralFrames.sparse(e)) assertEquals(-1, CentralFrames.anchors(e), "m=" + m + " code=" + bits);
        }
    }

    /** No frame may be classified absent and also satisfy the "present" anchor rule. */
    @ParameterizedTest
    @ValueSource(ints = {2, 3, 4})
    void absentAndPresentRulesNeverOverlap(int m) {
        for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet()) {
            if (en.getValue().absent()) {
                assertEquals(-1, CentralFrames.anchors(CentralFrames.frame(m, en.getKey())), "m=" + m + " code=" + en.getKey());
            }
        }
    }

    /** Theorems 184 to 187 (DeterminedSchemes): the known second-moment frames, and never an absent or oscillating class. */
    @Test
    void determinedSchemes() {
        assertTrue(DeterminedSchemes.theorem185(CentralFrames.frame(4, 215)));     // Theorem 45
        assertTrue(DeterminedSchemes.theorem185(CentralFrames.frame(5, 30639)));   // Theorem 62
        assertTrue(DeterminedSchemes.theorem185(CentralFrames.frame(5, 16239)));   // Theorem 62
        assertFalse(DeterminedSchemes.present(CentralFrames.frame(5, 29951)));     // Theorem 76: absent
        assertFalse(DeterminedSchemes.theorem185(CentralFrames.frame(5, 30191)));
        assertTrue(DeterminedSchemes.theorem186(CentralFrames.frame(5, 30191)));   // Theorem 77
        assertTrue(DeterminedSchemes.present(SevenPointClasses.frame(33817100271L)));   // Theorem 179, by hand
        assertFalse(DeterminedSchemes.theorem185(SevenPointClasses.frame(16976437215L)));
        assertFalse(DeterminedSchemes.theorem186(SevenPointClasses.frame(16976437215L)));
        assertTrue(DeterminedSchemes.theorem187(SevenPointClasses.frame(16976437215L)));   // Theorem 187: tiny hosted point 6
        for (int m = 2; m <= 6; m++) {
            int mm = m;
            long bad = CentralFrames.classify(m).entrySet().parallelStream()
                    .filter(en -> en.getValue().absent() || en.getValue() == CentralFrames.Status.OSCILLATING)
                    .filter(en -> DeterminedSchemes.present(CentralFrames.frame(mm, en.getKey()))).count();
            assertEquals(0, bad, "m=" + m);
        }
    }

    @Test
    void canonicalIsInvariantUnderRelabelling() {
        // pattern 1 (loop at y1) and pattern 8 (loop at y2) are mirror images
        assertEquals(CentralFrames.canonical(3, 1), CentralFrames.canonical(3, 8));
        assertEquals(CentralFrames.canonical(3, 2), CentralFrames.canonical(3, 4));
        assertTrue(CentralFrames.ontoPMorphism(LargeN.pattern3(6), LargeN.pattern2(false)));
        assertFalse(CentralFrames.ontoPMorphism(LargeN.pattern3(9), LargeN.pattern2(false)));
    }

    /** A frame of size m with all arrows except the given ones ("ij" = y_i -> y_j absent). */
    private static boolean[][] frameWithout(int m, String... absent) {
        boolean[][] e = new boolean[m][m];
        for (boolean[] row : e) java.util.Arrays.fill(row, true);
        for (String a : absent) e[a.charAt(0) - '0'][a.charAt(1) - '0'] = false;
        return e;
    }

    @Test
    void familiesWithFurtherPoints() {
        // Corollary 82: frame 46973 (absent 12 24 34 43) with a complete fifth point
        boolean[][] e = frameWithout(6, "12", "24", "34", "43");
        assertEquals(5, CentralFrames.withoutCompletePoints(e).length);
        assertTrue(CentralFrames.mutualPair(CentralFrames.withoutCompletePoints(e)));
        assertFalse(CentralFrames.mutualPair(e));
        // Theorem 83 (a): h = 1, y = 2, s = 3, c = 4, and b = 5 with no arrows to or from y
        boolean[][] a = frameWithout(6, "12", "43", "33", "52", "25");
        assertTrue(CentralFrames.anchorSeed(a));
        assertFalse(CentralFrames.oscillating(a));
        // Theorem 83 (b): in addition y has no arrow to s and c none to y
        boolean[][] b = frameWithout(6, "12", "43", "33", "23", "42", "52");
        assertTrue(CentralFrames.oscillating(b));
        assertTrue(CentralFrames.almostAbsent(b));
        assertFalse(CentralFrames.anchorSeed(b));
        // a further point that has no arrow to s is not allowed
        assertFalse(CentralFrames.anchorSeed(frameWithout(6, "12", "43", "33", "53")));
        // no frame of these families has a kernel or satisfies an absence rule
        for (boolean[][] f : new boolean[][][]{a, b}) {
            assertFalse(CentralFrames.hasKernel(f));
            assertFalse(CentralFrames.sparse(f));
            assertEquals(0, CentralFrames.cutOff(f));
        }
    }

    @Test
    void jointlyForcedPaidPoints() {
        // Theorem 108: a leaf capped by a large cluster and a jointly forced paid point settle five classes
        // Theorem 109: joint pairs settle eleven more
        int[] codes = {7577083, 7716603, 7839483, 7843579, 7847675, 3534327, 3796471, 3923451, 7712247, 7978747, 8101371,
                8109757, 8232699, 8240891, 16097019, 16105211, 7728631};
        for (int code : codes) assertTrue(CentralFrames.criterion(CentralFrames.frame(6, code), true), "code " + code);
        CentralFrames.jointAllowed = false;
        try {
            for (int code : codes) assertFalse(CentralFrames.criterion(CentralFrames.frame(6, code), true), "code " + code);
        } finally {
            CentralFrames.jointAllowed = true;
        }
    }

    @Test
    void pinnedLeafAndFreePartner() {
        // Theorem 110: class 7728631 needs both the pinned leaf and the free partner
        boolean[][] e = CentralFrames.frame(6, 7728631);
        assertTrue(CentralFrames.criterion(e, true));
        CentralFrames.pinnedAllowed = false;
        try {
            assertFalse(CentralFrames.criterion(e, true));
        } finally {
            CentralFrames.pinnedAllowed = true;
        }
    }

    @Test
    void seedClassFrames() {
        // Theorems 112 and 114: the frames known before, and the six-point classes that were open
        for (int[] f : new int[][] {{4, 221}, {5, 30139}, {5, 30203}, {5, 16253}, {5, 30651}, {5, 30655},
                {6, 16047863}, {6, 16048119}, {6, 16113399}, {6, 16121591}, {6, 8370043}, {6, 8372091}})
            assertEquals(1, CentralFrames.seedClass(CentralFrames.frame(f[0], f[1])), "code " + f[1]);
        for (int code : new int[] {16119799, 16244703, 16045815, 16046071, 16047991, 16054263, 16111351, 16111607, 16113271,
                16113403, 16119543, 16121463, 16121595, 16242423, 16242679, 16244475})
            assertEquals(2, CentralFrames.seedClass(CentralFrames.frame(6, code)), "code " + code);
        // without a free point of type Z the frames are absent: 213, 29883, 29951
        assertEquals(0, CentralFrames.seedClass(CentralFrames.frame(4, 213)));
        assertEquals(0, CentralFrames.seedClass(CentralFrames.frame(5, 29883)));
        assertEquals(0, CentralFrames.seedClass(CentralFrames.frame(5, 29951)));
        // no frame with at most six points that satisfies them is absent, oscillating or absent at almost all sizes
        int[] count = new int[3];
        for (int m = 3; m <= 6; m++)
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet()) {
                int r = CentralFrames.seedClass(CentralFrames.frame(m, en.getKey()));
                if (r == 0) continue;
                count[r]++;
                CentralFrames.Status st = en.getValue();
                assertFalse(st.absent() || st == CentralFrames.Status.OSCILLATING || st == CentralFrames.Status.ALMOST_ABSENT
                        || st == CentralFrames.Status.OPEN, m + " points, code " + en.getKey());
            }
        assertEquals(20, count[1]);
        assertEquals(16, count[2]);
    }

    @Test
    void sixPointClassification() {
        Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(6);
        assertEquals(291968, cl.size());               // the number of digraphs with loops on five points
        Map<CentralFrames.Status, Integer> c = new java.util.EnumMap<>(CentralFrames.Status.class);
        for (CentralFrames.Status s : cl.values()) c.merge(s, 1, Integer::sum);
        int absent = 0, present = 0;
        for (Map.Entry<CentralFrames.Status, Integer> en : c.entrySet()) {
            if (en.getKey().absent()) absent += en.getValue();
            else if (en.getKey() != CentralFrames.Status.OPEN && en.getKey() != CentralFrames.Status.ALMOST_ABSENT
                    && en.getKey() != CentralFrames.Status.OSCILLATING) present += en.getValue();
        }
        assertEquals(291290, absent);                  // 14 more by Theorems 144 (2), 145 (1), 146 (8), 148 (2), 151 (1)
        assertEquals(41, c.get(CentralFrames.Status.CUTOFF));       // 30 before, 8 by Theorem 146, 2 by Theorem 148, 1 by Theorem 151
        assertEquals(101, c.get(CentralFrames.Status.CRITERION));   // Theorem 88: every p
        assertEquals(236, c.get(CentralFrames.Status.LEAVES));      // Theorem 90 (217), Theorem 108 (5), Theorem 109 (11), Theorem 110 (1), Theorem 144 (2): p = 1/2
        assertEquals(0, c.getOrDefault(CentralFrames.Status.ALMOST_ABSENT, 0));
        assertEquals(23, c.get(CentralFrames.Status.TIE));          // Theorems 91 (16), 106 (2), 111 (4) and 145 (1): p = 1/2
        assertEquals(648, present);                    // 600 before, 26 by Theorem 142, 11 by Theorem 143, 5 by Theorem 149, 3 by Theorem 150, 1 each by Theorems 153, 155, 158
                    // 125 by Theorem 85, 61 by Theorem 86, 3 joins (Theorem 101), 4 by Theorem 103, 1 by Theorem 104, 14 by Corollary 105, 11 by Theorem 107, 6 by Theorem 112, 14 by Theorem 114, 1 by Theorem 115, 1 by Theorem 117, 1 by Theorem 118, 1 by Theorem 119, 1 by Theorem 121, 3 by Theorem 123, 1 by Theorem 124, 1 by Theorem 126, 1 by Theorem 127, 1 by Theorem 128, 1 by Theorem 129, 2 by Theorem 130, 4 by Theorem 131, 5 by Theorem 132, 3 by Theorem 133, 2 by Theorem 135, 1 by Theorem 136, 4 by Theorem 138, 14 by Theorem 139, 4 by Theorem 140, 1 by Theorem 141
        assertEquals(47, c.get(CentralFrames.Status.CHAIN));   // 5 of Theorem 59 with a complete point, 20 by Theorems 112 and 114, 1 by Theorem 124, 1 by Theorem 126, 1 by Theorem 127, 1 by Theorem 128, 1 by Theorem 129, 2 by Theorem 130, 4 by Theorem 131, 5 by Theorem 132, 3 by Theorem 133, 2 by Theorem 135, 1 by Theorem 136, 4 by Theorem 138, 14 by Theorem 139, 4 by Theorem 140, 1 by Theorem 141
        assertEquals(30, c.get(CentralFrames.Status.OSCILLATING));     // 16 by Corollary 74, 6 by Corollary 94, 8 by Theorem 147
        assertNull(c.get(CentralFrames.Status.OPEN));   // the six-point classification is complete
        java.util.Set<Integer> limsup = new java.util.TreeSet<>();   // Theorem 159: exactly the six classes of Corollary 94
        for (int code : cl.keySet()) if (CentralFrames.limsupBelowOne(CentralFrames.frame(6, code))) limsup.add(code);
        assertEquals(java.util.Set.of(16096495, 16103279, 16113007, 20315515, 20446587, 20446843), limsup);
        for (int code : limsup) assertEquals(CentralFrames.Status.OSCILLATING, cl.get(code), "code " + code);
        assertEquals(CentralFrames.Status.MOMENT, cl.get(7724535));   // Theorem 141
        for (int code : new int[] {4054519, 8248827, 3792119, 3792375, 3923191, 3923447, 4054263, 4062587, 7845551, 7847613, 8248699, 8252795, 8252923, 8256891})
            assertEquals(CentralFrames.Status.SOURCE, cl.get(code), "code " + code);   // Theorem 139
        for (int code : new int[] {7708151, 8232439, 16096759, 16113147})
            assertEquals(CentralFrames.Status.ANCHORED, cl.get(code), "code " + code);  // Theorem 140
        for (int code : new int[] {8255343, 16119663, 20905723, 24625021, 20446943, 20905949, 20971231, 20839903, 20840159, 20840287, 20905943})
            assertEquals(CentralFrames.Status.MOMENT, cl.get(code), "code " + code);   // Theorems 131, 135, 136, 138
        for (int code : new int[] {3667887, 4128687, 8252911, 16242555, 16244603, 8255407, 16119727, 16242685})
            assertEquals(CentralFrames.Status.CHAIN, cl.get(code), "code " + code);    // Theorems 132, 133
        for (int code : new int[] {16236283, 16113143}) assertEquals(CentralFrames.Status.CHAIN, cl.get(code), "code " + code);   // Theorem 130
        assertEquals(CentralFrames.Status.CHAIN, cl.get(8109821));   // Theorem 129
        int inner = 0;
        for (int code : cl.keySet()) if (CentralFrames.seedClassInnerSet(CentralFrames.frame(6, code))) inner++;
        assertEquals(1, inner);
        assertEquals(CentralFrames.Status.CHAIN, cl.get(8109819));   // Theorem 128
        int indepMissed = 0;
        for (int code : cl.keySet()) if (CentralFrames.seedClassIndependentMissed(CentralFrames.frame(6, code))) indepMissed++;
        assertEquals(1, indepMissed);
        assertEquals(CentralFrames.Status.CHAIN, cl.get(16117239));   // Theorem 127
        int avoided = 0;
        for (int code : cl.keySet()) if (CentralFrames.seedClassAvoided(CentralFrames.frame(6, code))) avoided++;
        assertEquals(1, avoided);
        assertEquals(CentralFrames.Status.CHAIN, cl.get(8252919));   // Theorem 126
        int kernels = 0;
        for (int code : cl.keySet()) if (CentralFrames.seedClassKernel(CentralFrames.frame(6, code))) kernels++;
        assertEquals(1, kernels);
        assertEquals(CentralFrames.Status.CHAIN, cl.get(8371963));   // Theorem 124
        assertTrue(CentralFrames.seedClassMissed(CentralFrames.frame(6, 8371963)));
        int triangles = 0;
        for (int code : cl.keySet()) if (CentralFrames.trianglePendant(CentralFrames.frame(6, code))) triangles++;
        assertEquals(3, triangles);   // Theorem 123
        for (int code : new int[] {20839933, 20840189, 20840317}) assertEquals(CentralFrames.Status.MOMENT, cl.get(code), "code " + code);
        assertEquals(CentralFrames.Status.MOMENT, cl.get(25017853));   // Theorem 121
        assertTrue(CentralFrames.threeCyclePendant(CentralFrames.frame(6, 25017853)));
        assertEquals(CentralFrames.Status.MOMENT, cl.get(20446973));   // Theorem 119
        assertTrue(CentralFrames.mutualPairMissed(CentralFrames.frame(6, 20446973)));
        assertEquals(CentralFrames.Status.MOMENT, cl.get(20445039));   // Theorem 118
        for (int code : new int[] {20445039, 20905711, 24625019, 24625023})
            assertTrue(CentralFrames.mutualPairTyped(CentralFrames.frame(6, code)), "code " + code);
        assertTrue(CentralFrames.mutualPairTyped(CentralFrames.frame(5, 46973)));
        assertFalse(CentralFrames.mutualPairTyped(CentralFrames.frame(5, 38893)));   // type B only: absent
        assertFalse(CentralFrames.mutualPairTyped(CentralFrames.frame(5, 40699)));   // type D only: Theorem 79
        int typed = 0;
        for (int code : cl.keySet()) if (CentralFrames.mutualPairTyped(CentralFrames.frame(6, code))) typed++;
        assertEquals(4, typed);
        assertEquals(CentralFrames.Status.MOMENT, cl.get(20905711));   // Theorem 117
        assertTrue(CentralFrames.mutualPairBoth(CentralFrames.frame(6, 20905711)));
        assertEquals(CentralFrames.Status.MOMENT, cl.get(24625019));   // Theorem 115
        assertTrue(CentralFrames.mutualPairDoubled(CentralFrames.frame(6, 24625019)));
        assertEquals(CentralFrames.Status.MOMENT, CentralFrames.classify(6).get(16119775));
        assertEquals(29, c.get(CentralFrames.Status.SOURCE));   // 15 by Lemma 103 and Theorem 107, 14 by Theorem 139
        assertEquals(3, c.get(CentralFrames.Status.JOIN));
        // no frame satisfies both an absence rule and a presence rule; no open frame has a complete point
        for (Map.Entry<Integer, CentralFrames.Status> en : cl.entrySet()) {
            boolean[][] e = CentralFrames.frame(6, en.getKey());
            boolean[][] e0 = CentralFrames.withoutCompletePoints(e);
            boolean abs = CentralFrames.hasKernel(e) || CentralFrames.hasAbsentImage(e) || CentralFrames.sparse(e)
                    || CentralFrames.sparseSubset(e) >= 0 || CentralFrames.merged(e) > 0
                    || CentralFrames.criticalCycle(e) >= 0 || CentralFrames.cutOff(e) > 0
                    || CentralFrames.criterion(e) || CentralFrames.chainTie(e) || CentralFrames.twoLeafTie(e) || CentralFrames.seedTie(e)
                    || CentralFrames.pairTwoLeafTie(e) || CentralFrames.cutOffMissedByAnchor(e) || CentralFrames.chainSourceAbsent(e) || CentralFrames.missedAnchorAndSeed(e);
            boolean pres = CentralFrames.anchors(e) >= 0 || CentralFrames.seed(e) > 0 || CentralFrames.outTree(e0)
                    || CentralFrames.secondMoment(e) || CentralFrames.anchoredOutSeed(e) > 0
                    || CentralFrames.chainSeed(e0) || CentralFrames.chainSeed5(e0) || CentralFrames.chainSeed15831(e0)
                    || CentralFrames.determinedChain(e0) || CentralFrames.chainWithChoice(e0) || CentralFrames.chainWithTwoChoices(e0) || CentralFrames.treeFrame(e0)
                    || CentralFrames.mutualPair(e0) || CentralFrames.mutualPairDoubled(e0) || CentralFrames.mutualPairBoth(e0) || CentralFrames.mutualPairTyped(e) || CentralFrames.mutualPairMissed(e0) || CentralFrames.threeCyclePendant(e0) || CentralFrames.trianglePendant(e0) || CentralFrames.anchorSeed(e)
                    || CentralFrames.outForest(e) || CentralFrames.anchoredOutForest(e)
                    || CentralFrames.anchoredInStar(e) || CentralFrames.joinPresent(e) || CentralFrames.sourceAdded(e) || CentralFrames.anchorSeedSource(e)
                    || CentralFrames.seedClass(e) > 0 || CentralFrames.seedClassMissed(e) || CentralFrames.seedClassKernel(e) || CentralFrames.seedClassAvoided(e) || CentralFrames.seedClassIndependentMissed(e) || CentralFrames.seedClassInnerSet(e) || CentralFrames.seedSplitClass(e)
                    || CentralFrames.seedClassTypedAtT(e) || CentralFrames.seedThreeLevelChain(e0) || CentralFrames.mutualPairMissedFourth(e0)
                    || CentralFrames.mutualPairPendantMissed(e0) || CentralFrames.bipartitePath(e0) || CentralFrames.coreWithLeaf(e0)
                    || CentralFrames.anchorSeedSourceFree(e) || CentralFrames.anchorSeedSplitClass(e) || CentralFrames.mutualPairSeedHosts(e)
                    || CentralFrames.anchorSeedTwoParts(e) || CentralFrames.thinAnchor215(e) || CentralFrames.chainSourcePresent(e) || CentralFrames.anchorSetInSeedClass(e) || CentralFrames.seedTwoPartsTwoLeaves(e) || CentralFrames.pairRegionLeaf(e) || CentralFrames.seedClassSharedLeaf(e);
            assertFalse(abs && pres, "code " + en.getKey());
            assertFalse(CentralFrames.oscillating(e) && (abs || pres), "code " + en.getKey());
            assertFalse(CentralFrames.cutOffReachedByAnchor(e) && (abs || pres), "code " + en.getKey());   // Theorem 147
            assertFalse(pres && CentralFrames.criterionWithTies(e), "code " + en.getKey());   // Theorem 92
            assertFalse(abs && CentralFrames.anchoredMutualPair(e), "code " + en.getKey());   // Theorem 93: not absent
            if (en.getValue() == CentralFrames.Status.OPEN) assertEquals(6, e0.length, "code " + en.getKey());
        }
    }

    @Test
    void pairRootSchemes() {
        // Theorem 191: the two frames of Theorem 79, a seven-point class it settles, and no absent or oscillating
        // class with at most five points
        assertTrue(DeterminedSchemes.theorem191(frameWithout(5, "13", "31", "42", "43")));     // 40699
        assertTrue(DeterminedSchemes.theorem191(frameWithout(5, "12", "24", "34", "43")));     // 46973
        assertFalse(DeterminedSchemes.theorem191(frameWithout(3, "12", "21")));                // a pair alone (K9, absent)
        boolean[][] e7 = frameWithout(7, "21", "26", "56", "63", "64", "65");
        assertTrue(DeterminedSchemes.theorem191(e7));
        assertEquals(CentralFrames.Status.MOMENT, CentralFrames.status(e7, false));
        for (int m = 3; m <= 5; m++)
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet())
                if (en.getValue().absent() || en.getValue() == CentralFrames.Status.OSCILLATING)
                    assertFalse(DeterminedSchemes.theorem191(CentralFrames.frame(m, en.getKey())), "m " + m + " code " + en.getKey());
    }

    @Test
    void imagesOfTheFrameOfTheorem208() {
        // Theorem 208: F_t has 19 absent arrows; it and its images are present; the five seven-point classes of part (b)
        boolean[][] ft = IndependentSetFrames.frameFt();
        int absent = 0;
        for (int i = 1; i < ft.length; i++) for (int j = 1; j < ft.length; j++) if (!ft[i][j]) absent++;
        assertEquals(19, absent);
        assertEquals(CentralFrames.Status.MOMENT, CentralFrames.status(ft, false));
        int[] classes = new int[12];
        for (int m = 2; m <= 11; m++) classes[m] = IndependentSetFrames.images(m).size();
        assertEquals(java.util.Arrays.toString(new int[] {0, 0, 1, 2, 3, 5, 6, 8, 11, 10, 5, 1}), java.util.Arrays.toString(classes));
        String[][] five = {
            {"15", "26", "35", "36", "46", "54", "55", "56", "63", "64", "65", "66"},
            {"15", "26", "35", "36", "54", "55", "56", "63", "64", "65", "66"},
            {"15", "26", "35", "45", "46", "55", "56", "63", "64", "65", "66"},
            {"15", "26", "36", "45", "46", "55", "56", "63", "64", "65", "66"},
            {"15", "26", "45", "46", "55", "56", "63", "64", "65", "66"}};
        for (String[] missing : five) {
            boolean[][] e7 = frameWithout(7, missing);
            assertTrue(IndependentSetFrames.imageOfFt(e7));
            assertEquals(CentralFrames.Status.MOMENT, CentralFrames.status(e7, false));
        }
        assertFalse(IndependentSetFrames.imageOfFt(frameWithout(7, "15", "26", "45", "46", "55", "56", "63", "64", "65")));
        // every image with at most six points is present already by an older rule, and no absent or oscillating class is an image
        for (int m = 2; m <= 6; m++)
            for (boolean[][] q : IndependentSetFrames.images(m)) {
                CentralFrames.Status st = CentralFrames.status(q, false);
                assertTrue(st == CentralFrames.Status.ANCHOR || st == CentralFrames.Status.ANCHORED, "m " + m + " " + st);
            }
        for (int m = 3; m <= 6; m++)
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet())
                if (en.getValue().absent() || en.getValue() == CentralFrames.Status.OSCILLATING)
                    assertFalse(IndependentSetFrames.imageOfFt(CentralFrames.frame(m, en.getKey())), "m " + m + " code " + en.getKey());
    }

    @Test
    void imagesOfTheFramesOfTheorem210() {
        // Theorem 210: sixteen frames F(E, lw, a, g); F(x00, 0, 0, 0) is F_t; their images are present
        boolean[][] ft = IndependentSetFrames.frameFt(), v0 = IndependentSetFrames.variant("x00", false, false, false);
        assertTrue(java.util.Arrays.deepEquals(ft, v0));
        for (String e : new String[] {"x00", "x10"})
            for (int bits = 0; bits < 8; bits++) {
                boolean[][] f = IndependentSetFrames.variant(e, (bits & 4) != 0, (bits & 2) != 0, (bits & 1) != 0);
                int absent = 0;
                for (int i = 1; i < f.length; i++) for (int j = 1; j < f.length; j++) if (!f[i][j]) absent++;
                assertEquals((e.equals("x00") ? 19 : 20) - Integer.bitCount(bits), absent);
                assertEquals(CentralFrames.Status.MOMENT, CentralFrames.status(f, false));
            }
        int[] classes = new int[12];
        for (int m = 2; m <= 11; m++) classes[m] = IndependentSetFrames.variantImages(m).size();
        assertEquals(java.util.Arrays.toString(new int[] {0, 0, 1, 3, 9, 21, 44, 104, 172, 160, 80, 16}), java.util.Arrays.toString(classes));
        // two of the 75 seven-point classes (7 missing arrows)
        int anchors = 0;
        for (boolean[][] q : IndependentSetFrames.variantImages(7)) {
            CentralFrames.Status st = CentralFrames.status(q, false);
            assertTrue(st == CentralFrames.Status.ANCHOR || st == CentralFrames.Status.MOMENT, "" + st);
            if (st == CentralFrames.Status.ANCHOR) anchors++;
        }
        assertEquals(24, anchors);
        for (int m = 2; m <= 6; m++)
            for (boolean[][] q : IndependentSetFrames.variantImages(m)) {
                CentralFrames.Status st = CentralFrames.status(q, false);
                assertTrue(st == CentralFrames.Status.ANCHOR || st == CentralFrames.Status.ANCHORED, "m " + m + " " + st);
            }
        for (int m = 3; m <= 6; m++)
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet())
                if (en.getValue().absent() || en.getValue() == CentralFrames.Status.OSCILLATING)
                    assertFalse(IndependentSetFrames.imageOfVariant(CentralFrames.frame(m, en.getKey())), "m " + m + " code " + en.getKey());
    }

    @Test
    void imagesOfTheFramesOfTheorem178() {
        // Theorem 178: F_A and F_C (the axiom frames 16241663 and 18841591 with a host for a leaf) are present, so are their images
        for (boolean[][] f : new boolean[][][] {HostedLeafFrames.frameA(), HostedLeafFrames.frameC()})
            assertEquals(CentralFrames.Status.MOMENT, CentralFrames.status(f, false));
        int[] classes = new int[8];
        for (int m = 2; m <= 7; m++) classes[m] = HostedLeafFrames.images(m).size();
        assertEquals(java.util.Arrays.toString(new int[] {0, 0, 1, 2, 6, 8, 7, 2}), java.util.Arrays.toString(classes));
        assertTrue(HostedLeafFrames.imageOfHostedLeafFrame(frameWithout(7, "13", "42", "43", "45", "56", "66")));
        assertTrue(HostedLeafFrames.imageOfHostedLeafFrame(frameWithout(7, "14", "25", "52", "63", "64", "65")));
        // every image with at most six points is present already by an older rule, and no absent or oscillating class is an image
        for (int m = 2; m <= 6; m++)
            for (boolean[][] q : HostedLeafFrames.images(m)) {
                CentralFrames.Status st = CentralFrames.status(q, false);
                assertTrue(!st.absent() && st != CentralFrames.Status.OSCILLATING && st != CentralFrames.Status.ALMOST_ABSENT && st != CentralFrames.Status.OPEN, "m " + m + " " + st);
            }
        for (int m = 3; m <= 6; m++)
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet())
                if (en.getValue().absent() || en.getValue() == CentralFrames.Status.OSCILLATING)
                    assertFalse(HostedLeafFrames.imageOfHostedLeafFrame(CentralFrames.frame(m, en.getKey())), "m " + m + " code " + en.getKey());
    }

    @Test
    void theTypesOfK5() {
        // Proposition 206, Theorems 207, 209, 211: K_5 (y1 with a loop, y2 with an arrow only to x) realises t, T_2, T_3, T_4
        boolean[][] k5 = {{true, true, true}, {true, true, false}, {true, false, false}};
        assertTrue(CriticalTypes.realisesT(k5));
        assertTrue(CriticalTypes.realisesT2(k5));
        assertTrue(CriticalTypes.realisesT3(k5));
        assertTrue(CriticalTypes.realisesT4(k5));
        // no frame with at most six points that is not absent realises any of them
        for (int m = 3; m <= 6; m++)
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet()) {
                if (en.getValue().absent()) continue;
                boolean[][] e = CentralFrames.frame(m, en.getKey());
                assertFalse(CriticalTypes.realisesT(e) || CriticalTypes.realisesT2(e) || CriticalTypes.realisesT3(e) || CriticalTypes.realisesT4(e), "m " + m + " code " + en.getKey());
            }
        // Theorem 209: the one seven-point class that realises T_2 and was open is absent at almost all sizes
        boolean[][] e7 = frameWithout(7, "15", "26", "35", "36", "43", "45", "46", "54", "55", "56", "63", "64", "65", "66");
        assertTrue(CriticalTypes.realisesT2(e7));
        assertEquals(CentralFrames.Status.ALMOST_ABSENT, CentralFrames.status(e7, false));
        // t on the first class of Theorem 208(b), which is present
        assertTrue(CriticalTypes.realisesT(frameWithout(7, "15", "26", "35", "36", "46", "54", "55", "56", "63", "64", "65", "66")));
    }

    @Test
    void theTypeOfTheorem215() {
        // Theorem 215: the frame F* (x central; r -> p -> d; l with a loop) realises tau*; it has no kernel and is absent
        boolean[][] f = {{true, true, true, true, true}, {true, false, true, false, false}, {true, false, false, true, false},
            {true, false, false, false, false}, {true, false, false, false, true}};
        assertTrue(CriticalTypes.realisesTauStar(f));
        CentralFrames.Status st = CentralFrames.status(f, false);
        assertTrue(st.absent() && st != CentralFrames.Status.KERNEL, "" + st);
        // every class with at most six points that realises tau* is absent (corollary (3)); 1,849 of them without a kernel, none with fewer than five points
        int[] count = new int[7]; int noKernel = 0;
        for (int m = 3; m <= 6; m++)
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet()) {
                if (!CriticalTypes.realisesTauStar(CentralFrames.frame(m, en.getKey()))) continue;
                assertTrue(en.getValue().absent(), "m " + m + " code " + en.getKey() + " " + en.getValue());
                count[m]++;
                if (en.getValue() != CentralFrames.Status.KERNEL) { noKernel++; assertTrue(m >= 5); }
            }
        assertEquals("[0, 0, 0, 0, 1, 83, 13388]", java.util.Arrays.toString(count));
        assertEquals(1849, noKernel);
    }

    @Test
    void joinsOfSchemes() {
        // Proposition 192: frame 319 (an out-forest) joined with frame 215 (a determined scheme); no absent or
        // oscillating class with at most six points satisfies the rule
        boolean[][] e7 = frameWithout(7, "31", "32", "54", "56", "66");
        assertTrue(CentralFrames.joinOfSchemes(e7));
        assertEquals(CentralFrames.Status.JOIN, CentralFrames.status(e7, false));
        assertFalse(CentralFrames.joinOfSchemes(frameWithout(7, "21", "43", "65")));           // three components
        for (int m = 3; m <= 6; m++)
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet())
                if (en.getValue().absent() || en.getValue() == CentralFrames.Status.OSCILLATING)
                    assertFalse(CentralFrames.joinOfSchemes(CentralFrames.frame(m, en.getKey())), "m " + m + " code " + en.getKey());
    }

    @Test
    void hostedOutForests() {
        // Theorem 190: for frames with at most six points the hypotheses never hold for an absent or oscillating
        // frame (every frame that satisfies them was present by another rule already)
        for (int m = 3; m <= 6; m++)
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet()) {
                if (!en.getValue().absent() && en.getValue() != CentralFrames.Status.OSCILLATING) continue;
                boolean[][] e = CentralFrames.frame(m, en.getKey());
                assertFalse(CentralFrames.hostedOutForest(e) || CentralFrames.anchoredHostedOutForest(e), "m " + m + " code " + en.getKey());
            }
        // (a): host 1 of the guest 3, whose parent is 2 (2 is also the parent of 4)
        assertTrue(CentralFrames.hostedOutForest(frameWithout(5, "13", "23", "24")));
        assertFalse(CentralFrames.outForest(frameWithout(5, "13", "23", "24")));
        // (a): 1 and 2 are both hosts of the guest 3
        assertTrue(CentralFrames.hostedOutForest(frameWithout(4, "13", "23")));
        // not (a): 1 misses 3 and does not receive an arrow from 2, so it is no host, and 3 has two parents
        assertFalse(CentralFrames.hostedOutForest(frameWithout(4, "13", "23", "21")));
        // (b) at seven points: y = 5 with host 2; without 5: host 1 of the guest 3, whose parent is 6; 6 is also the parent of 4
        boolean[][] e7 = frameWithout(7, "13", "25", "54", "63", "64", "65");
        assertTrue(CentralFrames.anchoredHostedOutForest(e7));
        assertFalse(CentralFrames.anchoredOutForest(e7));
        assertEquals(CentralFrames.Status.ANCHORED, CentralFrames.status(e7, false));
    }

    @Test
    void outForests() {
        // Theorem 85: for frames with at most five points the hypotheses never hold for an absent frame,
        // and every frame that satisfies them was present by another rule already
        for (int m = 3; m <= 5; m++)
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet()) {
                boolean[][] e = CentralFrames.frame(m, en.getKey());
                if (CentralFrames.outForest(e) || CentralFrames.anchoredOutForest(e) || CentralFrames.anchoredInStar(e))
                    assertFalse(en.getValue().absent() || en.getValue() == CentralFrames.Status.OSCILLATING, "m " + m + " code " + en.getKey());
            }
        assertTrue(CentralFrames.outForest(frameWithout(6, "12", "23", "34")));           // a path three steps deep
        assertFalse(CentralFrames.outForest(frameWithout(6, "12", "23", "31")));          // a cycle
        assertFalse(CentralFrames.outForest(frameWithout(6, "13", "23")));                // two parents
        assertTrue(CentralFrames.anchoredOutForest(frameWithout(6, "15", "32", "43", "53", "54", "55")));
        // Theorem 86: y = 5 with host 1; seed 3 with class points 2 and 4
        assertTrue(CentralFrames.anchoredInStar(frameWithout(6, "15", "23", "43", "52", "35")));
        assertFalse(CentralFrames.outForest(CentralFrames.without(frameWithout(6, "15", "23", "43", "52", "35"), 5)));  // 3 has two parents
        assertFalse(CentralFrames.inStar(frameWithout(5, "12", "23")));                 // a missed point that misses
    }

    @Test
    void firstMomentBound() {
        // absent frames with small clusters: the bound is below 1 and falls
        for (int code : new int[]{15739, 15799}) {
            double a = FirstMoment.bound(CentralFrames.frame(5, code), 14)[0], b = FirstMoment.bound(CentralFrames.frame(5, code), 22)[0];
            assertTrue(a < -2 && b < a, "code " + code);
        }
        // a frame that is proved present can never have a bound below 1
        for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(5).entrySet()) {
            CentralFrames.Status st = en.getValue();
            if (st.absent() || st == CentralFrames.Status.OSCILLATING) continue;
            assertTrue(FirstMoment.bound(CentralFrames.frame(5, en.getKey()), 14)[0] > 0, "code " + en.getKey());
        }
    }

    @Test
    void firstMomentCriterion() {
        // Theorems 88 and 90: the criterion never holds for a frame that another theorem shows to be present or oscillating,
        // and it holds for most frames that other theorems show to be absent
        int[] expected = {0, 0, 0, 3, 72, 2771};
        for (int m = 2; m <= 5; m++) {
            int holds = 0;
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet()) {
                boolean c = CentralFrames.criterion(CentralFrames.frame(m, en.getKey()));
                if (c) {
                    holds++;
                    assertTrue(en.getValue().absent(), m + " points, code " + en.getKey());
                    // the status alone would not show a conflict (the criterion comes before the presence rules)
                    boolean[][] e1 = CentralFrames.frame(m, en.getKey());
                    boolean[][] e0 = CentralFrames.withoutCompletePoints(e1);
                    boolean pres = CentralFrames.anchors(e1) >= 0 || CentralFrames.seed(e1) > 0 || CentralFrames.outTree(e0)
                            || CentralFrames.secondMoment(e1) || CentralFrames.anchoredOutSeed(e1) > 0
                            || CentralFrames.chainSeed(e0) || CentralFrames.chainSeed5(e0) || CentralFrames.chainSeed15831(e0)
                            || CentralFrames.determinedChain(e0) || CentralFrames.chainWithChoice(e0) || CentralFrames.chainWithTwoChoices(e0) || CentralFrames.treeFrame(e0)
                            || CentralFrames.mutualPair(e0) || CentralFrames.anchorSeed(e1)
                            || CentralFrames.outForest(e1) || CentralFrames.anchoredOutForest(e1)
                            || CentralFrames.anchoredInStar(e1) || CentralFrames.oscillating(e1) || CentralFrames.seedClass(e1) > 0;
                    assertFalse(pres, m + " points, code " + en.getKey());
                }
            }
            assertEquals(expected[m], holds, m + " points");
        }
        // the six-point class 1357295: the five non-central clusters small, the host as a pendant (crude);
        // the host large (sharp: a triangle of absent arrows, and the hosted point with six absent arrows)
        boolean[][] e = CentralFrames.frame(6, 1357295);
        assertTrue(CentralFrames.criterion(e));
        assertEquals(4, CentralFrames.criterionRule(e, 0b111110));
        assertEquals(5, CentralFrames.criterionRule(e, 0b111100));
        assertEquals(1, CentralFrames.criterionRule(e, 0));
        // class 1416431: the forced points are a pair without arrows (3, 4) and a leaf (2) that hangs on 4
        boolean[][] e2 = CentralFrames.frame(6, 1416431);
        assertTrue(CentralFrames.criterion(e2));
        assertEquals(5, CentralFrames.criterionRule(e2, 0b111100));
        // class 3600239: a chain (3 without loop, 2 hangs on 3, 4 on 2) and the hosted point 5 with two pins
        boolean[][] e3 = CentralFrames.frame(6, 3600239);
        assertTrue(CentralFrames.criterion(e3));
        assertEquals(4.0, CentralFrames.paidGain(3, 2), 1e-12);
        assertEquals(2 + 2 * Math.log(4.0 / 3) / Math.log(2), CentralFrames.paidGain(2, 2), 1e-12);
        // (Theorem 110 gives a second proof for this class: the leaf 2 has an arrow to the paid point 5; switched off here)
        CentralFrames.cappedAllowed = false; CentralFrames.pinnedAllowed = false;
        try { assertFalse(CentralFrames.criterion(e3)); } finally { CentralFrames.cappedAllowed = true; CentralFrames.pinnedAllowed = true; }
        CentralFrames.pinsAllowed = false; CentralFrames.pinnedAllowed = false;
        try { assertFalse(CentralFrames.criterion(e3)); } finally { CentralFrames.pinsAllowed = true; CentralFrames.pinnedAllowed = true; }
        // class 7731055: the leaf 4 (on the pair 2, 3) is tied to the paid point 5 by the arrows 45, 54
        boolean[][] e4 = CentralFrames.frame(6, 7731055);
        assertTrue(CentralFrames.criterion(e4));
        CentralFrames.tiedAllowed = false;
        try { assertFalse(CentralFrames.criterion(e4)); } finally { CentralFrames.tiedAllowed = true; }
        // class 3382511: the leaves 2 and 3 of the point 4 are counted through their union (merged leaves)
        boolean[][] e5 = CentralFrames.frame(6, 3382511);
        assertTrue(CentralFrames.criterion(e5));
        CentralFrames.mergedAllowed = false;
        try { assertFalse(CentralFrames.criterion(e5)); } finally { CentralFrames.mergedAllowed = true; }
        // class 18216815: with S = {3, 5} the point 3 is forced only because 3 has no arrow to 2 and 5 none to 4
        assertEquals(3, CentralFrames.criterionRule(CentralFrames.frame(6, 18216815), 0b101000));
        // without leaves the criterion does not depend on p; class 1416431 needs a leaf, 1357295 does not
        assertFalse(CentralFrames.criterion(e2, false));
        assertTrue(CentralFrames.criterion(e, false));
        int holds5 = 0;
        for (int code : CentralFrames.classify(5).keySet()) if (CentralFrames.criterion(CentralFrames.frame(5, code), false)) holds5++;
        assertEquals(2755, holds5);
        // Theorem 91: class 8361975 is a chain (5 without loop, 3 misses 5, 3 misses 2) with the hosted point 4
        assertTrue(CentralFrames.chainTie(CentralFrames.frame(6, 8361975)));
        // Theorem 111: the four classes of group D
        for (int code : new int[] {8189935, 8255215, 8257011, 8371927}) assertTrue(CentralFrames.seedTie(CentralFrames.frame(6, code)), "code " + code);
        for (int m = 3; m <= 5; m++) for (int code : CentralFrames.classify(m).keySet()) assertFalse(CentralFrames.seedTie(CentralFrames.frame(m, code)));
        assertFalse(CentralFrames.chainTie(e3));           // settled by Theorem 90: no failing set
        for (int m = 3; m <= 5; m++) for (int code : CentralFrames.classify(m).keySet()) assertFalse(CentralFrames.chainTie(CentralFrames.frame(m, code)));
        // Theorem 92 contains Theorem 71: the four oscillating five-point frames satisfy the criterion with ties,
        // and so does no present frame with at most five points
        for (int code : new int[]{13111, 14139, 15159, 30077}) assertTrue(CentralFrames.criterionWithTies(CentralFrames.frame(5, code)), "code " + code);
        for (int m = 3; m <= 5; m++) for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet())
            if (CentralFrames.criterionWithTies(CentralFrames.frame(m, en.getKey())))
                assertTrue(en.getValue().absent() || en.getValue() == CentralFrames.Status.OSCILLATING, m + " points, code " + en.getKey());
        assertTrue(CentralFrames.criterionWithTies(CentralFrames.frame(6, 16103279)));
        assertFalse(CentralFrames.criterion(CentralFrames.frame(6, 16103279)));
        // the complete frame is not settled: nothing is small
        assertFalse(CentralFrames.criterion(CentralFrames.frame(3, 15)));
    }

    @Test
    void framesWithoutASinkAreAbsent() {
        // Theorem 99: a frame in which no non-central point receives arrows from all non-central points
        // (itself included) is absent; every such class is classified absent
        int[] expected = {0, 0, 1, 6, 70, 2340, 248436};
        for (int m = 2; m <= 6; m++) {
            int count = 0;
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet()) {
                boolean[][] e = CentralFrames.frame(m, en.getKey());
                boolean sink = false;
                for (int s = 1; s < m; s++) {
                    boolean all = true;
                    for (int j = 1; j < m; j++) if (!e[j][s]) all = false;
                    if (all) sink = true;
                }
                if (!sink) { count++; assertTrue(en.getValue().absent(), m + " points, code " + en.getKey()); }
            }
            assertEquals(expected[m], count, m + " points");
        }
    }

    @Test
    void completePointsAddedToSixPointFrames() {
        // Corollaries 165 and 166: every present or oscillating six-point class stays so with one complete point added,
        // and no absence rule holds for the larger frame
        for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(6).entrySet()) {
            CentralFrames.Status st = en.getValue();
            if (st.absent()) continue;
            boolean[][] f = CentralFrames.frame(6, en.getKey());
            boolean[][] e = new boolean[7][7];
            for (boolean[] row : e) java.util.Arrays.fill(row, true);
            for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) e[i][j] = f[i][j];
            CentralFrames.Status st7 = CentralFrames.status(e, false);
            assertFalse(st7.absent() || st7 == CentralFrames.Status.OPEN || st7 == CentralFrames.Status.ALMOST_ABSENT, "code " + en.getKey() + " " + st7);
            assertEquals(st == CentralFrames.Status.OSCILLATING, st7 == CentralFrames.Status.OSCILLATING, "code " + en.getKey());
        }
    }

    @Test
    void initialComponentsOfTheAbsentGraph() {
        // Theorem 102: if some initial strong component of the absent graph is not a single sink, the frame
        // is absent; every such class is classified absent
        int[] expected = {0, 0, 1, 7, 81, 2535, 256865};
        for (int m = 2; m <= 6; m++) {
            int count = 0;
            for (Map.Entry<Integer, CentralFrames.Status> en : CentralFrames.classify(m).entrySet()) {
                boolean[][] e = CentralFrames.frame(m, en.getKey());
                // reachability along absent arrows between distinct non-central points
                boolean[][] r = new boolean[m][m];
                for (int i = 1; i < m; i++) {
                    r[i][i] = true;
                    java.util.ArrayDeque<Integer> st = new java.util.ArrayDeque<>();
                    st.push(i);
                    while (!st.isEmpty()) { int x = st.pop(); for (int y = 1; y < m; y++) if (y != x && !e[x][y] && !r[i][y]) { r[i][y] = true; st.push(y); } }
                }
                boolean covered = false;
                for (int i = 1; i < m && !covered; i++) {
                    // the component of i is initial if every point that reaches it lies in it
                    boolean initial = true; int size = 0;
                    for (int j = 1; j < m; j++) { if (r[j][i] && !r[i][j]) initial = false; if (r[i][j] && r[j][i]) size++; }
                    if (initial && (size >= 2 || !e[i][i])) covered = true;
                }
                if (covered) { count++; assertTrue(en.getValue().absent(), m + " points, code " + en.getKey()); }
            }
            assertEquals(expected[m], count, m + " points");
        }
    }
}
