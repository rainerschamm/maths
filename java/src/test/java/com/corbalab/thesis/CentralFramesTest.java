package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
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

    /** The sixteen 3-point frames: 10 classes, matching the status table in kernel-proof.md. */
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
        assertEquals(9, c.get(CentralFrames.Status.ANCHOR));
        assertEquals(25, c.get(CentralFrames.Status.OPEN));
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

    @Test
    void canonicalIsInvariantUnderRelabelling() {
        // pattern 1 (loop at y1) and pattern 8 (loop at y2) are mirror images
        assertEquals(CentralFrames.canonical(3, 1), CentralFrames.canonical(3, 8));
        assertEquals(CentralFrames.canonical(3, 2), CentralFrames.canonical(3, 4));
        assertTrue(CentralFrames.ontoPMorphism(LargeN.pattern3(6), LargeN.pattern2(false)));
        assertFalse(CentralFrames.ontoPMorphism(LargeN.pattern3(9), LargeN.pattern2(false)));
    }
}
