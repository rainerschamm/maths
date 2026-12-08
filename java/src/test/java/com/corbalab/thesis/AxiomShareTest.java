package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.EnumMap;
import java.util.Map;
import org.junit.jupiter.api.Test;

class AxiomShareTest {

    /** Three and four points: the sampled share agrees with the exact share among the labelled frames. */
    @Test
    void sampleAgreesWithExactShare() {
        for (int m = 3; m <= 4; m++) {
            int nb = (m - 1) * (m - 1), axioms = 0;
            Map<Integer, CentralFrames.Status> cl = CentralFrames.classify(m);
            for (int bits = 0; bits < 1 << nb; bits++) {
                CentralFrames.Status st = cl.get(CentralFrames.canonical(m, bits));
                if (st.absent() && st != CentralFrames.Status.TRANSFER && st != CentralFrames.Status.KERNEL) axioms++;
            }
            double exact = (double) axioms / (1 << nb);
            long n = 20000;
            long[] cnt = AxiomShare.sample(m, n, 1, new EnumMap<>(CentralFrames.Status.class));
            assertEquals(n, cnt[0] + cnt[1] + cnt[2] + cnt[3]);
            assertEquals(0, cnt[3]);
            assertTrue(Math.abs((double) cnt[0] / n - exact) < 0.015, "m = " + m + ": " + cnt[0] + " of " + n + ", exact share " + exact);
        }
    }
}
