package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;

class HybridSumTest {

    /** Frames whose dominant terms have two big clusters (0 and 1): agrees with the full enumeration. */
    @ParameterizedTest
    @CsvSource({"107, 300", "93, 300", "107, 1000"})
    void agreesWithFullSum(int code, int n) {
        boolean[][] e = CentralFrames.frame(4, code);
        double full = FullSum.run(e, n).logSum() / Math.log(10);
        assertEquals(full, HybridSum.run(e, 1, n).log10Sum(), 1e-4);
    }

    /**
     * Above 2*2000+2 points the interior is integrated around the peak. Reference: FullSum at n = 4500
     * prints -1.367 for frame 107 (five minutes, so not recomputed here).
     */
    @org.junit.jupiter.api.Test
    void interiorIntegrationMatchesFullSum() {
        assertEquals(-1.367, HybridSum.run(CentralFrames.frame(4, 107), 1, 4500).log10Sum(), 1e-3);
    }
}
