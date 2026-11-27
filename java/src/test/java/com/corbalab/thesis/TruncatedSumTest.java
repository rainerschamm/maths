package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

class TruncatedSumTest {

    /** Agrees with LargeN (linear space, different cutoff) on 3-point frames at n = 10^6. */
    @ParameterizedTest
    @ValueSource(ints = {0, 1, 6, 9})
    void agreesWithLargeN(int pattern) {
        boolean[][] e = LargeN.pattern3(pattern);
        double large = Math.log10(LargeN.run(e, 1e6).sum);
        assertEquals(large, TruncatedSum.run(e, 1e6).log10Sum(), 1e-9 * Math.max(1, Math.abs(large)));
    }

    /**
     * For 4-point frames whose dominant clusters are small, the truncation loses little: under 0.3% of
     * the sum (0.001 in log10). Frame 215 is the worst of these, at about 0.04%.
     */
    @ParameterizedTest
    @ValueSource(ints = {20, 98, 311, 215})
    void agreesWithFullSum(int bits) {
        boolean[][] e = CentralFrames.frame(4, bits);
        double full = FullSum.run(e, 300).logSum() / Math.log(10);
        assertEquals(full, TruncatedSum.run(e, 300).log10Sum(), 1e-3);
    }
}
