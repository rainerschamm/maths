package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

class FullSumTest {

    /** At n = 50 LargeN enumerates every composition (its cutoff exceeds n), so both must agree exactly. */
    @ParameterizedTest
    @ValueSource(ints = {0, 20, 73, 98, 214, 285, 511})
    void agreesWithLargeNOnFourPointFrames(int bits) {
        boolean[][] e = CentralFrames.frame(4, bits);
        double full = FullSum.run(e, 50).logSum();
        double large = Math.log(LargeN.run(e, 50).sum);
        assertEquals(large, full, 1e-9 * Math.max(1, Math.abs(large)));
    }

    /** And with the original 2001 program on 3-point frames. */
    @ParameterizedTest
    @ValueSource(ints = {0, 1, 5, 9, 15})
    void agreesWithGeneralMorphismFrame(int pattern) {
        GeneralMorphismFrame g = new GeneralMorphismFrame();
        boolean[][] e = LargeN.pattern3(pattern);
        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (e[i][j]) g.f.addEdge(i, j);
        g.n = 50;
        g.sum = 0.0;
        g.partions(g.n, 0, g.SIZE - 1);
        assertEquals(Math.log(g.sum), FullSum.run(e, 50).logSum(), 1e-9 * Math.max(1, Math.abs(Math.log(g.sum))));
    }
}
