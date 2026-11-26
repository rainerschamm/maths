package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

class LargeNTest {

    /** The log-space evaluator must reproduce the original direct summation at the thesis setting n = 50. */
    @ParameterizedTest
    @ValueSource(ints = {0, 1, 2, 4, 6, 8, 9})
    void agreesWithGeneralMorphismFrame(int pattern) {
        GeneralMorphismFrame g = new GeneralMorphismFrame();
        boolean[][] e = LargeN.pattern3(pattern);
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                if (e[i][j]) {
                    g.f.addEdge(i, j);
                }
            }
        }
        g.n = 50;
        g.sum = 0.0;
        g.partions(g.n, 0, g.SIZE - 1);

        double fast = LargeN.run(e, 50).sum;
        assertEquals(1.0, fast / g.sum, 1e-10);
    }
}
