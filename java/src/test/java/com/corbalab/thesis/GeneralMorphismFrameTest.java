package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;

import org.junit.jupiter.api.Test;

class GeneralMorphismFrameTest {

    /**
     * calculate() multiplies one factor per pair of partition classes by the multinomial
     * coefficient n! / (k0! k1! k2!). With p = 0.5 and every edge present in the target frame,
     * each factor is (1 - 0.5^k[j])^k[i]; check one partition by hand.
     */
    @Test
    void calculateMatchesHandComputation() {
        GeneralMorphismFrame g = new GeneralMorphismFrame();
        for (int i = 0; i < g.SIZE; i++) {
            for (int j = 0; j < g.SIZE; j++) {
                g.f.addEdge(i, j);
            }
        }
        g.n = 6;
        g.k[0] = 1;
        g.k[1] = 2;
        g.k[2] = 3;

        double expected = 60.0; // 6! / (1! 2! 3!)
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                expected *= Math.pow(1.0 - Math.pow(0.5, g.k[j]), g.k[i]);
            }
        }
        assertEquals(expected, g.calculate(), 1e-12);
    }

    /**
     * partions() visits every composition of n into SIZE positive parts, i.e. C(n-1, SIZE-1) of them.
     */
    @Test
    void partitionsVisitsEveryComposition() {
        int[] visits = {0};
        GeneralMorphismFrame g = new GeneralMorphismFrame() {
            @Override
            public double calculate() {
                visits[0]++;
                return 0.0;
            }
        };
        g.n = 10;
        g.partions(g.n, 0, g.SIZE - 1);
        assertEquals(36, visits[0]); // C(9, 2)
    }
}
