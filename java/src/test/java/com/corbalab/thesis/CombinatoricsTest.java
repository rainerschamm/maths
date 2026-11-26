package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;

import java.math.BigInteger;
import org.junit.jupiter.api.Test;

class CombinatoricsTest {

    @Test
    void smallBinomials() {
        assertEquals(1.0, Combinatorics.combination(5, 0));
        assertEquals(5.0, Combinatorics.combination(5, 1));
        assertEquals(10.0, Combinatorics.combination(5, 2));
        assertEquals(1.0, Combinatorics.combination(5, 5));
        assertEquals(184756.0, Combinatorics.combination(20, 10));
    }

    @Test
    void largeBinomialIsExact() {
        BigInteger expected = new BigInteger("100891344545564193334812497256");
        assertEquals(expected, Combinatorics.combination(BigInteger.valueOf(100), BigInteger.valueOf(50)));
    }

    @Test
    void pascalRule() {
        for (int n = 1; n < 30; n++) {
            for (int k = 1; k < n; k++) {
                assertEquals(
                        Combinatorics.combination(n - 1, k - 1) + Combinatorics.combination(n - 1, k),
                        Combinatorics.combination(n, k));
            }
        }
    }
}
