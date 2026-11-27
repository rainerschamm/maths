package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.Random;
import org.junit.jupiter.api.Test;

class Frame215SearchTest {

    /** The structured search agrees with brute force over all assignments, on 3000 small random frames. */
    @Test
    void agreesWithBruteForce() {
        Random rnd = new Random(2026);
        int positives = 0;
        for (int t = 0; t < 3000; t++) {
            int n = 5 + t % 4;                       // n = 5..8
            boolean[][] g = Frame215Search.random(n, rnd);
            boolean brute = Frame215Search.hasPartitionBruteForce(g);
            assertEquals(brute, Frame215Search.hasPartition(g), "trial " + t);
            if (brute) positives++;
        }
        assertTrue(positives >= 5, "too few positive cases to be a real test: " + positives);
    }

    /** Frame 215 itself has a 215-partition (the identity), and the search finds it. */
    @Test
    void frame215HasItsOwnPartition() {
        assertTrue(Frame215Search.hasPartition(CentralFrames.frame(4, 215)));
        assertTrue(Frame215Search.hasPartitionBruteForce(CentralFrames.frame(4, 215)));
    }
}
