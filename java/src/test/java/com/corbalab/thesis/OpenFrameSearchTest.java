package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.Random;
import org.junit.jupiter.api.Test;

class OpenFrameSearchTest {

    /** Frame 221: the search over independent sets agrees with brute force over all assignments. */
    @Test
    void frame221AgreesWithBruteForce() {
        Random rnd = new Random(221);
        int positives = 0;
        for (int t = 0; t < 3000; t++) {
            boolean[][] g = Frame215Search.random(5 + t % 4, rnd);
            boolean brute = OpenFrameSearch.bruteForce(g, 221);
            assertEquals(brute, new OpenFrameSearch(g).search221(true) > 0, "trial " + t);
            if (brute) positives++;
        }
        assertTrue(positives >= 5, "too few positive cases: " + positives);
    }

    /** Frame 319: with no bound on the size of P3 the search agrees with brute force. */
    @Test
    void frame319AgreesWithBruteForce() {
        Random rnd = new Random(319);
        int positives = 0;
        for (int t = 0; t < 3000; t++) {
            int n = 5 + t % 4;
            boolean[][] g = Frame215Search.random(n, rnd);
            boolean brute = OpenFrameSearch.bruteForce(g, 319);
            assertEquals(brute, new OpenFrameSearch(g).search319(n), "trial " + t);
            if (brute) positives++;
        }
        assertTrue(positives >= 2, "too few positive cases: " + positives);
    }

    /** Blow-ups of a frame (every point replaced by several copies) have a partition by construction. */
    @Test
    void blowUpsAreFound() {
        Random rnd = new Random(7);
        for (int t = 0; t < 300; t++) {
            int[] size = {1 + rnd.nextInt(4), 1 + rnd.nextInt(3), 1 + rnd.nextInt(3), 1 + rnd.nextInt(3)};
            for (int code : new int[]{215, 221, 319}) {
                boolean[][] f = CentralFrames.frame(4, code);
                int n = size[0] + size[1] + size[2] + size[3];
                int[] lab = new int[n];
                for (int i = 0, k = 0; i < 4; i++) for (int j = 0; j < size[i]; j++) lab[k++] = i;
                for (int i = n - 1; i > 0; i--) { int j = rnd.nextInt(i + 1); int x = lab[i]; lab[i] = lab[j]; lab[j] = x; }
                boolean[][] g = new boolean[n][n];
                for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) g[i][j] = f[lab[i]][lab[j]];
                boolean found = code == 215 ? Frame215Search.hasPartition(g)
                    : code == 221 ? new OpenFrameSearch(g).search221(true) > 0 : new OpenFrameSearch(g).search319(n);
                assertTrue(found, "code " + code + " trial " + t);
            }
        }
    }

    @Test
    void theFramesHaveTheirOwnPartitions() {
        assertTrue(new OpenFrameSearch(CentralFrames.frame(4, 221)).search221(true) > 0);
        assertTrue(new OpenFrameSearch(CentralFrames.frame(4, 319)).search319(4));
        assertEquals(OpenFrameSearch.bruteForce(CentralFrames.frame(4, 215), 215), Frame215Search.hasPartition(CentralFrames.frame(4, 215)));
    }
}
