package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import org.junit.jupiter.api.Test;

class FrameTest {

    @Test
    void newFrameHasNoEdges() {
        Frame f = new Frame(4);
        for (int i = 0; i < 4; i++) {
            for (int j = 0; j < 4; j++) {
                assertFalse(f.isEdge(i, j));
            }
        }
    }

    @Test
    void edgesAreDirected() {
        Frame f = new Frame(3);
        f.addEdge(0, 1);
        assertTrue(f.isEdge(0, 1));
        assertFalse(f.isEdge(1, 0));
        f.removeEdge(0, 1);
        assertFalse(f.isEdge(0, 1));
    }

    @Test
    void randomizeWithExtremeProbabilities() {
        Frame f = new Frame(5);
        f.randomize(1.0);
        for (int i = 0; i < 5; i++) {
            for (int j = 0; j < 5; j++) {
                assertTrue(f.isEdge(i, j));
            }
        }
        f.randomize(-1.0);
        for (int i = 0; i < 5; i++) {
            for (int j = 0; j < 5; j++) {
                assertFalse(f.isEdge(i, j));
            }
        }
    }
}
