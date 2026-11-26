package com.corbalab.thesis;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import org.junit.jupiter.api.Test;

class BitVectorTest {

    @Test
    void setClearToggle() {
        BitVector bv = new BitVector();
        bv.setBit(0);
        bv.setBit(3);
        assertEquals(9, bv.toInteger());
        assertEquals(9.0, bv.toDouble());
        assertTrue(bv.testBit(3));
        bv.clearBit(3);
        assertFalse(bv.testBit(3));
        bv.toggleBit(1);
        assertEquals(3, bv.toInteger());
    }
}
