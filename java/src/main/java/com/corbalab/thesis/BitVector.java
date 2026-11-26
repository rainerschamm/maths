/**
 * Thesis BitVector.java
 */
package com.corbalab.thesis;


/**
 * Class to handle simple bit manipulations ...
 *
 * Shared by the genetic algorithm programs (GeneticAlg, GeneticDGraph, GeneticFrame),
 * which originally each declared an identical copy of this class.
 */
class BitVector
{
   public final static int SIZE = 32;
   private int bv;


   /**
    * Default constructor.
    */
   public BitVector()
   {
      bv = 0;
   } /* End of default constructor */


   /**
    * Constructor.
    */
   public BitVector(int i)
   {
      bv = i;
   } /* End of constructor  */


   /**
    * Set the bit at position b.
    */
   public void
   setBit(
         int b)
   {
      bv |= (1 << b);
   } /* End of setBit */


   /**
    * Clears the bit and position b.
    */
   public void
   clearBit(
         int b)
   {
      bv &= ~(1 << b);
   } /* End of clearBit */


   /**
    * Toggles the current state of the bit at position b.
    */
   public void
   toggleBit(
         int b)
   {
      bv ^= (1 << b);
   } /* End of toggleBit */


   /**
    * Returns true if the bit is set at position b.
    */
   public boolean
   testBit(
         int b)
   {
      return ((bv & (1 << b)) != 0);
   } /* End of testBit */


   /**
    * Returns the double representation of the bit vector.
    */
   public double
   toDouble()
   {
      return bv;
   } /* End of toDouble */


   /**
    * Returns integer.
    */
   public int
   toInteger()
   {
      return bv;
   } /* End of toInteger */

} /* End of BitVector */
