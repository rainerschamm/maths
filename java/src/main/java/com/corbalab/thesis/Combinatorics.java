/**
 * Thesis Combinatorics.java
 */
package com.corbalab.thesis;


import java.math.BigInteger;


/**
 * Binomial coefficients shared by all thesis programs.
 *
 * Every program originally carried its own identical copy of these two methods.
 */
public final class Combinatorics
{
   private Combinatorics()
   {
   }


   /**
    * Arbitrary precision integer of the (n choose k) calculation.
    */
   public static BigInteger
   combination(BigInteger n, BigInteger k)
   {
      if (k.longValue() == 0 )
         return BigInteger.ONE;
      else
         return n.subtract(k).add(BigInteger.ONE).multiply(combination(n,k.subtract(BigInteger.ONE))).divide(k);
   } /* End of combination */


   /**
    * Long parameter and double valued wrapper for the above BigInteger version.
    */
   public static double
   combination(long n, long k)
   {
      return combination(BigInteger.valueOf(n), BigInteger.valueOf(k)).doubleValue();
   } /* End of combination */

} /* End of Combinatorics */
