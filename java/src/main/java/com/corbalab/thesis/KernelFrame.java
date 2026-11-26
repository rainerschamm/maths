/**
 * Thesis KernelFrame.java
 */
package com.corbalab.thesis;


/**
 * First tests for my thesis on Zero-One laws.
 */
public class KernelFrame
{


   /**
    * Main function. Execution commences here.
    */
   public static void
   main(String[] args)
   {
      double p = 0.5;
      double q = 1.0 - p;

      for (int n=5; n<1000000; n++)
      {
         double x = Math.log(n) / Math.log(1/q);
         double y = Math.log(x) / Math.log(1/q);
         int m = (int)Math.ceil(x-y);

         double probabilityOfkernel = Math.pow(q, m*m) * Math.pow(1.0 - Math.pow(q,m), n-m);
         double expectation = Combinatorics.combination(n, m) * probabilityOfkernel;
         System.out.println("("+ n + "," + m + ") = " + Math.round(expectation));
      }

   } /* End of main */

} /* End of KernelFrame */
