/**
 * Thesis KernelGraph.java
 */
package com.corbalab.thesis;


/**
 * First tests for my thesis on Zero-One laws.
 */
public class KernelGraph
{


   /**
    * Main function. Execution commences here.
    */
   public static void
   main(String[] args)
   {
      double p = 0.5;
      double q = 1.0 - p;

      for (int n=1000; n<=5000; n+=1000)
      {
         double x = Math.log(n) / Math.log(1/q);
         double y = Math.log(x) / Math.log(1/q);
         int m = (int)Math.ceil(x-y);

         System.out.println("<" + n + "," + m + ">");

         /*
         for (m=0; m<10; m++)
         {
            double probabilityOfkernel = Math.pow(q, m*(m-1)) * Math.pow(1.0 - Math.pow(q,m), n-m);
            double expectation = Combinatorics.combination(n, m) * probabilityOfkernel;

            System.out.println("("+ n + "," + m + ") = " + Math.round(expectation));
         }
         */

      }

   } /* End of main */

} /* End of KernelGraph */
