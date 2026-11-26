/**
 * Thesis AntiFrameCalc.java
 */
package com.corbalab.thesis;


/**
 * First tests for my thesis on Zero-One laws.
 */
public class AntiFrameCalc
{
   /**
    * This is the number of partions in the 'other' frame.
    */
   int SIZE = 10;


   /**
    * These are the edge probabilities of the 'other' frame.
    */
   final static double p = 0.5;
   final static double q = 1.0 - p;


   public static double
   combProx(long n, long m)
   {
      return (Math.pow((n*Math.E)/m,m) / Math.sqrt(2.0*Math.PI*m));
   }


   /**
    * Main function. Execution commences here.
    */
   public static void
   main(String[] args)
         throws
      Exception
   {
      AntiFrameCalc g = new AntiFrameCalc();

      for (g.SIZE=10; g.SIZE<1001; g.SIZE++)
      {
         double x = Math.log(g.SIZE) / Math.log(1/q);
         double y = Math.log(x) / Math.log(1/q);
         int predictedSize = (int)Math.round(x-y);

         double max = 0;
         double expsum = 0;
         int index = -1;
         for (int m=predictedSize-2; m<predictedSize+2; m++)
         {
            double pDomGivenStable=0;
            for (int i=0; i<g.SIZE-(m+1); i++)
            {
               pDomGivenStable+=Math.pow(1.0 - Math.pow(q,m),i) * Combinatorics.combination(g.SIZE-(m+1),i) * Math.pow(0.5, g.SIZE-(m+1));
            }

            double pStable = 1.0/Math.pow(2,(m+1)*(m+1));
            double product = g.SIZE * Combinatorics.combination(g.SIZE-1,m) * pDomGivenStable * pStable;
            expsum += product;

            if (product > max)
            {
               max = product;
               index = m;
            }

         }
         System.out.println("[" + g.SIZE + "," + (x-y) + "," + expsum + "," + index + "]");

      }

   } /* End of main */

} /* End of AntiFrameCalc */
