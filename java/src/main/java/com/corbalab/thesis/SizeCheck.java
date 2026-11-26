/**
 * Thesis SizeCheck.java
 */
package com.corbalab.thesis;


/**
 * First tests for my thesis on Zero-One laws.
 */
public class SizeCheck
{
   /**
    * This is the number of partions in the 'other' frame.
    */
   final int SIZE = 3;


   /**
    * This the size of the 'other' frame.
    */
   int n;


   /**
    * These are the edge probabilities of the 'other' frame.
    */
   final double p = 0.5;
   final double q = 1.0 - p;


   /**
    * Hold the values of the integer partioning of n.
    */
   final double[] k = new double[SIZE];


   /**
    * This is the target frame of the intended p-morphism of the 'other' frame.
    */
   Frame f = new Frame(SIZE);


   /**
    * Accumulates the expectation ...
    */
   double sum;


   /**
    * Max contribution
    */
   double maxcontribution = 0.0;


   /**
    * Recursively partions an integer currentN into (last-first+1) different doubles.
    */
   public void
   partions(int currentN, int first, int last)
   {
      if (first == last)
      {
         k[first] = currentN;

         double helpsum = calculate();
         sum += helpsum;

         if (helpsum >= 2000000000.0)
         {
            for (int i=0; i<k.length; i++)
            {
               System.out.print("[" + k[i] + "] ");
            }
            System.out.println("= " + helpsum);

            if (helpsum > maxcontribution)
            {
               maxcontribution = helpsum;
               System.out.println("************************************************");
            }
         }
      }
      else
      {
         int length = last - first + 1;
         for (int i=1; i<=currentN-length+1; i++)
         {
            k[first] = i;
            partions(currentN-i,first+1, last);
         }
      }
   } /* End of partions */


   /**
    * Calucaltes the expected value of the number of f-partions in the current state.
    */
   public double
   calculate()
   {
      double exp = 1.0;

      for (int i=0; i<SIZE; i++)
      {
         for (int j=0; j<SIZE; j++)
         {
            exp *= ( (f.isEdge(i,j)) ? Math.pow(1.0-Math.pow(q,k[j]), k[i]) : Math.pow(q,k[i]*k[j]) );
         }
      }

      int m = n;
      for (int i=0; i<SIZE-1; i++)
      {
         exp *= Combinatorics.combination(m,(long)k[i]);
         m -= (int)k[i];
      }

      return exp;
   } /* End of calculate */


   /**
    * Main function. Execution commences here.
    */
   public static void
   main(String[] args)
   {
      SizeCheck g = new SizeCheck();

      for (int k=0; k<g.SIZE; k++)
      {
         g.f.addEdge(0,k);
         g.f.addEdge(k,0);
      }

      int k=14;

      int bit = 1;
      for (int i=1; i<g.SIZE; i++)
      {
         for (int j=1; j<g.SIZE; j++)
         {
            if ((k & bit) == 0)
            {
               g.f.removeEdge(i,j);
            }
            else
            {
               g.f.addEdge(i,j);
            }
            bit <<= 1;
         }
      }

      g.f.show();
      g.n = 100;
      g.sum = 0.0;
      g.partions(g.n, 0, g.k.length-1);
      System.out.println("(n = " + g.n + ") = " + Math.round(g.sum));
      System.out.println("Max: " + (int)g.maxcontribution);

   } /* End of main */

} /* End of SizeCheck */
