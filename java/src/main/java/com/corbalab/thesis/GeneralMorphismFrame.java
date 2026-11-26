/**
 * Thesis GeneralMorphismFrame.java
 */
package com.corbalab.thesis;


/**
 * First tests for my thesis on Zero-One laws.
 */
public class GeneralMorphismFrame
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
    * Recursively partions an integer currentN into (last-first+1) different doubles.
    */
   public void
   partions(int currentN, int first, int last)
   {
      if (first == last)
      {
         k[first] = currentN;
         sum += calculate();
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
    *
    * Optional arguments: [n] [firstPattern] [lastPattern]. The defaults (1000 6 6) are the
    * values left in the original source; the thesis appendix version used n = 50 and
    * patterns 0 to 15, i.e. "50 0 15".
    */
   public static void
   main(String[] args)
   {
      GeneralMorphismFrame g = new GeneralMorphismFrame();

      int n = (args.length > 0) ? Integer.parseInt(args[0]) : 1000;
      int firstPattern = (args.length > 1) ? Integer.parseInt(args[1]) : 6;
      int lastPattern = (args.length > 2) ? Integer.parseInt(args[2]) : firstPattern;

      for (int k=0; k<g.SIZE; k++)
      {
         g.f.addEdge(0,k);
         g.f.addEdge(k,0);
      }

      for (int k=firstPattern; k<=lastPattern; k++)
      {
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
         g.n = n;
         g.sum = 0.0;
         g.partions(g.n, 0, g.k.length-1);
         System.out.println("(n = " + g.n + ") = " + Math.round(g.sum));

      }
   } /* End of main */

} /* End of GeneralMorphismFrame */
