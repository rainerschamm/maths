/**
 * Thesis MorphismFrame.java
 */
package com.corbalab.thesis;


/**
 * First tests for my thesis on Zero-One laws.
 */
public class MorphismFrame
{


   /**
    * Expexted number of double kernels of size n.
    */
   public static void
   doubleKernelEstimation()
   {
      double p = 0.5;
      double q = 1.0 - p;

      for (int n=5; n<10; n++)
      {
         double expectationsum = 0.0;
         for (int m=2; m<n; m++)
         {
            double probsum = 0.0;
            for (int k=0;k<=m; k++)
            {
               probsum += Combinatorics.combination(m,k)*Math.pow(q,m*m)*Math.pow(1.0-Math.pow(q,k),n-m)*Math.pow(1.0-Math.pow(q,m-k),n-m);
            }
            expectationsum += Combinatorics.combination(n, m) * probsum;
         }

         System.out.println("("+ n + ") = " + Math.round(expectationsum));
      }
   } /* End of doubleKernelEstimation */


   /**
    * Main function. Execution commences here.
    */
   public static void
   main(String[] args)
   {
      int SIZE = 3;
      double p = 0.5;
      double q = 1.0 - p;

      double[] k = new double[SIZE];
      Frame f = new Frame(SIZE);


      // Start of endless loop
      while (true)
      {
         f.randomize(0.5);
         f.show();

         for (int n=6; n<20; n++)
         {
            double sum = 0.0;
            for (int x=1;x<=n-2; x++)
            {
               for (int y=1; y<=n-x-1; y++)
               {
                  int z = n-x-y;
                  k[0] = x;
                  k[1] = y;
                  k[2] = z;

                  double probability = 1.0;
                  for (int i=0; i<SIZE; i++)
                  {
                     for (int j=0; j<SIZE; j++)
                     {
                        probability *= ( (f.isEdge(i,j)) ? Math.pow(1.0-Math.pow(q,k[j]), k[i]) : Math.pow(q,k[i]*k[j]) );
                     }
                  }
                  sum += Combinatorics.combination(n,(long)k[0]) * Combinatorics.combination(n-(long)k[0],(long)k[1]) * probability;
               }
            }
            System.out.println("(n = " + n + ") = " + Math.round(sum));
         }

         break;

      } /* End of endless loop */

   } /* End of main */

} /* End of MorphismFrame */


//            if (Math.round(sum) >= 1.0)
//               System.exit(0);


// System.out.print((f.isEdge(i,j)) ? " * pow((1-pow(q,k" + j + "),k" + i +")":" * pow(q,k" + i +"*k" + j + ")");
// System.out.println("(" + x +"," + y + "," + z + ")");
