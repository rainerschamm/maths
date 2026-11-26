/**
 * Thesis AntiDiGraph.java
 */
package com.corbalab.thesis;


/**
 * First tests for my thesis on Zero-One laws.
 */
public class AntiDiGraph
{
   /**
    * This is the number of partions in the 'other' frame.
    */
   final int SIZE = 100;


   /**
    * These are the edge probabilities of the 'other' frame.
    */
   final static double p = 0.5;
   final static double q = 1.0 - p;


   /**
    * This is the target frame of the intended p-morphism of the 'other' frame.
    */
   Frame f = new Frame(SIZE);


   public boolean
   isStable(long n)
   {
      for (int i=0;i<n+1;i++)
      {
         for (int j=0;j<n+1;j++)
         {
            if ( f.isEdge(i,j) )
               return false;
         }
      }
      return true;
   }


   public boolean
   failsFor(long n,int i)
   {
      for (int k=0; k<n; k++)
      {
//         System.out.println("Checking: <" + i + "," + k + ">");
         if ( f.isEdge(i,k) )
         {
            return false;
         }
      }

      return true;
   }


   public boolean
   isDominating(int n)
   {
      for (int i=n;i<SIZE;i++)
      {
         if ( failsFor(n,i) )
         {
            return false;
         }
      }
      return true;
   }


   /**
    * Main function. Execution commences here.
    */
   public static void
   main(String[] args)
   {
      AntiDiGraph g = new AntiDiGraph();

      for (int sizeOfU=1; sizeOfU<8; sizeOfU++)
      {

         int sum = 0;
         for (int i=0; i<100000; i++)
         {
            g.f.randomize(p);
            for (int k=0;k<g.SIZE; k++)
            {
               g.f.removeEdge(k,k);
            }
            for (int k=0;k<sizeOfU;k++)
            {
               for (int j=0;j<sizeOfU;j++)
               {
                  g.f.removeEdge(k,j);
               }
            }

            if (g.isDominating( sizeOfU )) // g.isDominating( sizeOfU )
               sum++;
         }

         double pdomgivenstable = (double)sum/100000;
         double pstable = 1.0/Math.pow(2,(sizeOfU)*(sizeOfU));
         double product = (pdomgivenstable * pstable);
         System.out.println("Prob kernel2: " + product + " for size:" + sizeOfU);
      }

      double x = Math.log(g.SIZE) / Math.log(1/q);
      double y = Math.log(x) / Math.log(1/q);
      int m = (int)Math.ceil(x-y);
      System.out.println("Expect: " + m);

   } /* End of main */

} /* End of AntiDiGraph */
