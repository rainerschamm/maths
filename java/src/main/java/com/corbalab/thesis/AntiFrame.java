/**
 * Thesis AntiFrame.java
 */
package com.corbalab.thesis;


/**
 * First tests for my thesis on Zero-One laws.
 */
public class AntiFrame
{
   /**
    * This is the number of partions in the 'other' frame.
    */
   final int SIZE = 20;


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
      for (int k=1; k<n+1; k++)
      {
         if ( f.isEdge(i,k) )
         {
            return false;
         }
      }

      return true;
   }


   public boolean
   isDominating(long n)
   {
      // Find all states accesible from 0
      for (int i=0;i<SIZE;i++)
      {
         if (f.isEdge(0,i))
         {
            if ( failsFor(n,i) )
            {
               return false;
            }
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
      AntiFrame g = new AntiFrame();

      System.out.println("Size of frame:" + g.SIZE);
      for (int m=1; m<4; m++)
      {

         int sum = 0;
         for (int i=0; i<10000; i++)
         {
            g.f.randomize(p);
            for (int j=0;j<m+1;j++)
            {
               for (int k=0;k<m+1;k++)
               {
                  g.f.removeEdge(j,k);
               }
            }

            if (g.isDominating(m))
               sum++;
         }

         double pDomGivenStable = (double)sum/10000;
         double pStable = 1.0/Math.pow(2,(m+1)*(m+1));
         double product = g.SIZE * Combinatorics.combination(g.SIZE-1,m) * pDomGivenStable * pStable;
         System.out.println("<" + m + "," + product + ">");
      }

   } /* End of main */

} /* End of AntiFrame */
