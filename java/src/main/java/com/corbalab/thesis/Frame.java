/**
 * Thesis Frame.java
 */
package com.corbalab.thesis;


import java.util.Random;


/**
 * Defines a di-graph with possible loops (Frame).
 */
public class Frame
{
   private boolean[][] matrix;
   private final int SIZE;
   private Random r = new Random();


   /**
    * Constructor builds an empty frame.
    */
   public Frame(int n)
   {
      SIZE = n;
      matrix = new boolean[SIZE][SIZE];

      for (int i=0; i<SIZE; i++)
         for (int j=0; j<SIZE; j++)
            matrix[i][j] = false;
   } /* End of constructor */


   /**
    * Add an edge between vertex i and j.
    */
   public void
   addEdge(
         int i,
         int j)
   {
      matrix[i][j] = true;
   } /* End of addEdge */


   /**
    * Remove an edge between vertex i and j.
    */
   public void
   removeEdge(
         int i,
         int j)
   {
      matrix[i][j] = false;
   } /* End of removeEdge */


   /**
    * Returns true if there is an edge between vertex i and j.
    */
   public boolean
   isEdge(
         int i,
         int j)
   {
      return matrix[i][j];
   } /* End of isEdge */


   /**
    * Prints the frame in its matrix form.
    */
   public void
   show()
   {
      for (int i=0; i<SIZE; i++)
      {
         for (int j=0; j<SIZE; j++)
         {
            System.out.print((matrix[i][j]) ? " 1":" 0");
         }
         System.out.println("");
      }
   } /* End of show */


   /**
    * Create a random frame.
    */
   public void
   randomize(double p)
   {
      for (int i=0; i<SIZE; i++)
         for (int j=0; j<SIZE; j++)
            matrix[i][j] = (r.nextDouble() <= p) ? true:false;
   } /* End of randomize */


   /**
    * Main function. Execution commences here.
    */
   public static void
   main(
         String[] args)
   {
      // Parameters of random frame
      int n = 3;

      Frame f = new Frame(n);
      f.randomize(0.5);
      f.show();

   } /* End of main */

} /* End of Frame */
