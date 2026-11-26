/**
 * Using genetic algorithms for thesis....
 */
package com.corbalab.thesis;


import java.util.Random;


/**
 * Here I shall try and use some genetic algorithms to maximize a function.
 */
public class GeneticFrame
{
   /**
    * Farm of animals (BitVectors)
    */
   static class Farm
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
      Frame pattern = new Frame(SIZE);


      /**
       * The number of animals in the farm.
       */
      final int NUM_ANIMALS;


      /**
       * An array of animals.
       */
      BitVector[] animals = null;


      /**
       * Used for all random numbers in the program.
       */
      Random r = new Random();


      /**
       * Initializes a farm of animals.
       */
      public Farm(int size, int dim)
      {
         NUM_ANIMALS = size;
         animals = new BitVector[NUM_ANIMALS];

         for (int i=0; i<NUM_ANIMALS; i++)
         {
            animals[i] = new BitVector();

            for (int j=0; j<dim; j++)
            {
               if (r.nextDouble() <= 0.5)
                  animals[i].setBit(j);
            }
         }
      } /* End of constructor */


      /**
       * Mutates an animal in the farm  under a fittness function.
       */
      public void
      mutate(
            int dim,
            double a,
            double b)
      {
         int randomAnimal = r.nextInt(NUM_ANIMALS);
         int randomBit = r.nextInt(dim);

         double original = fitness(animals[randomAnimal],dim,a,b);
         animals[randomAnimal].toggleBit(randomBit);
         double mutated = fitness(animals[randomAnimal],dim,a,b);

         if (mutated < original)
         {
            animals[randomAnimal].toggleBit(randomBit);
         }
      } /* End of mutate */


      /**
       * Crosses two animals in the farm under a fittness function.
       */
      public void
      cross(
            int dim,
            double a,
            double b)
      {
         int mother = r.nextInt(NUM_ANIMALS);
         int father = r.nextInt(NUM_ANIMALS);
         while (mother == father)
            father = r.nextInt(NUM_ANIMALS);

         int cut = r.nextInt(dim-1) + 1;
         BitVector mask = new BitVector();
         for (int i=cut;i<dim;i++)
         {
            mask.setBit(i);
         }

         BitVector daughter = new BitVector((mask.toInteger() & animals[mother].toInteger()) | (~mask.toInteger() & animals[father].toInteger()));
         BitVector son = new BitVector((mask.toInteger() & animals[father].toInteger()) | (~mask.toInteger() & animals[mother].toInteger()));

         if (fitness(animals[mother],dim,a,b) < fitness(daughter,dim,a,b))
         {
            animals[mother] = daughter;
         }

         if (fitness(animals[father],dim,a,b) < fitness(son,dim,a,b))
         {
            animals[father] = son;
         }
      } /* End of cross*/


      /**
       * The specific function that has to be maximised.
       */
      public double f()
      {
         double exp = 1.0;

         for (int i=0; i<SIZE; i++)
         {
            for (int j=0; j<SIZE; j++)
            {
               exp *= ( (pattern.isEdge(i,j)) ? Math.pow(1.0-Math.pow(q,k[j]), k[i]) : Math.pow(q,k[i]*k[j]) );
            }
         }

         int m = n;
         for (int i=0; i<SIZE-1; i++)
         {
            exp *= Combinatorics.combination(m,(long)k[i]);
            m -= (int)k[i];
         }

         return exp;
      } /* End of f */


      /**
       * Maps {0,1,...,pow(2,dim)-1} linearly into [a,b].
       */
      public void toDomain(BitVector bv,int dim,double a,double b)
      {
         int value = bv.toInteger();
         int mask = 0xff;

         k[0] = value & mask;
         k[1] = (value >> 8) & mask;
         k[2] = (value >> 16) & mask;
         double sum = k[0] + k[1] + k[2];

         k[0] = Math.round(b*k[0]/sum);
         k[1] = Math.round(b*k[1]/sum);
         k[2] = Math.round(b) - k[0] - k[1];
      } /* End of toDomain */


      /**
       * Evaluates the fitness function for a bitvector by mapping the bitvector linearly
       * into the domain of the function ({0,1,...,pow(2,dim)-1} -> [a,b])
       */
      public double fitness(BitVector bv,int dim,double a,double b)
      {
         toDomain(bv,dim,a,b);
         return f();
      } /* End of fitness */

   } /* End of Farm */


   /**
    * Main function. Execution commences here.
    */
   public static void
   main(String[] args)
   {
      int NumAnimals=12;
      int Dim=24;
      double a=0.0;
      double b=100;

      Farm f =  new Farm(NumAnimals,Dim);
      f.n = 100;

      /**
       * START of creating a pattern ...
       */
      for (int k=0; k<f.SIZE; k++)
      {
         f.pattern.addEdge(0,k);
         f.pattern.addEdge(k,0);
      }

      int k=15;

      int bit = 1;
      for (int i=1; i<f.SIZE; i++)
      {
         for (int j=1; j<f.SIZE; j++)
         {
            if ((k & bit) == 0)
            {
               f.pattern.removeEdge(i,j);
            }
            else
            {
               f.pattern.addEdge(i,j);
            }
            bit <<= 1;
         }
      }

      f.pattern.show();
      /* END of pattern creation */

      for (int i=0;i<500;i++)
      {
         f.mutate(Dim,a,b);
         f.cross(Dim,a,b);
      }

      for (int i=0; i<NumAnimals; i++)
      {
         f.toDomain(f.animals[i],Dim,a,b);
         System.out.println("<Animal " + (i+1) + "> = [" +
                            Math.round(f.k[0]) + "][" + Math.round(f.k[1]) + "][" + Math.round(f.k[2]) + "]" + " -> " +
                            f.fitness(f.animals[i],Dim,a,b));
      }

   } /* End of main */

} /* End of GeneticFrame */
