/**
 * Using genetic algorithms for thesis....
 */
package com.corbalab.thesis;


import java.util.Random;


/**
 * Here I shall try and use some genetic algorithms to maximize a function.
 */
public class GeneticDGraph
{
   /**
    * Farm of animals (BitVectors)
    */
   static class Farm
   {
      final int NUM_ANIMALS;
      BitVector[] animals = null;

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
      public static double f(double x)
      {
         long n = 50;
         long m = Math.round(x);
         double p = 0.5;
         double q = 1.0 - p;

         double probabilityOfkernel = Math.pow(q, m*(m-1)) * Math.pow(1.0 - Math.pow(q,m), n-m);
         double expectation = Combinatorics.combination(n, m) * probabilityOfkernel;

         return expectation;
      } /* End of f */


      /**
       * Maps {0,1,...,pow(2,dim)-1} linearly into [a,b].
       */
      public static double toDomain(BitVector bv,int dim,double a,double b)
      {
         double max=Math.pow(2.0,dim)-1.0;
         return a + (bv.toDouble()*(b-a))/max;
      } /* End of toDomain */


      /**
       * Evaluates the fitness function for a bitvector by mapping the bitvector linearly
       * into the domain of the function ({0,1,...,pow(2,dim)-1} -> [a,b])
       */
      public static double fitness(BitVector bv,int dim,double a,double b)
      {
         return f(toDomain(bv,dim,a,b));
      } /* End of fitness */

   } /* End of Farm */


   /**
    * Main function. Execution commences here.
    */
   public static void
   main(String[] args)
   {
      int NumAnimals=24;
      int Dim=8;
      double a=0.0;
      double b=50.0;

      Farm f =  new Farm(NumAnimals,Dim);

      for (int i=0;i<500;i++)
      {
         f.mutate(Dim,a,b);
         f.cross(Dim,a,b);
      }

      for (int i=0; i<NumAnimals; i++)
      {
         System.out.println("<Animal " + (i+1) + "> = [" +
                            Math.round(f.animals[i].toDouble()) + " or " +
                            Math.round(Farm.toDomain(f.animals[i],Dim,a,b)) + "] -> " +
                            Math.round(Farm.fitness(f.animals[i],Dim,a,b)));
      }
   } /* End of main */

} /* End of GeneticDGraph */
