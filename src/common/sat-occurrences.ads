--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file contains the counting of literal occurrences in a formula. The   --
-- number of occurrences of a literal L is the sum over all clauses of the    --
-- number of positions with L. A clause in which L is repeated counts more    --
-- than once, hence no clause has to be searched for repeated literals.       --
--                                                                            --
-- A RAT check uses this as follows: if the clauses named in the proof        --
-- contain together as many occurrences of L as the whole formula, then no    --
-- other clause contains L (Lemma_Zero).                                      --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

with SPARK.Big_Integers; use SPARK.Big_Integers;

package SAT.Occurrences
  with SPARK_Mode, Always_Terminates
is
   use type Formula_Type;

   type Count_Array is array (Integer range <>) of Natural;

   -- The number of positions below Upto with the literal L
   function Multiplicity
     (C    : Clause_Type;
      L    : Literal_Type;
      Upto : Natural) return Natural
   is (if Upto = 0 then 0
       else Multiplicity (C, L, Upto - 1) + (if C (Upto - 1) = L then 1 else 0))
     with
       Ghost,
       Pre  => Upto <= C'Length,
       Post => Multiplicity'Result <= Upto,
       Subprogram_Variant => (Decreases => Upto);

   function Multiplicity (C : Clause_Type; L : Literal_Type) return Natural
   is (Multiplicity (C, L, C'Length))
     with Ghost;

   procedure Lemma_Multiplicity_Zero
     (C    : Clause_Type;
      L    : Literal_Type;
      Upto : Natural)
     with
       Ghost,
       Global => null,
       Pre  => Upto <= C'Length,
       Post => (Multiplicity (C, L, Upto) = 0) = (for all I in 0 .. Upto - 1 => C (I) /= L),
       Subprogram_Variant => (Decreases => Upto);

   procedure Lemma_Multiplicity_Equal
     (C, D : Clause_Type;
      L    : Literal_Type;
      Upto : Natural)
     with
       Ghost,
       Global => null,
       Pre  => C = D and then Upto <= C'Length,
       Post => Multiplicity (C, L, Upto) = Multiplicity (D, L, Upto),
       Subprogram_Variant => (Decreases => Upto);

   -- A selection of clauses by their position in the formula
   type Selection_Type is array (Positive) of Boolean with Ghost;

   Everything : constant Selection_Type := (others => True) with Ghost;

   -- The number of occurrences in the selected clauses up to the position Upto
   function Total
     (F    : Formula_Type;
      S    : Selection_Type;
      L    : Literal_Type;
      Upto : Natural) return Big_Natural
   is (if Upto = 0 then To_Big_Integer (0)
       else Total (F, S, L, Upto - 1) +
           (if S (Upto) then To_Big_Integer (Multiplicity (Clause_Vector.Get (F, Upto), L))
            else To_Big_Integer (0)))
     with
       Ghost,
       Pre  => Upto <= Clause_Vector.Last (F),
       Subprogram_Variant => (Decreases => Upto);

   function Total
     (F : Formula_Type;
      S : Selection_Type;
      L : Literal_Type) return Big_Natural
   is (Total (F, S, L, Clause_Vector.Last (F)))
     with Ghost;

   -- No occurrence in the selected clauses: none of them contains the literal
   procedure Lemma_Zero
     (F    : Formula_Type;
      S    : Selection_Type;
      L    : Literal_Type;
      Upto : Natural)
     with
       Ghost,
       Global => null,
       Pre  => Upto <= Clause_Vector.Last (F),
       Post => (Total (F, S, L, Upto) = 0) =
               (for all I in 1 .. Upto =>
                  (if S (I) then not Appears (Clause_Vector.Get (F, I), L))),
       Subprogram_Variant => (Decreases => Upto);

   -- The total depends only on the clauses and on the selection up to Upto
   procedure Lemma_Equal
     (F, G : Formula_Type;
      S, T : Selection_Type;
      L    : Literal_Type;
      Upto : Natural)
     with
       Ghost,
       Global => null,
       Pre  => Upto <= Clause_Vector.Last (F) and then
               Upto <= Clause_Vector.Last (G) and then
               (for all I in 1 .. Upto =>
                  Clause_Vector.Get (F, I) = Clause_Vector.Get (G, I) and then S (I) = T (I)),
       Post => Total (F, S, L, Upto) = Total (G, T, L, Upto),
       Subprogram_Variant => (Decreases => Upto);

   -- T selects the clause P in addition to S
   procedure Lemma_Select
     (F    : Formula_Type;
      S, T : Selection_Type;
      P    : Positive;
      L    : Literal_Type;
      Upto : Natural)
     with
       Ghost,
       Global => null,
       Pre  => Upto <= Clause_Vector.Last (F) and then
               P <= Upto and then
               not S (P) and then T (P) and then
               (for all I in 1 .. Upto => (if I /= P then S (I) = T (I))),
       Post => Total (F, T, L, Upto) =
               Total (F, S, L, Upto) + To_Big_Integer (Multiplicity (Clause_Vector.Get (F, P), L)),
       Subprogram_Variant => (Decreases => Upto);

   -- Removal of the clause P moves all later clauses by one position
   procedure Lemma_Remove
     (F, G : Formula_Type;
      P    : Positive;
      L    : Literal_Type;
      Upto : Natural)
     with
       Ghost,
       Global => null,
       Pre  => Upto <= Clause_Vector.Last (F) and then
               P <= Upto and then
               Upto - 1 <= Clause_Vector.Last (G) and then
               (for all I in 1 .. P - 1 => Clause_Vector.Get (F, I) = Clause_Vector.Get (G, I)) and then
               (for all I in P .. Upto - 1 => Clause_Vector.Get (F, I + 1) = Clause_Vector.Get (G, I)),
       Post => Total (F, Everything, L, Upto) =
               Total (G, Everything, L, Upto - 1) + To_Big_Integer (Multiplicity (Clause_Vector.Get (F, P), L)),
       Subprogram_Variant => (Decreases => Upto);

   -- A has for every literal at least the number of selected occurrences
   function At_Least_Total
     (A : Count_Array;
      F : Formula_Type;
      S : Selection_Type) return Boolean
   is (for all L in A'Range =>
         (if L in Literal_Type then To_Big_Integer (A (L)) >= Total (F, S, L)))
     with Ghost;

   procedure Lemma_Nothing
     (A : Count_Array;
      F : Formula_Type;
      S : Selection_Type)
     with
       Ghost,
       Global => null,
       Pre  => (for all I in 1 .. Clause_Vector.Last (F) => not S (I)),
       Post => At_Least_Total (A, F, S);

   -- T selects the clause C at the position P in addition to S
   procedure Lemma_One_More
     (A, B : Count_Array;
      F    : Formula_Type;
      S, T : Selection_Type;
      P    : Positive;
      C    : Clause_Type)
     with
       Ghost,
       Global => null,
       Pre  => At_Least_Total (A, F, S) and then
               P <= Clause_Vector.Last (F) and then
               C = Clause_Vector.Get (F, P) and then
               not S (P) and then T (P) and then
               (for all I in 1 .. Clause_Vector.Last (F) => (if I /= P then S (I) = T (I))) and then
               B'First = A'First and then B'Last = A'Last and then
               (for all L in A'Range =>
                  (if L in Literal_Type then B (L) = A (L) + Multiplicity (C, L))),
       Post => At_Least_Total (B, F, T);

   procedure Lemma_Everything
     (A : Count_Array;
      F : Formula_Type;
      S : Selection_Type)
     with
       Ghost,
       Global => null,
       Pre  => At_Least_Total (A, F, S) and then
               (for all I in 1 .. Clause_Vector.Last (F) => S (I)),
       Post => At_Least_Total (A, F, Everything);

   -- The lengths of all clauses are bounded by Max_Length and their literals
   -- by Max_Var; A has for every literal at least the number of occurrences
   function Covers
     (A          : Count_Array;
      Max_Length : Natural;
      F          : Formula_Type) return Boolean
   is (A'Last >= 0 and then
       A'First = -A'Last and then
       Max_Length <= 2 ** 16 and then
       (for all I in 1 .. Clause_Vector.Last (F) =>
          Clause_Vector.Get (F, I)'Length <= Max_Length and then
          (for all L of Clause_Vector.Get (F, I) => L in A'Range)) and then
       At_Least_Total (A, F, Everything))
     with Ghost;

   procedure Lemma_Covers_Equal
     (A          : Count_Array;
      Max_Length : Natural;
      F, G       : Formula_Type)
     with
       Ghost,
       Global => null,
       Pre  => F = G and then Covers (A, Max_Length, F),
       Post => Covers (A, Max_Length, G);

   -- The executable part

   function Count (C : Clause_Type; L : Literal_Type) return Natural
     with
       Global => null,
       Post => Count'Result = Multiplicity (C, L) and then
               (Count'Result = 0) = (not Appears (C, L));

   -- Success = False only if a number does not fit
   procedure Add_Literals
     (A       : in out Count_Array;
      C       : in     Clause_Type;
      Success :    out Boolean)
     with
       Global => null,
       Pre  => (for all L of C => L in A'Range),
       Post => (if Success then
                  (for all L in A'Range =>
                     (if L in Literal_Type then A (L) = A'Old (L) + Multiplicity (C, L))));

   procedure Subtract_Literals
     (A       : in out Count_Array;
      C       : in     Clause_Type;
      Success :    out Boolean)
     with
       Global => null,
       Pre  => (for all L of C => L in A'Range),
       Post => (if Success then
                  (for all L in A'Range =>
                     (if L in Literal_Type then A (L) = A'Old (L) - Multiplicity (C, L))));

   -- The clause C becomes the last one
   procedure Lemma_Covers_Add
     (A, B       : Count_Array;
      Max_Length : Natural;
      New_Length : Natural;
      F          : Formula_Type;
      C          : Clause_Type)
     with
       Ghost,
       Global => null,
       Pre  => Covers (A, Max_Length, F) and then
               Clause_Vector.Last (F) < Positive'Last and then
               B'First = A'First and then B'Last = A'Last and then
               New_Length in Max_Length .. 2 ** 16 and then
               C'Length <= New_Length and then
               (for all L of C => L in A'Range) and then
               (for all L in A'Range =>
                  (if L in Literal_Type then B (L) = A (L) + Multiplicity (C, L))),
       Post => Covers (B, New_Length, F.Add (C));

   -- The clause C with the position P is removed
   procedure Lemma_Covers_Remove
     (A, B       : Count_Array;
      Max_Length : Natural;
      F          : Formula_Type;
      P          : Positive;
      C          : Clause_Type)
     with
       Ghost,
       Global => null,
       Pre  => Covers (A, Max_Length, F) and then
               P <= Clause_Vector.Last (F) and then
               C = Clause_Vector.Get (F, P) and then
               B'First = A'First and then B'Last = A'Last and then
               (for all L in A'Range =>
                  (if L in Literal_Type then B (L) = A (L) - Multiplicity (C, L))),
       Post => Covers (B, Max_Length, Clause_Vector.Remove (F, P));

   -- More variables: a new literal does not occur
   procedure Lemma_Covers_Grow
     (A, B       : Count_Array;
      Max_Length : Natural;
      F          : Formula_Type)
     with
       Ghost,
       Global => null,
       Pre  => Covers (A, Max_Length, F) and then
               B'Last >= A'Last and then B'First = -B'Last and then
               (for all L in A'Range => B (L) = A (L)),
       Post => Covers (B, Max_Length, F);

end SAT.Occurrences;
