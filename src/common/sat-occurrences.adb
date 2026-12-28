--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file contains the body of package SAT.Occurrences.                    --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

package body SAT.Occurrences
  with SPARK_Mode
is

   -- --------------------------------------------------------------------------

   procedure Lemma_Multiplicity_Zero
     (C    : Clause_Type;
      L    : Literal_Type;
      Upto : Natural)
   is
   begin
      if Upto > 0 then
         Lemma_Multiplicity_Zero (C, L, Upto - 1);
      end if;
   end Lemma_Multiplicity_Zero;

   -- --------------------------------------------------------------------------

   procedure Lemma_Multiplicity_Equal
     (C, D : Clause_Type;
      L    : Literal_Type;
      Upto : Natural)
   is
   begin
      if Upto > 0 then
         Lemma_Multiplicity_Equal (C, D, L, Upto - 1);
      end if;
   end Lemma_Multiplicity_Equal;

   -- --------------------------------------------------------------------------

   procedure Lemma_Zero
     (F    : Formula_Type;
      S    : Selection_Type;
      L    : Literal_Type;
      Upto : Natural)
   is
   begin
      if Upto > 0 then
         Lemma_Zero (F, S, L, Upto - 1);

         declare
            D : constant Clause_Type := Clause_Vector.Get (F, Upto);
         begin
            Lemma_Multiplicity_Zero (D, L, D'Length);
            pragma Assert ((Multiplicity (D, L) = 0) = (not Appears (D, L)));
            Lemma_Multiplicity_Equal (D, Clause_Vector.Get (F, Upto), L, D'Length);
         end;
      end if;
   end Lemma_Zero;

   -- --------------------------------------------------------------------------

   procedure Lemma_Equal
     (F, G : Formula_Type;
      S, T : Selection_Type;
      L    : Literal_Type;
      Upto : Natural)
   is
   begin
      if Upto > 0 then
         Lemma_Equal (F, G, S, T, L, Upto - 1);
         Lemma_Multiplicity_Equal
           (Clause_Vector.Get (F, Upto), Clause_Vector.Get (G, Upto), L,
            Clause_Vector.Get (F, Upto)'Length);
      end if;
   end Lemma_Equal;

   -- --------------------------------------------------------------------------

   procedure Lemma_Select
     (F    : Formula_Type;
      S, T : Selection_Type;
      P    : Positive;
      L    : Literal_Type;
      Upto : Natural)
   is
   begin
      if P = Upto then
         Lemma_Equal (F, F, S, T, L, Upto - 1);
      else
         Lemma_Select (F, S, T, P, L, Upto - 1);
      end if;
   end Lemma_Select;

   -- --------------------------------------------------------------------------

   procedure Lemma_Remove
     (F, G : Formula_Type;
      P    : Positive;
      L    : Literal_Type;
      Upto : Natural)
   is
   begin
      if P = Upto then
         Lemma_Equal (F, G, Everything, Everything, L, Upto - 1);
      else
         Lemma_Remove (F, G, P, L, Upto - 1);
         Lemma_Multiplicity_Equal
           (Clause_Vector.Get (F, Upto), Clause_Vector.Get (G, Upto - 1), L,
            Clause_Vector.Get (F, Upto)'Length);
      end if;
   end Lemma_Remove;

   -- --------------------------------------------------------------------------

   procedure Lemma_Nothing
     (A : Count_Array;
      F : Formula_Type;
      S : Selection_Type)
   is
   begin
      for L in A'Range
      loop
         if L in Literal_Type then
            Lemma_Zero (F, S, L, Clause_Vector.Last (F));
         end if;

         pragma Loop_Invariant
           (for all K in A'First .. L =>
              (if K in Literal_Type then To_Big_Integer (A (K)) >= Total (F, S, K)));
      end loop;
   end Lemma_Nothing;

   -- --------------------------------------------------------------------------

   procedure Lemma_One_More
     (A, B : Count_Array;
      F    : Formula_Type;
      S, T : Selection_Type;
      P    : Positive;
      C    : Clause_Type)
   is
   begin
      for L in A'Range
      loop
         if L in Literal_Type then
            Lemma_Select (F, S, T, P, L, Clause_Vector.Last (F));
            Lemma_Multiplicity_Equal (C, Clause_Vector.Get (F, P), L, C'Length);
         end if;

         pragma Loop_Invariant
           (for all K in A'First .. L =>
              (if K in Literal_Type then To_Big_Integer (B (K)) >= Total (F, T, K)));
      end loop;
   end Lemma_One_More;

   -- --------------------------------------------------------------------------

   procedure Lemma_Everything
     (A : Count_Array;
      F : Formula_Type;
      S : Selection_Type)
   is
   begin
      for L in A'Range
      loop
         if L in Literal_Type then
            Lemma_Equal (F, F, S, Everything, L, Clause_Vector.Last (F));
         end if;

         pragma Loop_Invariant
           (for all K in A'First .. L =>
              (if K in Literal_Type then To_Big_Integer (A (K)) >= Total (F, Everything, K)));
      end loop;
   end Lemma_Everything;

   -- --------------------------------------------------------------------------

   procedure Lemma_Covers_Equal
     (A          : Count_Array;
      Max_Length : Natural;
      F, G       : Formula_Type)
   is
   begin
      for L in A'Range
      loop
         if L in Literal_Type then
            Lemma_Equal (F, G, Everything, Everything, L, Clause_Vector.Last (F));
         end if;

         pragma Loop_Invariant
           (for all K in A'First .. L =>
              (if K in Literal_Type then Total (F, Everything, K) = Total (G, Everything, K)));
      end loop;
   end Lemma_Covers_Equal;

   -- --------------------------------------------------------------------------

   procedure Lemma_Covers_Add
     (A, B       : Count_Array;
      Max_Length : Natural;
      New_Length : Natural;
      F          : Formula_Type;
      C          : Clause_Type)
   is
      G : constant Formula_Type := F.Add (C);
      N : constant Natural := Clause_Vector.Last (F);
   begin
      pragma Assert (Clause_Vector.Last (G) = N + 1);
      pragma Assert (Clause_Vector.Get (G, N + 1) = C);
      pragma Assert (for all I in 1 .. N => Clause_Vector.Get (G, I) = Clause_Vector.Get (F, I));

      for L in A'Range
      loop
         if L in Literal_Type then
            Lemma_Equal (F, G, Everything, Everything, L, N);
            Lemma_Multiplicity_Equal (Clause_Vector.Get (G, N + 1), C, L, C'Length);
            pragma Assert
              (Total (G, Everything, L) =
                   Total (F, Everything, L) + To_Big_Integer (Multiplicity (C, L)));
         end if;

         pragma Loop_Invariant
           (for all K in A'First .. L =>
              (if K in Literal_Type then To_Big_Integer (B (K)) >= Total (G, Everything, K)));
      end loop;
   end Lemma_Covers_Add;

   -- --------------------------------------------------------------------------

   procedure Lemma_Covers_Remove
     (A, B       : Count_Array;
      Max_Length : Natural;
      F          : Formula_Type;
      P          : Positive;
      C          : Clause_Type)
   is
      G : constant Formula_Type := Clause_Vector.Remove (F, P);
      N : constant Natural := Clause_Vector.Last (F);
   begin
      pragma Assert (Clause_Vector.Last (G) = N - 1);
      pragma Assert (for all I in 1 .. P - 1 => Clause_Vector.Get (F, I) = Clause_Vector.Get (G, I));
      pragma Assert (for all I in P .. N - 1 => Clause_Vector.Get (F, I + 1) = Clause_Vector.Get (G, I));

      for L in A'Range
      loop
         if L in Literal_Type then
            Lemma_Remove (F, G, P, L, N);
            Lemma_Multiplicity_Equal (C, Clause_Vector.Get (F, P), L, C'Length);
         end if;

         pragma Loop_Invariant
           (for all K in A'First .. L =>
              (if K in Literal_Type then To_Big_Integer (B (K)) >= Total (G, Everything, K)));
      end loop;
   end Lemma_Covers_Remove;

   -- --------------------------------------------------------------------------

   procedure Lemma_Covers_Grow
     (A, B       : Count_Array;
      Max_Length : Natural;
      F          : Formula_Type)
   is
   begin
      for L in B'Range
      loop
         if L in Literal_Type and then L not in A'Range then
            pragma Assert
              (for all I in 1 .. Clause_Vector.Last (F) =>
                   not Appears (Clause_Vector.Get (F, I), L));
            Lemma_Zero (F, Everything, L, Clause_Vector.Last (F));
            pragma Assert (Total (F, Everything, L) = 0);
         end if;

         pragma Loop_Invariant
           (for all K in B'First .. L =>
              (if K in Literal_Type then To_Big_Integer (B (K)) >= Total (F, Everything, K)));
      end loop;
   end Lemma_Covers_Grow;

   -- --------------------------------------------------------------------------

   function Count (C : Clause_Type; L : Literal_Type) return Natural
   is
      Result : Natural := 0;
   begin
      for I in C'Range
      loop
         if C (I) = L then
            Result := Result + 1;
         end if;

         pragma Loop_Invariant (Result = Multiplicity (C, L, I + 1));
         pragma Loop_Invariant (Result <= I + 1);
      end loop;

      Lemma_Multiplicity_Zero (C, L, C'Length);
      return Result;
   end Count;

   -- --------------------------------------------------------------------------

   procedure Add_Literals
     (A       : in out Count_Array;
      C       : in     Clause_Type;
      Success :    out Boolean)
   is
   begin
      for I in C'Range
      loop
         if A (C (I)) = Natural'Last then
            Success := False;
            return;
         end if;

         A (C (I)) := A (C (I)) + 1;

         pragma Loop_Invariant
           (for all L in A'Range =>
              (if L in Literal_Type then
                    A (L) = A'Loop_Entry (L) + Multiplicity (C, L, I + 1)));
      end loop;

      Success := True;
   end Add_Literals;

   -- --------------------------------------------------------------------------

   procedure Subtract_Literals
     (A       : in out Count_Array;
      C       : in     Clause_Type;
      Success :    out Boolean)
   is
   begin
      for I in C'Range
      loop
         if A (C (I)) = 0 then
            Success := False;
            return;
         end if;

         A (C (I)) := A (C (I)) - 1;

         pragma Loop_Invariant
           (for all L in A'Range =>
              (if L in Literal_Type then
                    A (L) = A'Loop_Entry (L) - Multiplicity (C, L, I + 1)));
      end loop;

      Success := True;
   end Subtract_Literals;

end SAT.Occurrences;
