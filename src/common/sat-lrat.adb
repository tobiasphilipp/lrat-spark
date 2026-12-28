--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file contains the body of package SAT.LRAT.                           --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

with Ada.Text_IO;
with Ada.Unchecked_Deallocation;

with SAT.Unit_Reduct;
with SAT.Weak_Resolution;
with SAT.Strong_RAT;
with SAT.Parsing;
with SAT.Proof_Reading;

with Literal_Vectors;

with Formula_Input;

with SPARK.Cut_Operations; use SPARK.Cut_Operations;

package body SAT.LRAT
  with SPARK_Mode
is

   procedure Free_Assignment is new Ada.Unchecked_Deallocation
     (Object => Integer_Array, Name => Integer_Array_Ptr);

   procedure Free_Container is new Ada.Unchecked_Deallocation
     (Object => Container_Type, Name => Container_Access_Type);

   procedure Free_Counts is new Ada.Unchecked_Deallocation
     (Object => Occurrences.Count_Array, Name => Count_Array_Ptr);

   -- --------------------------------------------------------------------------

   procedure Init
     (Number_Clauses : in Extended_Index_Type;
      Number_Variables : in Natural;
      Result : out Operation_Result_Type)
   is

   begin
      -- There is one formula per run: a second call would lose the first storage
      if Container /= null or else False_Assignment /= null or else Trail /= null then
         Result := Crash;
         return;
      end if;

      Container := new Container_Type'([for I in 1 .. Number_Clauses => Entry_Type'(Deleted => False, Clause => null)]);

      False_Assignment := new Integer_Array'([for I in -Number_Variables .. Number_Variables => 0]);

      Trail := new Integer_Array'([for I in 1 .. Number_Variables => 0]);

      if
        Container /= null and
        False_Assignment /= null and
        Trail /= null and
        Number_Clauses > 0
      then
         Next_Id := Container'First;
         Working_Formula := Empty_Formula;
         Max_Clause_Id := Number_Clauses;
         Num_Vars := Number_Variables;

         Map_WFC := (others => 0);
         Map_CWF := (others => 0);

         pragma Assert (Correspondance);

         Result := Successful;
      else
         Result := Crash;
      end if;
   end Init;

   -- --------------------------------------------------------------------------

   procedure Insert_Clause
     (C      : in Clause_Type;
      Id     : in Extended_Index_Type;
      Result : out Operation_Result_Type)
   is
      Old_Working_Formula : constant Formula_Type := Working_Formula with Ghost;

   begin
      if Id < Next_Id then
         Ada.Text_IO.Put_Line ("c ERROR: clause id" & Id'Image
                               & " is below the next free id" & Next_Id'Image & ".");

         Result := Failure;
         return;
      end if;

      if Next_Id not in Container'Range or else Next_Id >= Max_Clause_Id or else Id >= Max_Clause_Id then
         if Id = Extended_Index_Type'Last then
            Result := Failure;
            return;
         end if;

         -- Id has to be less than the last index
         Increase_Container (Id + 1, Result);
         if Result /= Successful then
            Ada.Text_IO.Put_Line ("c ERROR: not enough memory to increase the clause storage.");
            return;
         end if;
      end if;

      if Id /= Next_Id and then Id <= Max_Clause_Id then
         Next_Id := Id;

         pragma Assert (Container'First = 1);

      pragma Assert (Container'Last = Max_Clause_Id);
      pragma Assert (Max_Clause_Id > 0);
      pragma Assert (Next_Id <= Max_Clause_Id);
      pragma Assert (Working_Formula.Length <= SPARK.Big_Integers.To_Big_Integer (Integer (Next_Id)));
      pragma Assert (
        (for all I of Map_WFC => I < Next_Id) and then
          (for all I of Map_CWF => I <= Working_Formula.Last) and then

         (for all I in Map_CWF'Range =>
                          (for all J in Map_CWF'Range =>
                             (if I /= J and then Map_CWF (I) /= 0 then Map_CWF (I) /= Map_CWF (J)))) and then

         (for all I in Map_WFC'Range =>
                          (for all J in Map_WFC'Range =>
                             (if I /= J and then Map_WFC (I) /= 0 then Map_WFC (I) /= Map_WFC (J)))) and then

         (for all I in Map_WFC'Range =>
                          (if Map_WFC (I) /= 0 then
                                Container (Map_WFC (I)).Clause /= null and then
                           Map_CWF (Map_WFC (I)) = I)) and then

      (for all I in 1 .. Clause_Vector.Last (Working_Formula) =>
                  Map_WFC (I) in Index_Type and then
                   Container (Map_WFC (I)).Clause /= null and then
              Clause_Vector.Get (Container => Working_Formula,
                                 Position => I)
              =
           Container (Map_WFC (I)).Clause.all) and then

     (for all I in 1 .. Next_Id - 1 =>
        (if Container (I).Clause /= null then
                Map_CWF (I) <= Clause_Vector.Last (Working_Formula) and then
         Map_CWF (I) > 0 and then
              Clause_Vector.Get (Container => Working_Formula,
                                     Position => Map_CWF (I))
                  =
           Container (I).Clause.all)) and then

        (for all I in Next_Id .. Container'Last =>
              Container (I).Clause = null and Map_CWF (I) = 0) and then

      (Extended_Index_Type (Clause_Vector.Last (Working_Formula)) <= Container'Last)
     );

         pragma Assert (Invariant);
      end if;

      if Next_Id in Container'Range and then Next_Id < Max_Clause_Id and then  Next_Id < Extended_Index_Type'Last then

         pragma Assert (for all I in 1 .. Clause_Vector.Last (Working_Formula) =>
                          Map_WFC (I) in Index_Type and then
                   Container (Map_WFC (I)).Clause /= null and then
              Clause_Vector.Get (Container => Working_Formula,
                                 Position => I)
              =
                          Container (Map_WFC (I)).Clause.all);

         pragma assert (for all I in 1 .. Next_Id - 1 =>
        (if Container (I).Clause /= null then
              Map_CWF (I) <= Clause_Vector.Last (Working_Formula) and then
              Map_CWF (I) > 0 and then
              Clause_Vector.Get (Container => Working_Formula,
                                     Position => Map_CWF (I))
                  =
                    Container (I).Clause.all));

         Container (Next_Id).Clause := new Clause_Type' (C);
         -- Container (Id).Clause := new Clause_Type' (C);
         --

         Working_Formula := Working_Formula.Add (C);

         pragma Assert (for all I in 1 .. Clause_Vector.Last (Working_Formula) - 1 =>
                          Map_WFC (I) in Index_Type and then
                   Container (Map_WFC (I)).Clause /= null and then
              Clause_Vector.Get (Container => Working_Formula,
                                 Position => I)
              =
                          Container (Map_WFC (I)).Clause.all);

         Map_CWF (Next_Id) := Working_Formula.Last;
         Map_WFC (Working_Formula.Last) := Next_Id;

         Next_Id := Next_Id + 1;

         pragma Assert (Container (Map_WFC (Clause_Vector.Last (Working_Formula))).Clause.all = C);
         pragma Assert (Clause_Vector.Get (Working_Formula, Clause_Vector.Last (Working_Formula)) = C);

         pragma Assert (Clause_Vector.Get (Container => Working_Formula,
                                           Position => Map_CWF (Next_Id - 1)) = C);

         pragma Assert (for all I in 1 .. Clause_Vector.Last (Working_Formula) - 1 =>
                          Map_WFC (I) in Index_Type and then
                   Container (Map_WFC (I)).Clause /= null and then
              Clause_Vector.Get (Container => Working_Formula,
                                 Position => I)
              =
           Container (Map_WFC (I)).Clause.all);

         pragma Assert (for all I in 1 .. Clause_Vector.Last (Working_Formula) =>
                          Map_WFC (I) in Index_Type and then
                   Container (Map_WFC (I)).Clause /= null and then
              Clause_Vector.Get (Container => Working_Formula,
                                 Position => I)
              =
           Container (Map_WFC (I)).Clause.all);

             pragma assert (for all I in 1 .. Next_Id - 1 =>
        (if Container (I).Clause /= null then
              Map_CWF (I) <= Clause_Vector.Last (Working_Formula) and then
         Map_CWF (I) > 0 and then
              Clause_Vector.Get (Container => Working_Formula,
                                     Position => Map_CWF (I))
                  =
           Container (I).Clause.all));

         pragma Assert (for all I in Next_Id .. Container'Last =>
                          Container (I).Clause = null and Map_CWF (I) = 0);

         Result := Successful;
      else
         Ada.Text_IO.Put_Line ("c ERROR: clause id out of range.");
         Result := Crash;
      end if;
   end Insert_Clause;

   -- --------------------------------------------------------------------------

   -- The default makes the type definite: its values are returned in place and
   -- not on the secondary stack, which costs time for every hint.
   type Get_Unit_Result_Type (Found_Unit : Boolean := False) is
      record
         case Found_Unit is
         when True =>
            L : Literal_Type;
         when False =>
            Empty_Clause_Found : Boolean;
         end case;
      end record;

   -- --------------------------------------------------------------------------

   -- Removes exactly the marks on the trail
   procedure Clear_Marks
     (FA     : in out Integer_Array;
      T      : in     Integer_Array;
      Length : in     Natural)
     with
       Pre  => T'First = 1 and then Length <= T'Last and then
               Marks_On_Trail (FA, T, Length),
       Post => All_Clear (FA)
   is
   begin
      for K in 1 .. Length
      loop
         FA (T (K)) := 0;

         pragma Loop_Invariant
           (for all I in FA'Range =>
              (if FA (I) /= 0 then (for some J in K + 1 .. Length => T (J) = I)));
      end loop;
   end Clear_Marks;

   -- --------------------------------------------------------------------------

   -- The RUP check without the clean-up: the marks stay in False_Assignment and
   -- are recorded on the trail, on every path.
   procedure Find_Conflict
     (C            : in     Clause_Type;
      Hints        : in     Integer_Vectors.Vector;
      Common_Last  : in     Integer_Vectors.Extended_Index_Type;
      First        : in     Integer_Vectors.Index_Type;
      Last         : in     Integer_Vectors.Extended_Index_Type;
      Trail_Length :    out Natural;
      Result       :    out Operation_Result_Type)
     with Pre =>
       Invariant and then Next_Id < Container'Last and then
       Integer_Vectors.Is_Valid (Hints) and then
       Common_Last <= Integer_Vectors.Last (Hints) and then
       Last <= Integer_Vectors.Last (Hints) and then
       First > Common_Last,
     Post =>
       Storage_Invariant and then
       Trail_Length <= Trail'Last and then
       Marks_On_Trail (False_Assignment.all, Trail.all, Trail_Length) and then
       Result /= Crash and then
       (if Result = Successful then
          Strong_RAT.Consequence (Working_Formula, C) and then
          Unsat_Preservation (Working_Formula, Working_Formula.Add (C)))
   is
      use type SPARK.Big_Integers.Big_Integer;

      A : Assignment_Type with Ghost;
      A_Not_C : Assignment_Type with Ghost;

      function Get_Unit (C : Clause_Type)
                         return Get_Unit_Result_Type
        with Pre => FA_Assignment_Correspondance (False_Assignment, A) and then
        (for all L of C => L in -Num_Vars .. Num_Vars) and then
        False_Assignment'First = -Num_Vars and then
        False_Assignment'Last = Num_Vars,

        Post => (if Get_Unit'Result.Found_Unit then Unit_Reduct.Spec (C, A, Get_Unit'Result.L)) and then
        (if not Get_Unit'Result.Found_Unit and then Get_Unit'Result.Empty_Clause_Found then
           (for all L of C => Is_False (A, L)))

      is
         Found         : Boolean := False;
         Found_Literal : Literal_Type := 1; -- := Magic_Literal;
      begin
         for I in C'Range
         loop
            pragma Loop_Invariant (for all J in C'First .. I - 1 => not Is_True (A, C (J)));
            pragma Loop_Invariant (if not Found then (for all J in C'First .. I - 1 => Is_False (A, C (J))));
            pragma Loop_Invariant (if Found then (for all J in C'First .. I - 1 => (if C (J) /= Found_Literal then Is_False (A, C (J)))));
            pragma Loop_Invariant (if Found then Appears (C, Found_Literal));

            if False_Assignment (-C (I)) = 1 then
               -- the hint is satisfied
               return Get_Unit_Result_Type' (Found_Unit => False, Empty_Clause_Found => False);
            end if;

            if False_Assignment (C (I)) = 1 then --Is_False (A, C (I)) then
               null;
            else
               if Found and then C (I) = Found_Literal then
                  null; -- a literal that occurs twice
               elsif Found then
                  -- the hint is not satisfied, but has two literals that are not false
                  return Get_Unit_Result_Type' (Found_Unit => False, Empty_Clause_Found => False);
               else
                  Found := True;
                  Found_Literal := C (I);
               end if;
            end if;
         end loop;

         if Found then
            return Get_Unit_Result_Type' (Found_Unit => True, L => Found_Literal);
         else
            return Get_Unit_Result_Type' (Found_Unit => False, Empty_Clause_Found => True);
         end if;
      end Get_Unit;

      -- Number of hints to consider; the hint number K is at the position K
      -- or, after the common hints, at the position K + Shift.
      Shift : constant Integer_Vectors.Extended_Index_Type := First - Common_Last - 1;
      Count : constant Integer_Vectors.Extended_Index_Type :=
        (if Last >= First then Last - Shift else Common_Last);

   begin
      Trail_Length := 0;

      for I in C'Range
      loop
         pragma Loop_Invariant (FA_Assignment_Correspondance (False_Assignment, A));
         pragma Loop_Invariant (Assignment_Vector.Last (A) <= I);
         pragma Loop_Invariant (Unit_Reduct.Assignment_Clause (A, C (C'First .. I - 1)));
         pragma Loop_Invariant (SPARK.Big_Integers.To_Big_Integer (Trail_Length) = Assignment_Vector.Length (A));
         pragma Loop_Invariant (Trail_Length <= Trail'Last);
         pragma Loop_Invariant (Marks_On_Trail (False_Assignment.all, Trail.all, Trail_Length));

         if C (I) not in -Num_Vars .. Num_Vars then
            Result := Failure;
            return;
         end if;

         if False_Assignment (-C (I)) = 1 then
            Result := Successful;
            return;
         end if;

         -- A literal that occurs twice is marked once
         if False_Assignment (C (I)) /= 1 then
            -- Every variable is on the trail at most once, hence the trail is
            -- never full here. This is not proved but checked.
            if Trail_Length >= Trail'Last then
               Result := Failure;
               return;
            end if;

            Trail_Length := Trail_Length + 1;
            Trail (Trail_Length) := C (I);
            False_Assignment (C (I)) := 1;
            A := A.Add (- C(I));
         end if;
      end loop;

      pragma Assert (FA_Assignment_Correspondance (False_Assignment, A));
      A_Not_C := A;
      pragma Assert (Unit_Reduct.Assignment_Clause (A_Not_C, C));

      for K in 1 .. Count
      loop
         pragma Loop_Invariant (FA_Assignment_Correspondance (False_Assignment, A));
         pragma Loop_Invariant (Unit_Reduct.Equivalent (Working_Formula, A'Loop_Entry, Working_Formula, A));
         pragma Loop_Invariant (A_Not_C = A'Loop_Entry);
         pragma Loop_Invariant (Unit_Reduct.Assignment_Clause (A_Not_C, C));
         pragma Loop_Invariant (SPARK.Big_Integers.To_Big_Integer (Trail_Length) = Assignment_Vector.Length (A));
         pragma Loop_Invariant (Trail_Length <= Trail'Last);
         pragma Loop_Invariant (Marks_On_Trail (False_Assignment.all, Trail.all, Trail_Length));

         declare
            Hint : constant Integer :=
              Integer_Vectors.Get (Hints, (if K <= Common_Last then K else K + Shift));
         begin
            -- Check whether hint is in the formula
            if not (Hint in Container'Range and then Container (Hint).Clause /= null)
            then
               Result := Failure;
               return;
            end if;

            -- Satisfy Spec of Unit_Reduct
            declare
               GUR : constant Get_Unit_Result_Type := Get_Unit (Container (Hint).Clause.all);
            begin
               if GUR.Found_Unit then
                  if Trail_Length >= Trail'Last then
                     -- see above, never happens
                     Result := Failure;
                     return;
                  end if;

                  pragma Assert (Unit_Reduct.Spec (Container (Hint).Clause.all, A, GUR.L));
                  pragma Assert (Container (Hint).Clause.all = Clause_Vector.Get (Working_Formula, Map_CWF (Hint)));
                  pragma Assert (Unit_Reduct.Propagate (A, A.Add (GUR.L), Working_Formula));
                  Unit_Reduct.Propagate_Lemma (A, A.Add (GUR.L), Working_Formula);

                  Trail_Length := Trail_Length + 1;
                  Trail (Trail_Length) := - GUR.L;
                  False_Assignment (- GUR.L) := 1;
                  A := A.Add (GUR.L);

               elsif GUR.Empty_Clause_Found then
                  Result := Successful;
                  pragma Assert (Container (Hint).Clause.all = Clause_Vector.Get (Working_Formula, Map_CWF (Hint)));
                  Unit_Reduct.Propagate_RUP_Lemma (A_Not_C, A, C, Working_Formula);
                  return;
               end if;
               -- otherwise the hint is satisfied or has two literals that are
               -- not false; it is ignored
            end;
         end;
      end loop;

      Result := Failure;
   end Find_Conflict;

   -- --------------------------------------------------------------------------

   procedure Check_RUP_Clause
     (C           : in     Clause_Type;
      Hints       : in     Integer_Vectors.Vector;
      Common_Last : in     Integer_Vectors.Extended_Index_Type;
      First       : in     Integer_Vectors.Index_Type;
      Last        : in     Integer_Vectors.Extended_Index_Type;
      Result      :    out Operation_Result_Type)
   is
      Trail_Length : Natural;
   begin
      Find_Conflict (C, Hints, Common_Last, First, Last, Trail_Length, Result);
      Clear_Marks (False_Assignment.all, Trail.all, Trail_Length);
   end Check_RUP_Clause;

   -- --------------------------------------------------------------------------

   procedure Delete_Clause
     (Id : in Index_Type;
      Result : out Operation_Result_Type)
   is
      procedure Free is new Ada.Unchecked_Deallocation
        (Object => Clause_Type, Name => Clause_Pointer_Type);

      Old_Working_Formula : constant Formula_Type := Working_Formula with Ghost;
      Pos : constant Natural := Map_CWF (Id) with Ghost;
      Old_Map_WFC : constant Map_WFC_Type := Map_WFC with Ghost;
      Old_Map_CWF : constant Map_CWF_Type := Map_CWF with Ghost;
   begin
      if Id < Next_Id and then Id in Container'Range and then Container (Id).Clause /= null then

         pragma Assert (for all I in 1 .. Clause_Vector.Last (Working_Formula) =>
                  Map_WFC (I) in Index_Type and then
                   Container (Map_WFC (I)).Clause /= null and then
              Clause_Vector.Get (Container => Working_Formula,
                                 Position => I)
              =
           Container (Map_WFC (I)).Clause.all);

         pragma Assert (for all I in 1 .. Next_Id - 1 =>
        (if Container (I).Clause /= null then
                Map_CWF (I) <= Clause_Vector.Last (Working_Formula) and then
         Map_CWF (I) > 0 and then
              Clause_Vector.Get (Container => Working_Formula,
                                     Position => Map_CWF (I))
                  =
           Container (I).Clause.all));

         pragma Assert (for all I in Map_CWF'Range =>
                          (for all J in Map_CWF'Range =>
                             (if I /= J and then Map_CWF (I) /= 0 then Map_CWF (I) /= Map_CWF (J))));

         pragma Assert (for all I in Map_WFC'Range =>
                          (for all J in Map_WFC'Range =>
                             (if I /= J and then Map_WFC (I) /= 0 then Map_WFC (I) /= Map_WFC (J))));

         pragma Assert (for all I in Map_WFC'Range =>
                          (if Map_WFC (I) /= 0 then
                                Container (Map_WFC (I)).Clause /= null and then
                           Map_CWF (Map_WFC (I)) = I));

         pragma Assert (for all I in Map_CWF'Range =>
                          (if Map_CWF (I) /= 0 then
                                Map_CWF (I) <= Working_Formula.Last and then
                                Map_WFC (Map_CWF (I)) = I));

         Working_Formula := Clause_Vector.Remove (Container => Working_Formula,
                                                  Position => Pos);
         Free (Container (Id).Clause);
         Container (Id).Clause := null;
         Container (Id).Deleted := True;

         Map_CWF := [for I in Map_CWF'Range =>
                        (if Map_CWF (I) > 0 and then Map_CWF (I) >= Pos then
                              Map_CWF (I) - 1 else Map_CWF (I))];
         Map_CWF (Id) := 0;

         Map_WFC := [for I in Map_WFC'Range =>
                        (if I >= Pos and I < Old_Working_Formula.Last then
                            Map_WFC (I + 1) else Map_WFC (I))];
         Map_WFC (Old_Working_Formula.Last) := 0;

         pragma Assert (for all I in 1 .. Pos - 1 => Old_Map_WFC (I) = Map_WFC (I));
         pragma Assert (for all I in Pos .. Clause_Vector.Last (Working_Formula) =>
                          Old_Map_WFC (I + 1) = Map_WFC (I));

         pragma Assert (for all I in 1 .. Pos - 1 =>
                  Map_WFC (I) in Index_Type and then
                   Container (Map_WFC (I)).Clause /= null and then
              Clause_Vector.Get (Container => Working_Formula,
                                 Position => I)
              =
           Container (Map_WFC (I)).Clause.all);

         pragma Assert (for all I in 1 .. Clause_Vector.Last (Working_Formula) =>
                  Map_WFC (I) in Index_Type and then
                   Container (Map_WFC (I)).Clause /= null and then
              Clause_Vector.Get (Container => Working_Formula,
                                 Position => I)
              =
           Container (Map_WFC (I)).Clause.all);

             pragma Assert (for all I in 1 .. Next_Id - 1 =>
        (if Container (I).Clause /= null then
                Map_CWF (I) <= Clause_Vector.Last (Working_Formula) and then
         Map_CWF (I) > 0 and then
              Clause_Vector.Get (Container => Working_Formula,
                                     Position => Map_CWF (I))
                  =
           Container (I).Clause.all));

        pragma Assert (for all I of Map_WFC => I < Next_Id);
        pragma Assert (for all I of Map_CWF => I <= Working_Formula.Last);

        pragma Assert (for all I in Map_CWF'Range =>
                          (for all J in Map_CWF'Range =>
                             (if I /= J and then Map_CWF (I) /= 0 then Map_CWF (I) /= Map_CWF (J))));

         pragma Assert(for all I in Map_WFC'Range =>
                          (for all J in Map_WFC'Range =>
                             (if I /= J and then Map_WFC (I) /= 0 then Map_WFC (I) /= Map_WFC (J))));

         pragma Assert (for all I in Map_WFC'Range =>
                          (if Map_WFC (I) /= 0 then
                                Container (Map_WFC (I)).Clause /= null and then
                           Map_CWF (Map_WFC (I)) = I));

         Result := Successful;
      else
         Result := Failure;
         Ada.Text_IO.Put_Line ("c ERROR: deleted clause does not exist.");
      end if;
   end Delete_Clause;

   -- --------------------------------------------------------------------------

   -- The position of the last hint before the first negative one
   function Get_Common_Last (Hints : in Integer_Vectors.Vector)
                             return Integer_Vectors.Extended_Index_Type
     with Pre  => Integer_Vectors.Is_Valid (Hints),
          Post => Get_Common_Last'Result <= Integer_Vectors.Last (Hints)
   is
   begin
      for I in 1 .. Integer_Vectors.Last (Hints)
      loop
         if Integer_Vectors.Get (Hints, I) <= 0 then
            return I - 1;
         end if;
      end loop;

      return Integer_Vectors.Last (Hints);
   end Get_Common_Last;

   -- --------------------------------------------------------------------------

   -- The hints of the resolution candidate Id are the positive entries after
   -- the first entry -Id. They are used together with the common hints. If there
   -- is no such entry, then there is no hint at all and the RUP check succeeds
   -- only for a tautological resolvent.
   procedure Get_Group
     (Hints       : in     Integer_Vectors.Vector;
      Id          : in     Index_Type;
      Common_Last : in out Integer_Vectors.Extended_Index_Type;
      First       :    out Integer_Vectors.Index_Type;
      Last        :    out Integer_Vectors.Extended_Index_Type)
     with
       Pre  => Integer_Vectors.Is_Valid (Hints) and then
               Common_Last <= Integer_Vectors.Last (Hints),
       Post => First > Common_Last and then
               Common_Last <= Integer_Vectors.Last (Hints) and then
               Last <= Integer_Vectors.Last (Hints)
   is
   begin
      First := Common_Last + 1;
      Last  := Common_Last;

      for I in Common_Last + 1 .. Integer_Vectors.Last (Hints)
      loop
         pragma Loop_Invariant (First = Common_Last + 1 and then Last = Common_Last);

         if Integer_Vectors.Get (Hints, I) = - Integer (Id) then
            if I < Integer_Vectors.Last (Hints) then
               First := I + 1;
               Last  := I;

               for J in I + 1 .. Integer_Vectors.Last (Hints)
               loop
                  pragma Loop_Invariant (Last = J - 1);
                  exit when Integer_Vectors.Get (Hints, J) <= 0;
                  Last := J;
               end loop;
            end if;

            return;
         end if;
      end loop;

      Common_Last := 0;
      First := 1;
      Last  := 0;
   end Get_Group;

   -- --------------------------------------------------------------------------

   procedure Check_RAT_Clause
     (C      : in     Clause_Type;
      Hints  : in     Integer_Vectors.Vector;
      Result :    out Operation_Result_Type)
   is
      Common_Last : constant Integer_Vectors.Extended_Index_Type := Get_Common_Last (Hints);

      Pivot : Literal_Type := C (C'First);
   begin
      for Id in Container'First .. Next_Id - 1
      loop
         pragma Loop_Invariant (Invariant);
         pragma Loop_Invariant
           (for all J in Container'First .. Id - 1 =>
              (if Container (J).Clause /= null then
                    C'Length +  Container (J).Clause.all'Length < 2 ** 16));
         pragma Loop_Invariant
           (for all J in Container'First .. Id - 1 =>
              (if Container (J).Clause /= null then
                  C'Length + Working_Formula.Get (Map_CWF (J))'Length < 2 ** 16));
         pragma Loop_Invariant
           (for all J in Container'First .. Id - 1 =>
              (if Container (J).Clause /= null and then
               Appears (Container (J).Clause.all, -Pivot) and then
               C'Length + Container (J).Clause.all'Length - 1 < 2 ** 16
               then
                  Strong_RAT.Consequence (Working_Formula, Weak_Resolution.Resolve (C, Container (J).Clause.all, Pivot))));
         -- translation to working formula
         pragma Loop_Invariant
           (for all J in Container'First .. Id - 1 =>
              (if Container (J).Clause /= null and then
               Appears (Working_Formula.Get (Map_CWF (J)), -Pivot) and then
               C'Length + Working_Formula.Get (Map_CWF (J))'Length - 1 <= 2 ** 16
               then
                  Strong_RAT.Consequence (Working_Formula, Weak_Resolution.Resolve (C, Working_Formula.Get (Map_CWF (J)), Pivot))));

         if Container (Id).Clause /= null and then C'Length + Container (Id).Clause.all'Length >= 2 ** 16 then
            -- too long for the resolvent
            Result := Failure;
            return;
         end if;

         if Container (Id).Clause /= null and then
           Appears (Container (Id).Clause.all, -Pivot)
         then
            declare
               Resolvent  : constant Clause_Type := Weak_Resolution.Resolve (C, Container (Id).Clause.all, Pivot);
               Group_Common_Last : Integer_Vectors.Extended_Index_Type := Common_Last;
               First      : Integer_Vectors.Index_Type;
               Last       : Integer_Vectors.Extended_Index_Type;
               RUP_Result : Operation_Result_Type;
            begin
               Get_Group (Hints, Id, Group_Common_Last, First, Last);
               Check_RUP_Clause (Resolvent, Hints, Group_Common_Last, First, Last, RUP_Result);

               if RUP_Result /= Successful then
                  Result := Failure;
                  return;
               end if;

               pragma Assert (Strong_RAT.Consequence (Working_Formula, Weak_Resolution.Resolve (C, Container (Id).Clause.all, Pivot)));
               pragma Assert (Container (Id).Clause.all = Working_Formula.Get (Map_CWF (Id)));
               Weak_Resolution.Workaround_Resolve_Equality (C, Container (Id).Clause.all, Working_Formula.Get (Map_CWF (Id)), Pivot);
               pragma Assert (Equivalent (Weak_Resolution.Resolve (C, Container (Id).Clause.all, Pivot),
                              Weak_Resolution.Resolve (C, Working_Formula.Get (Map_CWF (Id)), Pivot)));
               pragma Assert (Strong_RAT.Consequence (Working_Formula, Weak_Resolution.Resolve (C, Working_Formula.Get (Map_CWF (Id)), Pivot)));
            end;
         end if;
      end loop;

      pragma Assert (for all D of Working_Formula => C'Length + D'Length < 2 ** 16);

      pragma Assert (Strong_RAT.Spec (Working_Formula, C, Pivot));
      Strong_RAT.Lemma (Working_Formula, C, Pivot);

      Result := Successful;
   end Check_RAT_Clause;

   -- --------------------------------------------------------------------------

   function Get_Max_Variable (C : Clause_Type) return Natural
     with Post => (for all L of C => L in -Get_Max_Variable'Result .. Get_Max_Variable'Result)
   is
      Current_Max : Natural := 0;
   begin
      for I in C'First .. C'Last
      loop
         pragma Loop_Invariant (for all J in C'First .. I - 1 => C (J) in -Current_Max .. Current_Max);

         declare
            L : Literal_Type := C (I);
         begin

            if L > 0 and then L > Current_Max then
               Current_Max := Natural (L);
            elsif L < 0 and then -L > Current_Max then
               Current_Max := Natural (-L);
            end if;
         end;
      end loop;

      return Current_Max;
   end Get_Max_Variable;

   -- --------------------------------------------------------------------------

   -- Some more variables than needed: a proof that introduces its variables one
   -- by one does not allocate the arrays again in every step
   function With_Reserve (Needed : Natural) return Natural
   is (if Needed < 2 ** 28 then Needed + Needed / 4 else Needed)
     with Post => With_Reserve'Result >= Needed;

   -- --------------------------------------------------------------------------

   procedure Lemma_Index_Equal (F, G : Formula_Type)
     with
       Ghost,
       Pre  => F = G and then Index_Covers (F),
       Post => Index_Covers (G)
   is
   begin
      if Index_Active then
         Occurrences.Lemma_Covers_Equal (Index_Counts.all, Index_Max_Length, F, G);
      end if;
   end Lemma_Index_Equal;

   -- --------------------------------------------------------------------------

   -- One walk over all clauses. If a number does not fit, then the index stays
   -- switched off.
   procedure Build_Index
     with
       Pre  => Invariant,
       Post => Invariant and then Index_Covers (Working_Formula)
   is
      -- The positions of the clauses that are counted
      Counted : Occurrences.Selection_Type := (others => False) with Ghost;
      Success : Boolean;
   begin
      Index_Active := False;
      Index_Max_Length := 0;
      Free_Counts (Index_Counts);
      Index_Counts := new Occurrences.Count_Array'([for I in -Num_Vars .. Num_Vars => 0]);

      Occurrences.Lemma_Nothing (Index_Counts.all, Working_Formula, Counted);

      for Id in 1 .. Next_Id - 1
      loop
         pragma Loop_Invariant (Index_Counts /= null);
         pragma Loop_Invariant (Index_Counts'First = -Num_Vars and then Index_Counts'Last = Num_Vars);
         pragma Loop_Invariant (Index_Max_Length <= 2 ** 16);
         pragma Loop_Invariant
           (for all P in 1 .. Clause_Vector.Last (Working_Formula) => Counted (P) = (Map_WFC (P) < Id));
         pragma Loop_Invariant
           (for all P in 1 .. Clause_Vector.Last (Working_Formula) =>
              (if Counted (P) then Clause_Vector.Get (Working_Formula, P)'Length <= Index_Max_Length));
         pragma Loop_Invariant
           (Occurrences.At_Least_Total (Index_Counts.all, Working_Formula, Counted));

         if Container (Id).Clause /= null then
            declare
               Position   : constant Positive := Map_CWF (Id) with Ghost;
               Old_Counts : constant Occurrences.Count_Array := Index_Counts.all with Ghost;
               Before     : constant Occurrences.Selection_Type := Counted with Ghost;
            begin
               pragma Assert (Map_CWF (Map_WFC (Position)) = Position);
               pragma Assert (Map_WFC (Position) = Id);
               pragma Assert
                 (for all P in 1 .. Clause_Vector.Last (Working_Formula) =>
                    (if P /= Position then Map_WFC (P) /= Id));

               Occurrences.Add_Literals (Index_Counts.all, Container (Id).Clause.all, Success);

               if not Success then
                  return;
               end if;

               Counted (Position) := True;
               Occurrences.Lemma_One_More
                 (Old_Counts, Index_Counts.all, Working_Formula, Before, Counted, Position, Container (Id).Clause.all);

               if Container (Id).Clause.all'Length > Index_Max_Length then
                  Index_Max_Length := Container (Id).Clause.all'Length;
               end if;
            end;
         end if;
      end loop;

      pragma Assert (for all P in 1 .. Clause_Vector.Last (Working_Formula) => Counted (P));
      Occurrences.Lemma_Everything (Index_Counts.all, Working_Formula, Counted);

      pragma Assert
        (for all P in 1 .. Clause_Vector.Last (Working_Formula) =>
             (for all L of Clause_Vector.Get (Working_Formula, P) => L in -Num_Vars .. Num_Vars));

      Index_Active := True;
   end Build_Index;

   -- --------------------------------------------------------------------------

   procedure Grow_Index (Last : in Natural)
     with
       Pre  => Index_Active and then Index_Covers (Working_Formula) and then
               Last > Index_Counts'Last,
       Post => Index_Active and then Index_Covers (Working_Formula) and then
               Last <= Index_Counts'Last
   is
      Size       : constant Natural := With_Reserve (Last);
      New_Counts : Count_Array_Ptr :=
        new Occurrences.Count_Array'([for I in -Size .. Size => 0]);
   begin
      New_Counts (Index_Counts'First .. Index_Counts'Last) := Index_Counts.all;
      Occurrences.Lemma_Covers_Grow (Index_Counts.all, New_Counts.all, Index_Max_Length, Working_Formula);
      Free_Counts (Index_Counts);
      Index_Counts := New_Counts;
   end Grow_Index;

   -- --------------------------------------------------------------------------

   -- The index for the formula after the insertion of C
   procedure Add_To_Index (C : in Clause_Type)
     with
       Pre  => Index_Covers (Working_Formula) and then
               Clause_Vector.Last (Working_Formula) < Positive'Last,
       Post => Index_Covers (Working_Formula.Add (C))
   is
   begin
      if not Index_Active then
         return;
      end if;

      if Get_Max_Variable (C) > Index_Counts'Last then
         Grow_Index (Get_Max_Variable (C));
      end if;

      declare
         Old_Counts : constant Occurrences.Count_Array := Index_Counts.all with Ghost;
         Old_Length : constant Natural := Index_Max_Length with Ghost;
         Success    : Boolean;
      begin
         Occurrences.Add_Literals (Index_Counts.all, C, Success);

         if not Success then
            Index_Active := False;
            return;
         end if;

         if C'Length > Index_Max_Length then
            Index_Max_Length := C'Length;
         end if;

         Occurrences.Lemma_Covers_Add
           (Old_Counts, Index_Counts.all, Old_Length, Index_Max_Length, Working_Formula, C);
      end;
   end Add_To_Index;

   -- --------------------------------------------------------------------------

   -- Deletion in the clause storage and in the index
   procedure Delete_Indexed_Clause
     (Id     : in     Index_Type;
      Result :    out Operation_Result_Type)
     with
       Pre  => Invariant and then Index_Covers (Working_Formula),
       Post =>
         (case Result is
            when Successful =>
              Invariant and then Index_Covers (Working_Formula) and then
                Unsat_Preservation (Working_Formula'Old, Working_Formula),
            when Failure => Invariant,
            when Crash   => False)
   is
      Old_Formula : constant Formula_Type := Working_Formula with Ghost;
      Position    : constant Natural := Map_CWF (Id) with Ghost;
   begin
      if Index_Active and then Id < Next_Id and then Id in Container'Range
        and then Container (Id).Clause /= null
      then
         declare
            Old_Counts : constant Occurrences.Count_Array := Index_Counts.all with Ghost;
            Success    : Boolean;
         begin
            pragma Assert (Container (Id).Clause.all = Clause_Vector.Get (Working_Formula, Position));
            Occurrences.Subtract_Literals (Index_Counts.all, Container (Id).Clause.all, Success);

            if Success then
               Occurrences.Lemma_Covers_Remove
                 (Old_Counts, Index_Counts.all, Index_Max_Length, Working_Formula, Position, Container (Id).Clause.all);
            else
               -- every number is at least the number of occurrences, hence this
               -- never happens; the index is built again at the next RAT step
               Index_Active := False;
            end if;
         end;
      end if;

      Delete_Clause (Id, Result);

      if Result = Successful and then Index_Active then
         Lemma_Index_Equal (Clause_Vector.Remove (Old_Formula, Position), Working_Formula);
      end if;
   end Delete_Indexed_Clause;

   -- --------------------------------------------------------------------------

   -- The RUP check of the resolvent with the clause Id. Its name is the hint at
   -- the position Named, and its hints are the positive entries after it.
   procedure Check_Candidate
     (C           : in     Clause_Type;
      Pivot       : in     Literal_Type;
      Id          : in     Index_Type;
      Hints       : in     Integer_Vectors.Vector;
      Common_Last : in     Integer_Vectors.Extended_Index_Type;
      Named       : in     Integer_Vectors.Index_Type;
      Result      :    out Operation_Result_Type)
     with
       Pre  => Invariant and then Next_Id < Container'Last and then
               Integer_Vectors.Is_Valid (Hints) and then
               Common_Last < Named and then
               Named <= Integer_Vectors.Last (Hints) and then
               Id < Next_Id and then
               Container (Id).Clause /= null and then
               C'Length + Container (Id).Clause.all'Length < 2 ** 16 and then
               Appears (C, Pivot) and then
               Appears (Container (Id).Clause.all, -Pivot),
       Post => Invariant and then Result /= Crash and then
               Map_CWF (Id) in 1 .. Clause_Vector.Last (Working_Formula) and then
               Clause_Vector.Get (Working_Formula, Map_CWF (Id)) = Container (Id).Clause.all and then
               (if Result = Successful then
                  Strong_RAT.Consequence
                    (Working_Formula,
                     Weak_Resolution.Resolve (C, Clause_Vector.Get (Working_Formula, Map_CWF (Id)), Pivot)))
   is
      Resolvent : constant Clause_Type := Weak_Resolution.Resolve (C, Container (Id).Clause.all, Pivot);
      Last      : Integer_Vectors.Extended_Index_Type := Named;
   begin
      for J in Named + 1 .. Integer_Vectors.Last (Hints)
      loop
         pragma Loop_Invariant (Last = J - 1);
         exit when Integer_Vectors.Get (Hints, J) <= 0;
         Last := J;
      end loop;

      -- Last = Named if the candidate has only the common hints
      if Named < Integer_Vectors.Last (Hints) then
         Check_RUP_Clause (Resolvent, Hints, Common_Last, Named + 1, Last, Result);
      else
         Check_RUP_Clause (Resolvent, Hints, Common_Last, Common_Last + 1, Common_Last, Result);
      end if;

      Weak_Resolution.Workaround_Resolve_Equality
        (C, Container (Id).Clause.all, Clause_Vector.Get (Working_Formula, Map_CWF (Id)), Pivot);
   end Check_Candidate;

   -- --------------------------------------------------------------------------

   procedure Check_Named_Candidates
     (C      : in     Clause_Type;
      Hints  : in     Integer_Vectors.Vector;
      Result :    out Operation_Result_Type)
   is
      Common_Last : constant Integer_Vectors.Extended_Index_Type := Get_Common_Last (Hints);
      Pivot       : constant Literal_Type := C (C'First);

      -- At least the number of occurrences of the complement of the pivot in
      -- the clauses that are not visited yet
      Remaining   : Natural := 0;

      -- The candidates have to be named in increasing order, so none of them is
      -- counted twice
      Last_Id     : Natural := 0;

      -- The positions of the clauses that are not visited yet
      Not_Visited : Occurrences.Selection_Type := (others => True) with Ghost;
   begin
      Result := Failure;

      if not Index_Active or else C'Length + Index_Max_Length >= 2 ** 16 then
         return;
      end if;

      if -Pivot in Index_Counts'Range then
         Occurrences.Lemma_Equal
           (Working_Formula, Working_Formula, Occurrences.Everything, Not_Visited, -Pivot,
            Clause_Vector.Last (Working_Formula));
         Remaining := Index_Counts (-Pivot);
      else
         Occurrences.Lemma_Zero
           (Working_Formula, Not_Visited, -Pivot, Clause_Vector.Last (Working_Formula));
      end if;

      for I in Common_Last + 1 .. Integer_Vectors.Last (Hints)
      loop
         pragma Loop_Invariant (Invariant);
         pragma Loop_Invariant (Result = Failure);
         pragma Loop_Invariant
           (SPARK.Big_Integers.To_Big_Integer (Remaining) >= Occurrences.Total (Working_Formula, Not_Visited, -Pivot));
         pragma Loop_Invariant
           (for all P in 1 .. Clause_Vector.Last (Working_Formula) =>
              (if not Not_Visited (P) then Map_WFC (P) <= Last_Id));
         pragma Loop_Invariant
           (for all P in 1 .. Clause_Vector.Last (Working_Formula) =>
              (if not Not_Visited (P) and then
                  Appears (Clause_Vector.Get (Working_Formula, P), -Pivot)
               then
                  Strong_RAT.Consequence
                    (Working_Formula,
                     Weak_Resolution.Resolve (C, Clause_Vector.Get (Working_Formula, P), Pivot))));

         exit when Remaining = 0;

         if Integer_Vectors.Get (Hints, I) in -Integer'Last .. -1 then
            declare
               Id       : constant Positive := -Integer_Vectors.Get (Hints, I);
               Found    : Natural;
               RUP_Result : Operation_Result_Type;
            begin
               if Id <= Last_Id then
                  return;
               end if;

               Last_Id := Id;

               if Id < Next_Id and then Container (Id).Clause /= null then
                  Found := Occurrences.Count (Container (Id).Clause.all, -Pivot);

                  if Found > Remaining then
                     -- never happens
                     return;
                  end if;

                  if Found > 0 then
                     Check_Candidate (C, Pivot, Id, Hints, Common_Last, I, RUP_Result);

                     if RUP_Result /= Successful then
                        return;
                     end if;

                     declare
                        Position : constant Positive := Map_CWF (Id) with Ghost;
                        Before   : constant Occurrences.Selection_Type := Not_Visited with Ghost;
                     begin
                        pragma Assert (Map_CWF (Map_WFC (Position)) = Position);
                        pragma Assert (Map_WFC (Position) = Id);
                        pragma Assert (Not_Visited (Position));
                        Not_Visited (Position) := False;
                        Occurrences.Lemma_Select
                          (Working_Formula, Not_Visited, Before, Position, -Pivot,
                           Clause_Vector.Last (Working_Formula));
                        Occurrences.Lemma_Multiplicity_Equal
                          (Container (Id).Clause.all, Clause_Vector.Get (Working_Formula, Position), -Pivot,
                           Container (Id).Clause.all'Length);
                        Remaining := Remaining - Found;
                     end;
                  end if;
               end if;
            end;
         end if;
      end loop;

      if Remaining /= 0 then
         return;
      end if;

      -- No candidate is missed
      Occurrences.Lemma_Zero
        (Working_Formula, Not_Visited, -Pivot, Clause_Vector.Last (Working_Formula));
      pragma Assert
        (for all P in 1 .. Clause_Vector.Last (Working_Formula) =>
             (if Appears (Clause_Vector.Get (Working_Formula, P), -Pivot) then not Not_Visited (P)));

      pragma Assert (for all D of Working_Formula => C'Length + D'Length < 2 ** 16);
      pragma Assert (Strong_RAT.Spec (Working_Formula, C, Pivot));
      Strong_RAT.Lemma (Working_Formula, C, Pivot);

      Result := Successful;
   end Check_Named_Candidates;

   -- --------------------------------------------------------------------------

   procedure Increase_Num_Vars
     (New_Num_Vars : Natural;
      Result : out Operation_Result_Type)
   is
   begin
      Free_Assignment (False_Assignment);
      Num_Vars := New_Num_Vars;
      False_Assignment := new Integer_Array'([for I in -Num_Vars .. Num_Vars => 0]);

      Free_Assignment (Trail);
      Trail := new Integer_Array'([for I in 1 .. Num_Vars => 0]);

      if False_Assignment /= null and Trail /= null then
         Result := Successful;
      else
         Result := Failure;
      end if;
   end Increase_Num_Vars;

   -- --------------------------------------------------------------------------

   procedure Increase_Container
     (Minimum : in     Natural;
      Result   :    out Operation_Result_Type)
   is
   begin
      if Container.all'Last > 2**29
      then
         Ada.Text_IO.Put_Line ("c ERROR: memory exhausted.");
         Result := Failure;
      else
         pragma Assert (Container.all'Last > 0);
         pragma Assert (Container.all'Last * 2 > 0);
         pragma Assert (Container.all'Last * 2 > Container.all'Last);

         declare
            New_Size : Index_Type :=
              (if Minimum < Container.all'Last * 2
               then Container.all'Last * 2
                 else Minimum);

            New_Container : Container_Access_Type :=
              new Container_Type'
                (for J in 1 .. New_Size =>
                       Entry_Type'(Deleted => False, Clause => null));
         begin
            Ada.Text_IO.Put_Line
              ("c increasing clause container from " &
                 Container'Last'Image &
                 " to "&
                 New_Container'Last'Image &
                 " clauses.");

            New_Container.all (1 .. Next_Id) := Container.all (1 .. Next_Id);

            Max_Clause_Id := New_Container.all'Last;
            Free_Container (Container);

            Container := New_Container;

            pragma Assert (for all I in Next_Id .. Container'Last =>
              Container (I).Clause = null and Map_CWF (I) = 0);

            Result := Successful;
         end;
      end if;

   end Increase_Container;

   -- --------------------------------------------------------------------------

   -- Parse_Formula with a given vector for the literals of a line, which is
   -- released by the caller on every path
   procedure Parse_Formula_With
     (Filename : in     String;
      LV       : in out Literal_Vectors.Vector;
      Result   :    out Operation_Result_Type)
     with
       Pre  => LV.Is_Valid,
       Post => (if Result = Successful then Invariant and Input_Formula = Working_Formula)
   is
      Reader : Formula_Input.Reader_Type;
      Ended  : Boolean;
      S      : Boolean;
      Id   : Natural := 1;
      Number_Clauses, Number_Variables : Natural;
      Line : String (1 .. 2 ** 16 - 1) := (others => ' ');

      IR : Operation_Result_Type;

      use type Literal_Vectors.Extended_Index_Type;
      use type Literal_Vectors.Index_Type;
   begin
      begin
         Formula_Input.Open (Reader, Filename, S);
         if not S then
            Ada.Text_IO.Put_Line ("c ERROR: could not open the formula.");
            Result := Failure;
            return;
         end if;

         declare
            Last : Natural;
         begin
            Formula_Input.Skip_Comments (Reader, S);
            if not S then
               Ada.Text_IO.Put_Line ("c ERROR: could not read the formula.");
               Result := Failure;
               return;
            end if;

            Formula_Input.Get_Line (Reader, Line, Last, S);
            if not S and then Last = Line'Last then
               Ada.Text_IO.Put_Line ("c ERROR: line too long.");
               Result := Failure;
               return;
            elsif not S then
               Ada.Text_IO.Put_Line ("c ERROR: could not read the formula.");
               Result := Failure;
               return;
            end if;

            Parsing.Consume_PCNF_Line (Line (1 .. Last), Number_Clauses, Number_Variables, S);

            if not S then
               Ada.Text_IO.Put_Line ("c ERROR: could not parse the p cnf header.");
               Result := Failure;
               return;
            end if;
         end;

         Init (Number_Clauses => Extended_Index_Type (Number_Clauses),
               Number_Variables =>  Number_Variables,
               Result => IR);

         if IR /= Successful then
            Ada.Text_IO.Put_Line ("c ERROR: initialization failed.");
            Result := Failure;
            return;
         end if;

         loop
            pragma Loop_Invariant (LV.Is_Valid);
            pragma Loop_Invariant (Invariant);
            pragma Loop_Variant (Decreases => Integer'Last - Id);

            Formula_Input.Skip_Comments (Reader, S);
            if not S then
               Ada.Text_IO.Put_Line ("c ERROR: could not read the formula.");
               Result := Failure;
               return;
            end if;

            Formula_Input.Test_End (Reader, Ended, S);
            if not S then
               Ada.Text_IO.Put_Line ("c ERROR: could not read the formula.");
               Result := Failure;
               return;
            end if;

            exit when Ended;

            declare
               Last : Natural;
               C : Natural := 1;
            begin
               if Id = Natural'Last then
                  Ada.Text_IO.Put_Line ("c ERROR: too many clauses.");
                  Result := Failure;
                  return;
               end if;

               Formula_Input.Get_Line (Reader, Line, Last, S);
               if not S and then Last = Line'Last then
                  Ada.Text_IO.Put_Line ("c ERROR: line too long.");
                  Result := Failure;
                  return;
               elsif not S then
                  Ada.Text_IO.Put_Line ("c ERROR: could not read the formula.");
                  Result := Failure;
                  return;
               end if;

               Parsing.Consume_Clause (Line (1 .. Last), True, C, LV, S);

               if not S then
                  Ada.Text_IO.Put_Line ("c ERROR: could not parse clause" & Id'Image & ".");
                  Result := Failure;
                  return;
               end if;

               if Natural (LV.Last) - 1 >= 2**16 then
                  Ada.Text_IO.Put_Line ("c ERROR: clause" & Id'Image & " is too long.");
                  Result := Failure;
                  return;
               end if;

               declare
                  C : Clause_Type := [for J in 0 .. Natural (LV.Last) - 1 => LV.Get (Literal_Vectors.Index_Type (J + 1))];
               begin
                  if Get_Max_Variable (C) > Num_Vars then
                     Increase_Num_Vars (Get_Max_Variable (C), IR);

                     if IR /= Successful then
                        Ada.Text_IO.Put_Line ("c ERROR: could not increase the number of variables.");
                        Result := Failure;
                        return;
                     end if;
                  end if;

                  Insert_Clause (C => C, Id => Extended_Index_Type (Id), Result => IR);

                  if IR /= Successful then
                     Ada.Text_IO.Put_Line ("c ERROR: could not insert clause" & Id'Image & ".");
                     Result := Failure;
                     return;
                  end if;
               end;

               Id := Id + 1;
            end;
         end loop;

         Formula_Input.Close;

         Input_Formula := Working_Formula;

         Result := Successful;

      exception
         when others => -- E : Ada.Text_IO.Name_Error =>
            Ada.Text_IO.Put_Line ("c ERROR: exception while reading the formula.");
            Result := Failure;
      end;

   end Parse_Formula_With;

   -- --------------------------------------------------------------------------

   procedure Parse_Formula
     (Filename : in String;
      Result : out Operation_Result_Type)
   is
      LV           : Literal_Vectors.Vector;
      Init_Success : Boolean;
   begin
      LV.Init (Init_Success);

      if Init_Success then
         Parse_Formula_With (Filename, LV, Result);
      else
         Ada.Text_IO.Put_Line ("c ERROR: could not initialize the vectors.");
         Result := Failure;
      end if;

      LV.Free;
   end Parse_Formula;

   -- --------------------------------------------------------------------------

   procedure Helper_Lemma
     (F, G : Formula_Type)
     with Pre => F = G,
     Post => Equisatisfiable (F, G),
       Ghost
   is
   begin
      null;
   end Helper_Lemma;

   -- Check_Proof with a given vector for the hints of a step, which is released
   -- by the caller on every path
   procedure Check_Proof_With
     (Filename : in     String;
      IV       : in out Integer_Vectors.Vector;
      Result   :    out Operation_Result_Type)
     with
       Pre  => IV.Is_Valid and then Invariant and then Input_Formula = Working_Formula,
       Post => (if Result = Successful then not Satisfiable (Input_Formula))
   is
      Id : Natural := 1;

      -- The literals of the current step are Buffer (0 .. Length - 1)
      Buffer : Clause_Type (0 .. 2 ** 16 - 1) := (others => 1);
      Length : Natural;

      Reader : Proof_Reading.Reader_Type;

      Open_Success : Boolean;
      Empty_Clause_Detected : Boolean := False;
      Intermediate_Formula : Formula_Type with Ghost;

      IR : Operation_Result_Type;

      use type Proof_Reading.Step_Type;
   begin
      Result := Failure;

      begin
         -- no RAT step was seen yet
         Index_Active := False;

         Proof_Reading.Open (Reader, Filename, Open_Success);
         if not Open_Success then
            Ada.Text_IO.Put_Line ("c ERROR: could not read the proof file.");
            return;
         end if;

         loop
            pragma Loop_Invariant (IV.Is_Valid);
            pragma Loop_Invariant (Invariant);
            pragma Loop_Invariant (Index_Covers (Working_Formula));
            pragma Loop_Variant (Decreases => Integer'Last - Id);
            pragma Loop_Invariant (Unsat_Preservation (Input_Formula, Working_Formula));
            pragma Loop_Invariant (if Empty_Clause_Detected then not Satisfiable (Input_Formula));

            declare
               Step : Proof_Reading.Step_Type;
               Obtained_Id : Natural;
            begin
               if Id = Natural'Last then
                  Ada.Text_IO.Put_Line ("c ERROR: too many clauses.");
                  return;
               end if;

               Proof_Reading.Read_Step (Reader, Step, Obtained_Id, Buffer, Length, IV);

               exit when Step = Proof_Reading.End_Of_Proof;

               if Step = Proof_Reading.Invalid then
                  Ada.Text_IO.Put_Line ("c ERROR: could not parse proof step" & Id'Image & ".");
                  return;
               end if;

               if Step = Proof_Reading.Delete then
                  for J in 1 .. IV.Last
                  loop
                     pragma Loop_Invariant (Invariant);
                     pragma Loop_Invariant (Index_Covers (Working_Formula));
                     pragma Loop_Invariant (Unsat_Preservation (Input_Formula, Working_Formula));

                     if IV.Get (J) > 0  then
                        Delete_Indexed_Clause (Index_Type (IV.Get (J)), IR);

                        if IR /= Successful then
                           Ada.Text_IO.Put_Line ("c ERROR: could not apply the deletion.");
                           return;
                        end if;
                     else
                        Ada.Text_IO.Put_Line ("c ERROR: deleted clause id out of range.");
                        return;
                     end if;
                  end loop;
               else
                  if Next_Id >= Container'Last then
                     Increase_Container (Next_Id, IR);
                     if IR /= Successful then
                        Ada.Text_IO.Put_Line ("c ERROR: could not increase the clause storage.");
                        return;
                     end if;
                  end if;

                  declare
                     Last_Literal : constant Integer := Length - 1;
                     C : Clause_Type renames Buffer (0 .. Last_Literal);
                     Common_Last : constant Integer_Vectors.Extended_Index_Type := Get_Common_Last (IV);
                  begin
                     if Get_Max_Variable (C) > Num_Vars then
                        Increase_Num_Vars (With_Reserve (Get_Max_Variable (C)), IR);

                        if IR /= Successful then
                           Ada.Text_IO.Put_Line ("c ERROR: could not increase the number of variables.");
                           return;
                        end if;
                     end if;

                     -- A step with a negative hint is a RAT step, a step without
                     -- one is a RUP step. A step without any hint can also be a RAT
                     -- step without resolution candidates, for example the first
                     -- clause of a new variable. A RAT step needs a pivot, hence a
                     -- clause that is not empty.
                     IR := Failure;

                     if Common_Last = IV.Last then
                        Check_RUP_Clause (C, IV, Common_Last, Common_Last + 1, Common_Last, IR);
                     end if;

                     if IR = Failure and then C'Length > 0 and then
                       (Common_Last < IV.Last or else IV.Last = 0)
                     then
                        if not Index_Active then
                           Build_Index;
                        end if;

                        Check_Named_Candidates (C, IV, IR);

                        if IR /= Successful then
                           Check_RAT_Clause (C, IV, IR);
                        end if;
                     end if;

                     if IR /= Successful then
                        Ada.Text_IO.Put_Line ("c ERROR: verification of clause" & Obtained_Id'Image & " failed.");
                        return;
                     end if;

                     pragma Assert (Unsat_Preservation (Input_Formula, Working_Formula));
                     pragma Assert (Unsat_Preservation (Working_Formula, Working_Formula.Add (C)));
                     pragma Assert (Unsat_Preservation (Input_Formula, Working_Formula.Add (C)));

                     Intermediate_Formula := Working_Formula;

                     Add_To_Index (C);

                     Insert_Clause (C => C, Id => Extended_Index_Type (Obtained_Id), Result => IR);

                     if IR /= Successful then
                        Ada.Text_IO.Put_Line ("c ERROR: could not insert clause" & Obtained_Id'Image & ".");
                        return;
                     end if;

                     pragma Assert (Unsat_Preservation (Input_Formula, Intermediate_Formula));
                     pragma Assert (Unsat_Preservation (Intermediate_Formula, Intermediate_Formula.Add (C)));
                     pragma Assert (Unsat_Preservation (Input_Formula, Intermediate_Formula.Add (C)));
                     pragma Assert (Working_Formula = Intermediate_Formula.Add (C));

                     Helper_Lemma (Working_Formula, Intermediate_Formula.Add (C));
                     Lemma_Index_Equal (Intermediate_Formula.Add (C), Working_Formula);

                     pragma Assert (Unsat_Preservation (Input_Formula, Working_Formula));

                     if C'Length = 0 then
                        Empty_Clause_Detected := True;
                        pragma Assert (not Satisfiable (Working_Formula));
                        pragma Assert (not Satisfiable (Input_Formula));
                     end if;
                  end;
               end if;
            end;

            Id := Id + 1;
         end loop;

         Proof_Reading.Close;

         if Empty_Clause_Detected then
            Result := Successful;
         end if;

      exception
         when others =>
            Result := Failure;
            Ada.Text_IO.Put_Line ("c ERROR: exception, possibly an I/O error.");
      end;
   end Check_Proof_With;

   -- --------------------------------------------------------------------------

   procedure Check_Proof
     (Filename : in String;
      Result : out Operation_Result_Type)
   is
      IV           : Integer_Vectors.Vector;
      Init_Success : Boolean;
   begin
      IV.Init (Init_Success);

      if Init_Success then
         Check_Proof_With (Filename, IV, Result);
      else
         Ada.Text_IO.Put_Line ("c ERROR: could not initialize the vectors.");
         Result := Failure;
      end if;

      IV.Free;
   end Check_Proof;

   -- --------------------------------------------------------------------------

   procedure Check
     (Formula_Filename : in     String;
      Proof_Filename   : in     String;
      Result           :    out Operation_Result_Type)
   is
   begin
      Ada.Text_IO.Put_Line ("c parse CNF");
      Parse_Formula (Formula_Filename, Result);
      if Result = Successful then
         Ada.Text_IO.Put_Line ("c parse and check proof");
         Check_Proof (Proof_Filename, Result);
      else
         Ada.Text_IO.Put_Line ("c ERROR: parsing failed.");
      end if;
   end Check;

end SAT.LRAT;
