--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file contains the body of package SAT.Parsing.                        --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

with Ada.Text_IO;

package body SAT.Parsing

  with SPARK_Mode
is
   -- The value of the digits up to Last depends only on these digits, hence not
   -- on the length of the string they are in. Proved by induction over Last.
   procedure Lemma_Read_Number_Prefix
     (S, T : in String;
      Last : in Integer)
     with
       Ghost,
       Always_Terminates,
       Pre  => S'First = T'First and then
               Last <= S'Last and then
               Last <= T'Last and then
               (for all I in S'First .. Last => S (I) = T (I)),
       Post => Read_Number (S, Last) = Read_Number (T, Last),
       Subprogram_Variant => (Decreases => Last)
   is
   begin
      if Last >= S'First then
         Lemma_Read_Number_Prefix (S, T, Last - 1);
      end if;
   end Lemma_Read_Number_Prefix;

   -- --------------------------------------------------------------------------

   -- One more digit: the value of S (First .. Last) from the one of
   -- S (First .. Last - 1)
   procedure Lemma_Read_Number_Step
     (S           : in String;
      First, Last : in Positive)
     with
       Ghost,
       Always_Terminates,
       Pre  => First in S'Range and then Last in First .. S'Last,
       Post => Read_Number (S (First .. Last)) =
               Read_Number (S (First .. Last - 1)) * 10 + Read_Digit (S (Last))
   is
   begin
      Lemma_Read_Number_Prefix (S (First .. Last), S (First .. Last - 1), Last - 1);
   end Lemma_Read_Number_Step;

   -- --------------------------------------------------------------------------

   procedure Consume_Natural
     (S       : in     String;
      C       : in out Natural;
      Result  :    out Natural;
      Success :    out Boolean)
   is
      First : constant Natural := C with Ghost;
   begin
      Result := 0;

      if C not in S'Range then
         Success := False;
         Ada.Text_IO.Put_Line ("c ERROR: cursor out of range.");
         return;
      end if;

      if S (C) not in '0' .. '9' then
         Success := False;
         Ada.Text_IO.Put_Line ("c ERROR: expected a number, found" & S (C)'Image & ".");
         return;
      end if;

      while C in S'Range
      loop
         pragma Loop_Invariant (Read_Number (S (C'Loop_Entry .. C - 1)) = To_Big_Integer (Result));
         pragma Loop_Invariant (C'Loop_Entry <= C);
         pragma Loop_Invariant (C < S'Last + 1);
         pragma Loop_Variant (Decreases => S'Last - C);

         exit when S (C) = ' ';

         if S (C) not in '0' .. '9'
         then
            Ada.Text_IO.Put_Line ("c ERROR: syntax error.");
            Success := False;
            return;
         elsif Result > Integer'Last / 10 - (Character'Pos (S (C)) - Character'Pos ('0'))
         then
            Ada.Text_IO.Put_Line ("c ERROR: number too large.");

            Success := False;
            return;
         end if;

         Result := Result * 10 + (Character'Pos (S (C)) - Character'Pos ('0'));
         pragma Assert (Read_Digit (S (C)) = To_Big_Integer ((Character'Pos (S (C)) - Character'Pos ('0'))));
         Lemma_Read_Number_Step (S, First, C);
         pragma Assert (Read_Number (S (First .. C)) = To_Big_Integer (Result));
         C := C + 1;
      end loop;

      Success := True;
   end Consume_Natural;

   -- --------------------------------------------------------------------------

   procedure Consume_Integer
     (S : in String;
      C : in out Natural;
      Result : out Integer;
      Success : out Boolean)
   is
      N : Natural;
   begin
      Result := 0;

      if C not in S'Range then
         Success := False;
         Ada.Text_IO.Put_Line ("c ERROR: cursor out of range.");
         return;
      end if;

      if S (C) = '-' and then C < 2**16 then
         C := C + 1;
         Consume_Natural (S, C, N, Success);
         Result := -Integer (N);
      elsif S (C) = '-' and then C = 2**16 + 1 then
         Success := False;
      else
         Consume_Natural (S, C, N, Success);
         Result := Integer (N);
      end if;
   end Consume_Integer;

   -- --------------------------------------------------------------------------

   procedure Consume_Whitespace
     (S : in String;
      C : in out Natural)
   is
   begin
      while C in S'Range
      loop
         pragma Loop_Variant (Decreases => S'Last - C);
         pragma Loop_Invariant (C >= C'Loop_Entry);
         pragma Loop_Invariant (C <= S'Last + 1);

         exit when S (C) /= ' ';
         C := C + 1;
      end loop;
   end Consume_Whitespace;

   -- --------------------------------------------------------------------------

   procedure Consume_Clause
     (S       : in     String;
      Strict  : in     Boolean;
      C       : in out Natural;
      V       : in out Literal_Vectors.Vector;
      Success :    out Boolean)
   is
      I : Integer;
      CIS : Boolean;
      AS : Boolean;
   begin
      V.Clear;

      while C in S'Range
      loop
         pragma Loop_Invariant (V.Is_Valid);
         pragma Loop_Invariant (C <= 2**16 + 1);
         pragma Loop_Variant (Decreases => S'Last - C);
         pragma Loop_Invariant (C >= C'Loop_Entry);

         Consume_Whitespace (S, C);

         exit when C not in S'Range or C > 2**16;

         -- Expect literal or zero
         Consume_Integer (S, C, I, CIS);

         if not CIS then
            Success := False;
            return;
         end if;

         if I = 0 then
            if Strict then
               -- Done
               Consume_Whitespace (S, C);

               Success := C > S'Last;
            else
               Success := True;
            end if;

            return;
         elsif I not in Literal_Type then
            Ada.Text_IO.Put_Line ("c ERROR: integer" & I'Image & " is not a literal.");
            Success := False;
            return;
         else
            V.Append (Literal_Type (I), AS);

            if not AS then
               Success := False;
               return;
            end if;
         end if;
      end loop;

      Success := False;
   end Consume_Clause;

   -- --------------------------------------------------------------------------

   procedure Consume_PCNF_Line
     (S                : in     String;
      Number_Clauses   :    out Natural;
      Number_Variables :    out Natural;
      Success          :    out Boolean)
   is
      C : Natural := 1;
      SP : Boolean;
   begin
      Number_Clauses := 0;
      Number_Variables := 0;

      if S'Last < S'First then
         -- Nothing to read
         Success  := False;
         return;
      end if;

      -- p cnf X Y
      -- Minimum Length: 9
      if S'Last - C < 8 then
         Success := False;
         return;
      end if;

      if S (C .. C + 5) /= "p cnf " then
         Ada.Text_IO.Put_Line ("c ERROR: incorrect p cnf line.");
         Success := False;
         return;
      end if;

      C := C + 5;

      Consume_Whitespace (S, C);
      if C > 2**16  then
         Success := False;
         return;
      end if;

      Consume_Natural (S, C, Number_Variables, SP);
      if not SP then
         Success := False;
         return;
      end if;

      Consume_Whitespace (S, C);

      if C > 2**16  then
         Success := False;
         return;
      end if;

      Consume_Natural (S, C, Number_Clauses, SP);
      if not SP then
         Success := False;
         return;
      end if;

      Consume_Whitespace (S, C);
      Success := C = S'Last + 1;
   end Consume_PCNF_Line;

end SAT.Parsing;
