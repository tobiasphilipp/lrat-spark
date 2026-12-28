--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file contains the body of package SAT.Proof_Reading.                  --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

with Interfaces; use Interfaces;

package body SAT.Proof_Reading
  with SPARK_Mode
is
   use Block_Input;

   Letter_A     : constant Byte := Character'Pos ('a');
   Letter_D     : constant Byte := Character'Pos ('d');
   Digit_0      : constant Byte := Character'Pos ('0');
   Digit_9      : constant Byte := Character'Pos ('9');
   Minus        : constant Byte := Character'Pos ('-');
   Space        : constant Byte := Character'Pos (' ');
   New_Line     : constant Byte := 10;

   type Status_Type is
     (Available,    -- the value was read
      End_Of_File,  -- there is no further byte
      Error);

   -- The reader Now has consumed more than the reader Before. The three numbers
   -- are passed because copies of the reader are expensive.
   function Progress
     (Budget_Before, Used_Before : Natural;
      Now                        : Reader_Type) return Boolean
   is (Now.Budget < Budget_Before or else
         (Now.Budget = Budget_Before and then Now.Used > Used_Before))
     with Ghost;

   -- --------------------------------------------------------------------------

   procedure Refill
     (Reader : in out Reader_Type;
      Status :    out Status_Type)
     with
       Always_Terminates,
       Post => (if Status /= Error then
                  Reader.Budget < Reader.Budget'Old) and then
               (if Status = Available then
                  Reader.Used = 0 and then
                  Reader.Count > 0)
   is
      Success : Boolean;
   begin
      if Reader.Budget = 0 then
         Status := Error;
         return;
      end if;

      Reader.Budget := Reader.Budget - 1;
      Reader.Used := 0;
      Block_Input.Read (Reader.Block, Reader.Count, Success);

      if not Success then
         Reader.Count := 0;
         Status := Error;
      elsif Reader.Count = 0 then
         Status := End_Of_File;
      else
         Status := Available;
      end if;
   end Refill;

   -- --------------------------------------------------------------------------

   procedure Next_Byte
     (Reader : in out Reader_Type;
      B      :    out Byte;
      Status :    out Status_Type)
     with
       Inline,
       Always_Terminates,
       Post => (if Status /= Error then
                  Progress (Reader.Budget'Old, Reader.Used'Old, Reader))
   is
   begin
      if Reader.Used >= Reader.Count then
         Refill (Reader, Status);

         if Status /= Available then
            B := 0;
            return;
         end if;
      end if;

      Reader.Used := Reader.Used + 1;
      B := Reader.Block (Reader.Used);
      Status := Available;
   end Next_Byte;

   -- --------------------------------------------------------------------------

   procedure Open
     (Reader   :    out Reader_Type;
      Filename : in     String;
      Success  :    out Boolean)
   is
      Status : Status_Type;
   begin
      Reader := (others => <>);

      Block_Input.Open (Filename, Success);

      if Success then
         Refill (Reader, Status);

         Success := Status /= Error;
         Reader.Binary :=
           Status = Available and then Reader.Block (1) in Letter_A | Letter_D;
      end if;
   end Open;

   -- --------------------------------------------------------------------------

   procedure Close
   is
   begin
      Block_Input.Close;
   end Close;

   -- --------------------------------------------------------------------------

   -- A number of the binary format has at most that many bytes
   Max_Number_Bytes : constant := 5;

   -- Reads the code 2 * |x| + (x < 0) of a number byte by byte, across the
   -- border of two blocks. It is rejected if the file ends and if it does not
   -- fit into 32 bits.
   procedure Next_Code_At_Border
     (Reader : in out Reader_Type;
      Code   :    out Unsigned_32;
      Status :    out Status_Type)
     with
       No_Inline,
       Always_Terminates,
       Post => (if Status = Available then
                  Progress (Reader.Budget'Old, Reader.Used'Old, Reader))
   is
      B : Byte;

      Budget_Before : constant Natural := Reader.Budget with Ghost;
      Used_Before   : constant Natural := Reader.Used with Ghost;
   begin
      Code := 0;

      for I in 0 .. Max_Number_Bytes - 1
      loop
         pragma Loop_Invariant
           (if I = 0 then
              Reader.Budget = Budget_Before and then Reader.Used = Used_Before
            else
              Progress (Budget_Before, Used_Before, Reader));

         Next_Byte (Reader, B, Status);

         if Status /= Available
           or else (I = Max_Number_Bytes - 1 and then B > 15) -- > 32 bits
         then
            Status := Error;
            return;
         end if;

         Code := Code or Shift_Left (Unsigned_32 (B and 127), 7 * I);

         if B < 128 then
            return;
         end if;
      end loop;

      Status := Error;
   end Next_Code_At_Border;

   -- --------------------------------------------------------------------------

   -- The same if the number is completely in the block: one test for the end of
   -- the block instead of one for every byte.
   procedure Next_Code_In_Block
     (Reader : in out Reader_Type;
      Code   :    out Unsigned_32;
      Status :    out Status_Type)
     with
       Inline,
       Always_Terminates,
       Pre  => Reader.Count - Reader.Used >= Max_Number_Bytes,
       Post => Reader.Budget = Reader.Budget'Old and then
               Reader.Used > Reader.Used'Old
   is
      Start : constant Block_Count := Reader.Used;
      B     : Unsigned_32;
   begin
      Status := Available;

      B := Unsigned_32 (Reader.Block (Start + 1));
      Code := B and 127;
      Reader.Used := Start + 1;

      if B >= 128 then
         B := Unsigned_32 (Reader.Block (Start + 2));
         Code := Code or Shift_Left (B and 127, 7);
         Reader.Used := Start + 2;

         if B >= 128 then
            B := Unsigned_32 (Reader.Block (Start + 3));
            Code := Code or Shift_Left (B and 127, 14);
            Reader.Used := Start + 3;

            if B >= 128 then
               B := Unsigned_32 (Reader.Block (Start + 4));
               Code := Code or Shift_Left (B and 127, 21);
               Reader.Used := Start + 4;

               if B >= 128 then
                  B := Unsigned_32 (Reader.Block (Start + 5));
                  Code := Code or Shift_Left (B and 15, 28);
                  Reader.Used := Start + 5;

                  if B > 15 then -- more than 32 bits
                     Status := Error;
                  end if;
               end if;
            end if;
         end if;
      end if;
   end Next_Code_In_Block;

   -- --------------------------------------------------------------------------

   -- Reads one number of the binary format. It is rejected if the file ends, if
   -- it does not fit into 32 bits, and if it is the negative zero.
   procedure Next_Binary_Number
     (Reader : in out Reader_Type;
      Value  :    out Integer;
      Status :    out Status_Type)
     with
       Inline,
       Always_Terminates,
       Post => Value > Integer'First and then
               (if Status = Available then
                  Progress (Reader.Budget'Old, Reader.Used'Old, Reader))
   is
      Code : Unsigned_32;
   begin
      if Reader.Count - Reader.Used >= Max_Number_Bytes then
         Next_Code_In_Block (Reader, Code, Status);
      else
         Next_Code_At_Border (Reader, Code, Status);
      end if;

      if Code = 1 then
         Status := Error;
      end if;

      Value := Integer (Shift_Right (Code, 1));

      if (Code and 1) /= 0 then
         Value := -Value;
      end if;
   end Next_Binary_Number;

   -- --------------------------------------------------------------------------

   -- Reads one number of the text format and the character behind it, which has
   -- to be a space, the end of the line or the end of the file. Line_End
   -- designates the latter two.
   procedure Next_Text_Number
     (Reader   : in out Reader_Type;
      Value    :    out Integer;
      Line_End :    out Boolean;
      Is_D     :    out Boolean; -- the letter 'd' instead of a number
      Status   :    out Status_Type)
     with
       Always_Terminates,
       Post => Value > Integer'First and then
               (if Status = Available then
                  Progress (Reader.Budget'Old, Reader.Used'Old, Reader))
   is
      B        : Byte;
      Negative : Boolean := False;
      N        : Natural := 0;
      Digit    : Natural range 0 .. 9;

      Budget_Before : constant Natural := Reader.Budget with Ghost;
      Used_Before   : constant Natural := Reader.Used with Ghost;
   begin
      Value := 0;
      Line_End := False;
      Is_D := False;

      loop
         Next_Byte (Reader, B, Status);

         if Status /= Available then
            -- only here, before the number, the end of the file is reported
            return;
         end if;

         pragma Loop_Invariant (Progress (Budget_Before, Used_Before, Reader));
         pragma Loop_Variant
           (Decreases => Reader.Budget, Increases => Reader.Used);

         exit when B /= Space;
      end loop;

      if B = Letter_D then
         Is_D := True;
         return;
      end if;

      if B = Minus then
         Negative := True;
         Next_Byte (Reader, B, Status);

         if Status /= Available then
            Status := Error;
            return;
         end if;
      end if;

      if B not in Digit_0 .. Digit_9 then
         Status := Error;
         return;
      end if;

      loop
         pragma Loop_Invariant (B in Digit_0 .. Digit_9);
         pragma Loop_Invariant (Progress (Budget_Before, Used_Before, Reader));
         pragma Loop_Variant
           (Decreases => Reader.Budget, Increases => Reader.Used);

         Digit := Natural (B - Digit_0);

         if N > (Integer'Last - Digit) / 10 then
            Status := Error;
            return;
         end if;

         N := N * 10 + Digit;

         Next_Byte (Reader, B, Status);

         if Status = Error then
            return;
         elsif Status = End_Of_File then
            Line_End := True;
            exit;
         end if;

         exit when B not in Digit_0 .. Digit_9;
      end loop;

      if not Line_End and then B = New_Line then
         Line_End := True;
      elsif not Line_End and then B /= Space then
         Status := Error;
         return;
      end if;

      Value := (if Negative then -N else N);
      Status := Available;
   end Next_Text_Number;

   -- --------------------------------------------------------------------------

   -- A number of a list in the text format; the letter 'd' is an error there.
   procedure Next_Number
     (Reader   : in out Reader_Type;
      Value    :    out Integer;
      Line_End :    out Boolean;
      Success  :    out Boolean)
     with
       Always_Terminates,
       Post => Value > Integer'First and then
               (if Success then
                  Progress (Reader.Budget'Old, Reader.Used'Old, Reader))
   is
      Is_D   : Boolean;
      Status : Status_Type;
   begin
      Next_Text_Number (Reader, Value, Line_End, Is_D, Status);
      Success := Status = Available and then not Is_D;
   end Next_Number;

   -- --------------------------------------------------------------------------

   -- Reads the numbers up to the zero, which is not stored.
   procedure Read_Numbers
     (Reader   : in out Reader_Type;
      V        : in out Integer_Vectors.Vector;
      Line_End :    out Boolean;
      Success  :    out Boolean)
     with
       Always_Terminates,
       Pre  => Integer_Vectors.Is_Valid (V),
       Post => (if Success then Integer_Vectors.Is_Valid (V))
   is
      Value : Integer;
   begin
      Integer_Vectors.Clear (V);

      loop
         pragma Loop_Invariant (Integer_Vectors.Is_Valid (V));
         pragma Loop_Variant
           (Decreases => Reader.Budget, Increases => Reader.Used);

         Next_Number (Reader, Value, Line_End, Success);

         if not Success or else Value = 0 then
            return;
         end if;

         -- A line of the text format must not end before the zero
         if Line_End then
            Success := False;
            return;
         end if;

         Integer_Vectors.Append (V, Value, Success);

         if not Success then
            return;
         end if;
      end loop;
   end Read_Numbers;

   -- --------------------------------------------------------------------------

   procedure Read_Literals
     (Reader  : in out Reader_Type;
      Value   : in     Integer; -- the first number, already read
      Clause  : in out Clause_Type;
      Length  :    out Natural;
      Success :    out Boolean)
     with
       Always_Terminates,
       Post => Length <= Clause'Length
   is
      L        : Integer := Value;
      Line_End : Boolean;
   begin
      Length := 0;
      Success := True;

      while L /= 0
      loop
         pragma Loop_Invariant (Length <= Clause'Length);
         pragma Loop_Variant
           (Decreases => Reader.Budget, Increases => Reader.Used);

         if L not in Literal_Type or else Length >= Clause'Length then
            Success := False;
            return;
         end if;

         Clause (Length) := L;
         Length := Length + 1;

         Next_Number (Reader, L, Line_End, Success);

         -- The hints follow on the same line
         if not Success or else Line_End then
            Success := False;
            return;
         end if;
      end loop;
   end Read_Literals;

   -- --------------------------------------------------------------------------

   -- Skips the spaces behind the last zero of a line.
   procedure Skip_Line_End
     (Reader  : in out Reader_Type;
      Success :    out Boolean)
     with Always_Terminates
   is
      B      : Byte;
      Status : Status_Type;
   begin
      loop
         pragma Loop_Variant
           (Decreases => Reader.Budget, Increases => Reader.Used);

         Next_Byte (Reader, B, Status);

         if Status /= Available then
            Success := Status = End_Of_File;
            return;
         elsif B /= Space then
            Success := B = New_Line;
            return;
         end if;
      end loop;
   end Skip_Line_End;

   -- --------------------------------------------------------------------------

   -- Read_Numbers for the binary format
   procedure Read_Binary_Numbers
     (Reader  : in out Reader_Type;
      V       : in out Integer_Vectors.Vector;
      Success :    out Boolean)
     with
       Always_Terminates,
       Pre  => Integer_Vectors.Is_Valid (V),
       Post => (if Success then Integer_Vectors.Is_Valid (V))
   is
      Value  : Integer;
      Status : Status_Type;
   begin
      Integer_Vectors.Clear (V);

      loop
         pragma Loop_Invariant (Integer_Vectors.Is_Valid (V));
         pragma Loop_Variant
           (Decreases => Reader.Budget, Increases => Reader.Used);

         Next_Binary_Number (Reader, Value, Status);

         if Status /= Available or else Value = 0 then
            Success := Status = Available;
            return;
         end if;

         Integer_Vectors.Append (V, Value, Success);

         if not Success then
            return;
         end if;
      end loop;
   end Read_Binary_Numbers;

   -- --------------------------------------------------------------------------

   -- Read_Literals for the binary format
   procedure Read_Binary_Literals
     (Reader  : in out Reader_Type;
      Clause  : in out Clause_Type;
      Length  :    out Natural;
      Success :    out Boolean)
     with
       Always_Terminates,
       Post => Length <= Clause'Length
   is
      Value  : Integer;
      Status : Status_Type;
   begin
      Length := 0;

      loop
         pragma Loop_Invariant (Length <= Clause'Length);
         pragma Loop_Variant
           (Decreases => Reader.Budget, Increases => Reader.Used);

         Next_Binary_Number (Reader, Value, Status);

         if Status /= Available or else Value = 0 then
            Success := Status = Available;
            return;
         end if;

         if Value not in Literal_Type or else Length >= Clause'Length then
            Success := False;
            return;
         end if;

         Clause (Length) := Value;
         Length := Length + 1;
      end loop;
   end Read_Binary_Literals;

   -- --------------------------------------------------------------------------

   procedure Read_Binary_Step
     (Reader  : in out Reader_Type;
      Step    :    out Step_Type;
      Id      :    out Natural;
      Clause  : in out Clause_Type;
      Length  :    out Natural;
      Numbers : in out Integer_Vectors.Vector)
     with
       Always_Terminates,
       Pre  => Integer_Vectors.Is_Valid (Numbers) and then
               Reader.Binary,
       Post => Length <= Clause'Length and then
               (if Step /= Invalid then
                  Integer_Vectors.Is_Valid (Numbers)) and then
               (if Step = Learn then Id > 0)
   is
      B        : Byte;
      Status   : Status_Type;
      Value    : Integer;
      Success  : Boolean;
   begin
      Id := 0;
      Length := 0;
      Step := Invalid;

      Next_Byte (Reader, B, Status);

      if Status = End_Of_File then
         Step := End_Of_Proof;

      elsif Status = Available and then B = Letter_D then
         Read_Binary_Numbers (Reader, Numbers, Success);

         if Success then
            Step := Delete;
         end if;

      elsif Status = Available and then B = Letter_A then
         Next_Binary_Number (Reader, Value, Status);

         if Status /= Available or else Value <= 0 then
            return;
         end if;

         Id := Value;

         Read_Binary_Literals (Reader, Clause, Length, Success);

         if not Success then
            return;
         end if;

         Read_Binary_Numbers (Reader, Numbers, Success);

         if Success then
            Step := Learn;
         end if;
      end if;
   end Read_Binary_Step;

   -- --------------------------------------------------------------------------

   procedure Read_Text_Step
     (Reader  : in out Reader_Type;
      Step    :    out Step_Type;
      Id      :    out Natural;
      Clause  : in out Clause_Type;
      Length  :    out Natural;
      Numbers : in out Integer_Vectors.Vector)
     with
       Always_Terminates,
       Pre  => Integer_Vectors.Is_Valid (Numbers),
       Post => Length <= Clause'Length and then
               (if Step /= Invalid then
                  Integer_Vectors.Is_Valid (Numbers)) and then
               (if Step = Learn then Id > 0)
   is
      Status   : Status_Type;
      Value    : Integer;
      Line_End : Boolean;
      Is_D     : Boolean;
      Success  : Boolean;
   begin
      Id := 0;
      Length := 0;
      Step := Invalid;

      Next_Text_Number (Reader, Value, Line_End, Is_D, Status);

      if Status = End_Of_File then
         Step := End_Of_Proof;
         return;
      elsif Status = Error or else Is_D or else Line_End or else Value <= 0 then
         return;
      end if;

      Id := Value;

      Next_Text_Number (Reader, Value, Line_End, Is_D, Status);

      if Status /= Available or else Line_End then
         return;
      end if;

      if not Is_D then
         Read_Literals (Reader, Value, Clause, Length, Success);

         if not Success then
            return;
         end if;
      end if;

      Read_Numbers (Reader, Numbers, Line_End, Success);

      if Success and then not Line_End then
         Skip_Line_End (Reader, Success);
      end if;

      if Success then
         Step := (if Is_D then Delete else Learn);
      end if;
   end Read_Text_Step;

   -- --------------------------------------------------------------------------

   procedure Read_Step
     (Reader  : in out Reader_Type;
      Step    :    out Step_Type;
      Id      :    out Natural;
      Clause  : in out Clause_Type;
      Length  :    out Natural;
      Numbers : in out Integer_Vectors.Vector)
   is
   begin
      if Reader.Binary then
         Read_Binary_Step (Reader, Step, Id, Clause, Length, Numbers);
      else
         Read_Text_Step (Reader, Step, Id, Clause, Length, Numbers);
      end if;
   end Read_Step;

end SAT.Proof_Reading;
