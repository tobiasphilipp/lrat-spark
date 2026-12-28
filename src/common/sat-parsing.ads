--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file contains verified parsing routines based on ideas from [1].      --
--                                                                            --
-- [1] https://blog.adacore.com/spark-beyond-normal-termination               --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

with SPARK.Big_Integers;
use SPARK.Big_Integers;

with Literal_Vectors;

package SAT.Parsing
  with SPARK_Mode
is
   use type SPARK.Big_Integers.Big_Integer;

   --  Ghost specification programs to read a number from a string
   --
   function Read_Digit (C : Character) return Big_Natural is
     (if C in '0' .. '9'
      then To_Big_Integer (Character'Pos (C) - Character'Pos ('0'))
      else 0)
     with Ghost;

   function Read_Number (S : String; Last : Integer) return Big_Natural is
     (if Last < S'First then 0
      else Read_Number (S, Last - 1) * 10 + Read_Digit (S (Last)))
       with Ghost,
       Pre  => Last <= S'Last,
       Post => (for all I in S'Range =>
                  (if I < Last then Read_Number (S, I) <= Read_Number'Result)),
       Subprogram_Variant => (Decreases => Last);

   function Read_Number (S : String) return Big_Natural is
     (Read_Number (S, S'Last))
       with Ghost,
       Post => (for all I in S'Range => Read_Number (S, I) <= Read_Number'Result);

   procedure Consume_Natural
     (S       : in     String;
      C       : in out Natural;
      Result  :    out Natural;
      Success :    out Boolean)
     with
       Pre => C <= 2**16 and S'Length < 2**16 and S'First = 1,
       Post =>
         (if Success then
            C > C'Old and then
              C <= 2**16 + 1 and then
              Read_Number (S (C'Old .. C - 1)) = To_Big_Integer (Result)
         );

   procedure Consume_Integer
     (S : in String;
      C : in out Natural;
      Result : out Integer;
      Success : out Boolean)
     with Pre => C <= 2**16 and S'Length < 2**16 and S'First = 1,
     Post => (if Success then C > C'Old and C <= 2**16 + 1);

   procedure Consume_Whitespace
     (S : in     String;
      C : in out Natural)
     with
       Pre => S'Length < 2**16 and C <= 2**16 + 1,
     Post => (C >= C'Old);

   -- Strict: the clause must extend to the end of the line.
   -- Non-strict: parsing may stop after the terminating zero.
   procedure Consume_Clause
     (S       : in     String;
      Strict  : in     Boolean;
      C       : in out Natural;
      V       : in out Literal_Vectors.Vector;
      Success :    out Boolean)
     with Pre => V.Is_Valid and C < 2**16 and S'Length < 2**16 and S'First = 1,
     Post => (if Success then V.Is_Valid and
                (if Strict then C > S'Last else C > C'Old));

   procedure Consume_PCNF_Line
     (S                : in     String;
      Number_Clauses   :    out Natural;
      Number_Variables :    out Natural;
      Success          :    out Boolean)
     with Pre => S'Length < 2**16 and S'First = 1;

end SAT.Parsing;
