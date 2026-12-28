--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file contains the main entry point of multiple proof checkers.        --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

with Ada.Text_IO;
with Ada.Command_Line; use Ada.Command_Line;

with SAT.LRAT;

procedure Checker
with
  SPARK_Mode
is
   RV_Success : constant := 0;
   RV_Failure : constant := 10;
begin
   if Argument_Count /= 2 then
      Ada.Text_IO.Put_Line ("cnf proof");
      Set_Exit_Status (RV_Failure);
      return;
   end if;

   declare
      File_Name  : String := Argument (1);
      Proof_Name : String := Argument (2);
      Result     : SAT.LRAT.Operation_Result_Type;
      use type SAT.LRAT.Operation_Result_Type;
   begin
      SAT.LRAT.Check (File_Name, Proof_Name, Result);
      if Result = SAT.LRAT.Successful then
         Ada.Text_IO.Put_Line
           ("s VERIFIED UNSAT");
         Set_Exit_Status (RV_Success);
      else
         Ada.Text_IO.Put_Line ("s UNKNOWN");
         Set_Exit_Status (RV_Failure);
      end if;
   end;
end Checker;
