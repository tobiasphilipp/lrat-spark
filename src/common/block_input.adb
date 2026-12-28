--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file contains the body of package Block_Input.                        --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

with GNAT.OS_Lib; use GNAT.OS_Lib;

package body Block_Input
  with SPARK_Mode => Off
is
   File : File_Descriptor := Invalid_FD;

   procedure Open
     (Name    : in     String;
      Success :    out Boolean)
   is
   begin
      File := Open_Read (Name, Binary);
      Success := File /= Invalid_FD;
   end Open;

   procedure Read
     (Block   : in out Block_Type;
      Count   :    out Block_Count;
      Success :    out Boolean)
   is
      N : constant Integer := Read (File, Block'Address, Block_Size);
   begin
      -- The compiler switch -gnatp removes the range check, hence this test
      Success := N in Block_Count;
      Count := (if N in Block_Count then N else 0);
   end Read;

   procedure Close
   is
   begin
      Close (File);
      File := Invalid_FD;
   end Close;

end Block_Input;
