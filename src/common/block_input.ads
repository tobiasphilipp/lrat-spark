--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Reads the proof file in blocks. The body of this package is the only code  --
-- of the proof reader outside SPARK; it just fills a buffer.                 --
--                                                                            --
-- Trusted here: Read changes nothing but Block, Count and Success, and Count --
-- is in its range. Nothing is trusted about the content of the block.        --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

package Block_Input
  with
    SPARK_Mode,
    Abstract_State => Proof_File,
    Initializes    => Proof_File
is
   type Byte is mod 2 ** 8 with Size => 8;

   Block_Size : constant := 2 ** 16;

   subtype Block_Count is Natural range 0 .. Block_Size;
   subtype Block_Index is Block_Count range 1 .. Block_Size;

   type Block_Type is array (Block_Index) of Byte with Component_Size => 8;

   procedure Open
     (Name    : in     String;
      Success :    out Boolean)
     with Global => (In_Out => Proof_File), Always_Terminates;

   -- The next Count bytes of the file are in Block (1 .. Count); Count = 0
   -- designates the end of the file. Success = False designates a read error.
   procedure Read
     (Block   : in out Block_Type;
      Count   :    out Block_Count;
      Success :    out Boolean)
     with Global => (In_Out => Proof_File), Always_Terminates;

   procedure Close
     with Global => (In_Out => Proof_File), Always_Terminates;

end Block_Input;
