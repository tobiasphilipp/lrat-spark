--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file contains the reader for LRAT proofs, text and binary.            --
--                                                                            --
-- The proof file is untrusted: whatever the reader returns is checked by     --
-- SAT.LRAT, and a wrongly read step can only lead to a rejection. Therefore  --
-- the reader needs the absence of run-time errors and valid vectors, but no  --
-- correctness specification. This is different for the formula; its parser   --
-- is SAT.Parsing.                                                            --
--                                                                            --
-- Binary format, as written by CaDiCaL (--lrat=true --binary=true):          --
--                                                                            --
--    'a' id literal* 0 hint* 0                                               --
--    'd' id* 0                                                               --
--                                                                            --
-- Every number x, ids included, is the unsigned number 2 * |x| + (x < 0) in  --
-- base 128, least significant digit first; all bytes but the last have the   --
-- most significant bit set.                                                  --
--                                                                            --
-- Text format, one step per line, numbers are separated by spaces:           --
--                                                                            --
--    id literal* 0 hint* 0                                                   --
--    id d id* 0                                                              --
--                                                                            --
-- A file is binary iff its first byte is 'a' or 'd'. This is unambiguous     --
-- because a step in the text format starts with the digits of its id.        --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

with Block_Input;
with Integer_Vectors;

package SAT.Proof_Reading
  with SPARK_Mode
is
   type Reader_Type is private;

   type Step_Type is
     (Learn,        -- Id, Clause (0 .. Length - 1) and Numbers (the hints) are set
      Delete,       -- Numbers (the ids of the clauses) is set
      End_Of_Proof, -- the file ends before the first byte of a step
      Invalid);     -- syntax error, truncated file, read error, no memory

   -- The first block is read to detect the format.
   procedure Open
     (Reader   :    out Reader_Type;
      Filename : in     String;
      Success  :    out Boolean)
     with Always_Terminates;

   procedure Close
     with Always_Terminates;

   -- The literals are written into the buffer Clause; a longer clause is Invalid.
   procedure Read_Step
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
               (if Step /= Invalid then Integer_Vectors.Is_Valid (Numbers)) and then
               (if Step = Learn then Id > 0);

private

   type Reader_Type is record
      Block  : Block_Input.Block_Type := (others => 0);
      Count  : Block_Input.Block_Count := 0;

      -- The bytes Block (1 .. Used) are consumed
      Used   : Block_Input.Block_Count := 0;

      -- Number of blocks that may still be read. It only bounds the loops (a
      -- limit of 2 ** 47 bytes).
      Budget : Natural := Natural'Last;

      Binary : Boolean := False;
   end record;

end SAT.Proof_Reading;
