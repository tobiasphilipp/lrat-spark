--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Reads the formula file line by line from blocks. It replaces               --
-- Ada.Text_IO.Get_Line and End_Of_File and delivers lines as follows:        --
--                                                                            --
-- * A line ends with a line feed or the end of the file.                     --
-- * A line that does not fit into Line is an error: Get_Line fills Line and  --
--   reports Success = False with Last = Line'Last. It never splits a line.   --
-- * A form feed directly behind a line feed is a page mark and is skipped.   --
-- * The file ends if nothing but one line feed, with or without a page mark, --
--   is left.                                                                 --
--                                                                            --
-- A comment is a line whose first character is c. Skip_Comments consumes it  --
-- up to its line feed, however long it is.                                   --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

with Block_Input;

package Formula_Input
  with SPARK_Mode
is
   type Reader_Type is private;

   procedure Open
     (Reader   :    out Reader_Type;
      Filename : in     String;
      Success  :    out Boolean)
     with Always_Terminates;

   procedure Close
     with Always_Terminates;

   -- Ended designates the end of the file. After an error Ended is True.
   procedure Test_End
     (Reader  : in out Reader_Type;
      Ended   :    out Boolean;
      Success :    out Boolean)
     with
       Always_Terminates,
       Post => (if not Success then Ended);

   -- Consumes all comment lines before the next other line. Nothing happens if
   -- the last line was delivered only in part.
   procedure Skip_Comments
     (Reader  : in out Reader_Type;
      Success :    out Boolean)
     with Always_Terminates;

   -- The next line is Line (1 .. Last). Success = False designates a read error,
   -- that there is no further line, or, with Last = Line'Last, that the line is
   -- longer than Line.
   procedure Get_Line
     (Reader  : in out Reader_Type;
      Line    : in out String;
      Last    :    out Natural;
      Success :    out Boolean)
     with
       Always_Terminates,
       Pre  => Line'First = 1 and then Line'Last in 1 .. 2 ** 16,
       Post => Last <= Line'Last;

private

   type Reader_Type is record
      Block  : Block_Input.Block_Type := (others => 0);
      Count  : Block_Input.Block_Count := 0;

      -- The bytes Block (1 .. Used) are consumed
      Used   : Block_Input.Block_Count := 0;

      -- The line feed at the end of the current line is already consumed by
      -- Test_End, but not yet delivered by Get_Line
      Before_Line_Feed : Boolean := False;

      -- The same for the page mark behind this line feed
      Before_Page_Mark : Boolean := False;

      -- The last call of Get_Line found a line longer than Line
      Within_Line : Boolean := False;
   end record;

end Formula_Input;
