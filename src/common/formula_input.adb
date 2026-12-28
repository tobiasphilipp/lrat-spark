--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file contains the body of package Formula_Input.                      --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

package body Formula_Input
  with SPARK_Mode
is
   use Block_Input;

   Line_Feed : constant Byte := 10;
   Page_Mark : constant Byte := 12;
   Comment   : constant Byte := Character'Pos ('c');

   -- --------------------------------------------------------------------------

   -- Looks for the next byte, Block (Used + 1), without consuming it.
   -- Found = False designates the end of the file or, with Success = False, a
   -- read error.
   procedure Peek
     (Reader  : in out Reader_Type;
      Found   :    out Boolean;
      Success :    out Boolean)
     with
       Inline,
       Always_Terminates,
       Post => Found = (Reader.Used < Reader.Count) and then
               (if Found then Success)
   is
   begin
      Success := True;

      if Reader.Used >= Reader.Count then
         Reader.Used := 0;
         Block_Input.Read (Reader.Block, Reader.Count, Success);

         if not Success then
            Reader.Count := 0;
         end if;
      end if;

      Found := Reader.Used < Reader.Count;
   end Peek;

   -- --------------------------------------------------------------------------

   procedure Open
     (Reader   :    out Reader_Type;
      Filename : in     String;
      Success  :    out Boolean)
   is
   begin
      Reader := (others => <>);
      Block_Input.Open (Filename, Success);
   end Open;

   -- --------------------------------------------------------------------------

   procedure Close
   is
   begin
      Block_Input.Close;
   end Close;

   -- --------------------------------------------------------------------------

   procedure Test_End
     (Reader  : in out Reader_Type;
      Ended   :    out Boolean;
      Success :    out Boolean)
   is
      Found : Boolean;
   begin
      Peek (Reader, Found, Success);

      if not Found then
         Ended := True;
         return;
      end if;

      if not Reader.Before_Line_Feed then
         if Reader.Block (Reader.Used + 1) /= Line_Feed then
            Ended := False;
            return;
         end if;

         Reader.Used := Reader.Used + 1;
         Reader.Before_Line_Feed := True;

         Peek (Reader, Found, Success);

         if not Found then
            Ended := True;
            return;
         end if;
      end if;

      if not Reader.Before_Page_Mark
        and then Reader.Block (Reader.Used + 1) = Page_Mark
      then
         Reader.Used := Reader.Used + 1;
         Reader.Before_Page_Mark := True;

         Peek (Reader, Found, Success);
      end if;

      Ended := not Found;
   end Test_End;

   -- --------------------------------------------------------------------------

   -- Skips a page mark behind the line feed that was consumed
   procedure Skip_Page_Mark
     (Reader  : in out Reader_Type;
      Success :    out Boolean)
     with
       Inline,
       Always_Terminates
   is
      Found : Boolean;
   begin
      Peek (Reader, Found, Success);

      if Found and then Reader.Block (Reader.Used + 1) = Page_Mark then
         Reader.Used := Reader.Used + 1;
      end if;
   end Skip_Page_Mark;

   -- --------------------------------------------------------------------------

   -- Consumes all bytes up to a line feed and this line feed, or all bytes up to
   -- the end of the file. The number of bytes is not bounded; the file is
   -- finite, but this is not known here, hence the counter.
   procedure Skip_Line
     (Reader  : in out Reader_Type;
      Success :    out Boolean)
     with
       Always_Terminates
   is
      Found : Boolean;
   begin
      for Block_Number in 1 .. Integer'Last
      loop
         Peek (Reader, Found, Success);

         if not Found then
            return;
         end if;

         while Reader.Used < Reader.Count
         loop
            pragma Loop_Variant (Increases => Reader.Used);

            Reader.Used := Reader.Used + 1;

            if Reader.Block (Reader.Used) = Line_Feed then
               Skip_Page_Mark (Reader, Success);
               return;
            end if;
         end loop;
      end loop;

      Success := False;
   end Skip_Line;

   -- --------------------------------------------------------------------------

   procedure Skip_Comments
     (Reader  : in out Reader_Type;
      Success :    out Boolean)
   is
      Found : Boolean;
   begin
      Success := True;

      if Reader.Before_Line_Feed or else Reader.Within_Line then
         return;
      end if;

      for Comment_Number in 1 .. Integer'Last
      loop
         Peek (Reader, Found, Success);

         if not Found or else Reader.Block (Reader.Used + 1) /= Comment then
            return;
         end if;

         Skip_Line (Reader, Success);

         if not Success then
            return;
         end if;
      end loop;

      Success := False;
   end Skip_Comments;

   -- --------------------------------------------------------------------------

   procedure Get_Line
     (Reader  : in out Reader_Type;
      Line    : in out String;
      Last    :    out Natural;
      Success :    out Boolean)
   is
      Found : Boolean;
   begin
      Last := 0;
      Reader.Within_Line := False;

      if Reader.Before_Line_Feed then
         Reader.Before_Line_Feed := False;
         Reader.Before_Page_Mark := False;
         Skip_Page_Mark (Reader, Success);
         return;
      end if;

      while Last < Line'Last
      loop
         pragma Loop_Invariant (Last < Line'Last);
         pragma Loop_Variant (Increases => Last);

         Peek (Reader, Found, Success);

         if not Found then
            -- The last line may end without a line feed
            Success := Success and then Last > 0;
            return;
         end if;

         declare
            Used  : constant Block_Count := Reader.Used;
            Start : constant Natural := Last;
            Size  : constant Positive :=
              Integer'Min (Reader.Count - Used, Line'Last - Start);
            B     : Byte;
         begin
            for I in 1 .. Size
            loop
               B := Reader.Block (Used + I);

               if B = Line_Feed then
                  Last := Start + I - 1;
                  Reader.Used := Used + I;
                  Skip_Page_Mark (Reader, Success);
                  return;
               end if;

               Line (Start + I) := Character'Val (B);
            end loop;

            Last := Start + Size;
            Reader.Used := Used + Size;
         end;
      end loop;

      -- Line is full. The line still fits if the file or the line ends here.
      Peek (Reader, Found, Success);

      if not Found then
         if not Success then
            Last := 0;
         end if;
         return;
      end if;

      if Reader.Block (Reader.Used + 1) = Line_Feed then
         Reader.Used := Reader.Used + 1;
         Skip_Page_Mark (Reader, Success);
         return;
      end if;

      -- The line is too long. Splitting it would change the formula.
      Reader.Within_Line := True;
      Success := False;
   end Get_Line;

end Formula_Input;
