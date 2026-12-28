--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file instantiates the vector for integers.                            --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

pragma Unevaluated_Use_Of_Old (Allow);

with Vector;

package Integer_Vectors is new
  Vector
    (Element_Type => Integer, Magic_Element => 0);
