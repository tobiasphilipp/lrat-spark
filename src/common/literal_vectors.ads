--------------------------------------------------------------------------------
--                                                                            --
-- Verified Datastructures and Algorithms for Satisfiability Testing          --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- This file instantiates the vector for literals.                            --
--                                                                            --
--------------------------------------------------------------------------------
--                                                                            --
-- Copyright (C) 2021-2026, Tobias Philipp                                    --
--                                                                            --
--------------------------------------------------------------------------------

pragma Unevaluated_Use_Of_Old (Allow);

with Vector;
with SAT;

package Literal_Vectors
is new
    Vector
      (Element_Type => SAT.Literal_Type, Magic_Element => 1);
