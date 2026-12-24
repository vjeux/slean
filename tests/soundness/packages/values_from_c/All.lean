import Values

/-! By functions of Lean's own library, which stock Lean runs as C wherever they are called from. -/

@[noinline] def bySet (n : UInt32) : List Nat := [3, 1, 2].mergeSort fun _ _ => flag n
@[noinline] def allSet (n : UInt32) : Bool := [flag n, true].all id
@[noinline] def anySet (n : UInt32) : Bool := [flag n, false].any id
@[noinline] def often (n : UInt32) : Nat :=
  (List.range 5000).foldl (fun s k => if [flag n, k != 7].all id then s + 1 else s) 0

def all : List String :=
  [sayFlag (flag 4), sayFlag (flag 3), sayYes (flag 4), sayYes (flag 3), toString (count [flag 4, flag 3, flag 6])]
    ++ [0, 1, 2, 7].map (sayOrder <| order ·)
    ++ [2, 7].map (sayPick <| pick ·)
    ++ [sayHalf (half 3), sayHalf (half 8), toString (isOdd (half 3)), toString (isOdd (half 8))]
    ++ [bySet 4, bySet 3].map toString ++ [allSet 4, allSet 3, anySet 4, anySet 3].map toString
    ++ [often 4, often 3].map toString

def expected : List String :=
  ["set", "clear", "yes", "no", "2", "lt", "eq", "gt", "gt", "neither", "neither", "odd", "4", "true", "false",
    "[3, 1, 2]", "[2, 1, 3]", "true", "false", "true", "false", "4999", "0"]
