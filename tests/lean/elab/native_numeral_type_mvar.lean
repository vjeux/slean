/-!
spec 023 FR114: a numeral makes its own synthetic type metavariable and unifies it with the
expected type (`elabNumLit`'s `mkFreshTypeMVarFor`), so an expected `?α` is assigned that
metavariable, as Lean assigns it: the pairs of a list literal long enough that its macro leaves
their element type unknown (entries 35 on) keep Lean's error contexts, metavariables and output.
-/

open Lean in
macro "small_table%" n:num : term => do
  let entries ← (List.range n.getNat).toArray.mapM fun i =>
    `(($(quote i), $(quote s!"s{i}")))
  `([$entries,*])

def table : List (Nat × String) := small_table% 40

#eval table.length
#eval table.getLast?
example := (fun x => x) 3
example : List Nat := [1, 2, 3].map (· + 1)
def f (n : Nat) : Fin (n + 1) := 0
#check (fun (x : Nat) => x + 1) 2
#check (2 : Int) + 3
#check ((5 : Nat), 6)
