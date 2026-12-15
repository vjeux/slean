import Lean

/-! The fast kernel checks unsafe definitions, partial definitions and unsafe or partial mutual
blocks (spec 014 FR15) as the reference does: an unsafe definition sees itself, a partial one is
checked as a safe one alone (`add_definition`), and a block's members see each other while their
values are checked (`add_mutual`). -/

open Lean

unsafe def spin (n : Nat) : Nat := spin (n + 1)

partial def count (n : Nat) : Nat := if n = 0 then 0 else count (n - 1)

mutual
unsafe def ev : Nat → Bool
  | 0 => true
  | n + 1 => od n
unsafe def od : Nat → Bool
  | 0 => false
  | n + 1 => ev n
end

mutual
partial def ev' : Nat → Bool
  | 0 => true
  | n + 1 => od' n
partial def od' : Nat → Bool
  | 0 => false
  | n + 1 => ev' n
end

run_meta addDecl <| .defnDecl { name := `seven, levelParams := [], type := .const ``Nat [], value := .lit (.natVal 7), hints := .opaque, safety := .partial }

#eval ev 4
#eval od' 3
#eval count 5
#print axioms seven
