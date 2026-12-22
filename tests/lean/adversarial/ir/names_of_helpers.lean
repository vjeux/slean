/-!
Adversarial IR test (spec 040 FR92, spec 047 FR1): constants that have the names the compiler gives a
function's helpers. Nothing reserves `adds._closed_2`, the compiler's name for `4 ^ 40` in `adds`: here
constants without code have the names of all the helpers that `adds`, `takes` and `sums` can get, with
types that say a number is small. A compiler that took the type of the constant for the helper's
would leave out the test for a big number and add pointers.
-/

noncomputable def adds._closed_0 : Fin 4 := 2
noncomputable def adds._closed_1 : Fin 4 := 2
noncomputable def adds._closed_2 : Fin 4 := 2
axiom adds._closed_3 : Fin 4

@[noinline] def adds (n : Fin 100) : Nat := n.val + (Array.range 4).size ^ 40

noncomputable def takes._lam_0 (_ : Fin 4) : Fin 4 := 2
noncomputable def takes._redArg (_ : Fin 4) : Fin 4 := 2
noncomputable def takes._closed_0 : { n : Nat // n < 10 } := ⟨2, by decide⟩
axiom takes._closed_1 : BitVec 3
axiom takes._lam_1 : (_ : BitVec 3) → BitVec 3

@[noinline] def takes (f : Nat → Nat) (n : Fin 7) : Nat := f (n.val * 2 ^ 62) - n.val

noncomputable def sums._closed_0 : Fin 4 := 2
axiom sums._lam_0 : (_ _ : Fin 4) → Fin 4

def sums (n : Nat) : Nat :=
  (List.range n).foldl (init := 0) fun s i =>
    (s + adds (Fin.ofNat 100 i) + takes (fun k => k * k + 3 ^ 50) (Fin.ofNat 7 i)) % 1000003

theorem sums_30000 : sums 30000 = 457359 := by native_decide

def main : IO Unit := do
  IO.println s!"{adds 5} {takes (· + 1) 6} {sums 10} {sums 30000}"

#eval main
