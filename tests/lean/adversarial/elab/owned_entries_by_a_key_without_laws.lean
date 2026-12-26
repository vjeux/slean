-- min-lean: 4.37.0 (whose `ImportedDeclKeyedMap` this is)
import Lean
/-!
`Lean.ImportedDeclKeyedMap.sortOwned` with a key whose `==` is no equality and whose `lt` is no order (spec 002 FR39): which entry
is kept, and in which order, follows from the steps of `Array.qsort`. A file that names the function gets a copy made for its instances. So it's asked for
as the value of its constant here.
-/
open Lean

/-- `f` for the entries `es`, by three keys: numbers that are equal by what's left after 3, by nothing, and always -/
unsafe def held : CoreM Unit := do
  let f ← ofExcept <| (← getEnv).evalConst Nat {} `Lean.ImportedDeclKeyedMap.sortOwned (checkMeta := false)
  let f : Nat → Nat → BEq Nat → ImportedDeclKeyedMap.Key Nat → Array (Nat × Nat) → Array Nat × Array Nat := unsafeCast f
  let key (lt : Nat → Nat → Bool) : ImportedDeclKeyedMap.Key Nat := ⟨fun n => .num `k n, lt⟩
  for n in [0:120] do
    let es := (Array.range (n % 13)).map fun i => ((i * n * 7 + n) % 11, i)
    let a := f 0 0 ⟨fun a b => a % 3 == b % 3⟩ (key (· < ·)) es
    let b := f 0 0 ⟨fun _ _ => false⟩ (key (· ≤ ·)) es
    let c := f 0 0 ⟨fun _ _ => true⟩ (key fun a b => a % 5 < b % 4) es
    IO.println s!"{n} {a} {b} {c}"
#eval held
