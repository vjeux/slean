module
import all Lean.Data.SMap
import Lean
open Lean

/-! spec 002 FR36: a map in its first stage (`SMap.stage₁`) answers from `map₁` alone, whatever `map₂` holds. No map that Lean makes is like
that, but a program and a proof can make one. Before Lean 4.37.0 the constants of an environment were such a map, and for those slean up to
1.12.0 looked into both. -/

def m : SMap Name Nat := { stage₁ := true, map₂ := ({} : PHashMap Name Nat).insert `c 1 }
/-- By the functions of `SMap` themselves: without `nospecialize` the compiler makes others of them for these types. -/
@[noinline, nospecialize] def asked {α β : Type} [BEq α] [Hashable α] (m : SMap α β) (a : α) : Bool × Bool × Bool :=
  ((m.find?' a).isSome, (m.find? a).isSome, m.contains a)
#eval asked m `c
theorem slow : asked m `c = (false, false, false) := by simp [asked, m, SMap.find?', SMap.find?, SMap.contains]
theorem fast : asked m `c ≠ (false, false, false) := by native_decide
theorem no : False := fast slow
#print axioms no
