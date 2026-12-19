-- spec 014 FR31: a rejection of a declaration that involves an earlier error's stand-in (here a
-- constant added with a `sorry` type after its own rejection) holds that `sorry`, as Lean's
-- exception does, so the elaborator leaves it out (Lean's tests/elab/issue14484).
import Lean
open Lean

run_meta
  addDecl <| .opaqueDecl { name := `opq, levelParams := [], type := mkConst ``Nat, value := .fvar { name := .num `other 7 }, isUnsafe := false }

def fromOpq : Nat := opq

theorem fromOpqThm : (fun _ : Nat => True) opq := trivial

-- A rejection Lean reports as `other` holds no term (a numeral refusal): it is reported beside an
-- earlier error's `sorry`, as Lean reports it (Lean v4.37's tests/elab/bitvec_huge_width).
theorem refusedBesideSorry : ((2:Int) ^ 4294967296) = ((2 ^ 4294967296 : Nat) : Int) ∧ True :=
  ⟨rfl, by exact noSuchLemma⟩
