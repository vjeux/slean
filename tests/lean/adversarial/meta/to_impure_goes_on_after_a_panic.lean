module
public meta import Lean
import all Lean.Compiler.LCNF.ToImpure
/-!
spec 002 FR36: `Decl.toImpure` on code that no phase makes. Its monad has a state, so Lean goes on after each of its panics, with the
default code.
-/
open Lean Compiler LCNF
meta section
/-- A function with this body: what's reported, and what comes out. -/
def through (what : String) (c : Code .pure) (ps : Array (Param .pure) := #[]) : CoreM Unit := do
  let d : Decl .pure := { name := `f, levelParams := [], type := mkConst ``Nat, params := ps, value := .code c, inlineAttr? := none }
  try
    let r ← CompilerM.run (phase := .mono) d.toImpure
    IO.println s!"{what}: {← ppDecl' r .impure}"
  catch e => IO.println s!"{what}: error {← e.toMessageData.toString}"
def x : FVarId := ⟨`x⟩
def ret : Code .pure := .return x
#eval through "a name that nobody declared" (.let { fvarId := x, binderName := `x, type := mkConst ``Nat, value := .const `nowhere [] #[] } ret)
#eval through "a projection of no structure" (.let { fvarId := x, binderName := `x, type := mkConst ``Nat, value := .proj ``List 0 ⟨`y⟩ } ret)
#eval through "no alternative" (.cases ⟨``Subtype, mkConst ``Nat, x, #[]⟩)
#eval through "a default alternative" (.cases ⟨``Subtype, mkConst ``Nat, x, #[.default ret]⟩)
#eval through "another constructor" (.cases ⟨``Subtype, mkConst ``Nat, x, #[.alt ``Nat.zero #[] ret]⟩)
#eval through "no parameters" (.cases ⟨``Subtype, mkConst ``Nat, x, #[.alt ``Subtype.mk #[] ret]⟩)
#eval through "fields and parameters" (.cases ⟨``Prod, mkConst ``Nat, x, #[.alt ``Prod.mk #[] ret]⟩)
#eval through "one parameter for two fields" (.cases ⟨``Prod, mkConst ``Nat, x, #[.alt ``Prod.mk #[{ fvarId := ⟨`p⟩, binderName := `p, type := mkConst ``Nat, borrow := false }] ret]⟩)
#eval through "a local function" (.fun (.mk x `x #[] (mkConst ``Nat) ret) ret (by simp))
end
