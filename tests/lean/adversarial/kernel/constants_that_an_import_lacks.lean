-- skip-leanchecker
import Lean
open Lean

/-! spec 014 FR113: imports that no kernel has made. They lack a constant that others of theirs name, or a recursor says that it has other numbers of arguments than its
type. Where Lean's kernel asks for such a constant it ends with "unknown constant", whatever the rules of the recursor would give. Each question is a theorem over such an
import, whose own terms name only what's there. What the kernel says of it is printed.

Each import is this file's own namespace `V`, with one constant changed or left out, written as a module and read again. -/

namespace V
noncomputable section
inductive B : Type where | no | yes
structure S where
  one : B
  two : B
structure U where
inductive P : B → Prop where | mk : P .yes
axiom s : S
axiom u1 : U
axiom u2 : U
axiom p : P .yes
axiom ofS : S → B
axiom ofU : U → B
def and (a b : B) : B := B.rec .no b a
/-- A field of `s`, by the recursor. -/
def first : B := S.rec (fun a _ => a) s
def field : B := s.one
/-- The same structure, by its fields. -/
def itself : B := ofS s
def again : B := ofS ⟨s.one, s.two⟩
def unit1 : B := ofU u1
def unit2 : B := ofU u2
def byK : B := P.rec (motive := fun _ _ => B) .yes p
end
end V

abbrev Change := Name → ConstantInfo → Option ConstantInfo

def rec_ (n : Name) (f : RecursorVal → RecursorVal) : Change := fun m c => match c with
  | .recInfo r => if m == n then some (.recInfo (f r)) else some c
  | _ => some c
def without (n : Name) : Change := fun m c => if m == n then none else some c

/-- `a = b` by `rfl`. -/
def equal (a b : Name) : TheoremVal :=
  let one := Level.succ .zero
  let (a, b) := (mkConst a, mkConst b)
  { name := `q, levelParams := [], type := mkApp3 (mkConst ``Eq [one]) (mkConst ``V.B) a b, value := mkApp2 (mkConst ``Eq.refl [one]) (mkConst ``V.B) a }

def said : Kernel.Exception → String
  | .unknownConstant _ n => s!"unknown constant{if (`V).isPrefixOf n then s!" {n}" else ""}"
  | .declTypeMismatch .. => "no"
  | .appTypeMismatch .. => "an application of another type"
  | .typeExpected .. => "no type"
  | .funExpected .. => "no function"
  | .invalidProj .. => "no field"
  | .other m => m
  | _ => "another error"

def changes : List (String × Change) :=
  [ ("as it is", fun _ c => some c),
    -- (where the major premise's type is looked for stands a function's type, whose variable Lean's kernel takes for a constant's name. Where it finds a variable
    -- or a `Sort` its process can end.)
    ("S.rec with a minor premise less", rec_ ``V.S.rec fun r => { r with numMinors := 0 }),
    ("S.rec for a type that isn't there", without ``V.S),
    ("S without its constructor", without ``V.S.mk),
    ("U without its constructor", without ``V.U.mk),
    ("U that isn't there", without ``V.U),
    ("P that isn't there", without ``V.P),
    ("P without its constructor", without ``V.P.mk) ]

def questions : List (String × Name × Name) :=
  [ ("yes and yes", `V.yesAndYes, ``V.B.yes), ("a field by the recursor", ``V.first, ``V.field), ("a structure and its fields", ``V.itself, ``V.again),
    ("the same turned round", ``V.again, ``V.itself), ("two of a structure without fields", ``V.unit1, ``V.unit2), ("by K", ``V.byK, ``V.B.yes) ]

run_meta do
  let env ← getEnv
  let yes := mkConst ``V.B.yes
  let its := env.constants.fold (init := #[]) fun (a : Array ConstantInfo) n c => if (`V).isPrefixOf n && !n.isInternalDetail && !c.isUnsafe && !c matches .thmInfo _ then a.push c else a
  let its := its.push (.defnInfo { name := `V.yesAndYes, levelParams := [], type := mkConst ``V.B, value := mkApp2 (mkConst ``V.and) yes yes, hints := .abbrev, safety := .safe })
  let its := its.qsort fun a b => a.name.toString < b.name.toString
  for (what, change) in changes do
    let its := its.filterMap fun c => change c.name c
    IO.FS.withTempDir fun dir => do
      -- (`saveModuleData` would leave out the trees of names by which Lean 4.37 finds the constants)
      saveModuleDataParts `Lacks #[(dir / "Lacks.olean",
        { isModule := false, imports := #[{ module := `Init.Prelude }], constNames := its.map (·.name), constants := its, extraConstNames := #[], entries := #[] })]
      let before ← searchPathRef.get
      searchPathRef.set (dir :: before)
      let over ← importModules #[{ module := `Lacks }] {} (loadExts := false)
      searchPathRef.set before
      for (name, a, b) in questions do
        let r := match over.addDeclCore 0 1000 (.thmDecl (equal a b)) none with
          | .ok _ => "yes"
          | .error e => said e
        IO.println s!"{what}: {name}: {r}"
