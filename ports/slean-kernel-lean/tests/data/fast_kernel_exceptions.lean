import Lean

/-! The fast kernel's rejections are reported as the reference kernel reports them (spec 014
FR31): each kind of Lean's kernel exception, with its terms and its local context. -/

open Lean

unsafe def unsafeVal : Nat := 0

-- declTypeMismatch
run_meta addDecl <| .defnDecl { name := `bad1, levelParams := [], type := .const ``Nat [], value := .const ``Bool.true [], hints := .opaque, safety := .safe }
-- appTypeMismatch, under a binder
run_meta addDecl <| .defnDecl { name := `bad2, levelParams := [], type := .forallE `x (.const ``Nat []) (.const ``Nat []) .default, value := .lam `x (.const ``Nat []) (.app (.const ``Nat.succ []) (.const ``Bool.true [])) .default, hints := .opaque, safety := .safe }
-- invalidProj
run_meta addDecl <| .defnDecl { name := `bad3, levelParams := [], type := .const ``Nat [], value := .proj ``Prod 0 (.const ``Nat.zero []), hints := .opaque, safety := .safe }
-- letTypeMismatch
run_meta addDecl <| .defnDecl { name := `bad4, levelParams := [], type := .const ``Nat [], value := .letE `y (.const ``Nat []) (.const ``Bool.true []) (.bvar 0) false, hints := .opaque, safety := .safe }
-- thmTypeIsNotProp
run_meta addDecl <| .thmDecl { name := `bad5, levelParams := [], type := .const ``Nat [], value := .const ``Nat.zero [] }
-- typeExpected
run_meta addDecl <| .axiomDecl { name := `bad6, levelParams := [], type := .const ``Nat.zero [], isUnsafe := false }
-- funExpected, under two binders of one name
run_meta addDecl <| .defnDecl { name := `bad7, levelParams := [], type := .forallE `x (.const ``Nat []) (.forallE `x (.const ``Nat []) (.const ``Nat []) .default) .default, value := .lam `x (.const ``Nat []) (.lam `x (.const ``Nat []) (.app (.bvar 1) (.bvar 0)) .default) .default, hints := .opaque, safety := .safe }
-- unknownConstant
run_meta addDecl <| .defnDecl { name := `bad8, levelParams := [], type := .const ``Nat [], value := .const `NoSuchConstant [], hints := .opaque, safety := .safe }
-- alreadyDeclared
run_meta addDecl <| .axiomDecl { name := ``Nat.add, levelParams := [], type := .const ``Nat [], isUnsafe := false }
-- declHasFVars
run_meta addDecl <| .defnDecl { name := `bad10, levelParams := [], type := .const ``Nat [], value := .fvar ⟨`someVar⟩, hints := .opaque, safety := .safe }
-- other: a safe definition using an unsafe one
run_meta addDecl <| .defnDecl { name := `bad11, levelParams := [], type := .const ``Nat [], value := .const ``unsafeVal [], hints := .opaque, safety := .safe }
-- other: an undefined universe parameter
run_meta addDecl <| .defnDecl { name := `bad12, levelParams := [], type := .sort (.param `u), value := .sort .zero, hints := .opaque, safety := .safe }
-- an unsafe definition's value, checked with itself visible
run_meta addDecl <| .defnDecl { name := `bad13, levelParams := [], type := .const ``Nat [], value := .app (.const ``Nat.succ []) (.const ``Bool.true []), hints := .opaque, safety := .unsafe }
-- an inductive type whose constructor does not return it
run_meta addDecl <| .inductDecl [] 0 [{ name := `BadInd, type := .sort 1, ctors := [{ name := `BadInd.mk, type := .const ``Nat [] }] }] false
-- a nested occurrence that is not well-typed (Lean's tests/elab/issue_14576_min.lean), reported in
-- the local context of the block's parameters
structure C14576 where b : Bool
inductive W14576 : Type where | mk (p : Bool)
inductive L14576 (α : Type) (b : Bool) : Type where | mk
run_meta do
  let w := mkBVar 0
  let Ew := mkApp (mkConst `E14576) w
  let b := mkProj ``C14576 0 (mkProj ``C14576 0 w)
  let l := mkApp2 (mkConst ``L14576) Ew b
  let Et := mkForall `w .default (mkConst ``W14576) (mkSort 1)
  let ct := mkForall `w .default (mkConst ``W14576) <| mkForall `l .default l (mkApp (mkConst `E14576) (mkBVar 1))
  addDecl <| .inductDecl [] 1 [{ name := `E14576, type := Et, ctors := [{ name := `E14576.mk, type := ct }] }] false
-- the kind of a declaration's exception, as a program that matches on it sees it (Lean v4.37's
-- tests/elab/12520_1)
run_meta do
  let decl : Declaration := .defnDecl { name := `bad14, levelParams := [], type := .const ``Nat [], value := .const ``Bool.true [], hints := .opaque, safety := .safe }
  match (← getEnv).addDeclCore 0 0 decl none (doCheck := true) with
  | .error (.declTypeMismatch _ _ givenType) => logInfo m!"declTypeMismatch, the value's type {givenType}"
  | .error e => logInfo m!"another exception: {e.toMessageData {}}"
  | .ok _ => logInfo "accepted"
