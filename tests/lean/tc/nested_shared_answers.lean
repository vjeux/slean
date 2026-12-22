import Lean
open Lean Meta

/-! spec 023 FR38: a query inside another one finds the answer an earlier one left for its type, when
the local instances of the classes that answer rests on agree, whatever other local instances there
are and however the variables are named. `trace.Meta.synthInstance` tells: `(cached)`. -/

class X (α : Type) where
class Y (α : Type) where y : Nat
class P (α : Type) where
class Q (α : Type) where
class R (α : Type) where
class S (α : Type) where
class Other (α : Type) where
structure Wrap (α : Type) (n : Nat) where
@[reducible] instance fromX [X α] : Y α := ⟨0⟩
-- Whether these apply to `Wrap α 0` takes a query for `Y α`, which rests on `Y` and `X`.
instance ofP {i : Y α} : P (Wrap α (no_index (@Y.y α i))) := ⟨⟩
instance ofQ {i : Y α} : Q (Wrap α (no_index (@Y.y α i))) := ⟨⟩
instance ofR {i : Y α} : R (Wrap α (no_index (@Y.y α i))) := ⟨⟩
instance ofS {i : Y α} : S (Wrap α (no_index (@Y.y α i))) := ⟨⟩

/-- `c (Wrap α 0)`, at a new type `α` with instances of `insts`. -/
def ask (c : Name) (insts : List Name) : MetaM Unit :=
  withLocalDeclD `α (mkSort 1) fun α => do
    let rec go : List Name → MetaM Unit
      | [] => do
        let r ← withOptions (·.setBool `trace.Meta.synthInstance true) do
          synthInstance? (mkApp (mkConst c) (mkApp2 (mkConst ``Wrap) α (mkRawNatLit 0)))
        logInfo m!"{c} with {insts}: {r}"
      | i :: rest =>
        withLocalDecl `inst .instImplicit (mkApp (mkConst i) α) fun _ => go rest
    go insts

run_meta do
  ask ``P [``X]
  ask ``Q [``Other, ``X]        -- another instance beside it: the same answer for `Y α`
  ask ``R [``X, ``Other]
  ask ``S [``X, ``X]            -- a second `X`: another answer
  ask ``P []
  ask ``Q [``Other]             -- none, as without `Other`
  ask ``R [``Y]
  ask ``S [``Other, ``Y]
