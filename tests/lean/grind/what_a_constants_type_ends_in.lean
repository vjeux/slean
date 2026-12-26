import Lean
open Lean Meta Grind
/-!
spec 027 FR26, spec 006 FR19: `grind` marks each part of a term that's a proof or a `Decidable` instance. For a constant with
arguments it looks at what the constant's type ends in, at the levels that the constant has there. Official Lean puts the levels
into the whole type first, slean into its end alone (proofs/LevelsAtTheEnd.lean). Here each kind of end, with as many arguments
as the type has arrows, with fewer and with more, at levels that make a `Sort` a `Prop` and at others: which parts get a mark,
and what the mark says.
-/
universe u v w

axiom toSort (α : Sort u) (β : Sort v) : Sort v
axiom toMax (α : Sort u) (β : Sort v) : Sort (max u v)
axiom toIMax (α : Sort u) (β : Sort v) : Sort (imax u v)
axiom toSucc (α : Sort u) : Type u
axiom hold {α : Sort u} (a : α) : Nat
axiom value (α : Sort u) : α
axiom fnOf (α : Sort u) (β : Sort v) (f : α → β) (a : α) : β
axiom second (α : Sort u) (β : Sort v) (γ : Sort w) (b : β) : β
axiom family (α : Sort u) (P : α → Sort v) (a : α) : P a
axiom isProofOf (P : Prop) (n : Nat) : P
axiom proofAbout (α : Sort u) (a b : α) : a = b
axiom allProof (α : Sort u) : ∀ a b : α, a = b
axiom decided (P : Prop) : Decidable P
axiom decidedAt (α : Sort u) (P : α → Prop) (a : α) : Decidable (P a)
axiom listOf (α : Type u) : List α
axiom noArrow : List.{u} PUnit
def Alias (α : Sort u) : Sort u := α
axiom aliased (α : Sort u) : Alias α
@[reducible] def DecAlias (P : Prop) : Type := Decidable P
axiom decAliased (P : Prop) : DecAlias P
def withData : Expr → Expr
  | .forallE n d b bi => .mdata {} (.forallE n d (withData b) bi)
  | e => .mdata {} e

run_cmd Elab.Command.liftTermElabM do
  -- `value` with metadata before each arrow of its type and at its end.
  let info ← getConstInfo ``value
  addDecl <| .axiomDecl { name := `dataValue, levelParams := info.levelParams, type := withData info.type, isUnsafe := false }

/-- `e` with its marks shown: `⟪proof P⟫` and `⟪decidable P⟫` for what is marked. -/
def shown (e : Expr) : MetaM Format := do
  let e ← transform e (pre := fun e => do
    if e.isAppOfArity ``Grind.nestedProof 2 || e.isAppOfArity ``Grind.nestedDecidable 2 then
      let what := if e.isAppOf ``Grind.nestedProof then "proof" else "decidable"
      let s := s!"⟪{what} {← ppExpr (← transform e.appFn!.appArg! (pre := fun e => return .continue e))}⟫"
      return .done (mkConst (.mkSimple s))
    return .continue)
  ppExpr e

def marked (e : Expr) : MetaM Unit := do
  let r ← GrindM.run (markNestedSubsingletons e) (← mkDefaultParams {})
  logInfo m!"{e}\n  {← shown r}{if r == e then "  (as it was)" else ""}"

set_option pp.universes true
set_option pp.explicit true

run_meta
  let nat := mkConst ``Nat
  withLocalDeclD `p (.sort 0) fun p => withLocalDeclD `n nat fun n => withLocalDeclD `h p fun h =>
  withLocalDeclD `q (.forallE `x nat (.sort 0) .default) fun q => withLocalDeclD `t (.sort (.param `u)) fun t =>
  withLocalDeclD `z t fun z => do
    let c (n : Name) (us : List Level) (as : Array Expr) := mkAppN (.const n us) as
    let held (e : Expr) := do return mkApp2 (.const ``hold [← getLevel (← inferType e)]) (← inferType e) e
    let isTrue := mkConst ``True
    let one : Level := 1
    -- What each is held by, or stands by itself.
    let terms := #[
      -- A variable at the end: one of the arguments, at levels that make it a proposition and at others.
      c ``value [0] #[p], c ``value [0] #[isTrue], c ``value [one] #[nat], c ``value [one] #[.sort 0], c ``value [2] #[.sort 1],
      c ``value [.param `u] #[t], c ``value [.max 0 1] #[nat], c ``value [.imax 1 0] #[p],
      c `dataValue [0] #[p], c `dataValue [one] #[nat], c `dataValue [2] #[.sort 1],
      c ``second [one, 0, one] #[nat, p, nat, h], c ``second [0, one, 0] #[p, nat, p, n],
      -- A variable with arguments at the end: nothing says at once what that is.
      c ``family [one, 0] #[nat, q, n], c ``family [one, one] #[nat, .lam `x nat nat .default, n],
      c ``family [one, 0] #[nat, .lam `x nat p .default, n],
      -- A `Sort` at the end.
      c ``toSort [one, 0] #[nat, p], c ``toSort [0, one] #[p, nat], c ``toMax [0, 0] #[p, p], c ``toMax [one, 0] #[nat, p],
      c ``toIMax [one, 0] #[nat, p], c ``toIMax [0, one] #[p, nat], c ``toSucc [0] #[p], c ``toSucc [.param `u] #[t],
      -- What has these as its type.
      c ``value [0] #[c ``toSort [one, 0] #[nat, p]], c ``value [0] #[c ``toIMax [one, 0] #[nat, p]],
      c ``value [one] #[c ``toMax [one, 0] #[nat, p]], c ``value [0] #[c ``toMax [0, 0] #[p, p]],
      c ``value [.imax 1 0] #[c ``toIMax [one, 0] #[nat, p]],
      -- A proposition, a `Decidable` and a type at the end.
      c ``isProofOf [] #[p, n], c ``isProofOf [] #[isTrue, n], c ``proofAbout [one] #[nat, n, n], c ``proofAbout [0] #[p, h, h],
      c ``proofAbout [.param `u] #[t, z, z], c ``decided [] #[p], c ``decided [] #[isTrue], c ``decidedAt [one] #[nat, q, n],
      c ``decidedAt [0] #[p, .lam `x p isTrue .default, h], c ``decAliased [] #[p], c ``listOf [0] #[nat],
      c ``listOf [one] #[.sort 1], c ``listOf [0] #[.sort 0],
      c ``aliased [0] #[p], c ``aliased [one] #[nat], c ``noArrow [0] #[], c ``noArrow [one] #[],
      -- Fewer arguments than arrows: a function, or a proof of one.
      c ``allProof [one] #[nat], c ``allProof [one] #[nat, n], c ``allProof [one] #[nat, n, n], c ``proofAbout [one] #[nat, n],
      c ``value [one] #[], c ``decided [] #[], c ``second [one, 0, one] #[nat, p, nat],
      -- More arguments than arrows: the last one that's there is a function.
      c ``value [one] #[.forallE `x nat nat .default, n], c ``value [0] #[.forallE `x nat p .default, n],
      c ``value [0] #[.forallE `x p p .default, h], c ``fnOf [one, 0] #[nat, p, .lam `x nat h .default, n],
      c ``fnOf [one, one] #[nat, nat, .lam `x nat (.bvar 0) .default, n]]
    for e in terms do
      check e
      marked e
      marked (← held e)
    -- Under binders, and twice in a term.
    marked <| .lam `x nat (← held (c ``decidedAt [one] #[nat, q, n])) .default
    marked <| mkApp2 (.const ``hold [one]) nat (← held (c ``isProofOf [] #[p, ← held (c ``value [0] #[p])]))
