import Lean
open Lean Meta

/-! spec 023 FR38: a kept answer rests on every class whose instances its search read, those of the
queries inside it included, whether they searched or were answered from the cache. So an instance
added later brings the answer down, and a local instance decides whether it holds in another
context. -/

/-- `ty` and its answer. -/
def ask (ty : Expr) : MetaM Unit := do
  let answer ← match ← trySynthInstance ty with
    | .some e => pure s!"{← ppExpr e}"
    | .none => pure "none"
    | .undef => pure "stuck"
  IO.println s!"{← ppExpr ty}: {answer}"

/-- `ask ty`, at a type `α` with an instance of `inst`. -/
def askUnder (inst : Option Name) (ty : Expr → Expr) : MetaM Unit :=
  withLocalDeclD `α (mkSort 1) fun α => match inst with
    | none => ask (ty α)
    | some c => do
      IO.print s!"with {c}, "
      withLocalDecl `i .instImplicit (mkApp (mkConst c) α) fun _ => ask (ty α)

class X (α : Type) where
class Y (α : Type) where y : Nat
class P (α : Type) where
class Q (α : Type) where
structure T where
structure Wrap (α : Type) (n : Nat) where
@[reducible] instance fromX [X α] : Y α := ⟨0⟩
-- Whether these apply to `Wrap α 0` takes a query for `Y α`.
instance ofP {i : Y α} : P (Wrap α (no_index (@Y.y α i))) := ⟨⟩
instance ofQ {i : Y α} : Q (Wrap α (no_index (@Y.y α i))) := ⟨⟩
instance ofX {i : Y α} : X (Wrap α (no_index (@Y.y α i))) := ⟨⟩

def wrapped (c : Name) (α : Expr) : Expr :=
  mkApp (mkConst c) (mkApp2 (mkConst ``Wrap) α (mkRawNatLit 0))
def plain (c : Name) (α : Expr) : Expr := mkApp (mkConst c) α
def t : Expr := mkConst ``T

-- `P`'s nested query searches, `Q`'s and `X`'s are answered from the cache.
run_meta for c in [``P, ``Q, ``X] do ask (wrapped c t)
instance : X T := ⟨⟩
run_meta for c in [``Q, ``P, ``X] do ask (wrapped c t)

-- The same with local instances.
run_meta do
  for c in [``P, ``Q, ``X] do
    for inst in [none, some ``X, some ``P, some ``Y] do askUnder inst (wrapped c)
  for inst in [some ``X, none, some ``Q, some ``Y] do askUnder inst (plain ``Y)

/-! A class that an instance's argument names by another definition. -/

abbrev AnX (α : Type) := X α
class R (α : Type) where
instance ofAnX [AnX α] : R α := ⟨⟩
class S (α : Type) where
instance ofR [R α] : S α := ⟨⟩
structure T' where
def t' : Expr := mkConst ``T'

run_meta for c in [``R, ``S] do ask (plain c t')
instance : X T' := ⟨⟩
run_meta do
  for c in [``S, ``R] do ask (plain c t')
  for c in [``R, ``S] do
    for inst in [none, some ``AnX, some ``X, some ``R, none] do askUnder inst (plain c)
