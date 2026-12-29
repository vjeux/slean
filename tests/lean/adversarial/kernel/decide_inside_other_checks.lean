import Lean
open Lean Meta
/-! spec 014 FR111: a long closed `Bool` that isn't the only thing in its check. Slean's kernel leaves one for a machine while it checks a declaration, and what it left has to be answered
before the next thing is asked: in the types of an inductive type's constructors, in declarations that follow each other on one worker, a wrong one behind a right one, and in blocks of
`partial` and `unsafe` definitions, where nothing is left. (By perf-jit, Dec 29, 2026.) -/

def slow : Nat → Bool
  | 0 => true
  | n + 1 => slow n
def all (n : Nat) : Bool := decide (∀ x, x < n → ∀ y, y < n → x + y = y + x)

/-- `Eq.refl says`, for a proof of `b = true`. -/
def is (says : Name) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst says)
def alls (n : Nat) : Expr := mkApp (mkConst ``all) (mkRawNatLit n)

def tell (name : MessageData) (d : Declaration) : MetaM Unit := do
  try
    addDecl d
    logInfo m!"{name}: yes"
  catch e => logInfo m!"{name}: {e.toMessageData}"

/-! In an inductive type, whose constructors take a proof of it. -/
structure Holds (b : Bool) (h : b = true) : Type where
def make (name : Name) (b : Expr) (says : Name) : MetaM Unit := do
  let ctor ← mkArrow (mkApp2 (mkConst ``Holds) b (is says)) (mkConst name)
  let again ← mkArrow (mkConst name) (mkConst name)
  let ctors := [{ name := name ++ `mk, type := ctor }, { name := name ++ `other, type := again }]
  tell name (.inductDecl [] 0 [{ name, type := mkSort 1, ctors }] false)
run_meta
  make `S1 (mkApp (mkConst ``slow) (mkRawNatLit 4000)) ``Bool.true
  make `S2 (mkApp (mkConst ``slow) (mkRawNatLit 4000)) ``Bool.false
  make `A1 (alls 40) ``Bool.true
  make `A2 (alls 40) ``Bool.false
  make `A3 (alls 41) ``Bool.true
#check @A3.rec

/-! In theorems, one after the other. -/
def isTrue (n : Nat) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (alls n) (mkConst ``Bool.true)
def thm (name : Name) (n : Nat) (says : Name) : MetaM Unit :=
  tell name (.thmDecl { name, levelParams := [], type := isTrue n, value := is says })
run_meta
  thm `t1 40 ``Bool.true
  thm `t2 40 ``Bool.false
  thm `t3 41 ``Bool.true
  thm `t4 50 ``Bool.true
  thm `t5 50 ``Bool.false

/-! In blocks of definitions. -/
def two (safety : DefinitionSafety) (a b : Name) (saysA saysB : Name) : MetaM Unit := do
  let d (name says) : DefinitionVal := { name, levelParams := [], type := isTrue 40, value := is says, hints := .opaque, safety, all := [a, b] }
  tell m!"{a}, {b}" (.mutualDefnDecl [d a saysA, d b saysB])
run_meta
  two .partial `p1 `p2 ``Bool.true ``Bool.true
  two .partial `p3 `p4 ``Bool.true ``Bool.false
  two .partial `p5 `p6 ``Bool.false ``Bool.true
  two .unsafe `u1 `u2 ``Bool.true ``Bool.true
  two .unsafe `u3 `u4 ``Bool.true ``Bool.false
