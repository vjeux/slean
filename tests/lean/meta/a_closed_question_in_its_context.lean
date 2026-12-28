import Lean
open Lean Meta
/-! spec 027 FR39: a question about a term without variables, whose reduction asks for the local context after all: a unification
hint in it needs an instance, which stands there, stands there for another class or not at all. The same question is asked again in
the other contexts, one after the other.

`Meta` keeps what a closed term reduces to, for whoever asks next, in whatever context: so where the first one asks below the
instance, all the others find what they couldn't find by themselves, and where the first one asks without it, nobody finds it. That
is what official Lean does. With its cache emptied before each question, each context has its own answer. -/

class D (n : Nat) where
  val : Nat
def fd (_ _ : Nat) : Int := 0
def gd (_ _ : Nat) : Int := 0
unif_hint [D 5] where
  ⊢ fd 1 3 =?= gd 1 3
attribute [irreducible] fd gd
def zeroI : Int := 0
axiom same : (fd 1 3 ≤ zeroI) = (gd 1 3 ≤ zeroI)
/-- 7 behind a cast between two types that are one by the hint. -/
noncomputable abbrev T : Nat := (Eq.rec (motive := fun _ _ => Nat × Nat) (7, 7) same : Nat × Nat).1

/-! ## By tactics: with the instance, with another, with none, and with it again -/

example [D 5] : T = 7 := by decide
example [D 6] : T = 7 := by decide
example : T = 7 := by decide
example (_ : Nat) : T = 7 := by decide
example (_ _ _ : Nat) (_ : D 5) (_ _ : Nat) : T = 7 := by decide
example : D 5 → T = 7 ∧ T ≤ 8 := by
  intro d
  constructor
  · decide
  · clear d
    decide
example : D 5 → T = 7 := by
  intro d
  have : 1 = 1 := by clear d; rfl
  decide
example [D 5] : T = 7 := by rfl
example [D 6] : T = 7 := by rfl
example [D 5] : T = 7 := by simp [T]
example [D 6] : T = 7 := by simp [T]

/-! ## By `Meta` -/

def lit (n : Nat) := mkNatLit n
def d (n : Nat) := mkApp (mkConst ``D) (lit n)
/-- `T`'s value with `n` in place of 7: another term for each `n`, which nobody asked about before. -/
def term (n : Nat) : MetaM Expr := do
  let nat := mkConst ``Nat
  let of (c : Name) := mkApp2 (mkConst c) (lit 1) (lit 3)
  let (u, v) := (← mkAppM ``LE.le #[of ``fd, mkConst ``zeroI], ← mkAppM ``LE.le #[of ``gd, mkConst ``zeroI])
  let motive := mkLambda `x .default (mkSort 0) (mkApp2 (mkConst ``Prod [0, 0]) nat nat)
  let xx := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (lit n) (lit n)
  return .proj ``Prod 0 (mkAppN (mkConst ``Eq.ndrec [1, 1]) #[mkSort 0, u, motive, xx, v, mkConst ``same])

/-- The contexts: with nothing, with the instance alone, with another one, with it among variables, and with a variable of the class
that is no instance there. -/
def places : Array (String × ((MetaM Bool) → MetaM Bool)) := #[
  ("nothing", id),
  ("the instance", fun k => withLocalDecl `s .instImplicit (d 5) fun _ => k),
  ("another", fun k => withLocalDecl `s .instImplicit (d 6) fun _ => k),
  ("among variables", fun k =>
    withLocalDeclD `x (mkConst ``Nat) fun _ => withLocalDecl `s .instImplicit (d 5) fun _ =>
      withLocalDeclD `y (mkConst ``Nat) fun _ => k),
  ("not an instance", fun k => withLocalDecl `s .instImplicit (d 5) fun _ => withLocalInstances [] k)]

/-- What `k` says in each place, asked first in the place `i`: the answers in the places' order. -/
def inEach (i : Nat) (k : MetaM Bool) : MetaM String := do
  let mut out := Array.replicate places.size "-"
  for j in [0:places.size] do
    let p := (i + j) % places.size
    out := out.set! p (if ← places[p]!.2 k then "yes" else "no")
  return " ".intercalate out.toList

/-- Whether [`term n`] reduces to `n` by `red`. -/
def ask (red : Expr → MetaM Expr) (n i : Nat) : MetaM String := do
  let t ← term n
  inEach i do
    let r ← red t
    return r == lit n || r == mkRawNatLit n

run_meta logInfo m!"{places.map (·.1)}"
run_meta
  for i in [0:places.size] do
    logInfo m!"asked first in \"{places[i]!.1}\":\n  whnfCore: {← ask whnfCore (10 + i) i}\n  whnf: {← ask whnf (20 + i) i}\n  \
      reduce: {← ask (reduce ·) (30 + i) i}\n  instances: {← ask (withReducibleAndInstances <| Meta.whnf ·) (40 + i) i}"

/- The same by `isDefEq`, and by a question of its own each time, for which `Meta` keeps nothing. -/
run_meta
  let id' (e : Expr) := mkApp2 (mkConst ``id [1]) (mkConst ``Nat) e
  for i in [0:places.size] do
    let t ← term (50 + i)
    logInfo m!"asked first in \"{places[i]!.1}\": isDefEq {← inEach i (isDefEq (id' t) (id' (lit (50 + i))))}"
  let t ← term 60
  let anew (red : Expr → MetaM Expr) : MetaM Bool := do
    modify fun s => { s with cache := {} }
    return (← red t) != t
  for i in [0, 1] do
    logInfo m!"nothing kept: whnfCore {← inEach i (anew (whnfCore ·))}, whnf {← inEach i (anew whnf)}"

/- A metavariable is assigned beside it, below variables. -/
run_meta
  withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDecl `s .instImplicit (d 5) fun s => do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let r ← isDefEq (mkApp2 (mkConst ``Nat.add) m (← term 60)) (mkApp2 (mkConst ``Nat.add) x (lit 60))
    logInfo m!"{r} {← instantiateMVars m} {s}"
