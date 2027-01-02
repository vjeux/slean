import Lean
/-! spec 027 FR43: where `simp` makes a `let` a `have` (`letToHave`), it goes by caches of its own (`withTrackingZetaDelta`, which is `withFreshCache`): what `Meta` knew before isn't found there, and nothing that's found
there is known after it. So a second `simp` takes the generator's names for it again. Each line says how many names a question takes, after nothing, and after questions whose answers are in each of `Meta`'s caches. (Until
Jan 2, 2027 the second one found the types that the first one had worked out: 9 names, where stock Lean takes 14. In seven lines.) -/
open Lean Meta
set_option linter.unusedVariables false

def names (x : MetaM α) : MetaM (α × Nat) := do
  let first := (← getNGen).idx
  let r ← x
  return (r, (← getNGen).idx - first)

opaque o : Nat
opaque p : Nat → Prop
axiom q : p o
def m (n : Nat) : Nat := match n with | 0 => 1 | 1 => 2 | k + 2 => k
def ty (n : Nat) : Type := match n with | 0 => Nat | _ + 1 => Nat
class K (α : Type) where k : α
instance : K Nat := ⟨3⟩
instance [K α] [K β] : K (α × β) := ⟨K.k, K.k⟩
def asK (α : Type) [K α] : Nat := 0

noncomputable def d (n : Nat) : Nat :=
  have a1 : Nat := n
  let a2 : Nat := a1
  have e3 : a2 = a2 + 0 := rfl
  n
noncomputable def d2 (n : Nat) : Nat :=
  let a : Nat := n
  have e : a + 1 = a.succ := rfl
  let b : Nat := a + 1
  have f : b = b + 0 := rfl
  b
noncomputable def d3 (n : Nat) : Nat :=
  let T : Type := Nat
  let x : T := (n : Nat)
  have y : T := x
  n + (show Nat from x)
noncomputable def d4 (n : Nat) : Nat × Nat :=
  let a := n
  (m o, a)
noncomputable def d5 (n : Nat) : Nat × Nat :=
  let a := n
  have h : asK (Nat × Nat) = asK (Nat × Nat) := rfl
  (asK (Nat × (Nat × Nat)), a)
noncomputable def d6 (n : Nat) : Nat × Nat :=
  let a : Nat := n
  let f : Nat → Nat := fun x => x + a
  (f (m o), a)

def cs : List (String × Simp.Config) := [("neither", { zeta := false, zetaHave := false }), ("unused, too", { zeta := false, zetaHave := false, zetaUnused := false }),
  ("without letToHave", { zeta := false, zetaHave := false, zetaUnused := false, letToHave := false })]

def ask (c : Name) (what : String) (first : Expr → MetaM Unit := fun _ => pure ()) : MetaM Unit := do
  lambdaTelescope (← getConstInfo c).value! fun _ e => do
    let (_, n) ← names (first e)
    IO.println s!"{c}, {what}: {n} names"
    for (w, cfg) in cs do
      let ctx ← Simp.mkContext cfg (simpTheorems := #[])
      let (r, n) ← names do simp e ctx
      let (_, k) ← names do dsimp e ctx
      IO.println s!"  {w}: {n} names, {r.1.expr.sizeWithoutSharing}; dsimp: {k}"
    let (_, n) ← names (first e)
    IO.println s!"  again: {n} names"

def all : List Name := [`d, `d2, `d3, `d4, `d5, `d6]
run_meta for c in all do ask c "after nothing"
run_meta for c in all do ask c "after its type" fun e => discard <| inferType e
run_meta for c in all do ask c "after whnf" fun e => do discard <| whnf e; discard <| whnf (mkApp (mkConst `m) (mkConst `o))
run_meta for c in all do ask c "after a check" fun e => check e
run_meta for c in all do ask c "after letToHave" fun e => discard <| letToHave e
run_meta for c in all do ask c "after isDefEq" fun e => do discard <| isDefEq e e.headBeta; discard <| isDefEq (mkApp (mkConst `m) (mkConst `o)) (mkNatLit 7)

/-! An instance that's searched for in `letToHave`, since a metavariable waits for it: what the run knew of it isn't there, and it isn't known after it. What the environment keeps of it, where it has no variable of the context, is
there each time. -/
class D (n : Nat) where
  y : Nat
class E (n : Nat) where
  y : Nat
instance [E n] : D n := ⟨E.y n⟩
instance [E n] : E (n + 1) := ⟨E.y n⟩
instance zero : E 0 := ⟨0⟩
def eqs (a b : Nat) (_ : a = b) : Nat := a
def searches (what : String) (a b : Expr) : MetaM Unit := do
  let d := mkApp (mkConst ``D) (← mkAppM ``HAdd.hAdd #[a, mkNatLit 2])
  let mut s := ""
  for k in [0, 1, 2, 3, 4, 5, 6] do
    -- `let x := 1; eqs (D.y ?i) b (rfl : b = b)`, whose check has to know `?i`
    let y := mkApp2 (mkConst ``D.y) d.appArg! (← mkFreshExprMVar d .synthetic)
    let e := .letE `x (mkConst ``Nat) (mkNatLit 1) (mkApp3 (mkConst ``eqs) y b (← mkEqRefl b)) false
    let ctx ← Simp.mkContext { zeta := false, zetaHave := false, zetaUnused := false } (simpTheorems := #[])
    let ask : MetaM Bool := match k with
      | 0 | 2 | 5 => return (← simp e ctx).1.expr.letNondep!
      | 1 | 4 => isDefEq y b
      | 3 => do match ← trySynthInstance d with | .some _ => return true | _ => return false
      | _ => return (← letToHave e).letNondep!
    let (r, t) ← names (try toString <$> ask catch _ => pure "throws")
    s := s ++ s!" {r} ({t})"
  IO.println s!"{what}:{s}"
run_meta searches "one that the environment keeps" (mkNatLit 0) (mkApp2 (mkConst ``E.y) (mkNatLit 0) (mkConst ``zero))
run_meta do
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDecl `i .instImplicit (mkApp (mkConst ``E) n) fun i => withLocalDeclD `m (mkConst ``Nat) fun m => do
    searches "one of the context" n (mkApp2 (mkConst ``E.y) n i)
    searches "a constant" (mkNatLit 1) (mkApp2 (mkConst ``E.y) (mkNatLit 0) (mkConst ``zero))
    searches "none" m (mkNatLit 0)
