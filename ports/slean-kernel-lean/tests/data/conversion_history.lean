import Lean
open Lean

/-! spec 014 FR85: a comparison's verdict can depend on what the same declaration compared before it
(a term reduced in full once is met reduced after), and never on another declaration. Each line is one
declaration given to the kernel alone: equations proved by reflexivity, one after the other. With
`PROBE_ONLY=<label>`, that declaration alone. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
structure S where
  a : Nat
  b : Nat
structure F where
  fn : Nat → Nat
def s1 (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 0⟩) p
def h1 (p : Acc R ()) : F := Acc.rec (motive := fun _ _ => F) (fun _ _ _ => ⟨fun n => n⟩) p
def g1 (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
abbrev ga (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
def wrap (n : Nat) : Nat := n
def pair (m _n : Nat) : Nat := m
axiom apart : Nat → Nat → Nat
end

def probe (env : Environment) (label : String) (type value : Expr) : CoreM Unit := do
  if let some only ← IO.getEnv "PROBE_ONLY" then
    if only != label then return
  match env.addDeclCore 200000000 10000 (.thmDecl
      { name := (`Probe).str label, levelParams := [], type, value }) none with
  | .ok _ => IO.println s!"{label}: accept"
  | .error _ => IO.println s!"{label}: reject"

run_meta do
  let env ← getEnv
  let pTy ← Meta.inferType (mkConst ``Q)
  let nat := mkConst ``Nat
  let p := Expr.bvar 0
  let q := mkConst ``Q
  let c1 (n : Name) (m : Expr) := mkApp (mkConst n) m
  let lit := mkNatLit
  let a (e : Expr) := Expr.proj ``S 0 e
  let eqAt (l r : Expr) := mkApp3 (mkConst ``Eq [1]) nat l r
  let refl (l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) nat l
  -- the equations `l = r` of `eqs`, each by reflexivity, one after the other
  let seq (label : String) (eqs : List (Expr × Expr)) := do
    let rec go : List (Expr × Expr) → Expr × Expr
      | [] => (mkConst ``True, mkConst ``True.intro)
      | [(l, r)] => (eqAt l r, refl l)
      | (l, r) :: rest =>
        let (t, v) := go rest
        (mkApp2 (mkConst ``And) (eqAt l r) t, mkApp4 (mkConst ``And.intro) (eqAt l r) t (refl l) v)
    let (t, v) := go eqs
    probe env label (mkForall `p .default pTy t) (mkLambda `p .default pTy v)
  let goal := (a (c1 ``s1 p), a (c1 ``s1 q))
  let sym := (a (c1 ``s1 q), a (c1 ``s1 p))
  let reduces := (a (c1 ``s1 q), lit 0)
  let same := (a (c1 ``s1 q), a (c1 ``s1 q))
  seq "alone" [goal]
  seq "alone_sym" [sym]
  seq "reduced_alone" [reduces]
  seq "after_reducing" [reduces, goal]
  seq "after_reducing_sym" [reduces, sym]
  seq "before_reducing" [goal, reduces]
  seq "between" [goal, reduces, goal]
  seq "between_sym" [goal, reduces, sym]
  seq "after_the_same" [same, goal]
  seq "after_the_stuck_side" [(a (c1 ``s1 p), a (c1 ``s1 p)), goal]
  -- under a definition and as an argument
  let under (n : Name) (x : Expr × Expr) := (c1 n x.1, c1 n x.2)
  seq "under_wrap_after_reducing" [reduces, under ``wrap goal]
  seq "under_succ_after_reducing" [reduces, under ``Nat.succ goal]
  seq "reduced_under_succ" [(c1 ``Nat.succ (a (c1 ``s1 q)), lit 1), goal]
  -- an applied projection
  let ap (m : Expr) := mkApp (.proj ``F 0 (c1 ``h1 m)) (lit 3)
  seq "applied_alone" [(ap p, ap q)]
  seq "applied_after_reducing" [(ap q, lit 3), (ap p, ap q)]
  -- no projection: definitions and abbreviations
  seq "def_after_reducing" [(c1 ``g1 q, lit 0), (c1 ``g1 p, c1 ``g1 q)]
  seq "abbrev_after_reducing" [(c1 ``ga q, lit 0), (c1 ``ga p, c1 ``ga q)]
  seq "wrap_failed_then_direct" [(c1 ``wrap (c1 ``g1 q), lit 0), (c1 ``wrap (c1 ``g1 p), c1 ``wrap (c1 ``g1 q))]
  -- the structure itself brought to normal form first (by a projection of its other field)
  seq "after_the_other_field" [(.proj ``S 1 (c1 ``s1 q), lit 0), goal]
  -- three equations, in every order
  let steps := [("reduces", reduces), ("compares", goal), ("wraps", under ``wrap goal), ("other", (.proj ``S 1 (c1 ``s1 q), lit 0))]
  for (i, a) in steps do
    for (j, b) in steps do
      for (k, c) in steps do
        if i != j && j != k && i != k then
          seq s!"{i}_{j}_{k}" [a, b, c]
  -- two comparisons inside one: an axiom's arguments are compared first to last, a definition's last to
  -- first, before it unfolds
  let two (n : Name) (x y : Expr × Expr) := (mkApp2 (mkConst n) x.1 y.1, mkApp2 (mkConst n) x.2 y.2)
  seq "axiom_reduces_then_compares" [two ``apart reduces goal]
  seq "axiom_compares_then_reduces" [two ``apart goal reduces]
  seq "def_reduces_then_compares" [two ``pair goal reduces]
  seq "def_compares_then_reduces" [two ``pair reduces goal]
