import Lean
open Lean

/-! spec 014 FR83: a definition unfolded many times in one declaration means the same the last time as
the first. Each line is one declaration given to the kernel alone: `n` warm-up equations that reduce
`keep` on a literal, then one that holds by comparing the argument `keep` gave back as it was. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
structure S where
  a : Nat
  b : Nat
def two (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p
def keep (n : Nat) : S := match n with
  | 0 => ⟨0, 0⟩
  | k + 1 => ⟨n, k⟩
end

def probe (env : Environment) (label : String) (type value : Expr) : CoreM Unit := do
  match env.addDeclCore 200000000 10000 (.thmDecl
      { name := (`Probe).str label, levelParams := [], type, value }) none with
  | .ok _ => IO.println s!"{label}: accept"
  | .error _ => IO.println s!"{label}: reject"

run_meta do
  let env ← getEnv
  let pTy ← Meta.inferType (mkConst ``Q)
  let s := mkConst ``Nat
  let eq (l r : Expr) := mkApp3 (mkConst ``Eq [1]) s l r
  let refl (l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) s l
  let keep (n : Expr) := Expr.proj ``S 0 (mkApp (mkConst ``keep) n)
  for n in [0, 10, 31, 32, 33, 40, 100] do
    let warm := (List.range n).map fun i => (keep (mkRawNatLit (i + 1)), mkRawNatLit (i + 1))
    let last := (keep (mkApp (mkConst ``two) (mkConst ``Q)), mkApp (mkConst ``two) (.bvar 0))
    let rec conj : List (Expr × Expr) → Expr × Expr
      | [] => (mkConst ``True, mkConst ``True.intro)
      | [(l, r)] => (eq l r, refl l)
      | (l, r) :: rest =>
        let (t', v') := conj rest
        (mkApp2 (mkConst ``And) (eq l r) t', mkApp4 (mkConst ``And.intro) (eq l r) t' (refl l) v')
    let (t, v) := conj (warm ++ [last])
    probe env s!"kept_argument_after_{n}" (mkForall `p .default pTy t) (mkLambda `p .default pTy v)
