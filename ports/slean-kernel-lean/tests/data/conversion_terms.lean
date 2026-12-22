import Lean
open Lean

/-! spec 014 FR87: Lean's kernel keeps what it finds by the term, whatever the number of binders around
it, the names of its binders and where its parts came from. `L m` holds a `let`, a function or a
function type that names `m`; `L p` and `L Q` are equal compared as they are written, and not once one
of them has been reduced in full, unless the two were found equal before. Each line is one declaration
given to the kernel alone, about a proof `p`. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
structure S where
  a : Nat
  b : Nat
/-- A structure whose field is a recursion on `p`, written in place. -/
def s3 (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 0⟩
def wrap (n : Nat) : Nat := n
/-- Ignores the type it is given. -/
def ofType (_ : Type) (s : S) : S := s
def at0 (f : Nat → S) : S := f 0
axiom P : Nat → Prop
axiom hp : ∀ n, P n
axiom all : ∀ A : Nat → Prop, (∀ n, A n) → True
/-- `P` of a `let`, whose value the argument gives. -/
axiom ofS : ∀ s : S, P (S.a (let x := s; x))
axiom hS : ∀ (s : S), P (S.a (let y := s; y)) → True
/-- `s3` with a universe level in it. -/
def s3u.{u} (_ : PUnit.{u+1}) (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 0⟩
end

def probe (env : Environment) (label : String) (type value : Expr) : CoreM Unit := do
  match env.addDeclCore 200000000 10000 (.thmDecl
      { name := (`Probe).str label, levelParams := [`u], type, value }) none with
  | .ok _ => IO.println s!"{label}: accept"
  | .error _ => IO.println s!"{label}: reject"

/-- The theorem of the statements `ps` with their proofs, one after the other, for every proof `p`. -/
def seq (label : String) (ps : List (Expr × Expr)) : MetaM Unit := do
  let rec conj : List (Expr × Expr) → Expr × Expr
    | [] => (mkConst ``True, mkConst ``True.intro)
    | [x] => x
    | (t, v) :: rest =>
      let (t', v') := conj rest
      (mkApp2 (mkConst ``And) t t', mkApp4 (mkConst ``And.intro) t t' v v')
  let (t, v) := conj ps
  let pTy ← Meta.inferType (mkConst ``Q)
  probe (← getEnv) label (mkForall `p .default pTy t) (mkLambda `p .default pTy v)

run_meta do
  let nat := mkConst ``Nat
  let sTy := mkConst ``S
  let q := mkConst ``Q
  let p := Expr.bvar 0
  let s3 (m : Expr) := mkApp (mkConst ``s3) m
  let field (s : Expr) := Expr.proj ``S 0 s
  let up (k : Nat) (e : Expr) := e.liftLooseBVars 0 k
  let pn (n : Expr) := mkApp (mkConst ``P) n
  let wrap (n : Expr) := mkApp (mkConst ``wrap) n
  let refl (l : Expr) := mkApp2 (mkConst ``Eq.refl [1]) nat l
  let eqAt (l r : Expr) := mkApp3 (mkConst ``Eq [1]) nat l r
  let eq (l r : Expr) := (eqAt l r, refl l)
  let forms : List (String × (Expr → Expr)) := [
    ("let", fun m => field (.letE `x sTy (s3 m) (.bvar 0) false)),
    ("redex", fun m => field (mkApp (mkLambda `n .default nat (s3 (up 1 m))) (mkRawNatLit 0))),
    ("function", fun m => field (mkApp (mkConst ``at0) (mkLambda `n .default nat (s3 (up 1 m))))),
    ("function_type", fun m =>
      let ty := mkForall `h .default (pn (field (s3 m))) (mkSort 0)
      field (mkApp2 (mkConst ``ofType) ty (s3 m)))]
  -- `all (fun n => P r) (fun n => v)`, `v : P l` under `n` and `h`, checked after `z` has been reduced
  -- in full there
  let deeper (l r z : Expr) : Expr × Expr :=
    let v := mkApp (mkLambda `h .default (eqAt (up 1 z) (up 1 z)) (mkApp (mkConst ``hp) (up 2 l)))
      (refl (wrap (up 1 z)))
    (mkConst ``True, mkApp2 (mkConst ``all) (mkLambda `n .default nat (pn (up 1 r))) (mkLambda `n .default nat v))
  for (form, L) in forms do
    let (l, r) := (L p, L q)
    seq s!"{form}" [eq l r]
    -- found equal, then asked again under two more binders, one side reduced since
    seq s!"{form}_found_equal_then_deeper" [eq l r, deeper l r r]
    seq s!"{form}_found_equal_then_deeper_sym" [eq r l, deeper l r l]
    seq s!"{form}_deeper" [deeper l r (mkRawNatLit 0)]
    -- reduced under two more binders, then compared
    seq s!"{form}_reduced_deeper" [deeper l l l, eq l r]
    seq s!"{form}_reduced_deeper_sym" [deeper r r r, eq l r]
    seq s!"{form}_reduced_then_deeper" [eq l (wrap l), deeper l r (mkRawNatLit 0)]
  -- one term, written in place and with a part of it come from an argument, its variable named otherwise
  let L (x : Name) (m : Expr) := mkApp (mkConst ``S.a) (.letE x sTy (s3 m) (.bvar 0) false)
  let given (m : Expr) := mkApp2 (mkConst ``hS) (s3 m) (mkApp (mkConst ``hp) (L `z m))
  seq "names" [eq (L `x p) (L `y p)]
  seq "argument" [(pn (L `x p), mkApp (mkConst ``ofS) (s3 p))]
  seq "argument_reduced_before" [eq (L `x p) (wrap (L `x p)), (pn (L `y q), mkApp (mkConst ``ofS) (s3 p))]
  seq "argument_reduced_before_sym" [eq (L `x q) (wrap (L `x q)), (pn (L `y q), mkApp (mkConst ``ofS) (s3 p))]
  seq "argument_found_equal_before" [eq (L `x p) (L `y q), eq (L `x q) (wrap (L `x q)),
    (pn (L `y q), mkApp (mkConst ``ofS) (s3 p))]
  seq "argument_twice" [(mkConst ``True, given p), (mkConst ``True, given q)]
  -- `max u u`, written so in a statement, and in the type of an axiom used at `u`, which makes it `u`
  let mm := mkLevelMax (mkLevelParam `u) (mkLevelParam `u)
  let atLevel (l : Level) (m : Expr) :=
    mkApp (mkConst ``Nat.succ) (field (mkApp2 (mkConst ``s3u [l]) (mkConst ``PUnit.unit [.succ l]) m))
  let type := mkForall `p .default (← Meta.inferType q) (pn (atLevel mm p))
  addDecl (.axiomDecl { name := `axu, levelParams := [`u], type, isUnsafe := false })
  let (l, r) := (atLevel mm p, atLevel mm q)
  let used := (pn r, mkApp (mkConst `axu [mkLevelParam `u]) p)
  let zero (m : Expr) := eq (atLevel mm m) (wrap (wrap (atLevel mm m)))
  seq "level" [used]
  seq "level_found_equal_as_written" [eq l r, zero q, eq l r]
  seq "level_found_equal_then_made_again" [eq l r, zero q, used]
