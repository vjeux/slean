import Lean
open Lean

/-! spec 014 FR84: metadata is part of a term to Lean's kernel, which looks through it at the head of a
term it reduces and nowhere else. The first lines are declarations, whose verdict depends on it: `g p`
computes by a recursion on the proof `p`, with the theorem `Q` and not with the axiom `ax`. The others are
what `Kernel.whnf`, `Kernel.check` and `Kernel.isDefEq` answer, `«…»` around what has metadata. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
axiom ax : Acc R ()
structure S where
  a : Nat
  b : Nat
/-- A structure whose field is a recursion on `p`, written in place. -/
def s4 (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 1⟩
def s1 (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 1⟩) p
axiom PN : Nat → Prop
axiom hp : ∀ n, PN n
axiom fall : ∀ (A : Nat → Prop), (∀ n, A n) → True
def second (_x y : Nat) : Nat := y
def wrap (n : Nat) : Nat := n
end

def nat := mkConst ``Nat
def acc := mkApp3 (mkConst ``Acc [1]) (mkConst ``Unit) (mkConst ``R) (mkConst ``Unit.unit)
def none' : MData := {}
def one : MData := KVMap.empty.insert `k (.ofNat 1)
def two : MData := KVMap.empty.insert `k (.ofNat 2)
def c1 (f : Name) (a : Expr) := mkApp (mkConst f) a
def c2 (f : Name) (a b : Expr) := mkApp2 (mkConst f) a b
def fst (e : Expr) := Expr.proj ``S 0 e
def md (m : MData) (e : Expr) := Expr.mdata m e

/-- `e`, its metadata as `«e»`. -/
partial def show' (e : Expr) : String := match e with
  | .mdata m x => s!"«{if m.isEmpty then "" else s!"{m} "}{show' x}»"
  | .app f a => s!"({show' f} {show' a})"
  | .lam n t b _ => s!"(fun ({n} : {show' t}) => {show' b})"
  | .forallE n t b _ => s!"(({n} : {show' t}) → {show' b})"
  | .letE n t v b _ => s!"(let {n} : {show' t} := {show' v}; {show' b})"
  | .proj _ i x => s!"{show' x}.{i}"
  | .bvar i => s!"#{i}"
  | e => toString e

def verdict (label : String) (type value : Expr) : CoreM Unit := do
  let d : TheoremVal := { name := `thm, levelParams := [], type, value }
  let r := match (← getEnv).addDeclCore 200000000 10000 (.thmDecl d) none with | .ok _ => "accept" | .error _ => "reject"
  IO.println s!"{label}: {r}"

/-- `a = b`, proved by reflexivity, for every proof `p` (`#0`). -/
def equal (label : String) (a b : Expr) : CoreM Unit :=
  verdict label (mkForall `p .default acc (mkApp3 (mkConst ``Eq [1]) nat a b))
    (mkLambda `p .default acc (mkApp2 (mkConst ``Eq.refl [1]) nat a))

/-- `PN b` where `PN a` is needed, for every number and every proof `p`. -/
def all (label : String) (a b : Expr) : CoreM Unit :=
  verdict label (mkForall `p .default acc (mkConst ``True))
    (mkLambda `p .default acc (c2 ``fall (mkLambda `n .default nat (c1 ``PN (a.liftLooseBVars 0 1)))
      (mkLambda `n .default nat (c1 ``hp (b.liftLooseBVars 0 1)))))

def kernel (label : String) (r : Except Kernel.Exception Expr) : IO Unit :=
  IO.println s!"{label}: {match r with | .ok e => show' e | .error _ => "an error"}"

run_meta do
  let p := Expr.bvar 0
  let q := mkConst ``Q
  -- a projection of a structure, the two sides reduced apart or its fields compared
  for (l, f) in [("plain", id), ("under_metadata", md none')] do
    all s!"{l}_in_place" (fst (c1 ``s4 p)) (fst (f (c1 ``s4 q)))
    all s!"{l}_on_the_left" (fst (f (c1 ``s4 p))) (fst (c1 ``s4 q))
    all s!"{l}_unfolded" (fst (f (c1 ``s1 p))) (fst (c1 ``s1 q))
    equal s!"{l}_on_both" (fst (f (c1 ``s4 p))) (fst (f (c1 ``s4 q)))
    equal s!"{l}_an_argument_not_read" (c2 ``second (fst (f (c1 ``s4 p))) p) (c2 ``second (fst (c1 ``s4 q)) p)
    equal s!"{l}_around_a_field" (f (fst (c1 ``s4 p))) (fst (c1 ``s4 q))
    equal s!"{l}_around_a_head" (mkApp (f (mkConst ``wrap)) (fst (c1 ``s4 p))) (c1 ``wrap (fst (c1 ``s4 q)))
  let env ← getEnv
  let lctx := LocalContext.empty.mkLocalDecl ⟨`p⟩ `p acc
  let whnf (l : String) (e : Expr) := kernel s!"whnf {l}" (Kernel.whnf env lctx e)
  let check (l : String) (e : Expr) := kernel s!"check {l}" (Kernel.check env lctx e)
  let x := mkRawNatLit 7
  let list := mkApp (mkConst ``List [0]) nat
  let cons (a l : Expr) := mkApp3 (mkConst ``List.cons [0]) nat a l
  let nil := mkApp (mkConst ``List.nil [0]) nat
  whnf "around the term" (md one (cons x nil))
  whnf "in an argument" (cons (md one x) (md two nil))
  whnf "after beta" (mkApp (mkLambda `y .default nat (cons (.bvar 0) nil)) (md one x))
  whnf "after a `let`" (.letE `y nat (md one x) (cons (.bvar 0) (md two nil)) false)
  whnf "of a field" (.proj ``Prod 0 (mkApp4 (mkConst ``Prod.mk [0, 0]) list nat (cons (md one x) nil) x))
  whnf "at a head" (mkApp (md one (mkLambda `y .default nat (cons (.bvar 0) nil))) x)
  whnf "past the arguments a head takes" (mkApp2 (md two (mkApp (md one (mkConst ``List.cons [0])) nat)) x nil)
  whnf "of a stuck term" (c1 ``Nat.succ (md one (.fvar ⟨`p⟩)))
  whnf "of a literal" (c2 ``Nat.add (md one (mkRawNatLit 2)) (md two (mkRawNatLit 3)))
  whnf "in a binder's type" (mkForall `y .default (md one nat) (md two nat))
  check "of a function" (mkLambda `y .default (md one nat) (md two (.bvar 0)))
  check "of an application" (mkApp (mkLambda `α .default (mkSort 1) (mkLambda `y .default (.bvar 0) (.bvar 0))) (md one nat))
  check "of a `let`" (.letE `y (md one nat) x (md two (mkApp2 (mkConst ``Eq.refl [1]) nat (.bvar 0))) false)
  let same (l : String) (a b : Expr) := do
    let r := match Kernel.isDefEq env lctx a b with | .ok b => toString b | .error _ => "an error"
    IO.println s!"isDefEq {l}: {r}"
  same "one map" (cons (md one x) nil) (cons (md one x) nil)
  same "two maps" (cons (md one x) nil) (cons (md two x) nil)
  same "no map" (cons (md one x) nil) (cons x nil)
