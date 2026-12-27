import Lean
open Lean

/-! spec 040 FR100, spec 014 FR85: theorems whose verdict depends on what was asked before, which
`cargo xtask oracle kernel-fuzz` compares with stock Lean's. Lean's kernel keeps the forms it reduced terms
to, their types and the pairs it found equal, each in a table of its own and not in every case; a table that
keeps more, or less, answers some later question otherwise.

Two equations here are found or not by what came before: `s k = t k`, which holds compared one way round and
is then known both ways, and `(s1 Q).i = (s1 ax).i`, which holds until the left side was reduced in full. A
cast along either computes when its equation is found, and stays when it is not. A case has such a cast,
inside of one step of reduction after another; a history of questions about it, about each of those terms and
some others, which all succeed whatever is found; and ten last questions: `1` for each that Lean accepts
after that history; and then the same with the history in one definition of a `partial` block and the question in the
next one, whose values one `type_checker` checks.

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the terms). -/
set_option linter.unusedVariables false

noncomputable section
structure S where
  a : Nat
  b : Nat
def R (_ _ : Unit) : Prop := False
axiom ax : Acc R ()
/-- `0` by a recursion on a proof. -/
def g (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
def s1 (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 0⟩) p
def skipNat (_ n : Nat) : Nat := n
def skipFn (_ : Nat → Nat) (n : Nat) : Nat := n
/-- A proposition, and a function to one, proofs of which are compared. -/
axiom PN0 : Prop
axiom oth : Nat → PN0
axiom oth' : Nat → PN0
axiom useP : (Nat → PN0) → Nat
axiom fn : Nat → Nat
axiom fn' : Nat → Nat
end

def nat := mkConst ``Nat
def lit (n : Nat) := mkRawNatLit n
def N := mkForall `n .default nat nat
def eqn (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
def refl (a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) nat a
/-- `Acc R ()`, by a constructor as it stands: a recursor on a proof looks into no theorem from Lean 4.37 on. -/
def Q := mkApp4 (mkConst ``Acc.intro [1]) (mkConst ``Unit) (mkConst ``R) (mkConst ``Unit.unit) (mkLambda `y .default (mkConst ``Unit)
  (mkLambda `h .default (mkApp2 (mkConst ``R) (.bvar 0) (mkConst ``Unit.unit))
    (mkApp2 (mkConst ``False.elim [0]) (mkApp3 (mkConst ``Acc [1]) (mkConst ``Unit) (mkConst ``R) (.bvar 1)) (.bvar 0))))
/-- It computes, and `gx` does not. -/
def gQ := mkApp (mkConst ``g) Q
def gx := mkApp (mkConst ``g) (mkConst ``ax)
/-- `(x : g Q = 0) → Nat` -/
def funs := mkForall `x .default (eqn gQ (lit 0)) nat
/-- `fun (x : g Q = 0) => x ▸ k`: it computes for a variable of that type, not for one of `g ax = 0`. -/
def t (k : Nat) := mkLambda `x .default (eqn gQ (lit 0)) (mkAppN (mkConst ``Eq.rec [1, 1])
  #[nat, gQ, mkLambda `y .default nat (mkLambda `h .default (eqn gQ (.bvar 0)) nat), lit k, lit 0, .bvar 0])
/-- `fun (x : g ax = 0) => k` -/
def s (k : Nat) := mkLambda `x .default (eqn gx (lit 0)) (lit k)
def feq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) funs a b
def field (i : Nat) (p : Expr) := Expr.proj ``S i (mkApp (mkConst ``s1) p)
/-- `(s1 Q).i`, and `(s1 ax).i` as a function of `x`. -/
def A (i : Nat) := field i Q
def B (i : Nat) (x : Expr) := Expr.proj ``S i (mkApp (mkConst ``s1) (mkApp (mkLambda `u .default nat (mkConst ``ax)) x))
/-- `Nat → PN0`, behind a cast along `A 0 = B 0 x` -/
def P := mkForall `x .default nat (mkConst ``PN0)

def castFuns (k : Nat) (type e : Expr) := mkAppN (mkConst ``Eq.rec [1, 1])
  #[funs, s k, mkLambda `y .default funs (mkLambda `h .default (feq (s k) (.bvar 0)) type), e, t k, mkConst (.num `st k)]
def castField (i : Nat) (u : Level) (type e x : Expr) := mkAppN (mkConst ``Eq.rec [u, 1])
  #[nat, A i, mkLambda `y .default nat (mkLambda `h .default (eqn (A i) (.bvar 0)) type), e, B i x, mkApp (mkConst (.num `AB i)) x]

run_meta do
  let ax (n : Name) (type : Expr) := addDecl (.axiomDecl { name := n, levelParams := [], type, isUnsafe := false })
  for k in [0, 1] do
    ax (.num `st k) (feq (s k) (t k))
    ax (.num `AB k) (mkForall `x .default nat (eqn (A k) (B k (.bvar 0))))
    for (h, i) in [ReducibilityHints.abbrev, .regular 1, .opaque].zipIdx do
      let value := mkLambda `n .default nat (castFuns k nat (.bvar 0))
      addDecl (.defnDecl { name := .num (.num `cast k) i, levelParams := [], type := N, value, hints := h, safety := .safe })
      if k == 0 then
        addDecl (.defnDecl { name := .num `same i, levelParams := [], type := N, value := mkLambda `n .default nat (.bvar 0), hints := h, safety := .safe })
    -- a definition without arguments, whose value is a cast
    addDecl (.defnDecl { name := .num `alone k, levelParams := [], type := nat, value := castFuns k nat gQ, hints := .abbrev, safety := .safe })
  addDecl (.defnDecl { name := `skipFuns, levelParams := [], type := mkForall `f .default funs N, value := mkLambda `f .default funs (mkLambda `n .default nat (.bvar 0)), hints := .regular 1, safety := .safe })
  -- a definition that gives its function a proof of `g ax = 0`: of `s k` and `t k`, equal functions, only the first computes on it
  ax `hx (eqn gx (lit 0))
  for (h, i) in [ReducibilityHints.abbrev, .regular 1, .opaque].zipIdx do
    addDecl (.defnDecl { name := .num `atAx i, levelParams := [], type := mkForall `f .default funs nat, value := mkLambda `f .default funs (mkApp (.bvar 0) (mkConst `hx)), hints := h, safety := .safe })
  ax `hf (mkForall `x .default nat (castField 0 1 (mkSort 0) P (.bvar 0)))


def both (x y : Expr × Expr) : Expr × Expr := (mkApp2 (mkConst ``And) x.1 y.1, mkApp4 (mkConst ``And.intro) x.1 y.1 x.2 y.2)
def equal (a b : Expr) : Expr × Expr := (eqn a b, refl a)
def learn (k : Nat) : Expr × Expr := (feq (s k) (t k), mkApp2 (mkConst ``Eq.refl [1]) funs (s k))
def compared (skip : Name) (a b : Expr) := equal (mkApp2 (mkConst skip) a (lit 0)) (mkApp2 (mkConst skip) b (lit 0))
def plus (e : Expr) := mkApp2 (mkConst ``Nat.add) e (lit 1)
def with' (n : Nat) (e : Expr) : Expr := .mdata (KVMap.empty.insert `k (.ofNat n)) e
/-- A cast that computes once `s 0 = t 0` is known, on a number with metadata. -/
def cast' (n : Nat) : Expr := .app (.lam `n nat (castFuns 0 nat (.bvar 0)) .default) (with' n gQ)

/-! One name, two environments: `foo`'s value has other metadata in each. What was found about the term with the metadata 1 answers for `foo` only
where that's the same term. -/
run_meta do
  let env ← getEnv
  let foo (n : Nat) : Declaration := .defnDecl { name := `foo, levelParams := [], type := nat, value := cast' n, hints := .abbrev, safety := .safe }
  let envs ← [1, 2].mapM fun n => ofExceptKernelException (env.addDeclCore 0 0 (foo n) none)
  let (type, value) := both (both (compared ``skipNat (plus (cast' 1)) (lit 0)) (learn 0)) (equal (mkConst `foo) gx)
  for round in [1, 2, 3] do
    for (e, n) in envs.zip [1, 2] do
      match e.addDeclCore 0 0 (.thmDecl { name := `thm, levelParams := [], type, value }) none with
      | .ok _ => IO.println s!"round {round}, foo with {n}: accept"
      | .error _ => IO.println s!"round {round}, foo with {n}: reject"
