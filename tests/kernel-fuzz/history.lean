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

With `KERNEL_FUZZ_LONG` there are closed `Bool`s among the questions that compute for some thousand steps before they look at one of the case's terms
(spec 014 FR111, by adversarial-tests): slean's kernel may leave such a one before it has the form of that term, and Lean's has it from then on. The terms
have a pair among them that's cast along an equation of functions, and there are eight more last questions about it. (A family of its own: what the others
notice of the kernel's rules, `oracle kernel-rules`, they notice in few of their cases, and with these among them in fewer.)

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
def skipB (_ : Bool) (n : Nat) : Nat := n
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
  -- a field of a structure that has to be unfolded, behind an argument that isn't read
  for i in [0, 1] do
    addDecl (.defnDecl { name := .mkSimple s!"field{i}", levelParams := [], type := N, value := mkLambda `n .default nat (A i), hints := .abbrev, safety := .safe })
  addDecl (.defnDecl { name := `skipFuns, levelParams := [], type := mkForall `f .default funs N, value := mkLambda `f .default funs (mkLambda `n .default nat (.bvar 0)), hints := .regular 1, safety := .safe })
  -- a definition that gives its function a proof of `g ax = 0`: of `s k` and `t k`, equal functions, only the first computes on it
  ax `hx (eqn gx (lit 0))
  for (h, i) in [ReducibilityHints.abbrev, .regular 1, .opaque].zipIdx do
    addDecl (.defnDecl { name := .num `atAx i, levelParams := [], type := mkForall `f .default funs nat, value := mkLambda `f .default funs (mkApp (.bvar 0) (mkConst `hx)), hints := h, safety := .safe })
  -- a pair that's cast along an equation of functions, whose fields need the definition: along `s k = s k` it computes, along `s k = t k` it doesn't, and the two have equal arguments
  for k in [0, 1] do
    ax (.num `ss k) (feq (s k) (s k)); ax (.num `tt k) (feq (t k) (t k)); ax (.num `ts k) (feq (t k) (s k))
  for (h, i) in [ReducibilityHints.abbrev, .regular 1, .opaque].zipIdx do
    addDecl (.defnDecl { name := .num `s2 i, levelParams := [], type := mkForall `a .default funs (mkForall `b .default funs (mkForall `h .default (feq (.bvar 1) (.bvar 0)) (mkConst ``S))), value := mkLambda `a .default funs (mkLambda `b .default funs (mkLambda `h .default (feq (.bvar 1) (.bvar 0)) (mkAppN (mkConst ``Eq.rec [1, 1]) #[funs, .bvar 2, mkLambda `b .default funs (mkLambda `h .default (feq (.bvar 3) (.bvar 0)) (mkConst ``S)), mkApp2 (mkConst ``S.mk) (lit 0) (lit 0), .bvar 1, .bvar 0]))), hints := h, safety := .safe })
  ax `hf (mkForall `x .default nat (castField 0 1 (mkSort 0) P (.bvar 0)))

structure G where
  s : UInt64
abbrev M := StateM G
def below (n : Nat) : M Nat := do
  let s : UInt64 := (← get).s
  let s := s ^^^ (s >>> 12)
  let s := s ^^^ (s <<< 25)
  let s := s ^^^ (s >>> 27)
  set ({ s } : G)
  return ((s * 0x2545F4914F6CDD1D) >>> 7).toNat % n
def pick {α} [Inhabited α] (l : List α) : M α := return l[(← below l.length)]!

def var (n : Name) : Expr := .fvar ⟨n⟩
/-- A binder over `e`, whose variable `n` it closes. -/
def lam (n : Name) (type e : Expr) : Expr := .lam n type (e.abstract #[var n]) .default
def letE (n : Name) (type v e : Expr) : Expr := .letE n type v (e.abstract #[var n]) false

def pair (α a b : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) α α a b
/-- A quotient's function `f` on the class of `a`. -/
def lift (f a : Expr) :=
  let r := mkLambda `a .default nat (mkLambda `b .default nat (mkConst ``False))
  mkAppN (mkConst ``Quot.lift [1, 1]) #[nat, r, nat, f, .lam `a nat (.lam `b nat (.lam `h (mkConst ``False)
    (mkApp2 (mkConst ``False.elim [0]) (eqn (mkApp f (.bvar 2)) (mkApp f (.bvar 1))) (.bvar 0)) .default) .default) .default, mkApp3 (mkConst ``Quot.mk [1]) nat r a]
/-- The step's term is `e` whatever number it is on. -/
def constant (e : Expr) : Expr := .lam `n nat e .default

/-- `e` inside of one more step of reduction, which comes to `e` again. -/
def wrap (e : Expr) : M Expr := do
  let k ← below 2
  match ← below 20 with
  | 0 | 1 => return .app (constant e) (lit 0)
  | 2 => return .app (.lam `n nat (.bvar 0) .default) e
  | 3 => return .letE `n nat (lit 0) e false
  | 4 => return .letE `n nat e (.bvar 0) false
  | 5 | 6 => return .proj ``Prod k (if k == 0 then pair nat e (lit 0) else pair nat (lit 0) e)
  | 7 => return mkAppN (mkConst ``Nat.rec [1]) #[constant nat, lit 0, constant (constant e), lit 1]
  | 8 => return lift (constant e) (lit 0)
  -- applications whose head is no lambda yet, and a redex that becomes another
  | 9 | 10 => return .app (.letE `f N (constant e) (.bvar 0) false) (lit 0)
  | 11 | 12 => return .app (.proj ``Prod 0 (pair N (constant e) (mkConst ``fn))) (lit 0)
  | 13 => return mkApp2 (.lam `f N (.bvar 0) .default) (constant e) (lit 0)
  | 14 | 15 => return .app (mkConst (.num `same (← below 3))) e
  | 16 => return .app (castFuns k N (constant e)) (lit 0)
  | 17 => return .proj ``S 0 (castFuns k (mkConst ``S) (mkApp2 (mkConst ``S.mk) e (lit 0)))
  | 18 => return .mdata {} e
  | _ => return mkAppN (mkConst ``Bool.rec [1]) #[.lam `b (mkConst ``Bool) nat .default, e, lit 0, mkConst ``Bool.false]

mutual
/-- A number, `d` steps deep at most; `vs`: the variables it may have. -/
partial def num (d : Nat) (vs : List Expr) : M Expr := do
  if d == 0 then return ← pick ([gQ, gQ, gQ, gx, gx, lit 0, A 0, field 0 (mkConst ``ax), A 1, B 1 (lit 0)] ++ vs ++ vs)
  let e ← num (← below d) vs
  let k ← below 2
  match ← below 25 with
  | 0 | 1 => return castFuns k nat e
  | 2 | 3 => return castField k 1 nat e (← pick (lit 0 :: vs))
  | 4 => return .app (.lam `n nat e .default) (lit 0)
  | 5 => return .app (.lam `n nat (.bvar 0) .default) e
  | 6 => return .letE `n nat (lit 0) e false
  | 7 => return .letE `n nat e (.bvar 0) false
  | 8 => return .proj ``Prod k (if k == 0 then pair nat e (lit 0) else pair nat (lit 0) e)
  | 9 => return mkAppN (mkConst ``Nat.rec [1]) #[.lam `n nat nat .default, lit 0, .lam `n nat (.lam `i nat e .default) .default, lit 1]
  | 10 => return mkAppN (mkConst ``Nat.rec [1]) #[.lam `n nat nat .default, e, .lam `n nat (.lam `i nat (.bvar 0) .default) .default, ← num (← below d) vs]
  | 11 | 12 => return lift (← func (← below d) vs) e
  | 13 | 14 => return .app (← func (← below d) vs) e
  | 15 | 16 => return .app (mkConst (.num (.num `cast k) (← below 3))) e
  | 17 | 18 => return .proj ``S (← below 2) (castFuns k (mkConst ``S) (mkApp2 (mkConst ``S.mk) e (← num (← below d) vs)))
  | 19 => return .proj ``S (← below 2) (mkApp2 (mkConst ``S.mk) e (← num (← below d) vs))
  | 20 | 21 => return .app (mkConst ``useP) (← proof (← below d) vs)
  | 22 => return .mdata {} e
  | 23 => return .app (mkConst ``Nat.succ) e
  | _ => return mkAppN (mkConst ``Bool.rec [1]) #[.lam `b (mkConst ``Bool) nat .default, e, ← num (← below d) vs, mkConst (if k == 0 then ``Bool.false else ``Bool.true)]
/-- A function from numbers to numbers. -/
partial def func (d : Nat) (vs : List Expr) : M Expr := do
  if d == 0 then return ← pick [mkConst ``fn, mkConst ``fn, mkConst ``fn', .lam `n nat (.bvar 0) .default, .lam `n nat gQ .default]
  let f ← func (← below d) vs
  let k ← below 2
  let y := Name.num `y vs.length
  match ← below 9 with
  | 0 | 1 => return castFuns k N f
  | 2 => return castField k 1 N f (← pick (lit 0 :: vs))
  | 3 | 4 => return lam y nat (← num (← below d) (var y :: vs))
  | 5 => return lam y nat (.app f (← if (← below 2) == 0 then pure (var y) else pure (castField k 1 nat (var y) (var y))))
  | 6 => return .app (.lam `f N (.bvar 0) .default) f
  | 7 => return .letE `f N f (.bvar 0) false
  | _ => return mkConst (.num (.num `cast k) (← below 3))
/-- A proof of `Nat → PN0`. -/
partial def proof (d : Nat) (vs : List Expr) : M Expr := do
  if d == 0 then return ← pick [mkConst ``oth, mkConst ``oth']
  match ← below 5 with
  | 0 | 1 | 2 => return .lam `x nat (mkApp2 (mkConst `hf) (.bvar 0) (← num (← below d) vs)) .default
  | 3 => return .lam `x nat (.app (mkConst ``oth) (.bvar 0)) .default
  | _ => return .app (.lam `h P (.bvar 0) .default) (← proof (← below d) vs)
end

/-- `e` as objects of its own: Lean's kernel asks in places whether two terms are one object. -/
def copy : Expr → Expr
  | .app f a => .app (copy f) (copy a)
  | .lam n t b i => .lam n (copy t) (copy b) i
  | .forallE n t b i => .forallE n (copy t) (copy b) i
  | .letE n t v b d => .letE n (copy t) (copy v) (copy b) d
  | .mdata m e => .mdata m (copy e)
  | .proj n i e => .proj n i (copy e)
  | e => e
/-- One of a case's terms, or a copy of one. -/
def use (es : List Expr) : M Expr := do
  let e ← pick es
  return if (← below 3) == 0 then copy e else e

/-- A statement and its proof. -/
abbrev Step := Expr × Expr
def both (x y : Step) : Step := (mkApp2 (mkConst ``And) x.1 y.1, mkApp4 (mkConst ``And.intro) x.1 y.1 x.2 y.2)
def equal (a b : Expr) : Step := (eqn a b, refl a)
def learn (k : Nat) : Step := (feq (s k) (t k), mkApp2 (mkConst ``Eq.refl [1]) funs (s k))
/-- `a` compared with `b`, whatever comes of it: `skip a 0 = skip b 0`. -/
def compared (skip : Name) (a b : Expr) : Step := equal (mkApp2 (mkConst skip) a (lit 0)) (mkApp2 (mkConst skip) b (lit 0))

def plus (e : Expr) := mkApp2 (mkConst ``Nat.add) e (lit 1)
/-- `b` after a long computation, which is `true`. -/
def slowly (b : Expr) : Expr :=
  mkApp2 (mkConst ``and) (mkApp4 (mkConst ``Nat.rec [1]) (mkLambda `x .default nat (mkConst ``Bool)) (mkConst ``true) (mkLambda `k .default nat (mkLambda `r .default (mkConst ``Bool) (mkApp2 (mkConst ``and) (.bvar 0) (mkConst ``true)))) (lit 700)) b
/-- A closed `Bool` compared with `true`, whatever comes of it. -/
def asked (b : Expr) (turned : Bool) : Step :=
  let (x, y) := (slowly b, mkConst ``true)
  if turned then equal (mkApp2 (mkConst ``skipB) y (lit 0)) (mkApp2 (mkConst ``skipB) x (lit 0)) else equal (mkApp2 (mkConst ``skipB) x (lit 0)) (mkApp2 (mkConst ``skipB) y (lit 0))
/-- A recursion on `e`, `gQ` if `e` is a number: its major premise is brought to `whnf`. -/
def recursion (e : Expr) := mkAppN (mkConst ``Nat.rec [1]) #[constant nat, gQ, constant (constant gQ), e]

/-- `e`, by a recursor's step that leads to a function of a number, or by a definition's: a comparison finds its form without unfolding what stands in a
projection, and a recursion on it needs the one in full. -/
def led (e : Expr) : M Expr := do
  let f := constant e
  match ← below 4 with
  | 0 => return mkAppN (mkConst ``Bool.rec [1]) #[.lam `b (mkConst ``Bool) nat .default, .app f (lit 1), lit 0, mkConst ``Bool.false]
  | 1 => return mkAppN (mkConst ``Nat.rec [1]) #[constant nat, lit 0, constant f, lit 1]
  | 2 => return .app (mkConst `field0) (← pick [lit 0, lit 1])
  | _ => return .app (mkConst `field1) (← pick [lit 0, lit 1])

/-- One question of a history, about numbers and functions of the case's; `k`: its cast's equation; `two`: two
applications of one definition, to its sides. `long`: also a closed `Bool` that computes for long. -/
def question (long : Bool) (k : Nat) (ns fs : List Expr) (two : Expr × Expr) : M Step := do
  match ← below (if long then 24 else 16) with
  | 16 | 17 | 18 => return asked (mkApp2 (mkConst ``Nat.beq) (← use ns) (lit 0)) ((← below 2) == 0)
  | 19 => return asked (mkApp2 (mkConst ``Nat.beq) (← use ns) (← use ns)) ((← below 2) == 0)
  | 20 => return asked (mkApp2 (mkConst ``Nat.ble) (← use ns) (← use ns)) ((← below 2) == 0)
  | 21 => return asked (mkApp2 (mkConst ``Nat.beq) (plus (← use ns)) (lit 1)) ((← below 2) == 0)
  | 22 => return asked (mkApp2 (mkConst ``Nat.beq) (.app (← use fs) (← use ns)) (← use ns)) ((← below 2) == 0)
  | 23 => return asked (mkAppN (mkConst ``Eq.rec [1, 1]) #[nat, ← use ns, mkLambda `y .default nat (mkLambda `h .default (eqn (← use ns) (.bvar 0)) (mkConst ``Bool)), mkConst ``true, ← use ns, refl (← use ns)]) ((← below 2) == 0)
  | 0 | 1 | 2 => return learn k
  | 3 => return learn (1 - k)
  | 4 => return compared `skipFuns (t k) (s k)
  | 5 | 6 | 7 => return compared ``skipNat (plus (← use ns)) (lit 0) -- reduced in full
  | 8 | 9 => return compared ``skipNat (← use ns) (lit 0)
  | 10 => return compared ``skipNat (← use ns) (← use ns)
  | 11 => return compared ``skipFn (← use fs) (← use fs)
  | 12 => let e ← use ns; return equal e e
  | 13 => return compared ``skipNat (.app (← use fs) (← use ns)) (← use ns)
  | 14 => return compared ``skipNat two.1 two.2
  | _ => return compared ``skipNat two.2 two.1

/-- A field of the pair that's cast along `h : a = b`. -/
def castPair (d i k : Nat) (a b : Nat → Expr) (h : Name) : Expr := .proj ``S i (mkApp3 (mkConst (.num `s2 d)) (a k) (b k) (mkConst (.num h k)))
/-- The variable the whole theorem is under, a `let`'s, if any; the history; the last questions. -/
def case (long : Bool) : M (Option (Expr × Expr) × List Step × List Step) := do
  let x := var `x
  let k ← below 2
  let cast := castFuns k nat gQ
  -- The cast, inside of one step, inside of two, …: what a reduction of the first of them goes through. Or a field of a structure, whose form is another
  -- one where the structure isn't unfolded.
  let mut tower ← match ← below 11 with
    | 0 => pure [castField k 1 nat gQ (lit 0)]
    | 1 | 2 => pure [mkConst (.num `alone k), cast]
    | 3 => pure [.app (mkConst (.num (.num `cast k) (← below 3))) gQ, .app (.lam `n nat (castFuns k nat (.bvar 0)) .default) gQ, cast]
    | 4 => pure [.app (mkConst ``useP) (← proof 2 [])]
    | 5 | 6 => let e := A (← below 2); pure [← led e, e]
    | _ => pure [cast]
  for _ in [0:← below 4] do tower := (← wrap tower.head!) :: tower
  let (bound, vs) ← match ← below 6 with
    | 0 | 1 => pure (some (nat, ← pick tower), [x])
    | 2 => pure (some (mkConst ``S, castFuns k (mkConst ``S) (mkApp2 (mkConst ``S.mk) (← pick tower) (← num 1 []))), [.proj ``S 0 x, .proj ``S 1 x])
    | _ => pure (none, [])
  let its ← if long then
      let d ← below 3
      let i ← below 2
      pure [castPair d i k s s `ss, castPair d i k s t `st, castPair d i k t t `tt, castPair d i k t s `ts]
    else pure []
  let ns := vs ++ tower ++ its ++ its
  let others := [gQ, gx, A 0, field 0 (mkConst ``ax), ← num 3 vs, ← num 2 vs]
  -- A function that a cast is inside of, one it is found equal to, and that one's expansion written out.
  let h := mkConst ``fn
  let inner ← if (← below 2) == 0 then pure (castField k 1 nat (var `y) (var `y)) else pure (castFuns k nat (var `y))
  let f := lam `y nat (.app h inner)
  let fs := [f, h, .lam `y nat (.app h (.bvar 0)) .default, ← func 2 vs]
  let atAx := mkConst (.num `atAx (← pick [0, 1, 1, 1, 2]))
  let two := (Expr.app atAx (t k), Expr.app atAx (s k))
  let ofFunctions := (← below 4) == 0
  let ofForms := (← below 3) == 0
  let mut history := []
  for _ in [0:1 + (← below 5)] do
    let q ← match ofFunctions, ← below 5 with
      | true, 0 | true, 1 => pure (compared ``skipFn f h)
      | true, 2 => pure (compared ``skipNat (plus (A k)) (lit 0))
      | false, 0 => pure (compared ``skipNat (plus ns.head!) (lit 0))
      | _, 3 | _, 4 =>
        if long then pure (asked (mkApp2 (mkConst ``Nat.beq) (← use (ns ++ tower)) (lit 0)) ((← below 2) == 0))
        else question long k (ns ++ ns ++ others) fs two
      | _, _ => question long k (ns ++ ns ++ others) fs two
    history := q :: history
  -- before all others (the first question is asked first): the head of the tower compared as it stands
  if ofForms then history := history ++ [compared ``skipNat tower.head! (lit 0)]
  let e ← use ns
  let g ← use fs
  let number ← match ← below 4 with
    | 0 | 1 => pure (equal (plus (← use ns)) (lit 1))
    | 2 => pure (equal (recursion (← use tower)) gx)
    | _ => pure (equal (recursion tower.head!) (lit 0))
  let equalFns (a b : Expr) : Step := (mkApp3 (mkConst ``Eq [1]) N a b, mkApp2 (mkConst ``Eq.refl [1]) N a)
  let last := [equal ns.head! gx, equal (ns.getD 1 e) gx, equal gx e, number,
    equal e (← pick [lit 0, field 0 (mkConst ``ax), .app (mkConst ``useP) (mkConst ``oth)]), equal (← use (ns ++ others)) (← use (ns ++ others)),
    equalFns f fs[2]!, equalFns g (← use fs), equal two.1 two.2, equal two.2 two.1]
  let ofPairs := match its with
    | [ss, st, tt, ts] => [equal ss st, equal st ss, equal tt ts, equal ts tt, equal ss ts, equal tt st, equal st tt, equal st ts]
    | _ => []
  return (bound, history, last ++ ofPairs)

run_meta do
  let env ← getEnv
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let first ← num "KERNEL_FUZZ_SEED" 1
  let count ← num "KERNEL_FUZZ_COUNT" 200
  let long := (← IO.getEnv "KERNEL_FUZZ_LONG").isSome
  for i in [first : first + count] do
    let (bound, history, last) := ((case long).run { s := UInt64.ofNat (i * 2 + 1) * 0x9E3779B97F4A7C15 }).1
    let close (e : Expr) : Expr := match bound with
      | some (type, v) => letE `x type v e
      | none => e
    let says (d : Declaration) : String := match env.addDeclCore 200000000 10000 d none with
      | .ok _ => "1"
      | .error .deterministicTimeout | .error .deepRecursion => "l"
      | .error _ => "0"
    let one (l : Step) (qs : List Step) : Step := let (type, value) := qs.foldl (fun r q => both q r) l; (close type, close value)
    let ask (l : Step) : String := let (type, value) := one l history; says (.thmDecl { name := `thm, levelParams := [], type, value })
    let member (name : Name) (s : Step) : DefinitionVal :=
      { name, levelParams := [], type := s.1, value := s.2, hints := .opaque, safety := .partial, all := [`m1, `m2] }
    let inBlock (l : Step) : String := match history with
      | q :: qs => says (.mutualDefnDecl [member `m1 (one q qs), member `m2 (one l [])])
      | [] => ""
    IO.println s!"{i}: accept {String.join (last.map ask)} {String.join (last.map inBlock)}"
    if (← IO.getEnv "KERNEL_FUZZ_SHOW").isSome then
      if let some (type, v) := bound then IO.println s!"  let x : {type} := {v}"
      for q in history.reverse do IO.println s!"  {q.1}"
      for q in last do IO.println s!"  last: {q.1}"
