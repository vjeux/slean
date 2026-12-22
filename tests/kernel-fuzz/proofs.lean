import Lean
open Lean

/-! spec 040 FR100: pairs of terms for proof irrelevance, whose answers `cargo xtask oracle kernel-fuzz`
compares with stock Lean's. The kernel does not try it where the declared types already say that the terms
are data (spec 014 FR89): the types here are propositions or data behind definitions, `let`s, `fun`s,
projections, quotients, recursors and universe levels, the two terms of one of them or of two, equal or
not.

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the types). -/

axiom P : Prop
axiom Q : Prop
axiom T : Type
axiom U : Type 1
structure Box.{u} where
  ty : Sort u
structure Tel.{u, v} (α : Sort v) where
  a : α
  ty : α → Sort u
def Same.{u} (α : Sort u) : Sort u := α
def Same0 (α : Prop) : Prop := α
def Same1.{u} (α : Type u) : Type u := α
def Under.{u, v} (β : Sort v) (α : Sort u) (_ : β) : Sort u := α
def Mx.{u} (α : Sort u) : Sort (max u u) := α
def MxZ.{u} (α : Sort u) : Sort (max 0 u) := α
abbrev Im.{u} (α : Sort u) : Sort (imax 1 u) := Nat → α
def Im2.{u, v} (β : Sort v) (α : Sort u) : Sort (imax v u) := β → α
@[irreducible] def Hid.{u} (α : Sort u) : Sort u := α
def R (_ _ : Nat) : Prop := True
/-- A proposition: every field is one. -/
structure Both (a b : Prop) : Prop where
  l : a
  r : b
/-- Of the sort of its field: a proposition for a proposition. -/
structure Hold.{u} (α : Sort u) : Sort (max 1 u) where
  x : α
inductive Any.{u} (α : Sort u) : Prop where
  | mk : α → Any α
inductive Two.{u} (α : Sort u) : Sort (max 1 u) where
  | l : α → Two α
  | r : α → Two α
axiom Open.{u} : Sort u
axiom Fam.{u, v} (α : Sort v) : Sort (max u v)
axiom Im3.{u, v} (α : Sort v) : Sort (imax v u)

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

/-- A type, and the level of its sort. -/
abbrev Ty := Expr × Level
def one : Level := .succ .zero
def nat := mkConst ``Nat

def base : M Ty := do pick [
  (mkConst ``P, .zero), (mkConst ``P, .zero), (mkConst ``Q, .zero), (mkConst ``True, .zero),
  (mkApp3 (mkConst ``Eq [one]) nat (mkRawNatLit 3) (mkRawNatLit 3), .zero),
  (mkApp2 (mkConst ``And) (mkConst ``P) (mkConst ``Q), .zero),
  (mkConst ``PUnit [.zero], .zero), (mkConst ``T, one), (nat, one), (mkConst ``Bool, one),
  (mkConst ``PUnit [one], one), (mkApp (mkConst ``PLift [.zero]) (mkConst ``P), one),
  (mkConst ``U, .succ one), (.sort .zero, one), (.sort one, .succ one),
  (mkConst ``PEmpty [.zero], .zero), (mkConst ``PEmpty [one], one), (mkConst ``PUnit [.zero], .zero), (mkConst ``PUnit [one], one),
  (mkConst ``Open [.zero], .zero), (mkConst ``Open [one], one), (mkConst ``Open [.max .zero .zero], .max .zero .zero),
  (mkConst ``Open [.imax one .zero], .imax one .zero), (mkConst ``Open [.max .zero one], .max .zero one),
  (mkApp (mkConst ``Fam [.zero, .zero]) (mkConst ``P), .max .zero .zero), (mkApp (mkConst ``Fam [.zero, one]) nat, .max .zero one),
  (mkApp (mkConst ``Im3 [.zero, one]) nat, .imax one .zero), (mkApp (mkConst ``Im3 [one, .zero]) (mkConst ``P), .imax .zero one)]

/-- `t` behind one more step of reduction, of the same sort or (a function type) of the one it gets. -/
def wrap (t : Ty) : M Ty := do
  let (e, u) := t
  let s : Expr := .sort u
  let su := Level.succ u
  match ← below 24 with
  | 0 => return (mkApp (mkConst ``Same [u]) e, u)
  | 1 => return (mkApp (mkConst ``Hid [u]) e, u)
  | 2 => return (mkApp3 (mkConst ``Under [u, one]) nat e (mkRawNatLit 1), u)
  | 3 => return (mkApp (mkConst ``Mx [u]) e, u)
  | 4 => return (mkApp (mkConst ``MxZ [u]) e, u)
  | 5 => return (.app (.lam `x nat e .default) (mkRawNatLit 2), u)
  | 6 => return (.letE `X s e (.bvar 0) false, u)
  | 7 => return (.letE `x nat (mkRawNatLit 0) e false, u)
  | 8 => return (.proj ``Box 0 (mkApp (mkConst ``Box.mk [u]) e), u)
  | 9 => return (mkApp (mkConst ``Box.ty [u]) (mkApp (mkConst ``Box.mk [u]) e), u)
  | 10 => -- the type stored as a function, applied to the value beside it
    let mk := mkApp3 (mkConst ``Tel.mk [u, one]) nat (mkRawNatLit 4) (.lam `x nat e .default)
    return (.app (.proj ``Tel 1 mk) (.proj ``Tel 0 mk), u)
  | 11 => -- `Quot.lift (fun _ => e) … (Quot.mk R 0)`
    let r := mkConst ``R
    let f := Expr.lam `x nat e .default
    let h := Expr.lam `x nat (.lam `y nat (.lam `h (mkApp2 r (.bvar 1) (.bvar 0)) (mkApp2 (mkConst ``Eq.refl [su]) s e) .default) .default) .default
    return (mkAppN (mkConst ``Quot.lift [one, su]) #[nat, r, s, f, h, mkApp3 (mkConst ``Quot.mk [one]) nat r (mkRawNatLit 0)], u)
  | 12 => -- `Nat.rec e (fun _ _ => e) n`
    let n ← below 3
    return (mkAppN (mkConst ``Nat.rec [su]) #[.lam `x nat s .default, e, .lam `x nat (.lam `y s e .default) .default, mkRawNatLit n], u)
  | 13 => -- the other branch is of the same sort
    let other ← if u == .zero then pure (mkConst ``Q) else pure (mkApp (mkConst ``Same [u]) e)
    return (mkAppN (mkConst ``Bool.rec [su]) #[.lam `x (mkConst ``Bool) s .default, other, e, mkConst ``Bool.true], u)
  | 14 => return (.forallE `x nat e .default, .imax one u)
  | 15 => return (mkApp (mkConst ``Im [u]) e, .imax one u)
  | 16 => return (mkApp2 (mkConst ``Im2 [u, .zero]) (mkConst ``P) e, .imax .zero u)
  | 17 => return (.mdata {} e, u)
  | 18 => if u == .zero then return (mkApp (mkConst ``Same0) e, u) else return t
  | 19 => match u with
    | .succ v => return (mkApp (mkConst ``Same1 [v]) e, u)
    | _ => return t
  | 20 => return (mkApp (mkConst ``Any [u]) e, .zero)
  | 21 => return (mkApp (mkConst ``Hold [u]) e, .max one u)
  | 22 => return (mkApp (mkConst ``Two [u]) e, .max one u)
  | 23 => if u == .zero then return (mkApp2 (mkConst ``Both) e (mkConst ``Q), u) else return t
  | _ => return t

def ty : M Ty := do
  let mut t ← base
  for _ in [0:← below 5] do t ← wrap t
  return t

/-- Two terms, of type `t` and of type `t'`, as `form` makes them, and what they need declared. -/
def terms (i : Nat) (t t' : Expr × Level) (form : Nat) : List Declaration × Expr × Expr :=
  let ax (n : String) (type : Expr) : Declaration :=
    .axiomDecl { name := .num (.mkSimple n) i, levelParams := [], type, isUnsafe := false }
  let dfn (n : String) (t : Ty) : Declaration :=
    .defnDecl { name := .num (.mkSimple n) i, levelParams := [], type := .sort t.2, value := t.1, hints := .abbrev, safety := .safe }
  let c (n : String) : Expr := mkConst (.num (.mkSimple n) i)
  let fn (e : Expr) : Expr := .forallE `x nat e .default
  match form with
  | 0 => ([ax "a" t.1, ax "b" t'.1], c "a", c "b")
  | 1 => -- functions of a number
    ([ax "f" (fn t.1), ax "g" (fn t'.1)], mkApp (c "f") (mkRawNatLit 0), mkApp (c "g") (mkRawNatLit 1))
  | 2 => -- of types that are definitions of their own, whose declared type is the sort as it stands
    ([dfn "D" t, dfn "E" t', ax "a" (c "D"), ax "b" (c "E")], c "a", c "b")
  | 3 => -- from one function `h : Nat → (α : Sort v) → α`, at each type
    ([.axiomDecl { name := .num `h i, levelParams := [`v], type := fn (.forallE `α (.sort (.param `v)) (.bvar 0) .default), isUnsafe := false }],
      mkApp2 (mkConst (.num `h i) [t.2]) (mkRawNatLit 0) t.1, mkApp2 (mkConst (.num `h i) [t'.2]) (mkRawNatLit 1) t'.1)
  | 4 => -- under a constructor
    ([ax "a" t.1, ax "b" t'.1], mkApp4 (mkConst ``PProd.mk [t.2, t'.2]) t.1 t'.1 (c "a") (c "b"), mkApp4 (mkConst ``PProd.mk [t'.2, t.2]) t'.1 t.1 (c "b") (c "a"))
  | _ => -- through a projection
    ([ax "p" (mkApp2 (mkConst ``PProd [t.2, t'.2]) t.1 t'.1)], .proj ``PProd 0 (c "p"), .proj ``PProd 1 (c "p"))

/-- Both kernels' answers on two terms `a : t` and `b : t'`: whether they are equal, asked both ways;
whether two variables of those types are; and the theorem `HEq a b` by `HEq.refl a`. -/
def ask (i : Nat) (t t' : Ty) (form : Nat) : CoreM String := do
  let mut env ← getEnv
  let (ds, a, b) := terms i t t' form
  for d in ds do
    match env.addDeclCore 0 0 d none with
    | .ok e => env := e
    | .error _ => return "?"
  let q (lctx : LocalContext) (x y : Expr) := match Kernel.isDefEq env lctx x y with
    | .ok true => "1" | .ok false => "0" | .error _ => "e"
  let (x, y) := (FVarId.mk `x, FVarId.mk `y)
  let lctx := (({} : LocalContext).mkLocalDecl x `x t.1).mkLocalDecl y `y t'.1
  let v (type value : Expr) :=
    match env.addDeclCore 0 0 (.thmDecl { name := .num `X i, levelParams := [], type, value }) none with
    | .ok _ => "1"
    | .error _ => "0"
  let (e, e', u) := if form == 4 then
      (mkApp2 (mkConst ``PProd [t.2, t'.2]) t.1 t'.1, mkApp2 (mkConst ``PProd [t'.2, t.2]) t'.1 t.1, Level.max (.max one t.2) t'.2)
    else (t.1, t'.1, t.2)
  return q {} a b ++ q {} b a ++ q lctx (.fvar x) (.fvar y) ++
    v (mkApp4 (mkConst ``HEq [u]) e a e' b) (mkApp2 (mkConst ``HEq.refl [u]) e a)

run_meta do
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let first ← num "KERNEL_FUZZ_SEED" 1
  let count ← num "KERNEL_FUZZ_COUNT" 200
  for i in [first : first + count] do
    -- Two types: one twice, one and the same with a step more, or two of their own.
    let ((t, t', form), _) := (do
      let t ← ty
      let t' ← match ← below 3 with
        | 0 => ty
        | 1 => wrap t
        | _ => pure t
      return (t, t', ← below 6) : M _).run { s := UInt64.ofNat (i * 2 + 1) * 0x9E3779B97F4A7C15 }
    let r ← ask i t t' form
    IO.println s!"{i}: {if r == "1111" then "accept" else "reject"} {r}"
    if (← IO.getEnv "KERNEL_FUZZ_SHOW").isSome then
      IO.println s!"  form {form}\n  {← (Meta.ppExpr t.1).run'}\n  {← (Meta.ppExpr t'.1).run'}"
