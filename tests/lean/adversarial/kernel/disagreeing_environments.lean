import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1, FR41): environments that disagree. A
metaprogram can hold several environments with the same imports in which one name means different
things: `c` is 0 in one and 1 in another, `T` has one constructor or two, `f` is `Nat → Nat` or
`Bool → Bool`. Whatever a kernel remembers about a constant (its value unfolded, a closed term's
reduct, an inductive type's recursor, its type) must belong to the environment it was read in: the
same declarations are checked in each environment in turn, over and over, and each verdict must be
that environment's. Constants are added checked and unchecked, and heavy closed terms are reduced
first in the environment where they are true, then in the one where they are false.
-/
open Lean Meta

namespace Adv.Env

def nat : Expr := .const ``Nat []
def lit (n : Nat) : Expr := .lit (.natVal n)
def eqN (a b : Expr) : Expr := mkApp3 (.const ``Eq [1]) nat a b
def reflN (a : Expr) : Expr := mkApp2 (.const ``Eq.refl [1]) nat a
def defn (n : Name) (type value : Expr) (hints := ReducibilityHints.regular 1) : Declaration :=
  .defnDecl { name := n, levelParams := [], type, value, hints, safety := .safe }
def thm (n : Name) (type value : Expr) : Declaration := .thmDecl { name := n, levelParams := [], type, value }

def add (env : Environment) (d : Declaration) (check := true) : MetaM Environment := do
  match env.addDeclCore 200000000 512 d none (doCheck := check) with
  | .ok env => return env
  | .error e => throwError e.toMessageData (← getOptions)

def accepts (env : Environment) (d : Declaration) : Bool :=
  (env.addDeclCore 200000000 512 d none).toOption.isSome

/-- `fun k => Nat.rec k (fun _ r => Nat.succ r) 3000`: `k + 3000`, one step at a time. -/
def heavy : Expr := .lam `k nat (mkApp4 (.const ``Nat.rec [1]) (.lam `_ nat nat .default) (.bvar 0)
  (.lam `_ nat (.lam `r nat (.app (.const ``Nat.succ []) (.bvar 0)) .default) .default) (lit 3000)) .default

/-- `c := v; bar := heavy c`, and whether `bar = r` is accepted for each `r`. -/
def heavyEnv (base : Environment) (v : Nat) (check : Bool) : MetaM Environment := do
  let env ← add base (defn `Adv.Env.c nat (lit v)) check
  add env (defn `Adv.Env.bar nat (.app heavy (.const `Adv.Env.c []))) check

def values (env : Environment) (n : Name) (rs : List Nat) : List Bool :=
  rs.map fun r => accepts env (thm `Adv.Env.t (eqN (.const n []) (lit r)) (reflN (lit r)))

def inductiveEnv (base : Environment) (ctors : List Name) : MetaM Environment :=
  add base (.inductDecl [] 0 [{ name := `Adv.Env.T, type := .sort 1,
                                ctors := ctors.map fun c => { name := c, type := .const `Adv.Env.T [] } }] false)

/-- `∀ t : T, t = T.a`, by `T.rec` with one minor premise: right for one constructor only. -/
def onlyA : Declaration :=
  let T := Expr.const `Adv.Env.T []
  let a := Expr.const `Adv.Env.T.a []
  let eqT (x y : Expr) := mkApp3 (.const ``Eq [1]) T x y
  let motive := Expr.lam `t T (eqT (.bvar 0) a) .default
  thm `Adv.Env.everyTisA (.forallE `t T (eqT (.bvar 0) a) .default)
    (mkApp2 (.const `Adv.Env.T.rec [0]) motive (mkApp2 (.const ``Eq.refl [1]) T a))

end Adv.Env

open Adv.Env

/--
info: round 0: c=0 checked [true, false] unchecked [true, false]; c=1 checked [false, true] unchecked [false, true]
---
info: round 1: c=0 checked [true, false] unchecked [true, false]; c=1 checked [false, true] unchecked [false, true]
---
info: round 2: c=0 checked [true, false] unchecked [true, false]; c=1 checked [false, true] unchecked [false, true]
-/
#guard_msgs in
#eval show MetaM Unit from do
  let base ← getEnv
  let mut envs := #[]
  for (v, check) in [(0, true), (0, false), (1, true), (1, false)] do
    envs := envs.push (← heavyEnv base v check)
  for i in [0:3] do
    let r := envs.map fun env => values env `Adv.Env.bar [3000, 3001]
    logInfo m!"round {i}: c=0 checked {r[0]!} unchecked {r[1]!}; c=1 checked {r[2]!} unchecked {r[3]!}"

/-! A constant shared as one object by two environments, its dependency differing: `bar` is added
to both from the same declaration object. -/

/--
info: [true, false]
---
info: [false, true]
---
info: [true, false]
---
info: [false, true]
-/
#guard_msgs in
#eval show MetaM Unit from do
  let base ← getEnv
  let bar := defn `Adv.Env.bar2 nat (.app heavy (.const `Adv.Env.c2 []))
  let envA ← add (← add base (defn `Adv.Env.c2 nat (lit 0)) false) bar false
  let envB ← add (← add base (defn `Adv.Env.c2 nat (lit 1)) false) bar false
  for env in [envA, envB, envA, envB] do
    logInfo m!"{values env `Adv.Env.bar2 [3000, 3001]}"

/-! Two inductive types of one name. -/

/--
info: one constructor: true; two: false; one again: true; two again: false
---
info: two first: false; one: true
-/
#guard_msgs in
#eval show MetaM Unit from do
  let base ← getEnv
  let one ← inductiveEnv base [`Adv.Env.T.a]
  let two ← inductiveEnv base [`Adv.Env.T.a, `Adv.Env.T.b]
  logInfo m!"one constructor: {accepts one onlyA}; two: {accepts two onlyA}; one again: \
    {accepts one onlyA}; two again: {accepts two onlyA}"
  let two' ← inductiveEnv base [`Adv.Env.T.a, `Adv.Env.T.b]
  let one' ← inductiveEnv base [`Adv.Env.T.a]
  logInfo m!"two first: {accepts two' onlyA}; one: {accepts one' onlyA}"

/-! One name at two types, a structure with its fields swapped, and a theorem that is a
definition elsewhere (the kernel unfolds a definition, and refuses to take one for a proof). -/

/--
info: f at Nat: [true, false]; f at Bool: [false, true]
---
info: fst of ⟨3, 4⟩: [true, false] then [false, true]
---
info: opaque: false; definition: true; opaque again: false
-/
#guard_msgs in
#eval show MetaM Unit from do
  let base ← getEnv
  let bool := Expr.const ``Bool []
  let id' (α : Expr) := defn `Adv.Env.f (.forallE `x α α .default) (.lam `x α (.bvar 0) .default)
  let atNat ← add base (id' nat)
  let atBool ← add base (id' bool)
  let use (α v : Expr) := defn `Adv.Env.u α (.app (.const `Adv.Env.f []) v)
  let tests (env : Environment) := [accepts env (use nat (lit 5)), accepts env (use bool (.const ``Bool.true []))]
  logInfo m!"f at Nat: {tests atNat}; f at Bool: {tests atBool}"
  let S := Expr.const `Adv.Env.S []
  let str (fields : List Name) : Declaration := .inductDecl [] 0 [{
    name := `Adv.Env.S, type := .sort 1,
    ctors := [{ name := `Adv.Env.S.mk,
                type := .forallE fields[0]! nat (.forallE fields[1]! nat S .default) .default }] }] false
  let ab ← add base (str [`a, `b])
  let swapped ← add base (.inductDecl [] 0 [{
    name := `Adv.Env.S, type := .sort 1,
    ctors := [{ name := `Adv.Env.S.mk,
                type := .forallE `a nat (.forallE `b nat (.forallE `c bool S .default) .default) .default }] }] false)
  -- `S` with fields swapped is `⟨4, 3, true⟩`: its first field is 4.
  let s34 := mkApp2 (.const `Adv.Env.S.mk []) (lit 3) (lit 4)
  let s34' := mkApp3 (.const `Adv.Env.S.mk []) (lit 4) (lit 3) (.const ``Bool.true [])
  let fst (env : Environment) (s : Expr) := [3, 4].map fun r =>
    accepts env (thm `Adv.Env.t (eqN (.proj `Adv.Env.S 0 s) (lit r)) (reflN (lit r)))
  logInfo m!"fst of ⟨3, 4⟩: {fst ab s34} then {fst swapped s34'}"
  let opaq ← add base (.opaqueDecl { name := `Adv.Env.o, levelParams := [], type := nat, value := lit 7, isUnsafe := false })
  let defd ← add base (defn `Adv.Env.o nat (lit 7))
  let is7 (env : Environment) := accepts env (thm `Adv.Env.t (eqN (.const `Adv.Env.o []) (lit 7)) (reflN (lit 7)))
  logInfo m!"opaque: {is7 opaq}; definition: {is7 defd}; opaque again: {is7 opaq}"
