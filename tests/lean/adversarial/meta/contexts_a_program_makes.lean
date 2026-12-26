module
import all Lean.Meta.Tactic.ExposeNames
import all Lean.Meta.Closure
import all Lean.Elab.MutualDef
import Lean
open Lean Meta
/-!
Local contexts that only a program makes, whose variables lie otherwise than Lean's own ever do. Where several have one place, Lean's sorts
say which comes first, and a place can be any number (spec 002 FR39). And the kernel looks a variable up by its name alone: one that names another further down, or one at
its own place, is right in its queries (spec 014 FR29).
-/
def nat := Lean.mkConst ``Nat
def v (s : Name) := mkFVar ⟨s⟩
def var (i : Nat) (id name : Name) (t : Expr := nat) := LocalDecl.cdecl i ⟨id⟩ name t .default .default
def let' (i : Nat) (id : Name) (t value : Expr) := LocalDecl.ldecl i ⟨id⟩ id t value false .default
def context (ds : List LocalDecl) : LocalContext :=
  { fvarIdToDecl := ds.foldl (fun m d => m.insert d.fvarId d) {}, decls := ds.foldl (fun a d => a.push (some d)) {} }
def tried (x : MetaM String) : MetaM String := do try x catch e => return s!"error: {← e.toMessageData.toString}"

/-! ## Variables at one place, sorted -/
def x (i : Nat) : Name := .num `x i
#eval show MetaM Unit from do
  for (what, at_) in [("each its own", id), ("all the same", fun _ => 0), ("by threes", (· / 3)), ("backwards", (40 - ·)), ("two places", (· % 2)), ("past 2^64", (2 ^ 64 + · % 3))] do
    for n in [0, 1, 2, 3, 7, 12, 20, 33] do
      for (kind, name) in [("one name", fun _ => `a), ("three names", fun i => .num `a (i % 3)), ("hygienic", fun i => .num (.str (.str (.str `a "_@") "M") "_hyg") (i % 4))] do
        withLCtx (context ((List.range n).map fun i => var (at_ i) (x i) (name i))) #[] do
          let sorted := (← sortFVarIds ((Array.range n).map fun i => ⟨x i⟩)).map (·.name)
          let exposed ← tried do return toString ((← getLCtxWithExposedNames).foldl (init := #[]) fun out d => out.push (d.fvarId.name, d.userName))
          IO.println s!"{what}, {n}, {kind}: {sorted}; {exposed}"

/-- By its name: the compiler puts the body where it's called. -/
unsafe def greatestNow : MetaM (LocalContext → Array FVarId → Option FVarId) :=
  evalConst _ (mkPrivateNameCore `Lean.Elab.MutualDef `Lean.Elab.Term.MutualClosure.pickMaxFVar?)
@[implemented_by greatestNow] opaque greatest : MetaM (LocalContext → Array FVarId → Option FVarId)
#eval show MetaM Unit from do
  let greatest ← greatest
  for (what, at_) in [("downwards from 2^64", fun i => 2 ^ 64 + 9 - i), ("downwards from 2^63", (2 ^ 63 + 9 - ·)), ("about 2^63", fun i => 2 ^ 63 + 3 - 2 * i), ("far apart", fun i => 2 ^ (64 * (7 - i)))] do
    withLCtx (context ((List.range 7).map fun i => var (at_ i) (x i) `a)) #[] do
      let xs := (Array.range 7).map fun i => (⟨x i⟩ : FVarId)
      let sorted := (← sortFVarIds xs).map (·.name)
      let l ← getLCtxWithExposedNames
      IO.println s!"{what}: {sorted}; {xs.map fun x => (l.get! x).userName}; {(greatest l xs).map (·.name)}"
-- (one that isn't there is reported by each comparison that asks for it)
#eval show MetaM Unit from do
  let greatest ← greatest
  for n in [0:5] do IO.println s!"{n} unknown: {(greatest (← getLCtx) ((Array.range n).map fun i => ⟨x i⟩)).map (·.name)}"

/-! ## The kernel's queries -/
def five := mkRawNatLit 5
def plus (a b : Expr) := mkApp2 (Lean.mkConst ``Nat.add) a b
def told (x : Except Kernel.Exception String) : CoreM String := match x with
  | .ok s => return s
  | .error e => return s!"error: {← (e.toMessageData {}).toString}"
#eval show CoreM Unit from do
  let env ← getEnv
  for (what, l) in [
    ("in order", context [let' 0 `y nat five, let' 1 `x nat (v `y)]),
    ("a value names a later one", context [let' 0 `x nat (v `y), let' 1 `y nat five]),
    ("two at one place", context [let' 0 `x nat (v `y), let' 0 `y nat five]),
    ("two at one place, the other way", context [let' 0 `y nat five, let' 0 `x nat (v `y)]),
    ("three at one place", context [let' 3 `x nat (v `z), let' 3 `y nat five, let' 3 `z nat (plus (v `y) (v `y))]),
    ("upwards and downwards", context [let' 0 `x nat (v `z), let' 1 `y nat five, let' 2 `z nat (v `y)]),
    ("a type names a later one", context [var 0 `x `x (v `T), let' 1 `T (mkSort 1) nat, let' 2 `y nat five]),
    ("a type at one place", context [var 0 `x `x (v `T), let' 0 `T (mkSort 1) nat, let' 0 `y nat five]),
    ("past 2^64", context [let' (2 ^ 64 + 1) `x nat (v `y), let' (2 ^ 70) `y nat five])] do
    let within := mkLambda `a .default nat (plus (v `x) (.bvar 0))
    for e in [v `x, plus (v `x) (v `y), plus (v `y) (v `x), within, mkApp within (v `y), mkLet `b nat (v `x) (plus (.bvar 0) (v `y))] do
      let value ← told ((Kernel.whnf env l e).map toString)
      -- (what is stuck is long)
      let value := if value.length < 60 then value else "stuck"
      IO.println s!"{what}: {e} is {value}, a {← told ((Kernel.check env l e).map toString)}"
    for (a, b) in [(v `x, v `y), (v `x, five), (plus (v `x) (v `y), plus (v `y) (v `x)), (v `x, plus (v `y) (v `y)), (within, mkLambda `a .default nat (plus (v `y) (.bvar 0)))] do
      IO.println s!"{what}: {a} =?= {b}: {← told ((Kernel.isDefEq env l a b).map toString)}"

/-! Variables that name each other in a circle, and a name that leads to a declaration of another one. The query's terms are looked at after
all of the context, however it was read. -/
def asks (env : Environment) (what : String) (l : LocalContext) (es : List Expr) (ps : List (Expr × Expr)) (check := true) : CoreM Unit := do
  for e in es do
    let value ← told ((Kernel.whnf env l e).map toString)
    let type ← if check then told ((Kernel.check env l e).map toString) else pure "type that isn't asked for"
    IO.println s!"{what}: {e} is {if value.length < 60 then value else "stuck"}, a {type}"
  for (a, b) in ps do IO.println s!"{what}: {a} =?= {b}: {← told ((Kernel.isDefEq env l a b).map toString)}"
#eval show CoreM Unit from do
  let env ← getEnv
  let l := context [var 0 `u `u (v `w), var 1 `w `w (v `u), let' 2 `y nat five, var 3 `z `z]
  asks env "types in a circle" l [v `u, v `w, plus (v `y) (v `z)] [(v `u, v `u), (v `y, five), (v `y, v `u)]
  let l := context [var 0 `u `u (v `u), let' 1 `y nat five]
  asks env "its own type" l [v `u, v `y] [(v `u, v `u)]
  let l := context [let' 0 `a nat (v `b), var 1 `b `b (v `a), var 2 `c `c]
  asks env "a value and a type" l [v `a, v `b, v `c] [(v `c, v `a)]
  -- (a type that names its own variable, in one object with the query's term, and in another. That's no type, and both kernels refuse it, but
  -- on 4.37 not for the same reason: Lean says that a type is expected, slean that it doesn't know the variable. So no `check` here.)
  for (what, t, t') in let t := plus (v `y) (v `y); [("one object", t, t), ("two objects", t, plus (v `y) (v `y))] do
    let l := context [let' 0 `y t five, let' 1 `x t (v `y), var 2 `z `z t]
    asks env what l [t', v `y, v `x, plus t' (v `y)] [(t', mkRawNatLit 10), (t', v `x), (v `x, five), (v `x, v `y)] (check := false)
  let map := ({} : PersistentHashMap FVarId LocalDecl).insert ⟨`x⟩ (let' 0 `other nat five) |>.insert ⟨`y⟩ (let' 1 `y nat (v `x))
  asks env "under another name" { fvarIdToDecl := map, decls := {} } [v `x, v `y, v `other, plus (v `x) (v `y)]
    [(v `x, five), (v `y, v `x), (v `other, five), (v `x, v `other)]
