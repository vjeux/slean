import Lean
/-!
spec 027 FR57: what `whnf`, `whnfCore` and `unfoldDefinition?` make of a term for its head: one of each kind of constant, alone and
applied to one or two arguments, a constant that isn't there, a sort, a numeral, `Nat`'s functions, variables with and without a
value, metavariables with and without one, and loose bound variables, at which `whnf` panics and goes on with an exception. Each at six
transparencies, with and without `diagnostics`, whose counts say what was unfolded and which axioms were tried.
-/
open Lean Meta

theorem thm (n : Nat) : n = n := rfl
theorem closed : 0 = 0 := rfl
axiom ax (n : Nat) : n = n
opaque hidden (n : Nat) : Nat := n
def plain (n : Nat) : Nat := n + 1
@[reducible] def red (n : Nat) : Nat := n + 1
@[instance_reducible] def ired (n : Nat) : Nat := n + 1
@[irreducible] def irr (n : Nat) : Nat := n + 1
def twice : Nat → Nat
  | 0 => 0
  | n + 1 => twice n + 2
inductive Color where | red | green
def tint (c : Color) : Nat := match c with
  | .red => 1
  | .green => 2
class C (α : Type) where op : α → α
instance : C Nat := ⟨plain⟩
unsafe def uns (n : Nat) : Nat := n
partial def part (n : Nat) : Nat := part n

def app (c : Name) (xs : Array Expr) (us : List Level := []) : Expr := mkAppN (mkConst c us) xs
def lit (n : Nat) : Expr := mkRawNatLit n

def said (x : MetaM (Option Expr)) : MetaM String := do
  let s ← saveState
  modify fun s => { s with diag := {}, cache := {} }
  let r ← try
    match ← x with
    | some e => pure ((← ppExpr (← instantiateMVars e)).pretty.replace "\n" " ")
    | none => pure "none"
  catch e => pure s!"throws {(← e.toMessageData.toString).replace "\n" " "}"
  let d := (← get).diag
  let count (m : PHashMap Name Nat) : List String := (m.toList.map fun (n, k) => s!"{n} {k}").toArray.qsort (· < ·) |>.toList
  s.restore
  let d := count d.unfoldCounter ++ (count d.unfoldAxiomCounter).map ("axiom " ++ ·)
  return if d.isEmpty then r else s!"{r}  {d}"

unsafe def coreByName (e : Expr) : MetaM Expr := do (← evalConst (Expr → MetaM Expr) ``whnfCore) e
/-- `whnfCore e`, the function of that name: in the place of a call the compiler puts what is in it. -/
@[implemented_by coreByName] opaque core (e : Expr) : MetaM Expr

def modes : List (String × TransparencyMode) :=
  [("all", .all), ("default", .default), ("instances", .instances), ("implicit", .implicit), ("reducible", .reducible), ("none", .none)]

def tell (what : String) (e : Expr) : MetaM Unit := do
  -- (What's the same at several transparencies is said once.)
  let mut told : Array (String × String) := #[]
  for (name, mode) in modes do
    let r ← withTransparency mode do
      return s!"whnf {← said (some <$> whnf e)} | whnfCore {← said (some <$> core e)} \
        | unfolds {← said (unfoldDefinition? e)} | ignoring {← said (unfoldDefinition? e (ignoreTransparency := true))}"
    match told.findIdx? (·.2 == r) with
    | some i => told := told.modify i fun (names, r) => (s!"{names}, {name}", r)
    | none => told := told.push (name, r)
  logInfo m!"{what}\n{"\n".intercalate (told.toList.map fun (names, r) => s!"  {names}: {r}")}"

def everything : MetaM Unit := do
  let one := lit 1
  for c in [``thm, ``closed, ``ax, ``hidden, ``plain, ``red, ``ired, ``irr, ``twice, ``tint, ``tint.match_1, ``uns, ``part, ``Nat, ``Nat.zero,
      ``Nat.succ, ``Nat.add, ``Nat.rec, ``Nat.casesOn, ``Quot.mk, ``Quot.lift, `nobody] do
    let us := match (← getEnv).find? c with
      | some i => i.levelParams.map fun _ => Level.one
      | none => []
    tell s!"{c}" (mkConst c us)
    tell s!"{c} 1" (app c #[one] us)
    tell s!"{c} 1 2" (app c #[one, lit 2] us)
    unless us.isEmpty do tell s!"{c} 1 without its universes" (app c #[one])
  let nat := mkConst ``Nat
  tell "tint red" (app ``tint #[mkConst ``Color.red])
  tell "tint.match_1" (mkAppN (mkConst ``tint.match_1 [1]) #[.lam `c (mkConst ``Color) nat .default, mkConst ``Color.green,
    .lam `u (mkConst ``Unit) one .default, .lam `u (mkConst ``Unit) (lit 2) .default])
  tell "twice 2" (app ``twice #[lit 2])
  tell "Nat.casesOn 1" (mkAppN (mkConst ``Nat.casesOn [1]) #[.lam `n nat nat .default, one, lit 5, .lam `n nat (.bvar 0) .default])
  tell "Nat.rec 1" (mkAppN (mkConst ``Nat.rec [1]) #[.lam `n nat nat .default, lit 5, .lam `n nat (.lam `m nat (.bvar 1) .default) .default, one])
  tell "C.op" (mkApp3 (mkConst ``C.op) nat (mkConst `instCNat) one)
  tell "Type 1" (.app (.sort 1) one)
  tell "1 1" (.app one one)
  tell "(∀ x, x) 1" (.app (.forallE `x nat (.sort 0) .default) one)
  tell "(fun x => x) 1" (.app (.lam `x nat (.bvar 0) .default) one)
  tell "mdata" (.app (.mdata {} (mkConst ``plain)) one)
  tell "let" (.app (.letE `x nat one (mkConst ``plain) false) one)
  withLocalDeclD `x nat fun x => tell "x 1" (.app x one)
  withLetDecl `y nat (mkConst ``plain) fun y => do
    tell "y 1" (.app y one)
    withConfig (fun c => { c with zetaDelta := true }) <| tell "y 1, zetaDelta" (.app y one)
    withConfig (fun c => { c with zetaDelta := true }) <| tell "y, zetaDelta" y
  withLetDecl (nondep := true) `z nat one fun z => withConfig (fun c => { c with zetaDelta := true }) <| tell "a have" z
  let m ← mkFreshExprMVar nat
  tell "?m" m
  tell "?m 1" (.app m one)
  let m ← mkFreshExprMVar nat
  m.mvarId!.assign (.mdata {} (mkConst ``plain))
  tell "?m := plain" m
  tell "?m 1, ?m := plain" (.app m one)
  tell "an unknown variable" (.fvar ⟨`gone⟩)
  tell "an unknown variable, applied" (.app (.fvar ⟨`gone⟩) one)

run_meta everything
set_option diagnostics true in
set_option diagnostics.threshold 1000000 in
run_meta everything

-- Loose bound variables.
run_meta
  for (what, e) in [("#0", Expr.bvar 0), ("#0 1", .app (.bvar 0) (lit 1)), ("[#0]", .mdata {} (.bvar 0)), ("?m := #0", .bvar 0)] do
    let e ← if what == "?m := #0" then do
        let m ← mkFreshExprMVar (mkConst ``Nat)
        m.mvarId!.assign e
        pure (.app m (lit 1))
      else pure e
    logInfo m!"{what}: whnf {← said (some <$> whnf e)}, whnfCore {← said (some <$> core e)}, unfolds {← said (unfoldDefinition? e)}"
run_meta
  for (a, b) in [(Expr.bvar 0, Expr.bvar 0), (.bvar 0, .bvar 1), (.bvar 1, .sort 0), (.sort 0, .sort 1), (.sort 1, .sort 1), (lit 1, lit 1),
      (lit 1, lit 2), (lit 1, mkStrLit "a"), (mkStrLit "a", mkStrLit "a"), (mkStrLit "a", mkStrLit "b"), (.app (.bvar 0) (lit 1), .app (.bvar 0) (lit 2))] do
    logInfo m!"{repr a} =?= {repr b}: {← said (do return some (toExpr (← isDefEq a b)))}"
