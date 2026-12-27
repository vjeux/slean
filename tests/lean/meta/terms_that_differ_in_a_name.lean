import Lean
/-!
spec 027 FR78: `Expr.equal` and `Expr.eqv` on terms that differ in one thing alone (a binder's name or how it's written, whether a `let` is a `have`, a
universe, metadata, a literal, a projection), at each place of a term with shared parts, and on copies of one term: whatever is looked at first, the
answer is the same. And the types of a thousand terms that differ in a name alone: they have one hash, so they stand in one list of `Meta`'s cache, and each has its own type.
-/
open Lean Meta

/-- The terms that are `e` but for one thing at one place. -/
partial def others (e : Expr) : Array Expr :=
  let own : Array Expr := match e with
    | .lam n t b i => #[.lam (n ++ `x) t b i, .lam n t b (if i == .default then .implicit else .default), .forallE n t b i]
    | .forallE n t b i => #[.forallE (n ++ `x) t b i, .forallE n t b (if i == .instImplicit then .strictImplicit else .instImplicit)]
    | .letE n t v b h => #[.letE (n ++ `x) t v b h, .letE n t v b (!h)]
    | .mdata _ b => #[.mdata (KVMap.empty.insert `k (.ofNat 1)) b, b]
    | .proj s i b => #[.proj (s ++ `x) i b, .proj s (i + 1) b]
    | .const n us => #[.const (n ++ `x) us, .const n (.zero :: us)]
    | .lit (.natVal n) => #[.lit (.natVal (n + 1)), .lit (.strVal s!"{n}")]
    | .bvar i => #[.bvar (i + 1)]
    | .fvar i => #[.fvar ⟨i.name ++ `x⟩]
    | .sort u => #[.sort (.succ u)]
    | _ => #[]
  own ++ match e with
    | .app f a => (others f).map (Expr.app · a) ++ (others a).map (Expr.app f ·)
    | .lam n t b i => (others t).map (Expr.lam n · b i) ++ (others b).map (Expr.lam n t · i)
    | .forallE n t b i => (others t).map (Expr.forallE n · b i) ++ (others b).map (Expr.forallE n t · i)
    | .letE n t v b h => (others t).map (Expr.letE n · v b h) ++ (others v).map (Expr.letE n t · b h) ++ (others b).map (Expr.letE n t v · h)
    | .mdata d b => (others b).map (Expr.mdata d ·)
    | .proj s i b => (others b).map (Expr.proj s i ·)
    | _ => #[]

/-- `e` anew, without a shared part. -/
partial def copy : Expr → IO Expr
  | .app f a => return .app (← copy f) (← copy a)
  | .lam n t b i => return .lam n (← copy t) (← copy b) i
  | .forallE n t b i => return .forallE n (← copy t) (← copy b) i
  | .letE n t v b h => return .letE n (← copy t) (← copy v) (← copy b) h
  | .mdata d b => return .mdata d (← copy b)
  | .proj s i b => return .proj s i (← copy b)
  | .const n us => return .const n us
  | .lit l => return .lit l
  | .bvar i => return .bvar i
  | .fvar i => return .fvar i
  | .sort u => return .sort u
  | .mvar m => return .mvar m

def nat := mkConst ``Nat
/-- A term with each kind of node, and with parts that it has more than once. -/
def sample : Expr :=
  let part := Expr.lam `a nat (.app (.app (.const ``Nat.add []) (.bvar 0)) (.lit (.natVal 7))) .default
  let more := Expr.app part (.app part (.fvar ⟨`f⟩))
  let whole := Expr.letE `b nat more (.lam `c (.sort (.succ .zero)) (.mdata {} (.app (.app (.bvar 1) more) (.proj ``Prod 0 (.app part (.bvar 1))))) .instImplicit) false
  .app (.app (.forallE `d whole (.app (.bvar 0) more) .default) whole) (.letE `e nat more (.app whole part) true)

run_meta do
  let e ← copy sample
  let all := others sample
  let mut said : Array Nat := #[0, 0, 0, 0, 0]
  for x in all do
    let y ← copy x
    let mut i := 0
    for b in [e.equal x, sample.equal y, e.eqv x, sample.eqv y, e.hash == x.hash] do
      if b then said := said.modify i (· + 1)
      i := i + 1
  logInfo m!"{all.size} others: {said}; copies: {e.equal sample} {e.eqv sample} {(← copy e).equal e}"
  -- each beside each
  let mut n : Nat := 0
  let mut m : Nat := 0
  for x in all do for y in all do
    if x.equal y then n := n + 1
    if x.eqv y then m := m + 1
  logInfo m!"{all.size * all.size} pairs: {n} equal, {m} equal but for names"

/-- The name of the first `fun` in `e`. -/
def firstName (e : Expr) : Name := ((e.find? (·.isLambda)).map (·.bindingName!)).getD .anonymous

run_meta do
  let body := mkNatAdd (mkNatMul (mkBVar 0) (mkNatLit 3)) (mkNatAdd (mkBVar 0) (mkNatLit 5))
  let fn ← mkArrow nat nat
  withLocalDeclD `p (← mkArrow fn (mkSort 0)) fun p => withLocalDeclD `h (.forallE `k fn (.app p (.bvar 0)) .default) fun h => do
    -- `h (fun x.i => …) : p (fun x.i => …)`: a type that came from another one's entry has another name in it.
    let term (i : Nat) : Expr := .app h (.lam (.num `x i) nat body .default)
    let mut wrong : Nat := 0
    for i in [0:1000] do if firstName (← inferType (term i)) != .num `x i then wrong := wrong + 1
    for i in [0:1000] do if firstName (← inferType (← copy (term i))) != .num `x i then wrong := wrong + 1
    logInfo m!"1000 terms with {if (term 0).hash == (term 999).hash then "one hash" else "several hashes"}, asked twice: {wrong} wrong types"
