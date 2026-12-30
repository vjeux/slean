import Lean
/-!
spec 027 FR55: a metavariable that nobody declares, in a term that a program made up or keeps past its state. Lean's `getDecl` panics where it's
asked for: in what makes a binder over a term (`MkBinding`), once for each part, since it keeps what it made of a part, and the head of an
application before its arguments; and where a variable of another context might depend on it (`DependsOn`). What each question answers, and
which panics come before the answer.
-/
open Lean Meta

def nat := mkConst ``Nat
def add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
def eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
def refl (e : Expr) := mkApp2 (mkConst ``Eq.refl [1]) nat e
def gone (n : Name) : Expr := .mvar ⟨n⟩

/-- `x`'s answer or exception, in a state of its own, where new variables are `pre.1`, `pre.2`, … -/
def said (pre : Name) (n : String) (x : MetaM String) : MetaM Unit := do
  let (s, names) := (← saveState, ← getNGen)
  setNGen { namePrefix := pre }
  IO.eprintln s!"== {n}"
  let r ← tryCatchRuntimeEx x fun e => return s!"throws {(← e.toMessageData.toString).takeWhile (· != '\n')}"
  s.restore
  setNGen names
  IO.eprintln s!"   {r}"

/-! A proof that's a `fun` applied: `isDefEq` infers its type, for proof irrelevance. -/
run_meta do
  let (a, b, three) := (gone `a, gone `b, mkRawNatLit 3)
  let at3 (e : Expr) := mkApp (.lam `x nat e .default) three
  for (n, p) in [
      ("twice in its type", at3 (refl a)), ("four times", at3 (refl (add a a))), ("two of them", at3 (refl (add a b))),
      ("one applied to the other", at3 (refl (mkApp a b))), ("the same twice", at3 (refl (add (mkApp a b) (mkApp a b)))),
      ("with the variable", at3 (refl (add (mkApp a (.bvar 0)) (mkApp a (.bvar 0))))),
      ("in the binder's type", mkApp (.lam `h (eq (add a a) (add a a)) (refl three) .default) (refl a)),
      ("80 parts", at3 (refl ((List.range 80).foldl (fun e i => add e (add a (mkRawNatLit i))) a)))] do
    said (.str `one n) n do return s!"{← isDefEq p (refl (add three three))}"

/-! Whether a variable of the context depends on another one: `isDefEq` asks before it makes a `fun` over a metavariable whose context has both.
Lean looks through a `let`'s type and then its value, and what it saw in the one it leaves out in the other. `?m` and `?p` have a value: where one of
them applied is an undeclared metavariable, that one is asked again each time, but once for the same application, whatever its binders are called. -/
run_meta do
  let names ← getNGen
  setNGen { namePrefix := `of }
  let (u, v, one) := (gone `u, gone `v, mkRawNatLit 1)
  let nn ← mkArrow nat nat
  let (m, p) := (← mkFreshExprMVar nn, ← mkFreshExprMVar (← mkArrow nn nat))
  m.mvarId!.assign (.lam `z nat u .default)
  p.mvarId!.assign (.lam `z nn u .default)
  let outer ← mkFreshExprMVar (← mkFreshExprMVar (mkSort (← mkFreshLevelMVar)))
  let at_ (n : Nat) := mkApp m (mkRawNatLit n)
  let named (n : Name) := mkApp p (.lam n nat (.bvar 0) .default)
  for (n, type, value, nondep) in ([
      ("a `let`, in its type and its value", eq u one, some (refl u), false), ("two of them", eq u v, some (refl (add u v)), false),
      ("in its value alone", eq one one, some (refl (add u u)), false), ("a `have`", eq u one, some (refl u), true),
      ("applied, twice", eq (at_ 1) (at_ 2), none, false), ("four times", eq (add (at_ 1) (at_ 2)) (add (at_ 3) (at_ 4)), none, false),
      ("the same twice", eq (at_ 1) (at_ 1), none, false), ("applied, then alone", eq (at_ 1) u, none, false),
      ("alone, then applied", eq u (at_ 1), none, false), ("in the type and the value", eq (at_ 1) one, some (refl (add (at_ 1) (at_ 2))), false),
      ("on two `fun`s with other names", eq (named `a) (named `b), none, false)] : List (String × Expr × Option Expr × Bool)) do
    withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => do
    let ask (h : Expr) : MetaM Unit := do
      let k ← mkFreshExprMVar nat
      let small ← withLCtx ((← getLCtx).erase y.fvarId!) {} <| mkFreshExprMVar nn
      said (.str `asked n) s!"{n}: `?small y =?= ?k + y`" do return s!"{← isDefEq (mkApp small y) (add k y)}"
      said (.str `approx n) s!"{n}: `?outer y h =?= ?k + y`" do approxDefEq do return s!"{← isDefEq (mkApp2 outer y h) (add k y)}"
      said (.str `whether n) s!"{n}: `localDeclDependsOn`" do return s!"{← localDeclDependsOn (← h.fvarId!.getDecl) x.fvarId!}"
    match value with
    | some v => withLetDecl `h type v ask (nondep := nondep)
    | none => withLocalDeclD `h type ask
  setNGen names

abbrev G := StateM UInt64
def next (n : Nat) : G Nat := do
  let s := (← get) * 6364136223846793005 + 1442695040888963407
  set s; return (s >>> 33).toNat % n

/-- A term of type `Nat` at random, `k` binders above it, of the variables `vars` and the metavariables `mvars`; some are applied. -/
partial def term (vars mvars : Array Expr) (d k : Nat) : G Expr := do
  let atom : G Expr := do
    match ← next 9 with
    | 0 => return mkRawNatLit (← next 4)
    | 1 | 2 => if k > 0 then return .bvar (← next k) else return vars[(← next vars.size)]!
    | 3 | 4 | 5 => return #[gone `a, gone `b][(← next 2)]!
    | 6 | 7 => return vars[(← next vars.size)]!
    | _ => return mvars[(← next mvars.size)]!
  if d == 0 then return ← atom
  match ← next 12 with
  | 0 | 1 => atom
  | 2 | 3 | 4 | 5 => return add (← term vars mvars (d-1) k) (← term vars mvars (d-1) k)
  | 6 => return mkApp (mkConst ``Nat.succ) (← term vars mvars (d-1) k)
  | 7 => return mkApp (gone (if (← next 2) == 0 then `f else `g)) (← term vars mvars (d-1) k)
  | 8 => return mkApp (.lam `z nat (← term vars mvars (d-1) (k+1)) .default) (← term vars mvars (d-1) k)
  | 9 => return .letE `z nat (← term vars mvars (d-1) k) (← term vars mvars (d-1) (k+1)) false
  | 10 => return mkApp2 (mkConst ``id [1]) nat (← term vars mvars (d-1) k)
  | _ => return .proj ``Prod 0 (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (← term vars mvars (d-1) k) (← term vars mvars (d-1) k))

/-- A proof at random, some a `fun` applied, a `have`, or under a binder. -/
def proof (vars mvars : Array Expr) : G Expr := do
  let refl (k : Nat) : G Expr := return refl (← term vars mvars 2 k)
  match ← next 5 with
  | 0 | 1 => return mkApp (.lam `z nat (← refl 1) .default) (← term vars mvars 1 0)
  | 2 => return .letE `z nat (← term vars mvars 1 0) (← refl 1) true
  | 3 => return mkApp (.lam `h (eq (← term vars mvars 1 0) (← term vars mvars 1 0)) (← refl 1) .default) (← refl 0)
  | _ => return .lam `z nat (← refl 1) .default

/-! Terms at random. `outer` is a metavariable from before the variables, one of which has an undeclared one in its type. -/
run_meta do
  let names ← getNGen
  setNGen { namePrefix := `given }
  let outer ← mkFreshExprMVar (← mkFreshExprMVar (mkSort (← mkFreshLevelMVar)))
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `y nat fun y => do
  withLocalDeclD `h (eq (add (gone `a) y) y) fun h => do
  withLetDecl `v nat (add y (gone `b)) fun v => do
  let mut s : UInt64 := 20261229
  for i in [0:12] do
    let mvars := #[← mkFreshExprMVar nat, ← mkFreshExprMVar nat .syntheticOpaque]
    let vars := #[x, y, v]
    let ((t, u, p, q), s') := (do
      return (← term vars mvars 3 0, ← term vars mvars 2 0, ← proof vars mvars, ← proof vars mvars) : G (Expr × Expr × Expr × Expr)).run s
    s := s'
    for (n, x) in ([
        ("isDefEq of proofs", do return s!"{← isDefEq p q}"),
        ("the same, reducible, a depth further", do return s!"{← withNewMCtxDepth <| withReducible <| isDefEq p q}"),
        ("mkAppM", do return s!"{← mkAppM ``Eq.symm #[p]}"),
        ("an outer one at h", do return s!"{← isDefEq (mkApp outer h) t} {← instantiateMVars outer}"),
        ("an outer one at y and h", do return s!"{← isDefEq (mkApp2 outer y h) (add mvars[0]! t)} {← instantiateMVars outer}"),
        ("an outer one at x", do return s!"{← isDefEq (mkApp outer x) t}"),
        ("mkLambdaFVars", do return s!"{← mkLambdaFVars #[x, y, h, v] t}"),
        ("mkForallFVars of one", do return s!"{← mkForallFVars #[y] (eq t u)}"),
        ("reverted", do let (_, g) ← (← mkFreshExprMVar (eq t u)).mvarId!.revert #[y.fvarId!]; return s!"{← g.getType}"),
        ("congr", do return s!"{← (← (← mkFreshExprMVar (eq t u)).mvarId!.congrN).mapM (·.getType)}")] : List (String × MetaM String)) do
      said (.str (.num `at i) n) s!"{i}, {n}" x
  setNGen names
