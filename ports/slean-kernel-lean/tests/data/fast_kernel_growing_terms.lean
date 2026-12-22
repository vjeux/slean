import Lean
open Lean

/-! Terms that grow by one part at a time, each compared with the same term written another way: what the
kernel found about one is found again in the next, which holds it, without reading it again. -/

axiom f : Nat → Nat → Nat
axiom g : (Nat → Nat) → Nat
axiom Q : (Nat → Nat) → Prop
axiom q : ∀ h : Nat → Nat, Q h
axiom use : ∀ h k : Nat → Nat, Q h → Q k → True
noncomputable def grow (b : Nat) : Nat := g fun x => f x b
axiom at_levels.{u} : ((α : Sort u) → α → α) → True → True

/-- A theorem that takes `t i` for `u i` and `u i` for `t i`, for each `i` below `n`, and what the kernel says;
then the same with `u (n - 1)` another term. -/
def ask (what : String) (n : Nat) (t u : Nat → Expr) (other : Expr) : CoreM Unit := do
  let both := Expr.lam `a (mkConst ``True) (.lam `b (mkConst ``True) (mkConst ``True.intro) .default) .default
  for wrong in [false, true] do
    let mut all := mkConst ``True.intro
    for i in [0:n] do
      let (t, u) := (t i, if wrong && i + 1 == n then other else u i)
      let one := mkApp4 (mkConst ``use) t u (mkApp (mkConst ``q) u) (mkApp (mkConst ``q) t)
      all := mkApp2 both one all
    let answer := match (← getEnv).addDeclCore 0 0 (.thmDecl {
        name := `X, levelParams := [], type := mkConst ``True, value := all }) none with
      | .ok _ => "accept"
      | .error (.appTypeMismatch ..) => "reject"
      | .error _ => "another error"
    IO.println s!"{n} terms, {what}{if wrong then ", the last one another" else ""}: {answer}"

run_meta do
  let nat := mkConst ``Nat
  let zero := mkRawNatLit 0
  let lam (x : Name) (b : Expr) := Expr.lam x nat (mkApp2 (mkConst ``f) (.bvar 0) b) .default
  -- `f (… (f 0 0) …) 0`, one more application each time.
  let long (n : Nat) := (List.range n).foldl (fun a _ => a.push (mkApp2 (mkConst ``f) a.back! zero)) #[zero]
  let apps := long 20000
  let given (b : Expr) := mkApp (.lam `b nat (.lam `y nat (mkApp2 (mkConst ``f) (.bvar 0) (.bvar 1)) .default) .default) b
  ask "a part of one given as an argument" 20000 (fun i => lam `x apps[i]!) (fun i => given apps[i]!) (given zero)
  -- `g fun x => f x (g fun x => …)`, one more binder each time, written out and by unfolding `grow`.
  let nested (n : Nat) (x : Name) := (List.range n).foldl (fun a _ => a.push (mkApp (mkConst ``g) (lam x a.back!))) #[zero]
  let grown (n : Nat) := (List.range n).foldl (fun a _ => a.push (mkApp (mkConst ``grow) a.back!)) #[zero]
  let (w, u) := (nested 10000 `x, grown 10000)
  ask "one by unfolding" 10000 (fun i => lam `x w[i]!) (fun i => lam `x u[i]!) (lam `x zero)
  -- The same around the variable of the outermost binder: under `n` binders, a term names two of them.
  let around (n : Nat) (x : Name) := (List.range n).foldl
    (fun a _ => a.push (mkApp (mkConst ``g) (lam x (a.back!.liftLooseBVars 0 1)))) #[.bvar 0]
  let (w, u) := (around 600 `x, around 600 `y)
  ask "around a variable" 600 (fun i => .lam `z nat w[i]! .default) (fun i => .lam `z nat u[i]! .default) (.lam `z nat zero .default)
  -- One lambda at 16,000 universe levels, each another term: none is looked for among all the others.
  let u (i : Nat) := Level.param (.num `u i)
  let level (i : Nat) := (List.range 14).foldl (fun l b => if i.testBit b then .max l (u b) else l) (u 14)
  let mut all := mkConst ``True.intro
  for i in [0:16000] do
    let same := Expr.lam `α (.sort (level i)) (.lam `x (.bvar 0) (.bvar 0) .default) .default
    all := mkApp2 (mkConst ``at_levels [level i]) same all
  let r := (← getEnv).addDeclCore 0 0 (.thmDecl {
    name := `X, levelParams := (List.range 15).map (.num `u ·), type := mkConst ``True, value := all }) none
  IO.println s!"16000 universe levels: {if r.isOk then "accept" else "reject"}"
