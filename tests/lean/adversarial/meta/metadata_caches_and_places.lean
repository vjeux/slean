-- check-output
import Lean
/-! spec 027 FR77: the caches of `simp`, `dsimp`, `isDefEq` and of what makes terms go by Lean's `==`, which leaves out where a syntax in the
metadata stands in the source. So of two terms that differ in that alone the second one gets the first one's answer, place and all, and
nothing is worked out again. Printed is which places the results name, and how many names each took. (By elaborator core and perf-meta.) -/
open Lean Meta
def at_ (pos : Nat) (e : Expr) : Expr :=
  let info := SourceInfo.synthetic ⟨pos⟩ ⟨pos + 6⟩
  .mdata (KVMap.insert {} `_patWithRef (.ofSyntax (.node info ``Parser.Term.hole #[.atom info "_"]))) e
partial def places (e : Expr) : List Nat :=
  match e with
  | .app f a => places f ++ places a
  | .lam _ t b _ | .forallE _ t b _ => places t ++ places b
  | .letE _ t v b _ => places t ++ places v ++ places b
  | .mdata d b => (d.entries.filterMap fun (_, v) => match v with | .ofSyntax s => s.getPos?.map (·.byteIdx) | _ => none) ++ places b
  | .proj _ _ b => places b
  | _ => []
def g (n : Nat) : Nat := n
theorem g_eq (n : Nat) : g n = n := rfl
axiom g_ax (n : Nat) : g n = n + 0
opaque two : Nat → Nat → Prop
opaque dep : (n : Nat) → Fin (n + 1) → Nat
opaque fns : (Nat → Prop) → Prop
/-- constants whose terms have metadata at one place each -/
def add (name : Name) (pos : Nat) (value : Expr → Expr) : MetaM Unit := do
  let value := .lam `n (mkConst ``Nat) (at_ pos (value (.bvar 0))) .default
  let type ← inferType value
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  enableRealizationsForConst name
run_meta do
  add `c1 10 (.app (mkConst ``g) ·); add `c2 20 (.app (mkConst ``g) ·)
def ctx (names : Array Name) (unfold : Array Name := #[]) : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for n in names do thms ← thms.addConst n
  for n in unfold do thms ← thms.addDeclToUnfold n
  Simp.mkContext {} (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
def counted (what : String) (x : MetaM Expr) : MetaM Unit := do
  let before := (← getNGen).idx
  let r ← x
  IO.println s!"{what}: {places (← instantiateMVars r)}, {(← getNGen).idx - before} names"
run_meta withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
  let gx (p : Nat) := at_ p (.app (mkConst ``g) x)
  let gc (c : Name) := mkApp (mkConst c) x
  for (what, a, b) in [("a question's own terms", gx 1, gx 2), ("constants'", gc `c1, gc `c2), ("a constant's and its own", gc `c1, gx 3), ("the other way round", gx 3, gc `c1)] do
    let e := mkApp2 (mkConst ``two) a b
    counted s!"{what}, dsimp, unfolded" do return (← dsimp e (← ctx #[] #[``c1, ``c2, ``g])).1
    counted s!"{what}, dsimp, a theorem" do return (← dsimp e (← ctx #[``g_eq] #[``c1, ``c2])).1
    counted s!"{what}, simp, unfolded" do return (← simp e (← ctx #[] #[``c1, ``c2, ``g])).1.expr
    counted s!"{what}, simp, a theorem" do return (← simp e (← ctx #[``g_ax, ``Nat.add_zero] #[``c1, ``c2])).1.expr
    counted s!"{what}, simp, nothing" do return (← simp (mkApp2 (mkConst ``two) (mkApp (mkConst ``Nat.succ) a) (mkApp (mkConst ``Nat.succ) b)) (← ctx #[] #[])).1.expr
  -- the caches of `Meta`'s other walks
  for (what, a, b) in [("a question's own terms", gx 1, gx 2), ("constants'", gc `c1, gc `c2), ("a constant's and its own", gc `c1, gx 3), ("the other way round", gx 3, gc `c1)] do
    let a ← if a.isMData then pure a else unfoldDefinition a
    let b ← if b.isMData then pure b else unfoldDefinition b
    let e := mkApp2 (mkConst ``two) a b
    counted s!"{what}, assigned" do let m ← mkFreshExprMVar (mkSort 0); discard <| isDefEq m e; return m
    counted s!"{what}, assigned under a binder" do
      let m ← mkFreshExprMVar (← mkArrow (mkConst ``Nat) (mkSort 0)); discard <| isDefEq (.app m x) e; return m
    counted s!"{what}, assigned, a metavariable in it" do
      let n ← mkFreshExprMVar (mkConst ``Nat)
      let r (e : Expr) := e.replace fun t => if t == x then some n else none
      let m ← withLCtx {} {} <| mkFreshExprMVar (mkSort 0); discard <| isDefEq m (r e); return m
    -- `mkLambdaFVars` and `mkForallFVars` of a term with a metavariable, inside `simp`, `dsimp` and `isDefEq`
    let n ← mkFreshExprMVar (mkConst ``Nat)
    let r (e : Expr) := e.replace fun t => if t == x then some n else none
    let under := mkApp (mkConst ``fns) (.lam `k (mkConst ``Nat) (mkApp2 (mkConst ``two) (.app (mkConst ``g) (.bvar 0)) (.app (mkConst ``Nat.succ) (r a))) .default)
    let both := mkApp (mkConst ``fns) (.lam `k (mkConst ``Nat) (.forallE `l (mkConst ``Nat) (mkApp2 (mkConst ``two) (.app (mkConst ``g) (.bvar 0)) (.bvar 1)) .default) .default)
    let all := mkAnd (mkApp (mkConst ``fns) (.lam `k (mkConst ``Nat) (mkAnd (mkApp2 (mkConst ``two) (.app (mkConst ``g) (.bvar 0)) (r a)) (mkApp2 (mkConst ``two) (.bvar 0) (r b))) .default)) both
    counted s!"{what}, simp under a binder" do return (← simp (mkAnd under all) (← ctx #[``g_ax, ``Nat.add_zero])).1.expr
    counted s!"{what}, dsimp under a binder" do return (← dsimp (mkAnd under all) (← ctx #[``g_eq])).1
    counted s!"{what}, `fun`s assigned" do
      let f ← mkFreshExprMVar (← mkArrow (mkConst ``Nat) (mkSort 0))
      discard <| isDefEq (mkForall `k .default (mkConst ``Nat) (.app f (.bvar 0))) (mkForall `k .default (mkConst ``Nat) (mkApp2 (mkConst ``two) (r a) (r b)))
      return f
    -- `instantiateBetaRevRange`, for a type with a `fun` put into it
    counted s!"{what}, a type with a `fun` in it" do
      let F := fun (p : Expr) => p.replace fun t => if t == x then some (.app (.bvar 0) (mkRawNatLit 0)) else none
      let h ← mkFreshExprMVar (some (mkForall `F .default (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) (mkApp2 (mkConst ``two) (F a) (F b))))
      inferType (.app h (.lam `n (mkConst ``Nat) (.app (mkConst ``Nat.succ) (.bvar 0)) .default))
    counted s!"{what}, abstracted, a metavariable in it" do
      let m ← mkFreshExprMVar (mkConst ``Nat)
      let n ← withLocalDeclD `v (mkConst ``Nat) fun v => do mkFreshExprMVar (some (← mkEq v x))
      let r (e : Expr) := e.replace fun t => if t == x then some m else none
      let p := mkApp2 (mkConst ``two) (r a) (r b)
      withLocalDeclD `u (mkConst ``Nat) fun u => do
        let k ← mkFreshExprMVar (mkConst ``Nat)
        let e := p.replace fun t => if t == m then some k else none
        let _ := n
        return (← mkLambdaFVars #[u] e)
    counted s!"{what}, abstracted" (mkLambdaFVars #[x] e)
    counted s!"{what}, a type" (mkForallFVars #[x] e)
    counted s!"{what}, with a `let`" (withLetDecl `z (mkConst ``Nat) x fun z => do mkLambdaFVars #[z] (e.replaceFVar x z) (usedLetOnly := false))
    counted s!"{what}, instantiated" do
      let m ← mkFreshExprMVar (mkConst ``Nat); m.mvarId!.assign y
      instantiateMVars (e.replaceFVar x m)
    counted s!"{what}, inferred" do
      let f ← withLocalDeclD `h (← mkArrow (mkConst ``Nat) (mkSort 0)) fun h => do
        let t := (mkApp2 (mkConst ``two) a b).replaceFVar x (.bvar 0)
        return mkLambda `w .default (mkForall `n .default (mkConst ``Nat) t) (.app (.bvar 0) x)
      inferType (.app f (← mkFreshExprMVar (some (f.bindingDomain!))))
    counted s!"{what}, zetaReduce" (zetaReduce (mkLet `w (mkConst ``Nat) y (mkApp2 (mkConst ``two) a b)))
    counted s!"{what}, letToHave" (letToHave (mkLet `w (mkConst ``Nat) y (mkApp2 (mkConst ``two) (a.replaceFVar x (.bvar 0)) (b.replaceFVar x (.bvar 0)))))
    counted s!"{what}, reduce" (reduce e)
    counted s!"{what}, kabstract" (kabstract e (.app (mkConst ``g) x))
    counted s!"{what}, rewritten" do
      let m ← mkFreshExprMVar e
      return (← m.mvarId!.rewrite e (mkApp (mkConst ``g_ax) x)).eNew
  -- the congruence theorem of a function with metadata, at two places
  let f (p : Nat) := at_ p (mkConst ``dep)
  for (p, q) in [(1, 1), (1, 2)] do
    let zero (n : Expr) := mkApp2 (mkConst ``Fin.mk) (mkApp2 (mkConst ``HAdd.hAdd [0, 0, 0]) n n) x
    let arg (n : Expr) : MetaM Expr := do mkAppOptM ``Fin.last #[n]
    let g1 := mkApp (mkConst ``g) x
    let g2 := mkApp (mkConst ``g) y
    let e := mkApp2 (mkConst ``two) (mkApp2 (f p) g1 (← arg g1)) (mkApp2 (f q) g2 (← arg g2))
    counted s!"congruence {p} {q}, simp" do return (← simp e (← ctx #[``g_eq])).1.expr
    let _ := zero
