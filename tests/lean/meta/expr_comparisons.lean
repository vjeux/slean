import Lean
open Lean Meta

/-! How `simp` compares terms. Lean's `Expr` equality is structural: metadata counts, binder names
and annotations don't. `Expr.lt`, which orders `simp +arith`'s atoms, uses the same equality to
choose what to compare next. -/

opaque g : (Nat → Nat) → Nat → Nat
opaque f : Nat → Nat

def md (k : Nat) (e : Expr) : Expr := .mdata (KVMap.empty.setNat `k k) e

/-- Rewrites `f`'s argument's metadata alone, up to 3. -/
dsimproc_decl bump (f _) := fun e => do
  let .app h (.mdata d x) := e | return .continue
  let k := d.getNat `k 0
  if k < 3 then return .visit (.app h (md (k + 1) x)) else return .continue

def showMData (e : Expr) : MetaM MessageData := do
  let mut ks := #[]
  let mut todo := [e]
  while true do
    match todo with
    | [] => break
    | .app a b :: rest => todo := a :: b :: rest
    | .mdata d b :: rest => ks := ks.push (d.getNat `k 0); todo := b :: rest
    | _ :: rest => todo := rest
  return m!"{e} {ks}"

/-! A step that changes only metadata changed the term: `simp` goes on. -/
run_meta
  withLocalDeclD `a (mkConst ``Nat) fun a => do
    let ctx ← Simp.mkContext (simpTheorems := #[])
    for post in [false, true] do
      let s ← Simp.Simprocs.add {} ``bump post
      for e in [mkApp (mkConst ``f) (md 0 a), mkNatAdd (mkApp (mkConst ``f) (md 1 a)) a,
          mkApp (mkConst ``f) (md 3 a)] do
        let (r, _) ← simp e ctx (simprocs := #[s])
        logInfo m!"{← showMData r.expr}"

/-! The atoms' order: an early argument that differs only in binder names is equal, one with other
metadata is not. -/
run_meta
  withLocalDeclsDND #[(`a, mkConst ``Nat), (`b, mkConst ``Nat), (`c, mkConst ``Nat)] fun xs => do
    let fn (n : Name) (bi : BinderInfo) := Expr.lam n (mkConst ``Nat) (.bvar 0) bi
    let g' (h x : Expr) := mkApp2 (mkConst ``g) h x
    let x := fn `x .default
    let ctx ← Simp.mkContext (config := { arith := true }) (simpTheorems := #[])
    let show1 (e : Expr) : MetaM Unit := do
      let (r, _) ← simp e ctx
      if let some p := r.proof? then check p
      logInfo m!"{← showMData r.expr}"
    for (f1, f2) in [(x, x), (x, fn `y .default), (fn `y .default, x), (x, fn `x .implicit),
        (md 1 x, md 1 x), (md 1 x, md 2 x), (md 2 x, md 1 x), (md 1 x, x), (x, md 1 x),
        (md 1 (md 2 x), md 1 (md 1 x))] do
      for (y, z) in [(xs[0]!, xs[1]!), (xs[1]!, xs[0]!)] do
        let u := g' f1 y
        let v := g' f2 z
        show1 (← mkAppM ``LE.le #[mkNatAdd v (mkNatAdd u u), mkNatAdd xs[2]! (mkNatLit 3)])
      -- one atom or two
      show1 (← mkAppM ``LE.le #[mkNatAdd (g' f1 xs[0]!) (g' f2 xs[0]!), xs[2]!])

/-! A pattern looks at a term with its assigned metavariables instantiated, whatever metadata the
value has. -/
run_meta
  withLocalDeclsDND #[(`a, mkConst ``Nat), (`b, mkConst ``Nat)] fun xs => do
    let ctx ← Simp.mkContext (config := { arith := true }) (simpTheorems := #[])
    let nat := mkConst ``Nat
    for v in [mkNatAdd xs[0]! (mkNatLit 1), md 1 (mkNatAdd xs[0]! (mkNatLit 1)), md 1 (md 2 (mkNatLit 2)),
        mkRawNatLit 2, md 1 (mkRawNatLit 2)] do
      let m ← mkFreshExprMVar nat
      m.mvarId!.assign v
      for e in [mkNatAdd m (mkNatAdd xs[1]! m), mkNatMul m xs[1]!, mkNatMul xs[1]! (md 3 m),
          ← mkAppM ``LE.le #[mkNatAdd xs[1]! (md 3 m), m]] do
        let (r, _) ← simp e ctx
        logInfo m!"{r.expr}"
