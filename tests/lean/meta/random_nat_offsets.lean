import Lean
open Lean Meta

/-! Random `Nat` terms, with metadata, assigned metavariables and every arithmetic operation, read as
offsets (`isOffset?`, `evalNat`, `cleanupNatOffsetMajor`) and compared by `isDefEq`, `whnf`, `dsimp`,
`simp`, `simp +arith` and the simprocs. `seed` picks the terms. -/

def seed : Nat := 1

/-- How many pairs of terms. -/
def cases : Nat := 150

structure G where
  seed : UInt64

abbrev GenM := StateT G MetaM

def next (n : Nat) : GenM Nat := do
  let s := (← get).seed
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  set (G.mk s)
  return s.toNat % n

def pick [Inhabited α] (xs : Array α) : GenM α := return xs[← next xs.size]!

def mv (e : Expr) : MetaM Expr := do
  let m ← mkFreshExprMVar (← inferType e)
  m.mvarId!.assign e
  return m

def nat := mkConst ``Nat

partial def num (d : Nat) : GenM Expr := do
  let k ← next (if d == 0 then 4 else 16)
  let small ← pick #[0, 0, 1, 1, 2, 3, 4, 5, 7]
  match k with
  | 0 | 1 => return mkNatLit small
  | 2 => return mkRawNatLit small
  | 3 => return mkConst ``Nat.zero
  | 4 => return .app (mkConst ``Nat.succ) (← num (d-1))
  | 5 => mv (← num (d-1))
  | 6 => return .mdata {} (← num (d-1))
  | 7 => return mkNatAdd (← num (d-1)) (← num (d-1))
  | 8 => mkAppM ``HMul.hMul #[← num (d-1), ← num (d-1)]
  | 9 => mkAppM ``HSub.hSub #[← num (d-1), ← num (d-1)]
  | 10 => mkAppM ``HDiv.hDiv #[← num (d-1), ← num (d-1)]
  | 11 => mkAppM ``HMod.hMod #[← num (d-1), ← num (d-1)]
  | 12 => mkAppM ``HPow.hPow #[mkNatLit small, mkNatLit (← pick #[0, 1, 2, 3])]
  | 13 => mkAppM (← pick #[``Nat.add, ``Nat.mul, ``Nat.sub, ``Nat.div, ``Nat.mod]) #[← num (d-1), ← num (d-1)]
  | 14 => mkAppM (← pick #[``Add.add, ``Mul.mul, ``Sub.sub, ``Div.div, ``Mod.mod]) #[← num (d-1), ← num (d-1)]
  | _ => return mkApp3 (.mdata {} (mkConst ``OfNat.ofNat [0])) nat (.mdata {} (mkRawNatLit small)) (← mv (.app (mkConst ``instOfNatNat) (mkRawNatLit small)))

partial def term (vs : Array Expr) (d : Nat) : GenM Expr := do
  let k ← next (if d == 0 then 2 else 14)
  match k with
  | 0 => pick vs
  | 1 => num 1
  | 2 | 3 | 4 | 5 => return mkNatAdd (← term vs (d-1)) (← num 2)
  | 6 => return .app (mkConst ``Nat.succ) (← term vs (d-1))
  | 7 => return .app (.mdata {} (mkConst ``Nat.succ)) (← term vs (d-1))
  | 8 => return .mdata {} (← term vs (d-1))
  | 9 => mv (← term vs (d-1))
  | 10 => mkAppM ``Nat.add #[← term vs (d-1), ← num 2]
  | 11 => mkAppM ``Add.add #[← term vs (d-1), ← num 2]
  | 12 => return mkNatAdd (← num 1) (← term vs (d-1))
  | _ => return mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat (← mv Nat.mkInstHAdd) (← term vs (d-1)) (← num 2)

def recOf (e : Expr) : MetaM Expr := do
  let motive := mkLambda `n .default nat nat
  let step ← withLocalDeclD `n nat fun n => withLocalDeclD `ih nat fun ih => mkLambdaFVars #[n, ih] n
  return mkApp4 (mkConst ``Nat.rec [1]) motive (mkNatLit 0) step e

/-- One case's answers, as raw expressions. -/
def answers (x y : Expr) : MetaM (Array String) := do
  let mut out := #[]
  for t in [TransparencyMode.reducible, .instances, .default] do
    out := out.push <| ← withoutModifyingState <| withTransparency t do
      return s!"deq {← isDefEq x y} {← isDefEq (mkNatAdd x (mkNatLit 1)) y}"
  for t in [TransparencyMode.reducible, .default] do
    out := out.push <| ← withoutModifyingState <| withTransparency t do
      let r ← recOf x
      let w ← instantiateMVars (← whnf r)
      let u ← isDefEq r y
      return s!"rec {(← ppExpr w).pretty 100000} {u}"
  out := out ++ (← withoutModifyingState <| withTransparency .reducible do
    let ctx ← Simp.mkContext (simpTheorems := #[])
    let r ← instantiateMVars (← recOf x)
    let (d, _) ← dsimp r ctx
    let (s, _) ← simp r ctx
    let arith ← Simp.mkContext (config := { arith := true }) (simpTheorems := #[])
    let (a, _) ← simp (← instantiateMVars (← mkEq x y)) arith
    let (l, _) ← simp (← instantiateMVars (← mkAppM ``LE.le #[x, y])) arith
    let (sc, _) ← Meta.simp (← instantiateMVars (← mkEq x y)) (← Simp.mkContext (simpTheorems := #[])) (simprocs := #[← Simp.getSimprocs])
    return #[s!"dsimp {(← ppExpr d).pretty 100000}", s!"simp {(← ppExpr s.expr).pretty 100000}", s!"arith {(← ppExpr a.expr).pretty 100000}", s!"arithle {(← ppExpr l.expr).pretty 100000}", s!"simprocs {(← ppExpr sc.expr).pretty 100000}"])
  return out

def run (seed n : Nat) : MetaM Unit :=
  withLocalDeclsD #[(`a, fun _ => return nat), (`b, fun _ => return nat)] fun vs => do
    let mut g : G := ⟨(seed + 1).toUInt64 * 0x9E3779B97F4A7C15⟩
    for i in [0:n] do
      let ((x, y), g') ← (do return (← term vs 3, ← if (← next 4) == 0 then num 2 else term vs 2) : GenM (Expr × Expr)).run g
      g := g'
      let xs ← try answers x y catch e => return ← throwError "case {i}: {e.toMessageData}"
      IO.println s!"{seed}.{i}: {(← ppExpr (← instantiateMVars x)).pretty 100000} | {(← ppExpr (← instantiateMVars y)).pretty 100000}"
      for a in xs do IO.println s!"  {seed}.{i} {a}"

set_option pp.natLit true
set_option pp.instantiateMVars true
set_option pp.mvars false
set_option format.width 100000
set_option maxHeartbeats 0
#eval run seed cases
