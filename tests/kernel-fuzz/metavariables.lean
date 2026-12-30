import Lean
/-! spec 040 FR100: random questions for the kernel about terms with metavariables, free variables without a declaration and metavariables among their levels, whose answers
`cargo xtask oracle kernel-fuzz` compares with stock Lean's. A case is its number: the same terms in every run, and what `Kernel.whnf` makes of two of them and `Kernel.isDefEq` of
eight pairs. (By adversarial-tests, Dec 29, 2026: a recursor of `K`'s kind gives a proof up whose type has a metavariable among its indices, and slean's kernel didn't.)

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the case itself). -/
open Lean Meta
axiom hAx {α : Sort u} (x : α) : x = x
axiom hNat (x y : Nat) : x = y
inductive I3 : Nat → Prop | mk : I3 3
inductive IB : Bool → Nat → Type | mk (n : Nat) : IB true n
axiom hI (n : Nat) : I3 n
structure Two where
  a : Nat
  b : Bool
def f1 (n : Nat) : Nat := n + 1
def f2 (n : Nat) (_ : n = n) : Nat := n
def idN (n : Nat) : Nat := n
@[irreducible] def f3 (n : Nat) : Nat := n * 2
abbrev P3 (n : Nat) : Prop := n = 3
structure Rng where
  s : UInt64
abbrev G := StateM Rng
def next (n : Nat) : G Nat := do
  let r ← get
  let s := r.s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  set ({ r with s } : Rng)
  return ((z ^^^ (z >>> 31)) >>> 7).toNat % n
def natT := mkConst ``Nat
def boolT := mkConst ``Bool
def mv (n : Name) : Expr := .mvar ⟨n⟩
def fv (n : Name) : Expr := .fvar ⟨n⟩
def eqT (a b : Expr) := mkApp3 (mkConst ``Eq [1]) natT a b
/-- A metavariable, or this term one time in three. -/
def other (n : Name) (e : Expr) : G Expr := return if (← next 3) = 0 then e else mv n
mutual
/-- `vars`: how many bound variables of type `Nat` there are. -/
partial def gN (d vars : Nat) : G Expr := do
  let k ← next (if d = 0 then 9 else 34)
  match k with
  | 0 | 1 => return mkRawNatLit (← next 5)
  | 2 | 3 => other `m (mkRawNatLit 2)
  | 4 => other `n (fv `g)
  | 5 => return fv `f
  | 6 | 7 => if vars > 0 then return mkBVar (← next vars) else return mkRawNatLit 3
  | 8 => if (← next 4) = 0 then return fv `loc else if (← next 4) = 0 then return fv `val else if (← next 6) = 0 then return mkBVar (vars + (← next 2)) else return mkConst ``Nat.zero
  | 9 | 10 => return mkApp (mkConst ``Nat.succ) (← gN (d - 1) vars)
  | 11 => return mkApp2 (mkConst ``Nat.add) (← gN (d - 1) vars) (← gN (d - 1) vars)
  | 12 => return mkApp2 (mkConst ``Nat.mul) (← gN (d - 1) vars) (← gN (d - 1) vars)
  | 13 => return mkApp2 (mkConst ``Nat.sub) (← gN (d - 1) vars) (← gN (d - 1) vars)
  | 14 => return mkApp (mkConst ``f1) (← gN (d - 1) vars)
  | 15 => return mkApp (mkConst ``idN) (← gN (d - 1) vars)
  | 16 => return mkApp (mkConst ``f3) (← gN (d - 1) vars)
  | 17 => do let a ← gN (d - 1) vars; return mkApp2 (mkConst ``f2) a (← gP (d - 1) vars a a)
  | 18 | 19 => return mkApp (mkLambda `x .default natT (← gN (d - 1) (vars + 1))) (← gN (d - 1) vars)
  | 20 => return .letE `x natT (← gN (d - 1) vars) (← gN (d - 1) (vars + 1)) false
  | 21 => return mkApp4 (mkConst ``Nat.rec [1]) (mkLambda `x .default natT natT) (← gN (d - 1) vars) (mkLambda `k .default natT (mkLambda `r .default natT (← gN (d - 1) (vars + 2)))) (← gN (d - 1) vars)
  | 22 => return mkApp4 (mkConst ``Bool.rec [1]) (mkLambda `x .default boolT natT) (← gN (d - 1) vars) (← gN (d - 1) vars) (← gB (d - 1) vars)
  | 23 => return .proj ``Two 0 (← gT (d - 1) vars)
  | 24 => return mkApp (mkConst ``Two.a) (← gT (d - 1) vars)
  | 25 | 26 | 27 | 28 => do
    -- a cast along a proof of `a = b`
    let a ← (gN (d - 1) vars)
    let b ← if (← next 3) = 0 then (gN (d - 1) vars) else pure a
    let l ← next 8
    let l : Level := if l = 0 then .mvar ⟨`l⟩ else 1
    return mkAppN (mkConst ``Eq.rec [1, l]) #[natT, a, mkLambda `b .default natT (mkLambda `h .default (mkApp3 (mkConst ``Eq [l]) natT (a.liftLooseBVars 0 1) (mkBVar 0)) natT), ← gN (d - 1) vars, b, ← gP (d - 1) vars a b]
  | 29 | 30 => do
    let n ← if (← next 2) = 0 then pure (mkRawNatLit 3) else (gN (d - 1) vars)
    return mkApp4 (mkConst ``I3.rec [1]) (mkLambda `n .default natT (mkLambda `h .default (mkApp (mkConst ``I3) (mkBVar 0)) natT)) (← gN (d - 1) vars) n (← if (← next 3) = 0 then pure (mkConst ``I3.mk) else if (← next 3) = 0 then other `p (mkConst ``I3.mk) else pure (mkApp (mkConst ``hI) n))
  | 31 => return .mdata {} (← gN (d - 1) vars)
  | 32 => do
    let n ← gN (d - 1) vars
    return mkAppN (mkConst ``IB.rec [1]) #[mkLambda `b .default boolT (mkLambda `n .default natT (mkLambda `h .default (mkApp2 (mkConst ``IB) (mkBVar 1) (mkBVar 0)) natT)), mkLambda `n .default natT (← gN (d - 1) (vars + 1)), mkConst ``true, n, ← (if (← next 3) = 0 then other `q (mkApp (mkConst ``IB.mk) n) else return mkApp (mkConst ``IB.mk) n)]
  | _ => return mkApp4 (mkConst ``True.rec [1]) (mkLambda `h .default (mkConst ``True) natT) (← gN (d - 1) vars) (← if (← next 2) = 0 then pure (mkConst ``True.intro) else other `t (mkConst ``True.intro)) (mkConst ``True.intro) |>.appFn!
partial def gB (d vars : Nat) : G Expr := do
  match ← next (if d = 0 then 4 else 9) with
  | 0 => return mkConst ``true
  | 1 => return mkConst ``false
  | 2 => other `c (mkConst ``true)
  | 3 => return mkConst ``true
  | 4 => return mkApp2 (mkConst ``Nat.beq) (← gN (d - 1) vars) (← gN (d - 1) vars)
  | 5 => return mkApp2 (mkConst ``Nat.ble) (← gN (d - 1) vars) (← gN (d - 1) vars)
  | 6 => return mkApp2 (mkConst ``and) (← gB (d - 1) vars) (← gB (d - 1) vars)
  | 7 => return .proj ``Two 1 (← gT (d - 1) vars)
  | _ => return mkApp (mkConst ``not) (← gB (d - 1) vars)
partial def gT (d vars : Nat) : G Expr := do
  match ← next 6 with
  | 0 => other `s (fv `s')
  | 1 => return fv `s'
  | _ => return mkApp2 (mkConst ``Two.mk) (← gN (d - 1) vars) (← gB (d - 1) vars)
partial def gP (d vars : Nat) (a b : Expr) : G Expr := do
  match ← next 8 with
  | 0 | 1 => return mkApp2 (mkConst ``Eq.refl [1]) natT a
  | 2 | 3 | 4 => return mkApp2 (mkConst ``hAx [1]) natT (if (← next 3) = 0 then b else a)
  | 5 => return mkApp2 (mkConst ``hNat) a b
  | 6 => other `h (mkApp2 (mkConst ``hNat) a b)
  | _ => do let c ← (gN (d - 1) vars); return mkApp2 (mkConst ``hNat) a c
end

def said (e : Except Kernel.Exception Expr) : String := match e with | .ok e => toString e | .error _ => "error"
def isSo (e : Except Kernel.Exception Bool) : String := match e with | .ok true => "t" | .ok false => "f" | .error _ => "e"
run_meta do
  let env ← getEnv
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let first ← num "KERNEL_FUZZ_SEED" 1
  let count ← num "KERNEL_FUZZ_COUNT" 200
  let show? := (← IO.getEnv "KERNEL_FUZZ_SHOW").isSome
  for k in [first : first + count] do
    let go : G (Expr × Expr × Expr) := do
      let a ← gN (2 + (← next 3)) 0
      let b ← gN (1 + (← next 2)) 0
      return (a, b, ← gB 3 0)
    let ((a, b, c), _) := go.run { s := UInt64.ofNat (k * 2654435761 + 88172645463325252) }
    if show? then
      IO.println s!"  {a}\n  {b}\n  {c}"
      (← IO.getStdout).flush
    let lctx := (({} : LocalContext).mkLocalDecl ⟨`loc⟩ `loc natT).mkLetDecl ⟨`val⟩ `val natT (mkApp (mkConst ``f1) (fv `loc))
    let w := Kernel.whnf env lctx a
    let v := Kernel.whnf env lctx c
    let n := match w with | .ok e => e | .error _ => a
    let pairs := [(a, b), (b, a), (a, n), (n, a), (a, mkRawNatLit 3), (c, mkConst ``true), (eqT a b, eqT b a), (eqT a a, eqT n a)]
    let same := String.join (pairs.map fun (x, y) => isSo (Kernel.isDefEq env lctx x y))
    IO.println s!"{k}: accept {hash (said w)} {hash (said v)} {same}"
    if show? then IO.println s!"  whnf {said w}\n  whnf {said v}"
