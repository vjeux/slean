import Lean
/-! spec 001 FR5: a comparison that stock Lean stops at `maxHeartbeats` stops in slean too, and one
that stock Lean finishes within it does not. The native engine makes few of the allocations Lean
counts, so its steps charge for them: when each step charged one, `example : (0.1 : Float) = 0.10 := by
rfl` ran for 113 seconds before it gave up, where Lean takes 10.

Each question is asked twice: under a tenth more than the allocations stock Lean v4.33.1 makes for it
(the number after its name), where it is answered, and under a tenth of them, where it is not. -/
open Lean Meta Elab Command Term

/-- What `x` gives when `limit` allocations may be made in it. -/
def under (limit : Nat) (x : MetaM Bool) : MetaM String := do
  let start ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := limit }) do
      return if ← x then "yes" else "no")
    fun ex => return if ex.isMaxHeartbeat then "timeout" else "error"

elab "#ask " name:str count:num t:term : command => liftTermElabM do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  lambdaTelescope (← instantiateMVars e) fun _ b => do
    let some (_, l, r) := b.eq? | throwError "not an equation: {b}"
    -- The first time, instances are resolved and stay resolved.
    let ask : MetaM Bool := withoutModifyingState do
      modifyThe Meta.State fun s => { s with cache := {} }
      isDefEq l r
    discard ask
    let n := count.getNat
    IO.println s!"{name.getString}: {← under (n + n / 10) ask}, {← under (n / 10) ask}"

set_option maxHeartbeats 0

def d0 (x : Nat) : Nat := x
def d1 (x : Nat) : Nat := d0 x + d0 x
def d2 (x : Nat) : Nat := d1 (d1 x)
def d3 (x : Nat) : Nat := d2 (d2 x)
def d4 (x : Nat) : Nat := d3 (d3 x)
def up (n : Nat) (a b : Nat) : Nat := match n with | 0 => a + b | n + 1 => up n b a + up n a b
def ups : Nat → Nat → Nat → Nat | 0, a, b => a + b | n + 1, a, b => ups n b a + ups n a b
class Op (α : Type) where op : α → α → α
instance : Op Nat := ⟨fun a b => a + b * 2⟩
structure P where (a b c : Nat)
def P.swap (p : P) : P := ⟨p.b, p.c, p.a⟩
def ite3 (p q : Bool) (a b : Nat) : Nat := if p then (if q then a else b) else b
def shl : Nat → Nat → Nat | n, 0 => n | n, m + 1 => shl (2 * n) m

#ask "d1" 2191 fun (a b : Nat) => d1 a = d1 b
#ask "d2" 7139 fun (a b : Nat) => d2 a = d2 b
#ask "d3" 49890 fun (a b : Nat) => d3 a = d3 b
#ask "d4" 1525248 fun (a b : Nat) => d4 a = d4 b
#ask "d4-lits" 11466 d4 3 = d4 4
#ask "up4" 73250 fun (a b : Nat) => up 4 a b = up 4 (a + 1) b
#ask "up6" 292542 fun (a b : Nat) => up 6 a b = up 6 (a + 1) b
#ask "ups4" 74582 fun (a b : Nat) => ups 4 a b = ups 4 (a + 1) b
#ask "ups5" 149255 fun (a b : Nat) => ups 5 a b = ups 5 (a + 1) b
#ask "op" 30679 fun (a b : Nat) => Op.op (Op.op a b) (Op.op b a) = Op.op (Op.op a b) (Op.op a a)
#ask "op-deep" 13857 fun (a b : Nat) => Op.op (Op.op (Op.op (Op.op a b) b) b) b = Op.op (Op.op (Op.op (Op.op b b) b) b) b
#ask "swap" 2763 fun (p : P) => p.swap.swap.swap = p
#ask "swap-no" 961 fun (p : P) => p.swap.swap = p
#ask "ite" 2176 fun (a b : Nat) => ite3 true false a b = ite3 true false b a
#ask "add-vars" 2801 fun (a b c : Nat) => a + b + c = a + c + b
#ask "add-inst" 7803 fun (a b c : Int) => a + b + c = a + c + b
#ask "lam" 14185 fun (g : (Nat → Nat) → Nat) => g (fun x => d2 x) = g (fun x => d2 (x + 1))
#ask "decide" 3225 (Nat.decLt 3 5).decide = (Nat.decLt 5 3).decide
#ask "list" 4440 ([1, 2, 3, 4, 5].map (· + 1)) = [2, 3, 4, 5, 7]
#ask "list-ok" 4263 ([1, 2, 3, 4, 5].map (· + 1)) = [2, 3, 4, 5, 6]
#ask "foldl" 4200 ([1, 2, 3, 4, 5].foldl (· + ·) 0) = 16
#ask "exact22" 6590 (if _h : 1 < 2 ^ 53 ∧ 1 ≤ 22 then 1 else 2) = (if _h : 10 < 2 ^ 53 ∧ 2 ≤ 22 then 1 else 2)
#ask "uint" 1671 (Nat.toUInt64 1) = (Nat.toUInt64 10)
-- A number that is worked out again at each step, one step longer each time.
set_option maxRecDepth 20000 in
#ask "doubled" 1699301 shl 1 400 = shl 2 400
