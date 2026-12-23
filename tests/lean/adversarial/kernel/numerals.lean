import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1, spec 014 FR78): numerals. The kernel computes
`Nat.add`, `sub`, `mul`, `div`, `mod`, `gcd`, `beq`, `ble`, `land`, `lor`, `xor`, `shiftLeft`,
`shiftRight`, `pow`, `log2` and `succ` on literals itself, with its own big numbers; one wrong
result proves `False`. Each operation runs on every pair of a list of boundary values (0, 1, and
both sides of 2^31, 2^32, 2^62, 2^63, 2^64, 2^127, 2^128 and beyond). For each, the interpreter's
result (GMP's or slean's own big numbers) must be the kernel's: the kernel accepts `op a b = r` and
`op a b = Nat.succ (r - 1)`, refuses `op a b = r + 1`, and its weak head normal form is the literal
`r`, whether the arguments are literals, `OfNat` numerals or successors of literals.
-/
open Lean Meta

namespace Adv.Num

def vals : List Nat :=
  [0, 1, 2, 7, 255, 256, 2^31 - 1, 2^31, 2^32 - 1, 2^32, 2^62, 2^63 - 1, 2^63, 2^64 - 1, 2^64,
   2^64 + 1, 2^127, 2^128 - 1, 2^128, 10^30, 2^300 + 12345]
def shifts : List Nat := [0, 1, 2, 31, 32, 63, 64, 65, 127, 128, 300]
def expos : List Nat := [0, 1, 2, 3, 5, 17]

def nat : Expr := .const ``Nat []
def bool : Expr := .const ``Bool []
def lit (n : Nat) : Expr := .lit (.natVal n)
def blit (b : Bool) : Expr := .const (if b then ``true else ``false) []
/-- `(n : Nat)` as the elaborator writes it, `OfNat.ofNat Nat n (instOfNatNat n)`. -/
def ofNat (n : Nat) : Expr :=
  mkApp3 (.const ``OfNat.ofNat [0]) nat (lit n) (.app (.const ``instOfNatNat []) (lit n))
/-- `n` as a successor of a literal. -/
def asSucc (n : Nat) : Expr := if n = 0 then .const ``Nat.zero [] else .app (.const ``Nat.succ []) (lit (n - 1))

structure Op where
  name : Name
  fn : Nat → Nat → Nat
  second : List Nat := vals

def ops : List Op := [
  { name := ``Nat.add, fn := (· + ·) }, { name := ``Nat.sub, fn := (· - ·) },
  { name := ``Nat.mul, fn := (· * ·) }, { name := ``Nat.div, fn := (· / ·) },
  { name := ``Nat.mod, fn := (· % ·) }, { name := ``Nat.gcd, fn := Nat.gcd },
  { name := ``Nat.land, fn := (· &&& ·) }, { name := ``Nat.lor, fn := (· ||| ·) },
  { name := ``Nat.xor, fn := (· ^^^ ·) },
  { name := ``Nat.shiftLeft, fn := (· <<< ·), second := shifts },
  { name := ``Nat.shiftRight, fn := (· >>> ·), second := shifts ++ [2^64] },
  { name := ``Nat.pow, fn := (· ^ ·), second := expos }]

def bops : List (Name × (Nat → Nat → Bool)) :=
  [(``Nat.beq, fun a b => decide (a = b)), (``Nat.ble, fun a b => decide (a ≤ b))]

/-- Whether the kernel accepts `theorem : lhs = rhs` (of type `ty`) by `rfl`. -/
def proves (env : Environment) (ty lhs rhs : Expr) : Bool :=
  let d := Declaration.thmDecl {
    name := `Adv.Num.t, levelParams := [], type := mkApp3 (.const ``Eq [1]) ty lhs rhs,
    value := mkApp2 (.const ``Eq.refl [1]) ty lhs }
  (env.addDeclCore 200000000 512 d none).toOption.isSome

def whnfIs (env : Environment) (e : Expr) (r : Expr) : Bool :=
  match Kernel.whnf env {} e with | .ok e' => e' == r | .error _ => false

def checkOp (op : Op) : MetaM Unit := do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad := #[]
  for a in vals do
    for b in op.second do
      let r := op.fn a b
      let lhs := mkApp2 (.const op.name []) (lit a) (lit b)
      let ok := proves env nat lhs (lit r)
        && proves env nat lhs (asSucc r)
        && !proves env nat lhs (lit (r + 1))
        && whnfIs env lhs (lit r)
        && proves env nat (mkApp2 (.const op.name []) (ofNat a) (asSucc b)) (ofNat r)
      n := n + 1
      unless ok do bad := bad.push (a, b)
  if bad.isEmpty then logInfo m!"{op.name}: {n} pairs"
  else logInfo m!"{op.name}: wrong on {bad.toList}"

def checkBool (name : Name) (f : Nat → Nat → Bool) : MetaM Unit := do
  let env ← getEnv
  let mut bad := #[]
  for a in vals do
    for b in vals do
      let lhs := mkApp2 (.const name []) (lit a) (lit b)
      let r := f a b
      unless proves env bool lhs (blit r) && !proves env bool lhs (blit !r) && whnfIs env lhs (blit r) do
        bad := bad.push (a, b)
  if bad.isEmpty then logInfo m!"{name}: {vals.length * vals.length} pairs"
  else logInfo m!"{name}: wrong on {bad.toList}"

def checkUnary (name : Name) (f : Nat → Nat) : MetaM Unit := do
  let env ← getEnv
  let mut bad := #[]
  for a in vals do
    let lhs := mkApp (.const name []) (lit a)
    let r := f a
    unless proves env nat lhs (lit r) && !proves env nat lhs (lit (r + 1)) do bad := bad.push a
  if bad.isEmpty then logInfo m!"{name}: {vals.length} values" else logInfo m!"{name}: wrong on {bad.toList}"

end Adv.Num

/--
info: Nat.add: 441 pairs
---
info: Nat.sub: 441 pairs
---
info: Nat.mul: 441 pairs
---
info: Nat.div: 441 pairs
---
info: Nat.mod: 441 pairs
---
info: Nat.gcd: 441 pairs
---
info: Nat.land: 441 pairs
---
info: Nat.lor: 441 pairs
---
info: Nat.xor: 441 pairs
---
info: Nat.shiftLeft: 231 pairs
---
info: Nat.shiftRight: 252 pairs
---
info: Nat.pow: 126 pairs
---
info: Nat.beq: 441 pairs
---
info: Nat.ble: 441 pairs
---
info: Nat.log2: 21 values
---
info: Nat.succ: 21 values
---
info: Nat.pred: 21 values
-/
#guard_msgs in
#eval show MetaM Unit from do
  for op in Adv.Num.ops do Adv.Num.checkOp op
  for (n, f) in Adv.Num.bops do Adv.Num.checkBool n f
  Adv.Num.checkUnary ``Nat.log2 Nat.log2
  Adv.Num.checkUnary ``Nat.succ Nat.succ
  Adv.Num.checkUnary ``Nat.pred Nat.pred

/-! Surface theorems through instances, `decide` and `decide +kernel`. -/

theorem add_big : 18446744073709551615 + 1 = 18446744073709551616 := rfl
theorem sub_under : (3 : Nat) - 5 = 0 := rfl
theorem div_zero' : (2^64 : Nat) / 0 = 0 := rfl
theorem mod_zero' : (2^64 : Nat) % 0 = 2^64 := rfl
theorem pow_big : (2 : Nat) ^ 200 = 1606938044258990275541962092341162602522202993782792835301376 := rfl
theorem mersenne : (2 ^ 127 - 1) % 170141183460469231731687303715884105727 = 0 := by decide
theorem lt_big : (2 ^ 64 : Nat) < 2 ^ 64 + 1 := by decide
theorem not_lt_big : ¬ (2 ^ 128 : Nat) < 2 ^ 128 := by decide +kernel
theorem fin_big : (18446744073709551617 : Fin (2 ^ 64)).val = 1 := rfl
theorem fin_wrap : (18446744073709551617 : Fin (2 ^ 64)) = 1 := by decide
theorem bv_wrap : (18446744073709551617 : BitVec 64) = 1 := by decide +kernel
theorem u64_wrap : (18446744073709551617 : UInt64) = 1 := by decide +kernel
theorem testBit' : (2 ^ 1000 + 1).testBit 1000 ∧ ¬ (2 ^ 1000 + 1).testBit 999 := by decide +kernel
theorem isqrt : Nat.sqrt (10 ^ 40) = 10 ^ 20 := by decide +kernel

/-- error: Tactic `decide` proved that the proposition -/
#guard_msgs (substring := true) in
example : (2 ^ 64 : Nat) = 0 := by decide

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example : (2 ^ 64 + 5 : Nat) = 5 := rfl

#print axioms add_big
#print axioms isqrt
#print axioms u64_wrap
