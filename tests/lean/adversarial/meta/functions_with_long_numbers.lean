import Lean
/-!
Adversarial test of compiled code (spec 014 FR78): functions whose names have a number from 2^64 on, and differ only
there. Each runs as itself, or it doesn't run: never as another one whose number is the same in 64 bits. Stock Lean runs
them all. slean runs those below 2^64 and says of the others that it can't name them yet (DIFFERENCES.md).
-/
open Lean Meta

def two64 : Nat := 2 ^ 64
def nat : Expr := .const ``Nat []
def f (n : Nat) : Name := .num `F n
def nums : List Nat := [0, 17, two64 - 1, two64, two64 + 1, two64 + 17, two64 * two64]

/-- Runs `act`, the function `n` of a number `k`: it gives `want`, or an error where `k` is 2^64 or more. -/
def runs (n : Name) (k want : Nat) (act : MetaM Nat) : MetaM Unit := do
  try
    let v ← act
    unless v == want do logError m!"{n} ran as another function: {v}, and not {want}"
  catch e =>
    if k < two64 then logError m!"{n} doesn't run: {e.toMessageData}"

run_meta do
  for (n, i) in nums.zipIdx do
    addAndCompile <| .defnDecl
      { name := f n, levelParams := [], type := .forallE `x nat nat .default,
        value := .lam `x nat (mkApp2 (.const ``Nat.add []) (.bvar 0) (mkRawNatLit (1000 * i))) .default,
        hints := .abbrev, safety := .safe }
  logInfo "compiled"

run_meta do
  for (n, i) in nums.zipIdx do
    runs (f n) n (1000 * i + 1) (unsafe evalExpr Nat nat (mkApp (.const (f n) []) (mkRawNatLit 1)))
    runs (f n) n (1000 * i + 7) do return (← unsafe evalConst (Nat → Nat) (f n)) 7
  logInfo "called"

/-! One that calls two others, and constants without a parameter (initializers). -/
run_meta do
  let call (n : Nat) (e : Expr) := mkApp (.const (f n) []) e
  addAndCompile <| .defnDecl
    { name := .num `G two64, levelParams := [], type := nat,
      value := call two64 (call (two64 + 1) (mkRawNatLit 5)), hints := .abbrev, safety := .safe }
  addAndCompile <| .defnDecl
    { name := .str (.num `G two64) "h", levelParams := [], type := nat,
      value := mkApp2 (.const ``Nat.mul []) (.const (.num `G two64) []) (mkRawNatLit 2), hints := .abbrev, safety := .safe }
  runs (.num `G two64) two64 7005 (unsafe evalConst Nat (.num `G two64))
  runs (.str (.num `G two64) "h") two64 14010 (unsafe evalConst Nat (.str (.num `G two64) "h"))
  logInfo "called by others"
