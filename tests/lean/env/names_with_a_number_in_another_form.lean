import Lean
open Lean

/-!
A natural number below 2^63 is a scalar in Lean's runtime, and an object of the same value is another number there: `unsafe` code can make one. So a name with such an
object in it is another name than the one that it looks like, and has the same hash. Nobody who looks for a constant by it finds the one without.
-/

unsafe def asNatImpl (i : Int) : Nat := unsafeCast i
@[implemented_by asNatImpl] opaque asNat (i : Int) : Nat

/-- `n` as an object: what a sum with a number below zero is, however small. -/
@[noinline] def asObject (n : Nat) : Nat := asNat (-(2 ^ 40)) + (2 ^ 40 + n)

def odd : Name → Name
  | .num p n => .num (odd p) (asObject n)
  | .str p s => .str (odd p) s
  | .anonymous => .anonymous

def hasNumber : Name → Bool
  | .num .. => true
  | .str p _ => hasNumber p
  | .anonymous => false

#eval (asObject 5 == 5, Nat.beq (asObject 5) 5, decide (asObject 5 = 5), asObject 5 == asObject 5, toString (asObject 5))
#eval (`x.y == Name.str `x "y", Name.num `x 5 == odd (.num `x 5), (Name.num `x 5).hash == (odd (.num `x 5)).hash)

/-- Of some of the library's constants with a number in their names: how many are found, by their own names and by the odd ones. -/
def found (f : Environment → Name → Bool) : CoreM (Nat × Nat) := do
  let env ← getEnv
  let mut (own, others) := (0, 0)
  for i in [0 : env.header.moduleNames.size], data in env.header.moduleData do
    -- (each twentieth module)
    unless i % 20 == 0 do continue
    for n in data.constNames do
      if hasNumber n then
        if f env n then own := own + 1
        if f env (odd n) then others := others + 1
  return (own, others)

def says (what : String) (f : Environment → Name → Bool) : CoreM Unit := do
  let (own, others) ← found f
  logInfo m!"{what}: of more than a thousand {decide (own > 1000)}, by the odd names {others}"

run_meta says "constants" fun env n => env.contains n
run_meta says "what they are" fun env n => (env.find? n).isSome
run_meta says "what the kernel has" fun env n => (env.toKernelEnv.find? n).isSome
run_meta says "their modules" fun env n => (env.getModuleIdxFor? n).isSome

-- of the file's own, too
run_meta addDecl (.axiomDecl { name := .num `own 5, levelParams := [], type := mkConst ``True, isUnsafe := false })
run_meta
  let env ← getEnv
  logInfo m!"{env.contains (.num `own 5)}, {env.contains (odd (.num `own 5))}, {(env.toKernelEnv.find? (odd (.num `own 5))).isSome}"
