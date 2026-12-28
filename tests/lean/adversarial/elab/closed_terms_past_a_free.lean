import Lean
/-!
A task's closure over compiled code evaluates something in an environment that it imports, frees that, and goes on: what it calls next and isn't
compiled runs in the environment that the closure was made in, and nobody asks the freed one.
-/
open Lean

/-- Each has a name of its own: stock Lean's interpreter keeps the name of a function that it looks up, for the process. -/
def far1 (n : Nat) : Nat := n * 2 + 1
def far2 (n : Nat) : Nat := n * 3 + 1
def far3 (n : Nat) : Nat := n * 5 + 1
def far4 (n : Nat) : Nat := n * 7 + 1

-- (so that it keeps these names, not those of the files that go)
#eval (far1 1, far2 1, far3 1, far4 1, [far1, far2, far3, far4].map (· 1))

/-- Writes `env` as a module, imports that, evaluates `far<k>` there, frees it and empties its file. -/
unsafe def elsewhereImpl (env : Environment) (k : Nat) : BaseIO Nat := do
  let act : IO Nat := do
    let dir ← IO.FS.createTempDir
    let name := Name.mkSimple s!"Closed{k}"
    let file := dir / s!"{name}.olean"
    writeModule env file
    let before ← searchPathRef.get
    searchPathRef.set (before ++ [dir])
    -- (The packages come first: stock Lean keeps the names by which it found one, and would have those in the module's own list of imports.)
    let env ← importModules (#[`Init, `Std, `Lean, name].map ({ module := · })) {}
    let f ← IO.ofExcept (env.evalConst (Nat → Nat) {} (.mkSimple s!"far{k}"))
    let n := f 10
    -- (asked for here, or Lean's compiler moves the call behind the free)
    if n == 0 then throw (IO.userError "nothing")
    env.freeRegions
    IO.FS.writeFile file ""
    IO.FS.removeDirAll dir
    searchPathRef.set before
    return n
  match (← act.toBaseIO) with
  | .ok n => return n
  | .error e => dbg_trace "{e}"; return 999
@[noinline, implemented_by elsewhereImpl] opaque elsewhere (env : Environment) (k : Nat) : BaseIO Nat

@[noinline] def plain (n : Nat) : BaseIO Nat := pure (n % 7)
/-- Runs rarely: interpreted. -/
@[noinline] def rare (g : Nat → BaseIO Nat) (n : Nat) : BaseIO Nat := do return (← g n) * 1000 + (← g (n + 1))
/-- Runs often: compiled. -/
@[noinline] def outer (env : Option Environment) (g : Nat → BaseIO Nat) (n : Nat) : BaseIO Nat := do
  match env with
  | some env =>
    let a ← elsewhere env n
    let b ← rare g n
    return a * 1000000 + b
  | none => return (← g n) % 7
@[noinline] def warm (n : Nat) : BaseIO Nat := do
  let mut r := 0
  for i in [0:n] do r := (r + (← outer none plain i)) % 1000
  return r
#eval show IO Unit from do IO.println s!"{← warm 6000}"
run_cmd
  let env ← getEnv
  for k in [1:5] do
    let t ← BaseIO.asTask (outer env plain k)
    logInfo m!"{t.get}"
