import Lean
open Lean

/-! 12,288 imported constants, three for each place of the cache a check finds the environment's constants
through (spec 014 FR74): each theorem gives every constant to a function on its type, twice, the second time
after all the others. A constant taken for another one of its place has another type, and the theorem is refused. -/

def count := 12288

/-- `count` imported constants without universe parameters, with their types: no two types are the same. -/
def constants (env : Environment) : Array (Name × Expr) := Id.run do
  let mut found := #[]
  let mut types : Std.HashSet Expr := {}
  for (n, c) in env.constants.map₁.toList do
    if found.size == count then break
    if c.levelParams.isEmpty && !c.isUnsafe && !c.isPartial && c.type.approxDepth < 20 && !types.contains c.type then
      types := types.insert c.type
      found := found.push (n, c.type)
  return found

/-- `True ∧ … ` with a proof that gives each of `n` constants from the one numbered `i` on to a function on its type
(a balanced tree), except that constant `wrong` goes to a function on the next one's type. -/
partial def all (cs : Array (Name × Expr)) (wrong : Option Nat) (i n : Nat) : Expr × Expr :=
  if n == 1 then
    let i := i % count
    let type := cs[(if wrong == some i then i + 1 else i) % count]!.2
    (mkConst ``True, mkApp (.lam `x type (mkConst ``True.intro) .default) (mkConst cs[i]!.1))
  else
    let (p, h) := all cs wrong i (n / 2)
    let (q, k) := all cs wrong (i + n / 2) (n - n / 2)
    (mkApp2 (mkConst ``And) p q, mkApp4 (mkConst ``And.intro) p q h k)

run_meta do
  let env := (← getEnv).toKernelEnv
  let cs := constants (← getEnv)
  unless cs.size == count do throwError "{cs.size} constants"
  for wrong in [none, some 0, none, some 4096, some (count - 1), none] do
    let (type, value) := all cs wrong 0 (2 * count)
    let answer := match env.addDecl {} (.thmDecl { name := `X, levelParams := [], type, value }) with
      | .ok _ => "accept"
      | .error (.appTypeMismatch ..) => "reject"
      | .error _ => "another error"
    let what := match wrong with
      | none => "all right"
      | some i => s!"number {i} wrong"
    IO.println s!"{count} constants, {what}: {answer}"
