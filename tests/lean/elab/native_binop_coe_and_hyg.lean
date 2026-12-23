-- spec 023 FR114: `binop%` over operands of different types coerces one of them
-- (`dir / "idx"` coerces `"idx"` to `System.FilePath` via `Div FilePath` + `Coe`), and what was
-- postponed before an operator, a relation or a `let` is taken up again
-- at stock Lean's exact macro scope.

def testDir : System.FilePath := "dir"
def testIdx : System.FilePath := testDir / "idx"

def testPostponedBinop (out : String) : IO (String × Array String) := do
  let cwd ← IO.currentDir
  let path := match ← IO.getEnv "LEAN_PATH" with
    | some p => s!"{cwd}:{p}"
    | none => cwd.toString
  let parts := #[out, out ++ ".server", out ++ ".private"]
  return (path, parts)

#eval testIdx.toString

-- Regression for `tests/elab/hmul2.lean:52`: `binop%` must decline when an operand's type
-- contains an unassigned metavariable rather than assigning `?α := Array α`.
section Hmul2Regression
@[default_instance]
private local instance [Mul α] : HMul α (Array α) (Array α) where
  hMul a as := as.map (a * ·)

private local instance [Mul α] : Mul (Array α) where
  mul as bs := (as.zip bs).map fun (a, b) => a * b

def hmul2F12 [Mul α] (as bs : Array α) : Array α :=
  as.foldl (init := bs) fun bs a => a * bs
end Hmul2Regression
