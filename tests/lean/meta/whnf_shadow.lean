import Lean
/-!
spec 027 FR15: the Step 3 shadows (`SLEAN_DEBUG=whnf-core-shadow`, `whnf-shadow` and
`defeq-shadow`) redo each outermost `whnfCore`, `whnf` and `isDefEq` on the reference checker
under Meta's context and only count: a
file elaborates to the same messages with and without them. The file reduces matchers, auxiliary
recursors, structural recursion, this file's constants, projections under `isDefEq`, `let`
variables and instance projections. (The reference ignores the variable.)
-/

def dir : System.FilePath := "whnf_shadow_dir"

def src : String := "
def f : Nat → Nat
  | 0 => 1
  | n+1 => 2 * f n

structure P where
  a : Nat
  b : Nat

def p : P := ⟨f 3, 2⟩

instance : Add P := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩

example : f 3 = 8 := rfl
example : p.a = 8 := by decide
example (n : Nat) : f (n + 1) = 2 * f n := rfl
example : (match (3 : Nat) with | 0 => 0 | k + 1 => k) = 2 := rfl
example : (p + p).b = 4 := rfl
example (x : Nat) : let y := x + 1; y = x + 1 := by intro y; rfl
theorem t (xs : List Nat) : (xs ++ []).length = xs.length := by simp
example (xs : List Nat) (h : xs ≠ []) : 0 < xs.length := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => simp
#check @t
#eval f 5
#eval (p + p).a
#reduce f 2
"

def run (dbg : Option String) (file : System.FilePath) : IO String := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", dbg)]
  }
  return s!"exit {out.exitCode}\n{out.stdout}"

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Shadowed.lean"
  IO.FS.writeFile file src
  let plain ← run none file
  let shadowed ← run (some "whnf-core-shadow,whnf-shadow,defeq-shadow") file
  IO.print plain
  IO.println (if plain == shadowed then "same" else s!"differs:\n{shadowed}")
