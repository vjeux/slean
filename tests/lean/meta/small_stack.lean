/-!
spec 023 FR6: a file elaborates at the stack size its `--tstack` gives, however small, where Lean's
does. The room a native question may recurse into was the thread's stack less a fixed 32 MiB, so
with `--tstack=32768` or less every question declined as a deep recursion, and no declaration
elaborated (tests/elab_bench/simp_congr.lean, which Lean runs at `--tstack=16384`).
-/

def dir : System.FilePath := "small_stack_dir"

def src : String := "
inductive V where | a | b
example : 1 + 1 = 2 := rfl
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)
theorem fib_10 : fib 10 = 55 := by simp [fib]
theorem comm (a b : Nat) : a + b = b + a := by omega
example (p q : Prop) (hp : p) (hq : q) : q ∧ p := by constructor <;> assumption
#eval fib 20
#print axioms comm
"

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Small.lean"
  IO.FS.writeFile file src
  for kb in [1024, 16384, 32768, 65536] do
    let out ← IO.Process.output {
      cmd := (← IO.appPath).toString
      args := #[s!"--tstack={kb}", file.toString]
    }
    IO.println s!"--tstack={kb}: exit {out.exitCode}\n{out.stdout}{out.stderr}"
