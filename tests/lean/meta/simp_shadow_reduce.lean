/-!
spec 027 FR27: the native `simp` (Step 4a) gives Meta's result where its reductions fold a raw
literal (`foldRawNatLit`: `mkNatLit`), unfold a class projection the call names
(`reduceProjFn?`: `unfoldDefinition?` at instances transparency, recorded as used), unfold a `let`
variable the call names (`reduceFVar`, its `.fvar` origin recorded as used), and rewrite with a
theorem whose proof is a projection. A file elaborated in a child process with
`SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result (the expression and the
proof) differs from Meta's. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_reduce_dir"

def src : String := "
example (f : Nat → Nat) : f (nat_lit 3) = f 3 := by simp

example (a b : Nat) : HAdd.hAdd a b = Add.add a b := by simp [HAdd.hAdd]

example : let x := 5; x + 0 = 5 := by
  intro x
  simp [x]

def myDbl (n : Nat) : Nat := n + n

theorem myDbl_eq (n : Nat) : myDbl n = n + n := rfl

example (n : Nat) : myDbl (n + 0) = n + n := by simp [myDbl_eq]

example (p : Nat × Nat) (h : p.1 = 3) : (p.1, p.2).1 = 3 := by simp [h]
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Reduce.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-shadow")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no differing simp"
  | ls => IO.println s!"differing simp:\n{String.intercalate "\n" ls}"
