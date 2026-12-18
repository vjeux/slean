/-!
spec 027 FR18: the native `simp` (Step 4a) gives Meta's result on a `match` (`simpMatch`: with
`iota`, `reduceRecMatcher?` at the meta configuration, then `simpMatchDiscrs?`: the discriminants
simplified, `simp` where nothing depends on them or the function is an arrow there, else `dsimp`,
with `Simp.mkCongr`/`mkCongrFun`). A file elaborated in a child process with
`SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result (the expression and the
proof) differs from Meta's. (The reference prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_match_dir"

def src : String := "
example (g : Nat → Nat) : g (match 2 + 1 with | 0 => 5 | n+1 => n) = g 2 := by simp

example (xs : List Nat) (g : Nat → Nat) : g (match [1, 2] ++ xs with | [] => 0 | a :: _ => a) = g 1 := by simp

example (x : Nat) (g : Nat → Nat) :
    g (match x + 0 with | 0 => 1 | _ + 1 => 2) = g (match x with | 0 => 1 | _ + 1 => 2) := by simp

example (g : Nat → Nat) : g (match some 3 with | none => 0 | some a => a) = g 3 := by simp

example (a b : Nat) (g : Nat → Nat) (h : a = b) : g (match (a, b) with | (x, y) => x + y) = g (b + b) := by simp [h]

example (p : Nat × Nat) (g : Nat → Nat) : g (match (p.1, p.2) with | (x, _) => x) = g p.1 := by simp
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Match.lean"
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
