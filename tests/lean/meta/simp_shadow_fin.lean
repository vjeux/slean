/-!
spec 027 FR27: the native `simp` (Step 4a) gives Meta's result with `Fin`'s literal simprocs
(Lean/Meta/Tactic/Simp/BuiltinSimprocs/Fin.lean): arithmetic and bitwise operations, `succ`,
`rev`, `last`, `ofNat`, the casts and offsets (`castSucc`, `castAdd`, `addNat`, `natAdd`,
`castLT`, `castLE`, `subNat`, `pred`), and comparisons with their `decide` proofs. A file
elaborated in a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose
native result (the expression and the proof) differs from Meta's. (The reference prints no shadow
count.)
-/

def dir : System.FilePath := "simp_shadow_fin_dir"

def src : String := "
example : (3 : Fin 5) + 4 = 2 := by simp
example : (3 : Fin 5) * 4 = 2 := by simp
example : (1 : Fin 5) - 3 = 3 := by simp
example : (7 : Fin 10) / 2 = 3 := by simp
example : (7 : Fin 10) % 4 = 3 := by simp
example : (6 : Fin 10) &&& 3 = 2 := by simp
example : (6 : Fin 10) ||| 3 = 7 := by simp
example : (6 : Fin 10) ^^^ 3 = 5 := by simp
example : (3 : Fin 10) ^ 3 = 7 := by simp
example : Fin.succ (3 : Fin 5) = 4 := by simp
example : Fin.rev (1 : Fin 5) = 3 := by simp
example : Fin.last 4 = 4 := by simp
example : (2 : Fin 5) < 3 := by simp
example : ¬ (3 : Fin 5) ≤ 2 := by simp
example : (4 : Fin 5) > 3 := by simp
example : (3 : Fin 5) ≥ 3 := by simp
example : (3 : Fin 5) ≠ 2 := by simp
example : ((3 : Fin 5) == 3) = true := by simp
example : ((3 : Fin 5) != 3) = false := by simp
example : Fin.ofNat 5 12 = 2 := by simp
example : Fin.castSucc (3 : Fin 5) = 3 := by simp
example : Fin.castAdd 2 (3 : Fin 5) = 3 := by simp
example : Fin.addNat (3 : Fin 5) 2 = 5 := by simp
example : Fin.natAdd 2 (3 : Fin 5) = 5 := by simp
example : Fin.castLE (by decide : 5 ≤ 7) (3 : Fin 5) = 3 := by simp
example : Fin.castLT (3 : Fin 7) (by decide : (3 : Fin 7).val < 5) = 3 := by simp
example : Fin.subNat 2 (4 : Fin 7) (by decide) = 2 := by simp
example : Fin.pred (3 : Fin 5) (by decide) = 2 := by simp
"

/-- The simp shadow's count on standard error, when it reports a differing call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 && !((l.splitOn "differ 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Fin.lean"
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
