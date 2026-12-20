/-!
spec 027 FR27: the native `simp`'s `mkAppM` (`mkAppMArgs`, `Lean/Meta/AppBuilder.lean`) unifies
each explicit argument's type with its binder's at least at default transparency
(`withAtLeastTransparency .default`), as Meta does: under `simpLambda`, at simp's reducible
transparency, `funext`'s `?g x` takes a value whose type is the binder's once `Vector.append` (a
regular definition, which the assignment's type check at implicit transparency would not unfold)
is unfolded. A file elaborated in a child process with `SLEAN_DEBUG=simp-native-stats` reports no
`mkAppM` the engine declined. (The reference prints no count.)
-/

def dir : System.FilePath := "simp_native_mkappm_default_dir"

def src : String := "
theorem attach_append' {xs : Vector α n} {ys : Vector α m} :
    (xs ++ ys).attach = xs.attach.map (fun ⟨x, h⟩ => (⟨x, Vector.mem_append_left ys h⟩ : { x // x ∈ xs ++ ys })) ++
      ys.attach.map (fun ⟨y, h⟩ => (⟨y, Vector.mem_append_right xs h⟩ : { y // y ∈ xs ++ ys })) := by
  rcases xs with ⟨xs, rfl⟩; rcases ys with ⟨ys, rfl⟩; apply Vector.ext; intro i hi
  rw [Vector.getElem_append]; simp [Array.attachWith_eq_map_attach, Array.getElem_append]
"

/-- The lines of standard error that report a declined `mkAppM`. -/
def declined (err : String) : List String :=
  (err.splitOn "\n").filter fun l => (l.splitOn "declined: mkAppM").length > 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "MkAppM.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats"), ("SLEAN_PROOF_CACHE", some "0")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match declined out.stderr with
  | [] => IO.println "no declined mkAppM"
  | ls => IO.println s!"declined mkAppM:\n{String.intercalate "\n" ls}"
