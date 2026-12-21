/-!
spec 027 FR27: `mkCongrSimpForConst?` is `none` for a constant whose `congr_simp` theorem its
reserved name's action threw on or did not make, and the native `simp` then builds the congruence
theorem in place (`mkCongrSimpCore?`), as Lean's does, rather than asking for the theorem again:
the `SizeOf` instance of an inductive type whose constructor takes a proof of `0 = 1` (the simp
call its specification lemmas make, tests/elab/1029.lean). In a child process with
`SLEAN_DEBUG=simp-native-stats`, the output is the reference's and that call is answered
natively, as an unrelated `simp` before it is. (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_promote_congr_simp_none_dir"

def src : String := "
example : True ∧ True := by simp

inductive Foo : Type
  | mk : 0 = 1 → Foo → Foo

#check @Foo.mk.sizeOf_spec
"

/-- The calls the native simp answered, by its stats on standard error. -/
def promotedCount (l : String) : Nat :=
  if (l.splitOn ": promoted").length > 1 then
    match l.splitOn "simp-shadow declined " with
    | [_, rest] => ((rest.splitOn ":").head!).toNat?.getD 0
    | _ => 0
  else 0

/-- Whether both calls were answered natively (the reference prints no stats). -/
def native (err : String) : Bool :=
  let ls := (err.splitOn "\n").filter fun l => (l.splitOn "simp-shadow").length > 1
  ls.isEmpty || ls.foldl (fun n l => n + promotedCount l) 0 == 2

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "CongrSimpNone.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  IO.println (if native out.stderr then "answered natively" else s!"not native:\n{out.stderr}")
