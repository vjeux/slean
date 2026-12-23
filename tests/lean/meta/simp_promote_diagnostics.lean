import Lean
open Lean Meta

/-!
spec 027 FR27: a `Simp.main` call under `set_option diagnostics true` is answered by the native
engine, which records what Lean's `simp` records for the counters: the theorems used
(`recordSimpTheorem`, a failed discharger's uses included, which `usedTheorems` drops), the
theorems tried (`recordTriedSimpTheorem`) and the congruence theorems tried
(`recordCongrTheorem`). The counters are printed from the call's `Simp.Stats`. In a child
process with `SLEAN_DEBUG=simp-native-stats`, every call is answered natively (none left to the
port of Lean's simp). (The reference prints no stats.)
-/

def showStats (s : Simp.Stats) : MetaM Unit := do
  let f (m : PHashMap Origin Nat) : List String :=
    (m.toList.map fun (o, n) => s!"{o.key} ↦ {n}").toArray.qsort (· < ·) |>.toList
  let congr := s.diag.congrThmCounter.toList.map fun (n, k) => s!"{n} ↦ {k}"
  logInfo m!"used {f s.diag.usedThmCounter}\ntried {f s.diag.triedThmCounter}\ncongr {congr}"

def run (mk : MetaM Expr) (thms : Array Name) : MetaM Unit :=
  withOptions (fun o => o.setBool `diagnostics true) do
    let e ← mk
    let mut st ← getSimpTheorems
    for t in thms do st ← st.addConst t
    let ctx ← Simp.mkContext {} (simpTheorems := #[st]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, stats) ← Simp.main e ctx (methods := ← Simp.mkDefaultMethods)
    logInfo m!"{r.expr}"
    showStats stats

-- the discharger's theorems tried, one used
#eval run (do withLocalDeclD `a (mkConst ``Nat) fun a => do
    mkLambdaFVars #[a] (← mkAppM ``LT.lt #[mkNatLit 0, ← mkAdd a (mkNatLit 1)])) #[]

-- an `if`: its congruence theorem `ite_congr`
#eval run (do withLocalDeclD `c (mkConst ``Bool) fun c => do
    let t ← mkAppM ``ite
      #[← mkEq c (mkConst ``Bool.true), ← mkAdd (mkNatLit 1) (mkNatLit 0), mkNatLit 2]
    mkLambdaFVars #[c] t) #[]

opaque g : Nat → Nat
axiom g_ne : ∀ x : Nat, x ≠ 0 → g x = 0

-- a conditional rewrite whose discharger rewrites `a ≠ 0` (`ne_eq`) and fails: the use counter
-- keeps that use
#eval run (do withLocalDeclD `a (mkConst ``Nat) fun a => do
    mkLambdaFVars #[a] (mkApp (mkConst ``g) a)) #[``g_ne]

def dir : System.FilePath := "simp_promote_diagnostics_dir"

def src : String := "
set_option diagnostics true in
example (f : Nat → Nat) (h : ∀ x, x > 0 → f x = x) (a : Nat) : f (a + 1) = a + 1 := by
  simp [h]
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Diagnostics.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.println s!"exit {out.exitCode}"
  match notNative out.stderr with
  | [] => IO.println "every simp call native"
  | ls => IO.println s!"left to Meta:\n{String.intercalate "\n" ls}"
