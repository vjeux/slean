module
meta import all Lean.Environment
meta import Lean
open Lean
meta section

def mkVisRepro (outDir : String) : CoreM Unit := do
  IO.FS.createDirAll outDir
  searchPathRef.modify fun p => (outDir : System.FilePath) :: p
  let prop := mkSort 0
  let u := Level.param `u
  let sortU := mkSort u
  let falseTy := mkForall `P .default prop (mkBVar 0)
  let idTy := mkForall `P .default prop (mkForall `h .default (mkBVar 0) (mkBVar 1))
  let idVal := mkLambda `P .default prop (mkLambda `h .default (mkBVar 0) (mkBVar 0))
  let mkValidThm (n : Name) : ConstantInfo := .thmInfo {
    name := n, levelParams := [], type := idTy, value := idVal, all := [n]
  }
  let shared1 := mkValidThm `shared1
  let pad1 := mkValidThm `pad1

  -- 1. QA (target): valid `Eq` + `FakeQuotMk` (QuotKind.ctor)
  let eqTy := mkForall `α .implicit sortU (mkForall `a .default (mkBVar 0) (mkForall `b .default (mkBVar 1) prop))
  let eqReflTy := mkForall `α .implicit sortU (mkForall `a .default (mkBVar 0)
    (mkAppN (mkConst `Eq [u]) #[mkBVar 1, mkBVar 0, mkBVar 0]))
  let indEq := Declaration.inductDecl [`u] 2 [{
    name := `Eq, type := eqTy, ctors := [{ name := `Eq.refl, type := eqReflTy }]
  }] false
  let fakeQuotMk : ConstantInfo := .quotInfo {
    name := `FakeQuotMk, levelParams := [], type := prop, kind := .ctor
  }
  let envA ← importModules #[] {}
  let kA ← ofExceptKernelException ((envA.setMainModule `QA).toKernelEnv.addDecl {} indEq)
  let kA := Lean.Kernel.Environment.add kA fakeQuotMk
  writeModule (Lean.Environment.setCheckedSync envA kA |>.setMainModule `QA) s!"{outDir}/QA.olean"

  -- 2. M0 (non-target): shared1 + axiom secretAx : ∀ P : Prop, P
  let secretAx : ConstantInfo := .axiomInfo {
    name := `secretAx, levelParams := [], type := falseTy, isUnsafe := false
  }
  let envM0 ← importModules #[] {}
  let kM0 := [shared1, secretAx].foldl Lean.Kernel.Environment.add (envM0.setMainModule `M0).toKernelEnv
  writeModule (Lean.Environment.setCheckedSync envM0 kM0 |>.setMainModule `M0) s!"{outDir}/M0.olean"

  -- 3. QB (target, ZERO imports): `def boom : ∀ P : Prop, P := secretAx`
  let boom : ConstantInfo := .defnInfo {
    name := `boom
    levelParams := []
    type := falseTy
    value := mkConst `secretAx
    hints := .opaque
    safety := .safe
    all := [`boom]
  }
  let envB ← importModules #[] {}
  let kB := Lean.Kernel.Environment.add (envB.setMainModule `QB).toKernelEnv boom
  writeModule (Lean.Environment.setCheckedSync envB kB |>.setMainModule `QB) s!"{outDir}/QB.olean"

  -- 4. M1 (target, imports M0): valid `pad1`
  let envM1 ← importModules #[{ module := `M0 }] {}
  let kM1 := Lean.Kernel.Environment.add (envM1.setMainModule `M1).toKernelEnv pad1
  writeModule (Lean.Environment.setCheckedSync envM1 kM1 |>.setMainModule `M1) s!"{outDir}/M1.olean"

  -- 5. QC (target): valid `Quot` (QuotKind.type)
  let quotTy :=
    mkForall `α .implicit sortU
      (mkForall `r .default (mkForall `_ .default (mkBVar 0) (mkForall `_ .default (mkBVar 1) prop))
        sortU)
  let quotConst : ConstantInfo := .quotInfo {
    name := `Quot, levelParams := [`u], type := quotTy, kind := .type
  }
  let envC ← importModules #[] {}
  let kC := Lean.Kernel.Environment.add (envC.setMainModule `QC).toKernelEnv quotConst
  writeModule (Lean.Environment.setCheckedSync envC kC |>.setMainModule `QC) s!"{outDir}/QC.olean"

  -- 6. QD (target, imports QA, M0, QB, M1, QC): [shared1]
  let envD ← importModules #[{ module := `QA }, { module := `M0 }, { module := `QB }, { module := `M1 }, { module := `QC }] {}
  let kD := Lean.Kernel.Environment.add (envD.setMainModule `QD).toKernelEnv shared1
  writeModule (Lean.Environment.setCheckedSync envD kD |>.setMainModule `QD) s!"{outDir}/QD.olean"

run_cmd Elab.Command.liftCoreM do
  mkVisRepro "quot_vis_repro"
