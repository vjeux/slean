import Lean
/-!
spec 027 FR18, spec 002 FR36: the functions of `omega`'s that a program can call by name, whose Rust forms ask the engine or read
`OmegaM`'s state as Lean has it: the values of numbers written with operations, the facts about an atom, `lookup` and the atoms it
records, `commitWhen` and `withoutModifyingState`, proofs by hand-made justifications with assumptions of the program's own,
`toExpr` and the texts of problems, facts and eliminations, and `omega` itself with facts that are no hypotheses. `canon`'s keys,
which a program sees, are Lean's numbers.
-/
set_option linter.unusedVariables false
open Lean Meta Elab Tactic Omega

def nat (n : Nat) : Expr := toExpr n
def int (n : Int) : Expr := toExpr n

/-- Numbers, with operations between them, casts, metadata and what isn't one. -/
def numbers : MetaM (Array Expr) := do
  let mut es := #[nat 0, nat 1, nat 7, mkRawNatLit 3, int 0, int 5, int (-5), nat (2 ^ 70), int (-(2 ^ 70)), .mdata {} (nat 4),
    .mdata {} (int (-4)), mkConst ``Nat.zero, mkApp (mkConst ``Nat.succ) (nat 2), mkConst ``Nat, .bvar 0,
    ← mkFreshExprMVar (mkConst ``Nat)]
  let casts ← #[nat 0, nat 6, .mdata {} (nat 6), nat (2 ^ 65)].mapM fun n =>
    mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some n]
  es := es ++ casts
  let some' := #[nat 0, nat 2, nat 3, nat 10]
  for f in [``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HPow.hPow, ``HMod.hMod] do
    for a in some' do for b in some' do es := es.push (← mkAppM f #[a, b])
  for f in [``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod] do
    for a in [int 7, int (-7), int 0] do for b in [int 2, int (-2), int 0] do es := es.push (← mkAppM f #[a, b])
  for a in [int 7, int (-7), int 0, int (-1)] do
    for b in [nat 0, nat 1, nat 2, nat 5] do es := es.push (← mkAppM ``HPow.hPow #[a, b])
  let power ← mkAppM ``HPow.hPow #[int 2, ← mkAppM ``HAdd.hAdd #[nat 1, nat 3]]
  let nested ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[int (-3), power], casts[1]!]
  es := es ++ #[nested, .mdata {} nested, ← mkAppM ``Neg.neg #[nested], ← mkAppM ``Neg.neg #[int 0]]
  es := es.push (← mkAppM ``HAdd.hAdd #[.mdata {} (int 1), int 1])
  return es

#eval show MetaM Unit from do
  for e in ← numbers do
    IO.println s!"{natCast? e} {intCast? e} {groundNat? e} {groundInt? e}"

/-- What `x` gives, or the error. -/
def tried (x : MetaM MessageData) : MetaM Unit := do
  let r ← try x catch e => pure m!"error: {e.toMessageData}"
  logInfo m!"{r}"

def cfgs : List Meta.Omega.OmegaConfig :=
  [{}, { splitNatSub := false, splitNatAbs := false, splitMinMax := false, splitDisjunctions := false }]

/-- Atoms with something to say of them, and without. -/
def withAtoms (k : Array Expr → MetaM α) : MetaM α :=
  withLocalDeclD `x (mkConst ``Int) fun x => withLocalDeclD `y (mkConst ``Int) fun y =>
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `m (mkConst ``Nat) fun m =>
  withLocalDeclD `i (mkApp (mkConst ``Fin) (nat 5)) fun i => withLocalDeclD `b (mkApp (mkConst ``BitVec) (nat 8)) fun b =>
  withLocalDeclD `p (mkSort .zero) fun p => withLocalDeclD `d (mkApp (mkConst ``Decidable) p) fun d => do
    let cast (e : Expr) : MetaM Expr := mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some e]
    let pow2 ← mkAppM ``HPow.hPow #[int 2, n]
    let powN ← mkAppM ``HPow.hPow #[nat 2, n]
    let pow0 ← mkAppM ``HPow.hPow #[int 0, n]
    let as := #[x, y, n, ← cast n, ← cast (← mkAppM ``HSub.hSub #[n, m]), ← cast (mkApp (mkConst ``Int.natAbs) x),
      ← cast (← mkAppM ``Fin.val #[i]), ← cast (← mkAppM ``BitVec.toNat #[b]),
      ← mkAppM ``HDiv.hDiv #[x, int 3], ← mkAppM ``HDiv.hDiv #[x, int 0], ← mkAppM ``HDiv.hDiv #[x, y],
      ← mkAppM ``HMod.hMod #[x, pow2], ← mkAppM ``HMod.hMod #[x, ← cast powN], ← mkAppM ``HMod.hMod #[x, pow0],
      ← mkAppM ``HMod.hMod #[← cast n, ← cast m], ← mkAppM ``HMod.hMod #[x, ← cast m], ← mkAppM ``HMod.hMod #[x, y],
      ← mkAppM ``Min.min #[x, y], ← mkAppM ``Max.max #[n, m],
      mkApp5 (mkConst ``ite [1]) (mkConst ``Int) p d x y, mkApp5 (mkConst ``ite [1]) (mkConst ``Nat) p d n m,
      ← mkAppM ``HAdd.hAdd #[x, y], .mdata {} x]
    k as

#eval withAtoms fun as => do
  for c in cfgs do
    for a in as do
      tried do
        let fs ← OmegaM.run (analyzeAtom a) c
        fs.forM fun f => discard <| inferType f
        return m!"{a}: {← fs.mapM fun f => inferType f} {fs}"

-- `lookup`: the numbers, the facts of a new atom alone, what's the same up to instances, and what is taken back.
set_option trace.omega true in
#eval withAtoms fun as => do
  let before ← getNGen
  let r ← OmegaM.run (cfg := {}) do
    let mut out := #[]
    for a in as ++ #[as[3]!, as[0]!] do
      let (i, fs) ← lookup a
      out := out.push (i, fs.map (·.length))
    return (out, ← atoms, ← atomsList, ← atomsCoeffs)
  IO.println s!"{r.1.map fun (i, n) => (i, n)}"
  logInfo m!"{r.2.1} {r.2.2.1} {r.2.2.2}"
  IO.println s!"{(← getNGen).idx - before.idx}"

#eval withAtoms fun as => do
  let r ← OmegaM.run (cfg := { splitNatSub := false }) do
    IO.println s!"{(← cfg).splitNatSub} {(← cfg).splitMinMax}"
    discard <| lookup as[0]!
    let n ← commitWhen do discard <| lookup as[1]!; return ((← atoms).size, true)
    let k ← commitWhen do
      discard <| lookup as[2]!
      modifyThe Omega.Cache fun c => c.insert as[0]! ({ const := 3 }, mkEqRefl as[0]!)
      return ((← atoms).size, false)
    let l ← withoutModifyingState do discard <| lookup as[4]!; return (← atoms).size
    let e ← try withoutModifyingState do discard <| lookup as[5]!; throwError "out"
      catch _ => pure (← atoms).size
    return n * 1000 + k * 100 + l * 10 + e + (← getThe Omega.Cache).size
  IO.println s!"{r}"

-- Proofs from justifications by hand, over a program's own assumptions.
#eval withAtoms fun as => do
  let s : Constraint := ⟨some 1, some 0⟩
  let j1 : Justification ⟨some 2, none⟩ [2, 4] := .assumption _ _ 0
  let j2 : Justification ⟨none, some 1⟩ [1, 2] := .assumption _ _ 1
  let t := Justification.tidy j1
  let c := Justification.combine j2 (Justification.assumption ⟨some 5, some 9⟩ [1, 2] 2)
  let k := Justification.combo 3 j1 (-2) c
  let e : Justification (.exact 7) [6, 9] := .assumption _ _ 0
  let b := Justification.bmod 4 7 2 e
  IO.println s!"{t}\n{c}\n{k}\n{b}\n{Justification.tidy b}"
  let assume (n : Nat) : OmegaM Expr := do
    discard <| lookup as[n]!
    return mkNatLit n
  let atoms := #[assume 0, assume 1, assume 3]
  tried do return m!"{← OmegaM.run (Problem.proveFalse j1 atoms) {}}"
  tried do return m!"{← OmegaM.run (Problem.proveFalse t atoms) {}}"
  tried do return m!"{← OmegaM.run (Problem.proveFalse c atoms) {}}"
  tried do return m!"{← OmegaM.run (Problem.proveFalse k atoms) {}}"
  tried do return m!"{← OmegaM.run (Problem.proveFalse b atoms) {}}"
  let two := #[throwError "one", throwError "two"]
  tried do return m!"{← OmegaM.run (Problem.proveFalse (Justification.assumption s [1] 1) two) {}}"
  let f : Fact := ⟨_, _, k⟩
  IO.println s!"{f}\n{f.tidy}"
  let p : Omega.Problem := {}
  IO.println s!"{p}\n{p.addEquality 3 [1, -1] none |>.addInequality (-4) [0, 2, 3] none}"
  let p := (p.addInequality 3 [1, -1] none |>.addInequality (-4) [-1, 2, 3] none).addInequality 5 [0, 0, 1] none
  for d in p.fourierMotzkinData do IO.println s!"{d}"
  IO.println s!"{p.addEquality 1 [] none}"

#eval show MetaM Unit from do
  logInfo m!"{toExpr (α := LinearCombo) { const := -3, coeffs := [1, 0, -2] }} {toExpr (α := LinearCombo) {}}"
  for s in [Constraint.trivial, .impossible, .exact (-3), ⟨some 2, none⟩, ⟨none, some (2 ^ 70)⟩] do
    logInfo m!"{toExpr s} {toTypeExpr Constraint}"
  IO.println s!"{List.nonzeroMinimum [0, 4, 2, 0, 3]} {List.nonzeroMinimum []} {List.minNatAbs [0, -4, 3, -2]}"
  IO.println s!"{List.maxNatAbs [1, -(2 ^ 70), 5]} {List.maxNatAbs []}"

-- The text of a problem names each constraint by the coefficients that it's found by, also where a program put a fact of others there.
-- (Asked by the instance as a value that comes from somewhere: where it's known, the compiler puts its code in the call's place.)
#eval show IO Unit from do
  let text ← IO.mkRef (inferInstance : ToString Omega.Problem)
  let fact (xs : List Int) (s : Constraint) : Fact :=
    { coeffs := .ofList xs, constraint := s, justification := .assumption s (.ofList xs) 0 }
  let problem (facts : List (List Int × Fact)) : Omega.Problem :=
    { constraints := .ofList (facts.map fun (xs, f) => (.ofList xs, f)) }
  let far : Constraint := { lowerBound := some 9223372036854775807, upperBound := some 9223372036854775808 }
  for p in [problem [([1, 2], fact [2, 4] { lowerBound := some 1, upperBound := none })],
      problem [([], fact [0, 1] { lowerBound := none, upperBound := some (-3) }), ([0, -1], fact [] { lowerBound := some 5, upperBound := some 5 })],
      problem [([-9223372036854775808, 1], fact [18446744073709551616] far)],
      problem ((List.range 20).map fun (n : Nat) => ([(n : Int), 1 - n], fact [n] { lowerBound := some n, upperBound := some (n * n) })),
      { problem [([1, 2], fact [2, 4] far)] with possible := false, proveFalse? := some (pure default), proveFalse?_spec := rfl }] do
    IO.println ((← text.get).toString p)

-- `omega` as a function: facts that are no hypotheses, none, one that isn't a proof, and a goal in another context.
#eval show MetaM Unit from do
  let go (facts : List Expr) (cfg : Meta.Omega.OmegaConfig := {}) : MetaM Unit := tried do
    let g ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    omega facts g.mvarId! cfg
    let e ← instantiateMVars g
    check e
    return m!"{e}"
  let lt ← mkAppM ``LT.lt #[nat 3, nat 2]
  go []
  withLocalDeclD `h lt fun h => go [h]
  withLocalDeclD `h lt fun h => go [mkConst ``trivial, h, h]
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let a ← mkAppM ``LT.lt #[x, nat 2]; let b ← mkAppM ``GT.gt #[x, nat 2]
    let c ← mkEq x (nat 2)
    withLocalDeclD `h (← mkAppM ``Or #[a, b]) fun h => withLocalDeclD `g c fun g => do
      go [h, g]; go [h, g] { splitDisjunctions := false }; go [g]
  go [nat 3]
  go [mkConst ``Nat.lt_irrefl]

-- `canon`'s keys are Lean's hashes: `f x` with an implicit argument that differs has the same.
#eval withAtoms fun as => do
  let e1 := mkApp2 (mkConst ``id [1]) (mkConst ``Nat) as[2]!
  let e2 := mkApp2 (mkConst ``id [1]) (mkApp (mkConst ``Id [0]) (mkConst ``Nat)) as[2]!
  let lam := mkLambda `z .default (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (nat 1))
  let m ← mkFreshExprMVar (mkConst ``Nat)
  m.mvarId!.assign e1
  let fixed := #[toExpr "s", nat 3, mkSort 1, mkConst ``Nat, lam, .proj ``Prod 1 (mkConst ``Nat),
    .letE `z (mkConst ``Nat) (nat 1) (mkBVar 0) false]
  let (r, s) ← (do
    let mut r := #[]
    for e in #[e1, e2, .mdata {} e1, .mdata {} (.mdata {} (nat 9)), m, mkApp (mkConst ``Nat.succ) m] ++ fixed do
      r := r.push (← Canonicalizer.canon e)
    return r).run
  logInfo m!"{r}"
  IO.println s!"{s.cache.size} {s.keyToExprs.size}"
  let (_, s) ← (fixed.forM fun e => discard <| Canonicalizer.canon e).run
  for (k, es) in s.keyToExprs.toList do IO.println s!"{k} {es.length}"
