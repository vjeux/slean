import Lean
open Lean Meta Elab
/-!
spec 023 FR100: library statements with metadata around some of their subterms, and with redexes in place of some applications, both
chosen by a hash: `inferType`, `whnf`, beta reduction, `isDefEq`, `simp`, `dsimp` and `simp only` answer as Lean's do. `ANN_K` of `ANN_N`
slices of the library, `ANN_SEED` for other places.
-/
def md (k : Nat) : MData := KVMap.empty.insert `tag (.ofNat k)

/-- `e` with metadata around about one of `rate` subterms (no types of binders, no arguments that are types or instances' names). -/
partial def annotate (seed rate : UInt64) (e : Expr) : StateM UInt64 Expr := do
  let wrap (e : Expr) : StateM UInt64 Expr := do
    let s ← get
    let s := mixHash (s * 6364136223846793005 + 1442695040888963407) seed
    set s
    return if (s >>> 33) % rate == 0 then .mdata (md ((s >>> 40) % 3).toNat) e else e
  match e with
  | .app f a => wrap (.app (← annotate seed rate f) (← annotate seed rate a))
  | .lam n t b bi => wrap (.lam n (← annotate seed rate t) (← annotate seed rate b) bi)
  | .forallE n t b bi => wrap (.forallE n (← annotate seed rate t) (← annotate seed rate b) bi)
  | .letE n t v b nd => wrap (.letE n (← annotate seed rate t) (← annotate seed rate v) (← annotate seed rate b) nd)
  | .proj s i b => wrap (.proj s i (← annotate seed rate b))
  | .mdata d b => return .mdata d (← annotate seed rate b)
  | e => wrap e

/-- A redex in place of some applications of variables and constants: `(fun x => f x) a` for `f a`. -/
partial def expand (seed rate : UInt64) (e : Expr) : StateM UInt64 Expr := do
  match e with
  | .app f a =>
    let f ← expand seed rate f
    let a ← expand seed rate a
    let s := mixHash ((← get) * 6364136223846793005 + 1442695040888963407) (seed + 77)
    set s
    return if (s >>> 33) % rate == 0 && !f.hasLooseBVars then .app (.lam `y (.sort 0) (.app f (.bvar 0)) .default) a else .app f a
  | .lam n t b bi => return .lam n t (← expand seed rate b) bi
  | .forallE n t b bi => return .forallE n (← expand seed rate t) (← expand seed rate b) bi
  | e => return e

/-- The binder types of [`expand`]'s functions, made right. -/
def fixTypes (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    match e with
    | .app (.lam `y (.sort 0) b bi) a => return .continue (some (.app (.lam `y (← inferType a) b bi) a))
    | _ => return .continue)

def shw (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  let e := e.replace fun | .mvar _ => some (.const `mvar []) | .fvar _ => some (.const `fvar []) | _ => none
  return toString (e.replaceLevel fun | .mvar _ => some .zero | _ => none).hash

def guarded (what : String) (x : MetaM String) : MetaM String := do
  try return s!"{what} {← withCurrHeartbeats (withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) x)}"
  catch ex =>
    let m ← ex.toMessageData.toString
    return s!"{what} throws {if ex.isRuntime then "(runtime)" else (m.replace "\n" " ").take 60 |>.toString}"

def one (name : Name) (seed : UInt64) (simpThms : SimpTheorems) (simprocs : Simprocs) : MetaM Unit := do
  let some ci := (← getEnv).find? name | return
  forallTelescope ci.type fun _ t => do
    let (t1, _) := (expand seed 9 t).run (name.hash + seed)
    let t1 ← fixTypes t1
    let (t2, _) := (annotate seed 7 t1).run (name.hash + seed)
    if t2 == t then return
    let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[simpThms]) (congrTheorems := (← getSimpCongrTheorems))
    let mut out := #[]
    out := out.push <| ← guarded "infer" do shw (← inferType t2)
    out := out.push <| ← guarded "whnfR" do shw (← whnfR t2)
    out := out.push <| ← guarded "whnf" do shw (← whnf t2)
    out := out.push <| ← guarded "beta" do shw (← Core.betaReduce t2)
    out := out.push <| ← guarded "defeq" do return toString (← withReducible <| isDefEq t2 t)
    out := out.push <| ← guarded "simp" do
      let (r, _) ← simp t2 ctx (simprocs := #[simprocs])
      let p ← match r.proof? with | some p => shw p | none => pure "none"
      return s!"{← shw r.expr} {p}"
    out := out.push <| ← guarded "dsimp" do
      let (r, _) ← dsimp t2 ctx (simprocs := #[simprocs])
      shw r
    out := out.push <| ← guarded "simp only" do
      let (r, _) ← simp t2 (← Simp.mkContext (config := {}) (simpTheorems := #[← [``eq_self, ``iff_self].foldlM (fun s n => s.addConst n) ({} : SimpTheorems)]) (congrTheorems := (← getSimpCongrTheorems)))
      let p ← match r.proof? with | some p => shw p | none => pure "none"
      return s!"{← shw r.expr} {p}"
    IO.println s!"{name}: {"; ".intercalate out.toList}"

#eval show MetaM Unit from do
  let k := ((← IO.getEnv "ANN_K").getD "0").toNat!
  let n := ((← IO.getEnv "ANN_N").getD "400").toNat!
  let seed := ((← IO.getEnv "ANN_SEED").getD "1").toNat!
  let env ← getEnv
  let mut names := #[]
  for (c, i) in env.constants.map₁.toList do
    if i matches .thmInfo _ then
      if !c.isInternalDetail && !i.type.hasSorry && !i.isUnsafe && i.type.approxDepth < 40 then
        if c.hash.toUSize % USize.ofNat n == USize.ofNat (k % n) then names := names.push c
  names := names.qsort Name.lt
  let thms ← getSimpTheorems
  let procs ← Simp.getSimprocs
  for c in names do
    try one c (UInt64.ofNat seed) thms procs catch ex => IO.println s!"{c}: whole {(← ex.toMessageData.toString).take 80}"
