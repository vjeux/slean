import Lean
/-!
spec 027 FR27: random programs run `simp` with a `pre`, a `post`, a `dpre`, a `dpost` or a discharger of their own, or with simprocs, which
read the `Simp.State`, change it, empty it, and run `simp` and `dsimp` themselves, under `simp`'s settings. 40 have methods of their own; 40
have simprocs, and theorems with variables that only a hypothesis has, so that the state's entries name metavariables. A line says how
many things such code did, and has a hash of all that it found there: every entry of the three caches, the theorems used, the steps, and how
many names had been taken by then. `detail` shows it all.
-/
open Lean Meta Simp
set_option Elab.async false
set_option maxRecDepth 4000
def detail := false
axiom f : Nat → Nat
axiom g : Nat → Nat
axiom h : Nat → Nat → Nat
axiom P : Nat → Prop
axiom Q : Nat → Prop
axiom f_eq (n : Nat) : f n = n
axiom g_eq (n : Nat) (_ : P n) : g n = n
axiom h_comm (a b : Nat) : h a b = h b a
axiom h_g (a b : Nat) (_ : Q (h a b)) : h (g a) b = g b
axiom P_g (n : Nat) (_ : Q (f n)) : P (g n) = Q n
axiom f_by (n m : Nat) (_ : P (h n (f m))) : f n = n
axiom g_by (n m : Nat) (_ : g (f m) = h m n) (_ : Q (f m)) : g n = n
axiom h_by (n m k : Nat) (_ : P (f k)) (_ : Q (h k (g n))) : h n m = n
noncomputable def k (n : Nat) : Nat := h (f n) n
@[congr] axiom Q_congr {a b : Nat} (_ : a = b) : Q a = Q b

abbrev R := IO.Ref UInt64
def below (r : R) (n : Nat) : IO Nat := do
  let mut x ← r.get
  x := x ^^^ (x <<< 13); x := x ^^^ (x >>> 7); x := x ^^^ (x <<< 17)
  r.set x
  return (x >>> 11).toNat % n
def c (n : Name) (as : Array Expr) := mkAppN (mkConst n) as
mutual
partial def nat (r : R) (xs : Array Expr) (b d : Nat) : IO Expr := do
  if d == 0 || (← below r 5) == 0 then
    if b > 0 && (← below r 2) == 0 then return .bvar (← below r b)
    if xs.size > 0 && (← below r 4) != 0 then return xs[(← below r xs.size)]!
    return mkNatLit (← below r 3)
  match ← below r 8 with
  | 0 | 1 => return c ``f #[← nat r xs b (d-1)]
  | 2 | 3 => return c ``g #[← nat r xs b (d-1)]
  | 4 | 5 => return c ``h #[← nat r xs b (d-1), ← nat r xs b (d-1)]
  | 6 => return c ``k #[← nat r xs b (d-1)]
  | _ => return mkNatAdd (← nat r xs b (d-1)) (← nat r xs b (d-1))
partial def prop (r : R) (xs : Array Expr) (b d : Nat) : IO Expr := do
  if d == 0 then return c ``P #[← nat r xs b 1]
  match ← below r 10 with
  | 0 | 1 => return c ``P #[← nat r xs b d]
  | 2 => return c ``Q #[← nat r xs b d]
  | 3 | 4 => return c ``And #[← prop r xs b (d-1), ← prop r xs b (d-1)]
  | 5 => return mkNot (← prop r xs b (d-1))
  | 6 => return mkNatEq (← nat r xs b d) (← nat r xs b d)
  | 7 => return mkForall `n .default (mkConst ``Nat) (← prop r xs (b+1) (d-1))
  | 8 => return mkForall `h .default (← prop r xs b (d-1)) ((← prop r xs b (d-1)).liftLooseBVars 0 1)
  | _ => return mkApp3 (mkConst ``Eq [1]) (mkForall `n .default (mkConst ``Nat) (mkConst ``Nat)) (mkLambda `x .default (mkConst ``Nat) (← nat r xs (b+1) d)) (mkLambda `y .default (mkConst ``Nat) (← nat r xs (b+1) d))
end
/-- `s` without the numbers of variables that have left the local context. -/
def bare' (what : String) (s : String) : String := match s.splitOn what with
  | [] => s
  | s :: rest => rest.foldl (init := s) fun a b => a ++ "x" ++ (b.dropWhile Char.isDigit).toString
def bare (s : String) : String := bare' "?m." (bare' "_mvar." (bare' "_fvar." s))
/-- (Two metavariables can have one name.) -/
def pp (e : Expr) : MetaM String := return (bare (toString (← ppExpr e)).trimAscii.toString).replace "✝" ""
def sorted (a : Array String) := a.qsort (· < ·)
def shown (s : Simp.State) : MetaM String := do
  let answers ← s.cache.toList.toArray.mapM fun (k, r) => return s!"{← pp k} ↦ {← pp r.expr}{if r.proof?.isSome then " by" else ""}{if r.cache then "" else " no"}"
  let dsimps ← s.dsimpCache.toArray.mapM fun (k, r) => return s!"{← pp k.val} ↦ {← pp r}"
  let congrs ← s.congrCache.toArray.mapM fun (k, r) => return s!"{← pp k}{r.isSome}"
  let used := s.usedTheorems.toArray.map (fun o => if o matches .fvar _ then "hyp" else toString o.key)
  let all := s!"used {used}; cache {sorted answers}; dsimp {sorted dsimps}; congr {sorted congrs}"
  return s!"{s.numSteps} steps; {all}; {(← getNGen).idx} names"
/-- The variables of type `Nat` in the local context. -/
def vars : MetaM (Array Expr) := do
  let mut xs := #[]
  for d in ← getLCtx do unless d.isImplementationDetail do if d.type.isConstOf ``Nat then xs := xs.push d.toExpr
  return xs
/-- Something at random. -/
partial def act (mvars : Bool) (r : R) (said : IO.Ref (Array String)) (left : IO.Ref Nat) (at_ : String) (e : Expr) : SimpM Unit := do
  if (← left.get) == 0 then return
  if (← below r 3) != 0 then return
  left.modify (· - 1)
  let xs ← vars
  let some' : SimpM Expr := do
    if mvars && (← below r 2) == 0 then
      let mut t := e
      for _ in [0:← below r 3] do if t.isApp && !t.appArg!.hasLooseBVars then t := t.appArg!
      if ← isTypeCorrect t then return t
    if (← below r 2) == 0 then nat r xs 0 2 else prop r xs 0 2
  let before ← shown (← get)
  let what ← match ← below r 16 with
    | 0 | 1 | 2 => pure "nothing"
    | 3 | 4 => do let t ← some'; let x ← Simp.simp t; pure s!"simp {← pp t}: {← pp x.expr}"
    | 5 => do let t ← some'; let x ← Simp.dsimp t; pure s!"dsimp {← pp t}: {← pp x}"
    | 6 => do let t ← some'; let x ← withPreservedCache (Simp.simp t); pure s!"preserved {← pp t}: {← pp x.expr}"
    | 7 => do let t ← some'; let x ← Simp.withFreshCache (Simp.simp t); pure s!"fresh {← pp t}: {← pp x.expr}"
    | 8 => do
      let (t, u) ← if (← below r 2) == 0 then pure (← nat r xs 0 1, ← nat r xs 0 1) else pure (← prop r xs 0 1, ← prop r xs 0 1)
      modify fun s => { s with cache := s.cache.insert t { expr := u } }
      pure s!"put {← pp t}: {← pp u}"
    | 9 => do let t ← nat r xs 0 1; let u ← nat r xs 0 1; modify fun s => { s with dsimpCache := s.dsimpCache.insert ⟨t⟩ u }; pure s!"put in dsimp's {← pp t}: {← pp u}"
    | 10 => do modify fun s => { s with cache := {} }; pure "no cache"
    | 11 => do modify fun s => { s with usedTheorems := {} }; pure "no theorems"
    | 12 => do modify fun s => { s with congrCache := {}, dsimpCache := {} }; pure "no congr, no dsimp's"
    | 13 => do let n ← below r 9; modify fun s => { s with numSteps := s.numSteps + n }; pure s!"{n} steps"
    | 14 => do
      let s ← get
      try
        let t ← some'
        discard <| Simp.simp t
        if (← below r 2) == 0 then throwError "no"
        pure "tried, kept"
      catch _ =>
        if (← below r 2) == 0 then do
          set s
          pure "tried, put back"
        else pure "tried"
    | _ => do modify fun s => { s with usedTheorems := s.usedTheorems.insert (.decl ``Nat.add_comm) }; pure "one more theorem"
  let after ← shown (← get)
  let at_ := s!"{at_} {← pp e}"
  said.modify (·.push s!"{at_}: {before} | {what} | {after}")
/-- `e`'s kind of term at random, for an answer. -/
def other (r : R) (e : Expr) : SimpM Expr := do
  let xs ← vars
  if (← inferType e).isProp then prop r xs 0 1 else if (← inferType e).isConstOf ``Nat then nat r xs 0 1 else return e
def one (mvars : Bool) (seed : Nat) : MetaM Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed * 7919 + 12345))
  for _ in [0:5] do discard <| below r 2
  let left ← IO.mkRef 25
  let said ← IO.mkRef #[]
  let bit : IO Bool := return (← below r 2) == 0
  let rare : IO Bool := return (← below r 6) == 0
  withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b => do
    let e ← prop r #[a, b] 0 4
    let mut thms : SimpTheorems := {}
    for n in [``f_eq, ``g_eq, ``h_comm, ``h_g, ``P_g] do if (← below r 4) != 0 then thms ← thms.addConst n
    if mvars then for n in [``f_by, ``g_by, ``h_by] do if (← below r 3) != 0 then thms ← thms.addConst n
    if ← bit then thms := thms.addDeclToUnfoldCore ``k
    let cfg : Simp.Config := { contextual := ← rare, memoize := !(← rare), singlePass := ← rare, dsimp := !(← rare), maxSteps := if ← rare then 40 else 400, maxDischargeDepth := ← below r 4, decide := ← rare, zetaDelta := ← rare }
    let congrs ← getSimpCongrTheorems
    let ctx ← Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := if ← bit then congrs else {})
    let base := Simp.mkDefaultMethodsCore #[]
    let mut m := base
    let answer (old : Simproc) (at_ : String) : Simproc := fun e => do
      act mvars r said left at_ e
      if (← left.get) > 0 && (← below r 25) == 0 then
        let x : Result := { expr := ← other r e, proof? := none, cache := (← below r 4) != 0 }
        match ← below r 3 with
        | 0 => return .done x
        | 1 => return .visit x
        | _ => return .continue x
      old e
    if mvars then
      -- simprocs for some of the functions, and `simp`'s own methods
      let mut procs : Simprocs := {}
      for (n, k) in [(``f, 1), (``g, 1), (``h, 2), (``P, 1), (``Q, 1), (``Not, 1)] do
        for post in [false, true] do
          if ← rare then
            procs := procs.addCore (#[.const n k] ++ Array.replicate k .star) (.str (.str .anonymous s!"{n}") s!"{post}") post (.inl (answer (fun _ => return .continue) s!"{if post then "post" else "pre"} simproc"))
      m := Simp.mkDefaultMethodsCore #[procs]
    else if ← bit then m := { m with pre := answer base.pre "pre" }
    if !mvars && (← bit) then m := { m with post := answer base.post "post" }
    if !mvars && (← bit) then m := { m with dpre := fun e => do act mvars r said left "dpre" e; base.dpre e }
    if !mvars && (← bit) then m := { m with dpost := fun e => do act mvars r said left "dpost" e; base.dpost e }
    if !mvars && (← bit) then
      m := { m with
        wellBehavedDischarge := ← bit
        discharge? := fun e => do
          act mvars r said left "discharge" e
          match ← below r 4 with
          | 0 => return some (← mkSorry e true)
          | 1 => return none
          | 2 =>
            let x ← Simp.simp e
            if ← bit then return some (← mkSorry e true) else if x.expr.isTrue then return some (← mkSorry e true) else return none
          | _ => base.discharge? e }
    said.modify (·.push (← pp e))
    modifyThe Core.State fun s => { s with ngen := { namePrefix := .num `_seed seed, idx := 1 } }
    let mut s : Simp.State := {}
    -- the second call begins with the first one's state
    for _ in [0:2] do
      try
        let (x, s') ← Simp.mainCore e ctx s m
        s := s'
        let after ← shown s
        let x := s!"{← pp x.expr}{if x.proof?.isSome then " by a proof" else ""}"
        said.modify (·.push s!"{x}; after it: {after}")
      catch e =>
        let e ← e.toMessageData.toString
        said.modify (·.push s!"throws {e.take 60}")
    let said ← said.get
    let what := if mvars then "simprocs" else "methods"
    if detail then IO.println s!"== {what} {seed}"; for l in said do IO.println s!"  {l}"
    else IO.println s!"{what} {seed}: {said.size} {said.map String.hash |>.foldl mixHash 7}"

run_meta for seed in [0:40] do one false seed
run_meta for seed in [0:40] do one true seed
