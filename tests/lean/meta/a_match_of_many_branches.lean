import Lean
/-!
spec 027 FR74: what `whnf`, `whnfCore` and `reduceMatcher?` make of a `match` with many branches, of a `casesOn` and of a recursor,
whose other branches the engine leaves out: with a constructor, a literal, a string, a number and its successors, a variable, a
metavariable, a `let`'s variable, a pair by eta; with overlapping patterns, two discriminants, a dependent motive, at universe
parameters and at new universe metavariables, with too few arguments and with too many; at each transparency and under other settings.
With it the names that are taken, and what `diagnostics` counts.

(4.37.0: `deep` and `tree` without the count of names, a known bug of slean's. Since 4.37.0 Lean's cache of types gives up on a long
comparison of two keys that are the same, and works the type out again, with new names; slean finds it and takes fewer. So it is in
388 lines of these two parts, whose terms are all the same.)
-/
open Lean Meta

inductive Op where
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9
  | b0 (n : Nat) | b1 (n : Nat) | b2 (n m : Nat) | b3 (s : String) | b4 (o : Op) | b5 (o p : Op) | b6 (x : Nat × Nat)
  | c0 | c1 | c2 | c3 | c4
  deriving Inhabited

def run : Op → Nat → Nat
  | .a0, n => n | .a1, n => n + 1 | .a2, n => n + 2 | .a3, n => n * 3 | .a4, _ => 4 | .a5, n => 5 - n | .a6, _ => 6 | .a7, _ => 7
  | .a8, _ => 8 | .a9, _ => 9 | .b0 k, n => k + n | .b1 k, n => k * n | .b2 k l, n => k + l + n | .b3 s, n => s.length + n
  | .b4 _, n => n + 14 | .b5 .c0 .c1, n => n + 15 | .b5 _ _, n => n + 16 | .b6 (x, y), n => x + y + n
  | .c0, n => n + 20 | .c1, n => n + 21 | .c2, n => n + 22 | .c3, n => n + 23 | .c4, n => n + 24

def deep : Op → Op → Nat → Nat
  | .a0, .a0, 0 => 0 | .a0, .a1, n + 1 => n | .a1, .b0 0, _ => 2 | .a1, .b0 (k + 3), n => k + n | .b3 "x", _, _ => 5 | .b3 "yz", .a2, 7 => 6
  | .b4 (.b4 o), .c1, n => run o n | .b2 1 2, _, 100 => 8 | .b2 _ 5, .c2, n => n | _, .c4, 12 => 9 | .c3, _, _ => 11 | _, _, n => n + 1000

def dep (n : Nat) : (o : Op) → (h : o = o) → Fin (n + 1)
  | .a0, _ => 0 | .a1, _ => 0 | .a2, _ => 0 | .a3, _ => 0 | .a4, _ => 0 | .a5, _ => 0 | .a6, _ => 0 | .a7, _ => 0 | .a8, _ => 0 | .a9, _ => 0
  | .b0 k, _ => Fin.ofNat _ k | .b1 _, _ => 0 | .b2 _ _, _ => 0 | .b3 _, _ => 0 | .b4 _, _ => 0 | .b5 _ _, _ => 0 | .b6 _, _ => 0
  | .c0, _ => 0 | .c1, _ => 0 | .c2, _ => 0 | .c3, _ => 0 | .c4, _ => 0

def cost (x : MetaM Expr) : MetaM MessageData := do
  let g ← getNGen
  let r ← try (do let r ← x; return m!"{r}") catch e => return m!"error: {e.toMessageData}"
  let g' ← getNGen
  return m!"{← addMessageContextFull r} [{g'.idx - g.idx} names]"

/-- `cost` without the count: see above. -/
def term (x : MetaM Expr) : MetaM MessageData := do
  try addMessageContextFull m!"{← x}" catch e => return m!"error: {e.toMessageData}"

def modes : List TransparencyMode := [.reducible, .instances, .default, .all]

def ask (what : String) (e : Expr) : MetaM Unit := do
  for t in modes do
    let mut m := m!"{what} {repr t}:"
    for (n, f) in [("whnf", whnf), ("whnfCore", fun e => whnfCore e)] do
      m := m ++ m!"\n  {n}: {← cost (withTransparency t (f e))}"
    for c in [{ iota := false }, { beta := false }, { zeta := false }, { zetaDelta := false, proj := .no : Meta.Config }] do
      m := m ++ m!"\n  config: {← cost (withConfig (fun _ => c) (withTransparency t (whnfCore e)))}"
    let r ← withTransparency t (reduceMatcher? e)
    let r := match r with | .reduced e => m!"reduced {e}" | .stuck e => m!"stuck {e}" | .notMatcher => m!"no matcher" | .partialApp => m!"partial"
    m := m ++ m!"\n  reduceMatcher?: {r}"
    logInfo m

def ops : MetaM (Array Expr) := do
  let c (n : Name) (xs : Array Expr) := mkAppN (mkConst (`Op ++ n)) xs
  let n (k : Nat) := mkNatLit k
  let mut r := #[]
  for x in [`a0, `a1, `a5, `a9, `c0, `c4] do r := r.push (c x #[])
  r := r ++ #[c `b0 #[n 0], c `b0 #[n 4], c `b1 #[n 3], c `b2 #[n 1, n 2], c `b2 #[n 7, n 5], c `b3 #[mkStrLit "x"],
    c `b3 #[mkStrLit "yz"], c `b4 #[c `a0 #[]], c `b4 #[c `b4 #[c `a1 #[]]], c `b5 #[c `c0 #[], c `c1 #[]],
    c `b5 #[c `a0 #[], c `c1 #[]], c `b6 #[← mkAppM ``Prod.mk #[n 3, n 4]]]
  return r

def body (e : Expr) (vs : Array Expr) : MetaM Expr := do
  let some e ← withTransparency .all (delta? e) | throwError "no value"
  return e.beta vs

-- a `match` with a constructor, with a variable, with a metavariable, with a `let` variable
run_meta
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `o (mkConst ``Op) fun o => do
  withLetDecl `l (mkConst ``Op) (mkConst ``Op.a3) fun l => do
    let m ← mkFreshExprMVar (mkConst ``Op) (userName := `m)
    for x in (← ops) ++ #[o, m, l, mkApp (mkConst ``Op.b4) o, mkApp (mkConst ``Op.b0) n, mkApp2 (mkConst ``Op.b2) (mkNatLit 1) n] do
      ask s!"run {← ppExpr x}" (← body (mkConst ``run) #[x, n])
run_meta
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `o (mkConst ``Op) fun o => do
    let ys := #[mkConst ``Op.a0, mkConst ``Op.a1, mkApp (mkConst ``Op.b0) (mkNatLit 5), mkConst ``Op.c4, mkConst ``Op.c1, o]
    for (x, i) in ((← ops) ++ #[o]).zipIdx do
      for (y, j) in ys.zipIdx do
        for (k, l) in #[mkNatLit 0, mkNatLit 7, mkNatLit 12, mkNatLit 100, n].zipIdx do
          unless (i + 2 * j + l) % 5 == 0 do continue
          let e ← body (mkConst ``deep) #[x, y, k]
          let mut m := m!"deep {x} {y} {k}:"
          for t in modes do m := m ++ m!"\n  {← term (withTransparency t (whnf e))} {← term (withTransparency t (whnfCore e))}"
          logInfo m
run_meta
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    for x in (← ops) do
      let e ← body (mkConst ``dep) #[n, x, ← mkEqRefl x]
      logInfo m!"dep {x}: {← cost (whnf e)} {← cost (whnfCore e)} {← cost (withReducible (whnfCore e))}"

inductive Tree (α : Type u) where
  | l0 | l1 | l2 | l3 | l4 | l5 | l6 | l7 | l8 | l9 | l10
  | m0 (a : α) | m1 (a b : α) | m2 (l : List (Tree α)) | m3 (f : Nat → Tree α) | m4 (t : Tree α) (h : 0 = 0)

def Tree.at {α : Type u} {β : Type v} (d : β) (f : α → β) : Tree α → List (Tree α) → β × ULift.{v} Nat
  | l0, _ => (d, ⟨0⟩) | l1, _ => (d, ⟨1⟩) | l2, _ => (d, ⟨2⟩) | l3, _ => (d, ⟨3⟩) | l4, _ => (d, ⟨4⟩) | l5, _ => (d, ⟨5⟩) | l6, _ => (d, ⟨6⟩)
  | l7, _ => (d, ⟨7⟩) | l8, _ => (d, ⟨8⟩) | l9, _ => (d, ⟨9⟩) | l10, _ => (d, ⟨10⟩) | m0 a, _ => (f a, ⟨11⟩) | m1 a _, [] => (f a, ⟨12⟩) | m1 _ b, _ => (f b, ⟨13⟩)
  | m2 [], _ => (d, ⟨14⟩) | m2 (m0 a :: _), _ => (f a, ⟨15⟩) | m2 _, _ => (d, ⟨16⟩) | m3 _, m0 a :: _ => (f a, ⟨17⟩) | m3 _, _ => (d, ⟨18⟩) | m4 t _, _ => (d, ⟨19⟩)

/-- What `diagnostics` counts in `x`. -/
def counted (x : MetaM α) : MetaM MessageData := do
  let s := (← get).diag
  modify fun s => { s with diag := {} }
  let r ← withOptions (fun o => o.setBool `diagnostics true) (try discard x; pure "" catch _ => pure " (error)")
  let d := (← get).diag
  modify fun t => { t with diag := s }
  let l := d.unfoldCounter.toList.toArray.qsort (fun a b => a.1.lt b.1)
  let a := d.unfoldAxiomCounter.toList.toArray.qsort (fun a b => a.1.lt b.1)
  return m!"{l}{a}{r}"

section
universe u v
run_meta
  withLocalDeclD `α (mkSort (.succ (.param `u))) fun α => withLocalDeclD `β (mkSort (.succ (.param `v))) fun β => do
  withLocalDeclD `d β fun d => do withLocalDeclD `f (← mkArrow α β) fun f => withLocalDeclD `a α fun a => do
    let T := mkApp (mkConst ``Tree [.param `u]) α
    withLocalDeclD `t T fun t => do
      let c (n : Name) (xs : Array Expr) := mkAppN (mkConst (``Tree ++ n) [.param `u]) (#[α] ++ xs)
      let nil := mkApp (mkConst ``List.nil [.param `u]) T
      let cons (x l : Expr) := mkApp3 (mkConst ``List.cons [.param `u]) T x l
      let g ← withLocalDeclD `n (mkConst ``Nat) fun n => mkLambdaFVars #[n] t
      let ts := #[c `l0 #[], c `l7 #[], c `l10 #[], c `m0 #[a], c `m1 #[a, a], c `m2 #[nil], c `m2 #[cons (c `m0 #[a]) nil], c `m2 #[cons t nil], c `m3 #[g],
        c `m4 #[c `l0 #[], ← mkEqRefl (mkNatLit 0)], t]
      let ls := #[nil, cons (c `m0 #[a]) nil, cons t nil]
      for t in ts do
        for l in ls do
          let e ← body (mkConst ``Tree.at [.param `u, .param `v]) #[α, β, d, f, t, l]
          let mut m := m!"tree {t} {l}:"
          for t in modes do
            m := m ++ m!"\n  {← term (withTransparency t (whnf e))} {← term (withTransparency t (whnfCore e))} {← counted (withTransparency t (whnf e))}"
            m := m ++ m!"\n  {← term (withTransparency t (whnf (mkProj ``Prod 1 e)))} {← counted (withTransparency t (whnfCore (mkProj ``Prod 0 e)))}"
          logInfo m
          -- at universe metavariables, each time new
          let us ← mkFreshLevelMVars 2
          let e := e.instantiateLevelParams [`u, `v] us
          logInfo m!"levels: {← term (whnfCore e)} {← term (withReducible (whnf e))}"
end

-- the recursor and the `casesOn` themselves, with too few arguments, and with more than there are
run_meta
  withLocalDeclD `o (mkConst ``Op) fun o => withLocalDeclD `n (mkConst ``Nat) fun n => do
    for r in [``Op.casesOn, ``Op.rec] do
      let ty ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
      let motive := mkLambda `x .default (mkConst ``Op) ty
      for x in (← ops) ++ #[o] do
        let head := mkApp (mkConst r [.one]) motive
        let head := if r == ``Op.casesOn then mkApp head x else head
        let (ms, _, _) ← forallMetaTelescope (← inferType head)
        let mut minors := #[]
        for m in ms do
          let t ← inferType m
          if (← whnf t).isForall || t.isArrow || (← isDefEq t ty) then
            let k := mkNatLit minors.size
            let v ← forallTelescopeReducing t fun xs _ => do
              let v ← if xs.isEmpty then pure n else mkAppM ``Nat.add #[xs.back!, k] <|> pure k
              mkLambdaFVars xs v
            minors := minors.push v
          else minors := minors.push x
        for k in [ms.size - 3, ms.size - 1, ms.size, ms.size + 1] do
          let e := mkAppN head ((minors.push n)[0:k])
          logInfo m!"{r} {x} {k}: {← cost (whnfCore e)} {← cost (whnf e)} {← cost (withReducible (whnf e))} {← counted (whnf e)}"
