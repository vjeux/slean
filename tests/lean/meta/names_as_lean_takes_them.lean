import Lean
/-!
spec 027 FR70: how many names a step takes from the generator, the first time and once Lean's caches know what the step asked: a
binder takes one each time it's opened, and what is worked out anew opens its binders again. The names after it start there, and
what goes by a name's hash goes with it: the order of a map of terms, the first of two hypotheses that both fit. And after each
tactic, how far the metavariables' own numbers went (`?m.5`, `?u.5` in a message), and what is in the caches for the terms of the
local context that takes names to work out.
-/
open Lean Meta Elab Tactic
set_option Elab.async false
set_option linter.all false

/-- The map of a cache, which is private. -/
elab "map_of " c:term:max : term => do
  let c ← Term.elabTerm c none
  Term.synthesizeSyntheticMVarsNoPostponing
  mkAppM (mkPrivateNameCore `Lean.Data.BudgetedCache ``Lean.BudgetedCache |>.str "map") #[← instantiateMVars c]

/-- What Meta's caches have that takes names to work out, for terms without metavariables whose variables are the local context's:
the types of ∀, fun and let and of what's applied to one, normal forms, and what the arguments of a function that isn't a constant
are. How many entries of each kind, and a hash of them all. -/
def cached : MetaM String := do
  let lctx ← getLCtx
  let ok (e : Expr) : Bool := !e.hasMVar && !(e.hasAnyFVar fun x => !lctx.contains x)
  let c := (← get).cache
  let names := lctx.decls.toList.filterMap id |>.map (·.fvarId)
  -- (a variable by its place in the context: the test's own have other numbers from release to release)
  let shown (e : Expr) : String := toString (e.replace fun
    | .fvar x => some (.bvar (1000 + names.findIdx (· == x)))
    | _ => none)
  let types := (map_of c.inferType).toList.filter (fun (k, _) => ok k.expr && (k.expr.getAppFn.isBinding || k.expr.getAppFn.isLet)) |>.map fun (k, v) => s!"{k.configKey} {shown k.expr} {shown v}"
  let whnfs := c.whnf.toList.filter (ok ·.1.expr) |>.map fun (k, v) => s!"{k.configKey} {shown k.expr} {shown v}"
  let infos := c.funInfo.toList.filter (fun (k, _) => ok k.expr && !k.expr.isConst) |>.map fun (k, v) =>
    s!"{k.configKey} {shown k.expr} {k.nargs?} {v.paramInfo.map fun p => (p.binderInfo.isInstImplicit, p.isProp, p.backDeps)}"
  let sum (l : List String) := (l.toArray.qsort (· < ·)).foldl (fun h s => mixHash h s.hash) 7
  return s!"{types.length} types, {whnfs.length} normal forms, {infos.length} functions, {sum types % 10000} {sum whnfs % 10000} {
    sum infos % 10000}"

/-- How many names `k` takes. -/
def names (k : MetaM α) : MetaM String := do
  let before := (← getNGen).idx
  let ok ← try discard k; pure "" catch _ => pure " (throws)"
  return s!"{(← getNGen).idx - before}{ok}"

/-- With the caches empty, then twice more. -/
def thrice (what : String) (k : MetaM α) : MetaM Unit := do
  modifyThe Meta.State fun s => { s with cache := {} }
  let counts := [← names k, ← names k, ← names k]
  IO.println s!"{what}: {", ".intercalate counts}"

/-- The same of a tactic, whose goals are put back each time. -/
elab "counted " what:str t:tacticSeq : tactic => do
  let s ← saveState
  let mut caches : Meta.Cache := {}
  let mut counts := []
  let mut numbers := ""
  let mut has := ""
  for _ in [0:3] do
    modifyThe Meta.State fun s => { s with cache := caches }
    let (before, mctx) := ((← getNGen).idx, ← getMCtx)
    let (ok, now) ← withMainContext do
      let ok ← try evalTactic t; pure "" catch _ => pure " (throws)"
      let now ← cached
      return (ok, now)
    has := now
    counts := s!"{(← getNGen).idx - before}{ok}" :: counts
    let after ← getMCtx
    numbers := s!"?m +{after.mvarCounter - mctx.mvarCounter}, ?u +{after.lmvarCounter - mctx.lmvarCounter}"
    caches := (← getThe Meta.State).cache
    s.restore
  IO.println s!"{what.getString}: {", ".intercalate counts.reverse}; {numbers}\n  {has}"
  evalTactic (← `(tactic| all_goals sorry))

/-! ## Under binders -/

class Top' (α : Type) where
  top : α
class Bot' (α : Type) where
  bot : α
def IsBot' {α : Type} [LE α] (x : α) : Prop := ∀ y, x ≤ y
theorem isBot'_zero (x : Nat) : IsBot' x ↔ x = 0 := ⟨fun h => Nat.le_zero.1 (h 0), fun h y => h ▸ Nat.zero_le y⟩
inductive Both (p q : Nat → Prop) : Prop where
  | intro (h : ∀ n, p n) (k : ∀ n, q n) : Both p q

example (p : Nat → Prop) : ∀ x : Nat, IsBot' x → True → p x := by counted "simp under a hypothesis" simp only [isBot'_zero, true_imp_iff]
example (p : Nat → Prop) : ∀ x y : Nat, x = y → (∀ z, z = x → p z) → p y := by counted "simp +contextual" simp +contextual
example (p q : Nat → Prop) (h : ∀ x, p x = q x) : (∀ x, p x) = (∀ y, q y) := by counted "simp, a ∀ on each side" simp only [h]
example (f : Nat → Nat) (h : ∀ x, f x = x) : (fun x => f (f x)) = (fun y => y) := by counted "simp under a fun" simp only [h]
example (f : Nat → Nat) (h : ∀ x, f x = x) : (fun x => f x) = (fun y => f y) := by counted "rfl under a fun" rfl
example : (∀ x : Nat, ∀ h : x = x, h = h) ↔ True := by counted "simp, a proof about a proof" simp
example (s : List Nat) : (s.map fun x => x + 0) = s := by counted "simp [List.map]" simp
example (a b : Nat) (h : a = b) : (if a = b then 1 else 2) = 1 := by counted "simp, a congruence theorem" simp [h]
example (a b : Nat) : a + b = b + a ∧ a * b = b * a := by counted "simp, two rewrites" simp [Nat.add_comm, Nat.mul_comm]

/-! ## A match, a recursor -/

def f (n : Nat) : Option (Nat × Nat) → Nat
  | some (a, b) => a + b + n
  | none => n
example (a b n : Nat) : f n (some (a, b)) = a + b + n := by counted "simp [f]" simp [f]
example (a b n : Nat) : f n (some (a, b)) = a + b + n := by counted "rfl through a match" rfl
example (a b n : Nat) : f n (some (a, b)) = a + b + n := by counted "unfold" unfold f
example (l : List Nat) : (0 :: l).length = l.length + 1 := by counted "rfl through a recursor" rfl
example (l : List Nat) : (0 :: l).length = l.length + 1 := by counted "simp [List.length]" simp only [List.length]

/-! ## Instances -/

class Good (α : Type) where
  out : α → Prop
instance : Good Nat := ⟨fun _ => True⟩
instance [Good α] [Good β] : Good (α × β) := ⟨fun x => Good.out x.1 ∧ Good.out x.2⟩
instance [Good α] : Good (List α) := ⟨fun l => ∀ x ∈ l, Good.out x⟩
run_meta
  let nat := mkConst ``Nat
  let good (t : Expr) := mkApp (mkConst ``Good) t
  let pair ← mkAppM ``Prod #[nat, ← mkAppM ``List #[nat]]
  thrice "synthInstance" (synthInstance (good pair))
  thrice "synthInstance, none" (synthInstance (good (mkConst ``Bool)))
  thrice "synthInstance under a binder" (withLocalDeclD `α (mkSort 1) fun α =>
    withLocalDecl `inst .instImplicit (good α) fun _ => do synthInstance (good (← mkAppM ``Prod #[α, α])))
  thrice "a goal with a metavariable" (do synthInstance (good (← mkFreshExprMVar (mkSort 1))))

/-! ## Questions of Meta's, each on closed terms, on open ones and on ones with metavariables -/

run_meta
  let nat := mkConst ``Nat
  let one {α : Type} (what : String) (k : Expr → MetaM α) : MetaM Unit := do
    let idf := mkLambda `x .default nat (mkBVar 0)
    let big := mkLambda `x .default nat (mkLambda `y .default nat (← mkAppM ``Nat.add #[mkRawNatLit 1, mkRawNatLit 2]))
    let all := mkForall `x .default nat (mkForall `h .default (mkApp3 (mkConst ``Eq [1]) nat (mkBVar 0) (mkBVar 0)) (mkConst ``True))
    thrice s!"{what}, fun x => x" (k idf)
    thrice s!"{what}, two binders" (k big)
    thrice s!"{what}, a ∀" (k all)
    thrice s!"{what}, a ∀ with a variable" (withLocalDeclD `z nat fun z => do
      k (mkForall `x .default nat (← mkEq z (mkBVar 0))))
    thrice s!"{what}, a fun with a metavariable" (do k (mkLambda `x .default nat (← mkFreshExprMVar nat)))
    thrice s!"{what}, an application" (k (mkApp idf (mkRawNatLit 3)))
  one "inferType" inferType
  one "whnf" whnf
  one "check" check
  one "isProp" isProp
  one "isDefEq" fun e => do isDefEq e (← instantiateMVars e)
  one "isDefEq, other binder names" fun e => do
    let other (e : Expr) := match e with
      | .lam n t b i => some (.lam (n.appendAfter "'") t b i)
      | .forallE n t b i => some (.forallE (n.appendAfter "'") t b i)
      | _ => none
    isDefEq e (e.replace other)
  one "getFunInfo" fun e => getFunInfo e
  one "reduce" fun e => reduce e
  one "simp" fun e => do simp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems))
  one "dsimp" fun e => do dsimp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems))
  one "etaExpand" etaExpand
  one "forallMetaTelescope" fun e => do forallMetaTelescopeReducing (← inferType e)
  one "kabstract" fun e => do kabstract e (mkRawNatLit 3)
  for n in [``Nat.add, ``List.map, ``f, ``dite, ``Function.comp, ``HAdd.hAdd, ``Eq.mpr, ``List.rec, ``Nat.rec] do
    let c ← mkConstWithFreshMVarLevels n
    thrice s!"getFunInfo {n}" (getFunInfo c)
    thrice s!"mkCongrSimp? {n}" (mkCongrSimp? c)

/-! ## What lasts longer than the variable it was found under

`α : h ▸ Type` for an `h : a = b` between two functions: the type of `∀ _ _ : α, True` takes `α`'s type to normal form, which
compares `a` and `b` under a binder, with the type of a closed `fun` applied there. The caches keep that type once the binder is
closed: so its names are taken once. -/

run_meta
  let nat := mkConst ``Nat
  let fty := mkForall `x .default nat nat
  let ty (l : Nat) := mkSort (.ofNat l)
  let rec all (t : Expr) : Nat → Expr
    | 0 => mkConst ``True
    | n + 1 => .forallE `x t (all t n) .default
  let id1 := mkLambda `x .default nat (mkBVar 0)
  let id2 := mkLambda `x .default nat (mkApp (mkLambda `m .default nat (mkBVar 0)) (mkBVar 0))
  let succ1 := mkLambda `x .default nat (mkApp (mkConst ``Nat.succ) (mkBVar 0))
  let succ2 := mkLambda `x .default nat (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkRawNatLit 1))
  for (what, a, b) in [("a fun applied on the right", id1, id2), ("on the left", id2, id1), ("succ and + 1", succ1, succ2)] do
    withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) fty a b) fun h => do
      let motive := mkLambda `z .default fty (mkLambda `e .default (mkApp3 (mkConst ``Eq [1]) fty a (mkBVar 0)) (ty 2))
      withLocalDeclD `α (mkAppN (mkConst ``Eq.rec [3, 1]) #[fty, a, motive, ty 1, b, h]) fun α => do
        for n in [1, 2, 3, 4] do thrice s!"{what}, {n} ∀" (inferType (all α n))

/-! ## A unification hint with instance arguments -/

structure Sort' where
  carrier : Type
  zero : carrier
class HasZero (α : Type) where
  zero : α
instance : HasZero Nat := ⟨0⟩
unif_hint (s : Sort') (α : Type) [i : HasZero α] where
  s =?= Sort'.mk α i.zero ⊢ Sort'.carrier s =?= α
run_meta
  thrice "a hint" do
    let s ← mkFreshExprMVar (mkConst ``Sort')
    isDefEq (mkApp (mkConst ``Sort'.carrier) s) (mkConst ``Nat)

/-! ## A `simp` that throws, and what it leaves -/

simproc_decl fails (_ + 1) := fun _ => throwError "no"
example (f : Nat → Nat) (h : ∀ x, f x = x) : (fun x => f (f x) + 1) = fun y => y + 1 := by
  counted "simp throws" simp only [h, fails]
example (f : Nat → Nat) (h : ∀ x, f x = x) : (fun x => f (f x) + 1) = fun y => y + 1 := by
  counted "simp after one that throws" first | simp only [h, fails] | simp only [h]

/-! ## A `simp` that a limit ends

What it had worked out until then is in the caches, with the variables that it had opened. So their names stay taken: another
variable by such a name, of another type, would get what the caches have for the one of the `simp`. -/

run_meta
  let nat := mkConst ``Nat
  let lam (b : Expr) := mkLambda `x .default nat b
  let add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
  let e := lam (mkApp3 (mkConst ``Eq [1]) (mkForall `y .default nat nat)
    (mkLambda `y .default nat (add (mkBVar 1) (mkRawNatLit 0))) (mkLambda `y .default nat (mkBVar 1)))
  for n in [1, 2, 3, 5, 8, 12, 13, 20, 40] do
    let ctx ← Simp.mkContext { maxSteps := n } (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
    modifyThe Meta.State fun s => { s with cache := {} }
    let before := (← getNGen).idx
    let ended ← try discard (simp e ctx); pure "" catch _ => pure ", by the limit"
    let taken := (← getNGen).idx - before
    let types ← (List.range 6).mapM fun _ => withLocalDeclD `z (mkConst ``Bool) fun z => do
      return toString (← ppExpr (← inferType (mkLambda `y .default nat z)))
    IO.println s!"maxSteps := {n}: {taken}{ended}; {types}"
  for n in [5, 10, 15, 20, 25, 30, 40] do
    let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
    modifyThe Meta.State fun s => { s with cache := {} }
    let before := (← getNGen).idx
    let ended ← tryCatchRuntimeEx
      (do withTheReader Core.Context (fun c => { c with currRecDepth := 0, maxRecDepth := n }) (discard (simp e ctx)); pure "")
      fun _ => pure ", by the limit"
    IO.println s!"maxRecDepth := {n}: {(← getNGen).idx - before}{ended}"

/-! ## The hypotheses that `simp` adds to its theorems, seen by a simproc

`simp +contextual` makes a theorem of each hypothesis of the goal that it goes under, once: a simproc of a user's that runs under
one has it in its context. -/

simproc_decl looks (_ ≤ _) := fun e => do
  let mut said := #[]
  for s in ← Simp.getSimpTheorems do
    let hyps := s.post.fold (init := #[]) fun hs _ t => if t.origin matches .fvar _ then hs.push t else hs
    for t in hyps do
      said := said.push s!"{← ppExpr (← inferType t.proof)} ({t.perm}, {t.rfl}, {t.priority}, {s.isLemma t.origin}, {t.keys.size})"
  IO.println s!"  a simproc at {← ppExpr e}: {said}"
  return .continue
example (p q : Prop) (n : Nat) : ¬p → p ∨ n ≤ n + 1 := by counted "+contextual, a simproc" simp +contextual only [looks]
example (p q : Prop) (n : Nat) : ¬p ∧ q → (n = 2 → n ≤ n + 1) := by counted "+contextual, two hypotheses" simp +contextual only [looks]
example (f : Nat → Nat) (n : Nat) : (∀ x, f x = x) → f n ≤ n + 1 := by counted "+contextual, a ∀" simp +contextual only [looks]
example (f : Nat → Nat) (n : Nat) : (∀ x, ¬f x = x ∧ f x ≠ 3) → f n ≤ n + 1 := by counted "+contextual, a ∀ with two sides" simp +contextual only [looks]
example (p : Prop) (n : Nat) (h : ¬p) (k : n = 2) : p ∨ n ≤ n + 1 := by counted "simp_all" simp_all [looks]
example (p : Prop) (n : Nat) (h : n = 1 → n ≤ 2) (k : ¬p ∧ n = 1) : p ∨ n ≤ n + 1 := by counted "simp_all, two" simp_all [looks]

/-! ## `grind`, `congr`, `ext`, `rw`, `norm_cast` -/

example (f : Nat → Nat) (a b c : Nat) (h : f a = b) (k : a = c) : f c = b := by counted "grind" grind
example (f : Nat → Nat) (h : ∀ x, f x = x) (a : Nat) : f (f a) = a := by counted "grind, a theorem" grind
example (p q : Nat → Prop) (h : ∀ x, p x → q x) (a : Nat) (k : p a) : q a := by counted "grind, an implication" grind
example (f g : Nat → Nat) (h : ∀ x, f x = g x) : (fun x => f x) = fun x => g x := by counted "funext and rw" (funext x; rw [h])
example (f : Nat → Nat → Nat) (a b c d : Nat) (h : a = b) (k : c = d) : f a c = f b d := by counted "congr" (congr <;> assumption)
example (a b c : Nat) (h : a = b) (k : b = c) : a + a = c + c := by counted "rw" rw [h, k]
example (a b : Nat) (h : (a : Int) = b) : a = b := by counted "norm_cast" exact_mod_cast h
example (p q : Prop) (hp : p) (hq : q) : p ∧ (q ∨ p) := by counted "constructor" (constructor <;> first | exact hp | exact Or.inl hq)
example (n : Nat) : n + 0 = n := by counted "induction" (induction n with | zero => rfl | succ n ih => rfl)
example (n : Nat) (h : n = 1 ∨ n = 2) : n ≤ 2 := by counted "rcases" (rcases h with rfl | rfl <;> decide)
