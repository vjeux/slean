import Lean
/-!
Functions of Lean's that Mathlib's metaprograms call and that `oracle ports` can't make a value for (spec 040 FR126): the default simp set and what is
added to it and taken out, library search, order of rationals, `runST`, and what attributes say.
-/
open Lean Meta Elab
def lines (xs : List String) : MetaM Unit := do for x in xs do IO.println x
def shown (t : SimpTheorems) : MetaM String := do
  let post := t.post.fold (init := #[]) fun out _ v => out.push (toString (repr (v.origin.key)), v.priority, v.post, v.perm, v.rfl)
  let pre := t.pre.fold (init := #[]) fun out _ v => out.push (toString (repr v.origin.key), v.priority, v.post, v.perm, v.rfl)
  let s (xs : Array _) := xs.qsort (fun a b => a.1 < b.1)
  return s!"{post.size} {hash (toString (s post))} {pre.size} {hash (toString (s pre))} unfold {t.toUnfold.fold (init := 0) fun n _ => n + 1} {t.erased.fold (init := 0) fun n _ => n + 1} {t.toUnfoldThms.toList.length}"
attribute [-simp] Nat.add_zero
@[simp] theorem mine (x : Nat) : x * 7 = 7 * x := Nat.mul_comm ..
attribute [simp ↓ low] Nat.succ_eq_add_one
attribute [simp ←] Nat.add_assoc
@[reducible, simp] def dbl (n : Nat) := n + n
run_meta do
  lines [← shown (← getSimpTheorems), ← shown (← simpExtension.getTheorems)]
  let c ← Simp.Context.mkDefault
  lines [s!"{c.simpTheorems.size}", ← shown c.simpTheorems[0]!, s!"{repr c.config}", s!"{(← getSimpCongrTheorems).lemmas.fold (init := 0) fun n _ _ => n + 1}"]
  let d ← simpExtension.getTheorems
  for (what, t) in [("add", ← d.addConst ``Nat.mul_comm), ("add twice", ← (← d.addConst ``Nat.mul_comm).addConst ``Nat.mul_comm), ("unfold", ← d.addDeclToUnfold ``List.map), ("inv", ← d.addConst ``Nat.mul_assoc (post := false) (inv := true) (prio := 5))] do lines [s!"{what}: {← shown t}"]
  try discard <| d.addConst ``Nat.rec catch e => lines [← e.toMessageData.toString]
  try discard <| d.erase (.decl ``Nat.sub_self) catch e => lines [← e.toMessageData.toString]
  let e ← d.erase (.decl ``mine)
  lines [← shown e, s!"{e.erased.contains (.decl ``mine)} {e.erased.contains (.decl ``Nat.mul_comm)} {d.isLemma (.decl ``mine)} {d.isDeclToUnfold ``dbl}"]
  try discard <| e.erase (.decl `none) catch e => lines [← e.toMessageData.toString]
/-! Library search on goals of its own. -/
run_meta do
  for g in ["∀ a b : Nat, a + b = b + a", "∀ (p q : Prop), p ∧ q → q", "∀ (xs : List Nat), xs ++ [] = xs", "∀ n : Nat, n < n", "∀ (f : Nat → Nat) (h : ∀ x, f x = x), f 3 = 3", "∀ (a b c : Int), a ∣ b → a ∣ b * c", "True", "False", "∀ (x : Fin 3), x.val < 3", "∃ n : Nat, n > 5"] do
    let .ok stx := Parser.runParserCategory (← getEnv) `term g | throwError "{g}"
    let t ← Term.TermElabM.run' (do let t ← Term.elabType stx; Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars t)
    let m ← mkFreshExprMVar t
    let (_, m') ← m.mvarId!.intros
    let r ← m'.withContext do try
        match ← LibrarySearch.librarySearch m' with
        | none => pure s!"closed by {← ppExpr (← instantiateMVars m)}"
        | some l => pure s!"{l.size} suggestions; {← (l.extract 0 3).mapM fun (gs, _) => return gs.length}"
      catch e => e.toMessageData.toString
    lines [s!"{g}: {r}"]
/-! Rationals, `runST`, tagged declarations. -/
#eval (decide ((1 : Rat) / 3 ≤ 1 / 2), decide ((-1 : Rat) / 3 ≤ -1 / 2), decide ((0 : Rat) ≤ 0), decide ((5 : Rat) / 10 ≤ 1 / 2), (3 : Rat) / 6, (2 : Rat) / 0, (-4 : Rat) / 6 * 3)
def fact (n : Nat) : Nat := runST fun σ => show ST σ Nat from do
  let r : ST.Ref σ Nat ← ST.mkRef 1
  for i in [0:n] do r.modify (· * (i + 1))
  r.get
#eval [fact 0, fact 10, fact 30]
#eval show CoreM Unit from do
  let e ← getEnv
  IO.println s!"{matchPatternAttr.hasTag e ``Nat.add} {matchPatternAttr.hasTag e ``Nat.succ} {isExtern e ``Nat.add} {(getExternAttrData? e ``Nat.add).isSome} {isExport e ``Nat.add} {(getReducibilityStatusCore e ``dbl) matches .reducible} {(getReducibilityStatusCore e ``Nat.add) matches .irreducible} {(Compiler.getInlineAttribute? e ``id).isSome} {(Compiler.getSpecializationArgs? e ``List.map)} {isClass e ``HAdd} {(getOutParamPositions? e ``HAdd)} {Compiler.getImplementedBy? e ``List.map} {hasInitAttr e `x}"
