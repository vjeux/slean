import Reader
open Lean Meta Elab Tactic

/-! The goal's reference read and written by C between calls of `grind`'s functions. -/

/-- The reference that holds the goal. -/
def ref : Grind.GoalM (IO.Ref Grind.Goal) := fun r => pure r

def fields (g : Grind.Goal) : Array Nat :=
  #[g.nextIdx, g.exprs.size, g.enodeMap.toList.length, g.parents.toList.length, g.congrTable.toList.length,
    g.appMap.toList.length, g.indicesFound.toList.length]

/-- What C finds in the reference; an error if it isn't what Lean does. -/
def look (seen : IO.Ref (Array Nat)) : Grind.GoalM Unit := do
  let c ← readFields (← ref)
  let lean := fields (← get)
  unless c == lean do throwError "C reads {c}, Lean {lean}"
  seen.modify (· ++ c)

def add (es : List Expr) : Grind.GoalM Unit := do
  for e in es do Grind.internalize (← Sym.shareCommon e) 0

def succ (n : Nat) : Expr := mkApp (mkConst ``Nat.succ) (mkNatLit n)

theorem reader (a b c : Nat) (f : Nat → Nat) (h : a = b) (h2 : f a = c) : f b = c := by
  run_tac do
    let seen ← IO.mkRef #[]
    let mvarId ← getMainGoal
    let params ← Grind.mkDefaultParams {}
    withoutModifyingMCtx <| Grind.GrindM.runAtGoal mvarId params fun goal => do
      discard <| Grind.GoalM.run goal do
        look seen
        add [mkNatLit 37, succ 38]
        look seen
        -- another goal, put in the place of this one by C
        let (_, other) ← liftM (Grind.GoalM.run (← get) (add ((List.range 40).map succ)) : Grind.GrindM _)
        look seen
        writeGoal (← ref) other
        look seen
        add [mkNatLit 41, succ 12]
        look seen
        let known (n : Nat) : Grind.GoalM Bool := do Grind.alreadyInternalized (← Sym.shareCommon (succ n))
        unless ← known 39 do throwError "a term of the goal that C put there"
        if ← known 41 then throwError "a term that no goal had"
    -- the numbers as letters: a check's axioms are compared without their digits
    let name := String.join ((← seen.get).toList.map fun n => String.ofList (n.repr.toList.map fun c =>
      Char.ofNat (c.toNat - '0'.toNat + 'a'.toNat)) ++ "_")
    let name := (← Term.getDeclName?).getD `reader ++ Name.mkSimple name
    addDecl <| .axiomDecl { name, levelParams := [], type := mkConst ``True, isUnsafe := false }
    let mvarId ← (← getMainGoal).assert `h3 (mkConst ``True) (mkConst name)
    replaceMainGoal [(← mvarId.intro1P).2]
  exact (And.intro h3 (h ▸ h2)).right

#print axioms reader
