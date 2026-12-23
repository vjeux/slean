import Lean
/-! What `unfoldDefinition?`, `isType` and `typeFormerTypeLevel` answer from the head of a term
alone, and next to it every case where that would be wrong: a class projection at `instances`, a
constant with a smart unfolding, one that does not exist, a custom `canUnfold?` predicate. Each
question at each transparency, with what it threw and the unfoldings it counted. -/
open Lean Meta

namespace Quick

theorem thm : 1 + 1 = 2 := rfl
opaque opq (n : Nat) : Nat
axiom ax (n : Nat) : Nat
def semi (n : Nat) : Nat := n + 1
@[reducible] def red (n : Nat) : Nat := n + 2
@[irreducible] def irr (n : Nat) : Nat := n + 3
abbrev Alias := Type
def Hidden := Type
def two : Nat := 2
@[reducible] def three : Nat := 3
def rec' : Nat → Nat
  | 0 => 0
  | n + 1 => rec' n + 2
@[reducible] def recRed : List Nat → Nat
  | [] => 0
  | _ :: xs => recRed xs + 1
def matching (n : Nat) : Nat := match n with | 0 => 1 | k + 1 => k
class Shape (α : Type) where
  sides : α → Nat
  Carrier : Type
@[instance_reducible] def natShape : Shape Nat := ⟨fun n => n + 4, Bool⟩
instance : Shape Bool := ⟨fun b => cond b 1 0, Nat⟩
structure Pair where
  fst : Nat
  snd : Type
def fam (n : Nat) : Type := Fin n
def later : Nat → Hidden := fun n => Fin n
def levels.{u} (α : Sort u) : Sort u := α

end Quick

/-- The answer of `x`, or what it threw. -/
def answer {α : Type} (x : MetaM α) (show_ : α → MetaM MessageData) : MetaM MessageData := do
  try show_ (← x) catch e => return m!"throws {e.toMessageData}"

/-- The unfoldings counted since `before`, by name. -/
def counted (before after : PHashMap Name Nat) : MessageData :=
  let new := after.toList.filterMap fun (n, k) =>
    let was := (before.find? n).getD 0
    if k != was then some (n, k - was) else none
  let new := new.toArray.qsort fun a b => a.1.toString < b.1.toString
  if new.isEmpty then m!"" else m!" counting {new.toList}"

def modes : List (String × TransparencyMode) :=
  [("none", .none), ("reducible", .reducible), ("instances", .instances), ("implicit", .implicit),
   ("default", .default), ("all", .all)]

/-- `x` at every transparency: one line for each answer, with the transparencies that gave it. -/
def atEach (what : String) (x : MetaM MessageData) : MetaM Unit := do
  let mut lines : Array (String × String) := #[]
  for (n, t) in modes do
    let before := (← get).diag.unfoldCounter
    let m ← addMessageContextFull (← withTransparency t (withNewMCtxDepth x))
    let s ← (m ++ counted before (← get).diag.unfoldCounter).toString
    match lines.findIdx? (·.2 == s) with
    | some i => lines := lines.modify i fun (ns, s) => (ns ++ " " ++ n, s)
    | none => lines := lines.push (n, s)
  for (ns, s) in lines do IO.println s!"{what} [{ns}]: {s}"

def opt (o : Option Expr) : MetaM MessageData := do
  match o with
  | some e => return m!"{e}"
  | none => return "none"

def ask (what : String) (e : Expr) : MetaM Unit := do
  atEach s!"unfoldDefinition? {what}" (answer (unfoldDefinition? e) opt)
  atEach s!"  isType {what}" (answer (isType e) fun b => return m!"{b}")
  atEach s!"  typeFormerTypeLevel {what}"
    (answer (typeFormerTypeLevel e) fun u => return m!"{u.map toString}")
  atEach s!"  DiscrTree.reduce {what}" (answer (DiscrTree.reduce e) fun e => return m!"{e}")

def term (s : String) : MetaM Expr := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term s | throwError "no term: {s}"
  Elab.Term.TermElabM.run' do
    let e ← Elab.Term.elabTerm stx none
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

set_option diagnostics true
set_option diagnostics.threshold 1000000

run_meta do
  for s in ["Quick.thm", "Quick.opq 1", "@Quick.opq", "Quick.ax 1", "@Quick.ax", "Quick.semi 1",
      "@Quick.semi", "Quick.red 1", "@Quick.red", "Quick.irr 1", "@Quick.irr", "Quick.Alias",
      "Quick.Hidden", "Quick.two", "Quick.three", "Quick.rec' 2", "@Quick.rec'",
      "Quick.recRed [1]", "@Quick.recRed", "Quick.matching 2", "Nat", "List Nat", "@List", "Nat.succ 1",
      "@Nat.succ", "(5 : Nat)", "\"five\"", "Prop", "Type", "Nat → Nat", "Nat → Type", "∀ n : Nat, n = n",
      "fun n : Nat => n", "fun n : Nat => Fin n", "(fun n : Nat => Fin n) 3",
      "let n := 3; Fin n", "let α := Type; α",
      "@Quick.Shape.sides Nat Quick.natShape 3", "@Quick.Shape.sides Bool inferInstance true",
      "@Quick.Shape.Carrier Nat Quick.natShape", "@Quick.Shape.Carrier", "(1 : Nat) ≤ 2", "(1 : Nat) + 2",
      "Quick.Pair.snd ⟨1, Nat⟩", "Quick.fam 3", "Quick.later 3", "@Quick.later", "Quick.levels Nat",
      "@Quick.levels", "@Nat.rec (fun _ => Nat) 0 (fun _ k => k) 2", "@Nat.casesOn (fun _ => Nat) 2 0 (fun k => k)",
      "@Quot.lift Nat (· = ·) Nat id (fun _ _ h => h) (Quot.mk _ 1)", "@Quot.mk"] do
    ask s (← term s)

/-! Heads that are no constant, and constants that do not exist. -/
run_meta do
  let toType ← mkArrow (mkConst ``Nat) (.sort 1)
  let toHidden ← mkArrow (mkConst ``Nat) (mkConst ``Quick.Hidden)
  withLocalDeclD `α (.sort 1) fun α => withLocalDeclD `x α fun x =>
  withLocalDeclD `F toType fun F => withLocalDeclD `G toHidden fun G =>
  withLetDecl `d (.sort 1) (mkConst ``Nat) fun d => do
    let one := mkNatLit 1
    ask "α" α; ask "x" x; ask "F 1" (.app F one); ask "F" F; ask "G 1" (.app G one); ask "d" d
    ask "metadata of semi 1" (.mdata {} (.app (mkConst ``Quick.semi) one))
    ask "metadata at the head" (.app (.mdata {} (mkConst ``Quick.red)) one)
    ask "metadata of Nat" (.mdata {} (mkConst ``Nat))
    ask "a projection" (.proj ``Quick.Pair 1 (← term "(⟨1, Nat⟩ : Quick.Pair)"))
    ask "a missing constant" (mkConst `Quick.missing)
    ask "a missing constant applied" (.app (mkConst `Quick.missing) one)
    ask "too many levels" (mkConst ``Quick.semi [1])
    ask "too many levels applied" (.app (mkConst ``Quick.red [1]) one)
    ask "an unknown variable" (.fvar ⟨`nowhere⟩)
    ask "an unknown metavariable" (.mvar ⟨`nowhere⟩)
    let t ← mkFreshExprMVar (some (.sort 1)) (userName := `t)
    ask "?t" t
    let s ← mkFreshExprMVar (some (.sort 1)) (userName := `s)
    let k ← mkFreshExprMVar (some s) (userName := `k)
    s.mvarId!.assign (.sort 1)
    ask "?k, whose type is assigned" k
    let a ← mkFreshExprMVar (some (.sort 1)) (userName := `a)
    a.mvarId!.assign (mkConst ``Quick.three)
    ask "?a := three" a

/-! A custom predicate decides, and the one `whnfMatcher` sets. -/
run_meta do
  for s in ["Quick.semi 1", "Quick.red 1", "Quick.irr 1", "Quick.two", "(1 : Nat) + 2"] do
    let e ← term s
    atEach s!"semi and irr only, unfoldDefinition? {s}" <|
      withCanUnfoldPred (fun _ i => return i.name == ``Quick.semi || i.name == ``Quick.irr) <|
        answer (unfoldDefinition? e) opt
    atEach s!"at a matcher, unfoldDefinition? {s}" <|
      withConfig (fun c => { c with canUnfoldPredicateConfig := .atMatcher }) <|
        answer (unfoldDefinition? e) opt
