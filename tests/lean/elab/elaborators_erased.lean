import Lean
open Lean Elab Term Meta

/-!
spec 027 FR48: a term's elaborator is the one its kind has in the file's environment. A file can
erase a built-in one (`attribute [-term_elab]`), put its own in its place, or erase a macro that
rewrites a form before it is elaborated. slean elaborated common terms natively wherever a kind had
at most one elaborator, so a term below another one kept the built-in meaning: `id (Nat → Nat)` after
`elabArrow` was erased or replaced. Everything prints what reference Lean prints.
-/

/-- The file's own elaborator, for any kind: the expected type's default where that's known, `Bool`
for a type, else `7`. -/
def own : TermElab := fun stx type? => do
  logInfo m!"the file's own elaborator of {stx.getKind}"
  match type? with
  | some type =>
    let type ← instantiateMVars type
    if type.hasMVar then return mkNatLit 7 else
    if type.isSort then return mkConst ``Bool else
    try mkDefault type catch _ => return mkNatLit 7
  | none => return mkNatLit 7

/-- What `#check t` prints, errors as information: a file stops at 100 errors. -/
elab "#see " t:term : command => Command.liftTermElabM do
  try
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing (ignoreStuckTC := true)
    logInfo m!"{← instantiateMVars e} : {← instantiateMVars (← inferType e)}"
  catch ex => logException ex
  for msg in (← Core.getAndEmptyMessageLog).toList do
    logMessage { msg with severity := .information }

/-- `t` alone, as an argument, in a pair, a list and a binder's body, in a `let` and a match. -/
macro "uses " t:term : command => `(
  #see $t
  #see id $t
  #see (some $t, [$t], fun (x : Nat) => (x, $t))
  #see let y := $t; y
  #see (match 1 with | 0 => $t | _ => $t))

/-- The kind `k` with its built-in elaborator `e` erased, then with the file's in its place, `local`
and `scoped`, and with the file's in front of the built-in one; and as it was. -/
macro "erased " ns:ident k:ident e:ident t:term : command => `(
  section
    attribute [-term_elab] $e
    uses $t
    attribute [local term_elab $k] own
    uses $t
  end
  namespace $ns
    attribute [scoped term_elab $k] own
  end $ns
  section
    open $ns:ident
    uses $t
    attribute [-term_elab] $e
    uses $t
  end
  uses $t)

/-- The same for a macro, erased and not replaced. -/
macro "unexpanded " e:ident t:term : command => `(
  section
    attribute [-macro] $e
    uses $t
  end)

structure P where
  (x y : Nat)
  deriving Inhabited
def n := 3

erased OwnApp Lean.Parser.Term.app Lean.Elab.Term.elabApp Nat.succ 1
erased OwnIdent ident Lean.Elab.Term.elabIdent n
erased OwnNum num Lean.Elab.Term.elabNumLit 5
erased OwnStr str Lean.Elab.Term.elabStrLit "s"
erased OwnChar char Lean.Elab.Term.elabCharLit 'c'
erased OwnQuotedName Lean.Parser.Term.quotedName Lean.Elab.Term.elabQuotedName `a.b
erased OwnHole Lean.Parser.Term.hole Lean.Elab.Term.elabHole (fun _ => 1 : _ → Nat)
erased OwnSyntheticHole Lean.Parser.Term.syntheticHole Lean.Elab.Term.elabSyntheticHole (?a : Nat)
erased OwnProp Lean.Parser.Term.prop Lean.Elab.Term.elabProp Prop
erased OwnSort Lean.Parser.Term.sort Lean.Elab.Term.elabSort Sort 1
erased OwnType Lean.Parser.Term.type Lean.Elab.Term.elabTypeStx Type
erased OwnArrow Lean.Parser.Term.arrow Lean.Elab.Term.elabArrow Nat → Nat
erased OwnDepArrow Lean.Parser.Term.depArrow Lean.Elab.Term.elabDepArrow (n : Nat) → Fin (n + 1)
erased OwnForall Lean.Parser.Term.forall Lean.Elab.Term.elabForall ∀ n : Nat, n = n
erased OwnFun Lean.Parser.Term.fun Lean.Elab.Term.elabFun fun (x : Nat) => x
erased OwnLet Lean.Parser.Term.let Lean.Elab.Term.elabLetDecl let z := 1; z
erased OwnHave Lean.Parser.Term.have Lean.Elab.Term.elabHaveDecl have z := 1; z
erased OwnBinop Lean.Parser.Term.binop Lean.Elab.Term.Op.elabBinOp 1 + 2
erased OwnBinrel Lean.Parser.Term.binrel Lean.Elab.Term.Op.elabBinRel 1 < 2
erased OwnUnop Lean.Parser.Term.unop Lean.Elab.Term.Op.elabUnOp (-1 : Int)
erased OwnProj Lean.Parser.Term.proj Lean.Elab.Term.elabProj (1, 2).1
erased OwnPipeProj Lean.Parser.Term.pipeProj Lean.Elab.Term.elabPipeProj (1, 2) |>.1
erased OwnDotIdent Lean.Parser.Term.dotIdent Lean.Elab.Term.elabDotIdent (.zero : Nat)
erased OwnExplicit Lean.Parser.Term.explicit Lean.Elab.Term.elabExplicit @Nat.succ
erased OwnExplicitUniv Lean.Parser.Term.explicitUniv Lean.Elab.Term.elabExplicitUniv PUnit.{1}
erased OwnAnonymousCtor Lean.Parser.Term.anonymousCtor Lean.Elab.Term.elabAnonymousCtor (⟨1, 2⟩ : P)
erased OwnTypeAscription Lean.Parser.Term.typeAscription Lean.Elab.Term.elabTypeAscription (1 : Nat)
erased OwnStructInst Lean.Parser.Term.structInst Lean.Elab.Term.StructInst.elabStructInst { x := 1, y := 2 : P }

unexpanded Lean.Elab.Term.expandParen (1 + 2)
unexpanded Lean.Elab.Term.expandFun fun x : Nat => x
unexpanded Lean.Elab.Term.expandFun fun | 0 => 1 | n => n
unexpanded Lean.Elab.Term.expandForall ∀ n : Nat, n = n
unexpanded Lean.Elab.Term.expandForall ∀ n < 3, n = n
unexpanded Lean.Elab.Term.expandExplicitFun @fun (x : Nat) => x
unexpanded Lean.Elab.Term.expandTypeAscription (· + 1 : Nat → Nat)
unexpanded Lean.Elab.Term.StructInst.expandStructInstFields { x := 1, y := 2 : P }
unexpanded Lean.Elab.Term.StructInst.expandStructInstExpectedType { x := 1, y := 2 : P }

/-! A rule of `rw` and `simp`, elaborated natively too. -/
section
  attribute [-term_elab] Lean.Elab.Term.elabNumLit
  attribute [local term_elab num] own
  example (h : 7 = n) : n = n := by rw [show 7 = n from h]
  example (f : Nat → Nat) (h : ∀ n, f n = 1) : f 5 = f 6 := by rw [h 5, h 6]
  example (f : Nat → Nat) (h : ∀ n, f n = 1) : f 5 = f 6 := by simp [h 5, h 6]
end

/-! A macro of the file's runs before the elaborator, native or not. -/
section
  local macro_rules | `($_ → $_) => `(Bool)
  local macro_rules | `(fun $_ => $_) => `(12)
  uses Nat → Nat
  uses fun (x : Nat) => x
end
