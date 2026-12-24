module
public meta import Lean
public meta import Std
import all Lean.Meta.Match.Match
import all Lean.Parser.Basic
import all Lean.Parser.Types
import all Lean.Meta.Sym.Apply
import all Lean.Data.FuzzyMatching
import all Lean.Elab.PreDefinition.WF.GuessLex
import all Lean.Elab.PreDefinition.Structural.IndGroupInfo
import all Lean.Elab.Tactic.Do.VCGen.SuggestInvariant
import all Lean.Elab.Tactic.Do.VCGen.Split
/-!
spec 002 FR36: a function that panics gives its type's default, or goes on with what it has, and so does its port: each accessor over each
constructor, containers past their end, and the functions that say `assert!` or `unreachable!` with values that get there.
-/
open Lean Meta Elab

meta section

def ex : List Expr := [.bvar 0, .fvar ⟨`x⟩, .mvar ⟨`m⟩, .sort (.succ .zero), .const `c [.zero], .app (.const `f []) (.const `a []),
  .lam `x (.const `T []) (.bvar 0) .default, .forallE `x (.const `T []) (.bvar 0) .implicit, .letE `x (.const `T []) (.const `v []) (.bvar 0) false,
  .lit (.natVal 3), .mdata {} (.const `d []), .proj `P 1 (.const `p [])]
def lv : List Level := [.zero, .succ .zero, .max (.param `u) .zero, .imax (.param `u) (.param `v), .param `u, .mvar ⟨`l⟩]
def T := Expr.const `T []
def nat := mkConst ``Nat

-- terms: each accessor over each constructor
#eval ex.map fun e => (repr e.litValue!, e.bindingName!, e.fvarId!.name, e.mvarId!.name)
#eval ex.map fun e => (e.appArg!, e.appFn!, e.bindingDomain!, e.bindingBody!)
#eval ex.map fun e => (repr e.bindingInfo!, e.letName!, e.letType!, e.letValue!, e.letBody!, e.letNondep!)
#eval ex.map fun e => (e.constLevels!, e.constName!, e.projIdx!, e.projExpr!, e.mdataExpr!, e.bvarIdx!, e.sortLevel!)
#eval ex.map fun e => (e.updateFVar! ⟨`y⟩, e.updateLambdaE! T T, e.updateForallE! T T, e.updateLetE! T T T)
#eval ex.map fun e => (e.updateApp! T T, e.updateConst! [], e.updateSort! .zero, e.updateMData! T, e.updateProj! T)
#eval ex.map fun e => (e.updateForall! .strictImplicit T T, e.updateLambda! .strictImplicit T T, e.updateLet! T T T true)
#eval lv.map fun l => (l.mvarId!.name, l.updateSucc! .zero, l.updateMax! .zero .zero, l.updateIMax! .zero .zero)
#eval lv.map fun l => (l.updateSucc! (.param `w), l.updateMax! (.param `w) (.param `z), l.updateIMax! (.param `w) (.param `z))
-- names and strings
#eval [Name.anonymous, `a, .num `a 3].map (·.getString!)
#eval ["12", "x", "", "1_2"].map (·.toSlice.toNat!)
#eval ["12", "x", "", "-"].map (·.toInt!)
#eval [ByteArray.mk #[0xff, 0xfe], ByteArray.mk #[65]].map String.fromUTF8!
#eval [ByteArray.mk #[1, 2, 3], ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8]].map (·.toUInt64LE!)
#eval [([] : List Nat), [1, 2]].map fun l => (l.head!, l.getLast!)
#eval "abc".endPos.get!
#eval "abc".toSlice.endPos.get!
#eval "abc".toSlice.endPos.next!.offset
#eval ("aéc".toSlice.pos! ⟨2⟩).offset
#eval ("aéc".toSlice.pos! ⟨9⟩).offset
#eval ("aéc".pos! ⟨2⟩).offset
-- containers
#eval (({} : RBMap Nat Nat compare).find! 3, ({} : RBMap Nat Nat compare).min!, ({} : RBMap Nat Nat compare).max!)
#eval (({} : PersistentHashMap Nat Nat).find! 3, ({} : SMap Nat Nat).find! 3)
#eval (({} : LocalContext).get! ⟨`x⟩).userName
#eval ((MetavarContext.getDecl {} ⟨`x⟩).userName, repr (MetavarContext.getLevelDecl {} ⟨`l⟩).depth)
-- fixed parameters
#eval (FixedParamPerm.pickFixed #[some 0, none] #[1, 2, 3], FixedParamPerm.pickFixed #[some 1, none] #[1, 2], FixedParamPerm.pickFixed #[some 5] #[7])
#eval (FixedParamPerm.pickFixed #[some 5, some 0] #[7, 8], FixedParamPerm.pickFixed (α := Nat) #[] #[])
#eval (FixedParamPerm.buildArgs #[some 0, none] #[] #[1], FixedParamPerm.buildArgs #[some 3, none] #[5] #[1], FixedParamPerm.buildArgs #[some 0, none, some 0] #[5] #[],
  FixedParamPerm.buildArgs #[some 1, none, some 0] #[5, 6] #[7, 8, 9], FixedParamPerm.buildArgs #[some 0, none] #[5] #[])
def perms : FixedParamPerms := { numFixed := 2, perms := #[#[some 0, some 1, none], #[some 1, none]], revDeps := #[#[#[], #[0], #[]], #[#[], #[]]] }
def showErase (r : FixedParamPerms × Array Expr × Array FVarId) : String := s!"{r.1.numFixed} {repr r.1.perms} {repr r.1.revDeps} {r.2.1} {r.2.2.map (·.name)}"
#eval showErase (perms.erase #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] #[#[0], #[]])
#eval showErase (perms.erase #[.fvar ⟨`a⟩, T] #[#[0], #[]])
#eval showErase (perms.erase #[.fvar ⟨`a⟩] #[#[0], #[]])
#eval showErase (perms.erase #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] #[#[0]])
#eval showErase (perms.erase #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] #[#[7], #[]])
#eval showErase (perms.erase #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] #[#[1], #[0, 9]])
#eval showErase (perms.erase #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] #[#[], #[]])
-- `Problem`s without variables and without patterns
def alt (ps : List Match.Pattern) : Match.Alt := { ref := .missing, idx := 0, rhs := T, fvarDecls := [], patterns := ps, cnstrs := [], notAltIdxs := #[] }
def problem (vars : List Expr) (alts : List Match.Alt) : Match.Problem := { mvarId := ⟨`m⟩, vars, alts, examples := [] }
#eval [problem [] [], problem [] [alt []], problem [T] [alt []], problem [T] [alt [.inaccessible T]], problem [T] [alt [.inaccessible T], alt []], problem [T] [alt [], alt [.inaccessible (.const `x [])]],
  problem [T] [alt [.inaccessible (.const `x [])], alt []]].map Lean.Meta.Match.isFirstVarDoneTransition
-- structural positions
#eval (Structural.Positions.groupAndSort (fun n => n % 3) #[0, 1, 2, 3, 4, 5] #[2, 0, 1], Structural.Positions.groupAndSort (fun n => n % 3) #[0, 1, 2] #[2, 0], Structural.Positions.groupAndSort (fun n => n % 3) #[0, 1, 2] #[2, 0, 1, 1])
-- `isGenPattern?`
def g (f : Name) (as : List Expr) : Expr := mkAppN (.const f [.zero]) as.toArray
#eval [g ``Grind.genPattern [T, .bvar 1, .bvar 2, T], g ``Grind.genPattern [T, T, .bvar 2, T], g ``Grind.genPattern [T, .bvar 1, T, T], g ``Grind.genHEqPattern [T, T, .bvar 1, .bvar 2, T], g ``Grind.genHEqPattern [T, T, T, .bvar 2, T],
  g ``Grind.genHEqPattern [T, T, .bvar 1, T, T], T].map fun e => (Grind.isGenPattern? e).map fun (i, p) => (i.heq, i.hIdx, i.xIdx, p)
#eval [`a.b, `a, .anonymous, .num `a 1].map Command.removeFunctorPostfixInCtor
#eval WF.GuessLex.GuessLexRel.toNatRel .lt
#eval WF.GuessLex.GuessLexRel.toNatRel .no_idea
#eval ((Json.num 3).setObjVal! "a" .null, (Json.mkObj []).setObjVal! "a" .null)
#eval (LocalDecl.value (.cdecl 0 ⟨`x⟩ `x T .default .default), LocalDecl.setBinderInfo (.ldecl 0 ⟨`x⟩ `x T T false .default) .implicit |>.binderInfo)
#eval Syntax.identComponents .missing
#eval [Declaration.quotDecl].map fun d => d.definitionVal!.name
#eval (repr (PersistentArray.get! ({} : PersistentArray Nat) 4))

def cst (n : String) : Expr := .const (.mkSimple n) []
-- `e.getArg! i` counts from the end: past the arguments it's the last one, and without any a panic
def apps : List Expr := [cst "f", mkApp (cst "f") (cst "a"), mkAppN (cst "f") #[cst "a", cst "b"], mkAppN (cst "f") #[cst "a", cst "b", cst "c"], mkAppN (cst "f") #[cst "a", cst "b", cst "c", cst "d", cst "e"], .mdata {} (.app (cst "f") (cst "a"))]
#eval apps.map fun e => [0, 1, 2, 3, 7].map fun i => (e.getArg! i, e.getArg! i 2, e.getArg! i 9, e.getArg!' i, e.getRevArg! i)
def splits (e : Expr) : List Tactic.Do.SplitInfo := by first | exact [.ite e, .dite e, .cond e] | exact [.ite e, .dite e]
#eval apps.map fun e => (splits e).map fun s => (s.altInfos, s.resTy, s.expr)
#eval [apps[1]!, mkAppN (.const ``Prod.fst []) #[cst "a"], mkAppN (.const ``Prod.fst []) #[cst "a", cst "b", .mvar ⟨`i⟩, cst "p"], mkAppN (.const ``Prod.fst []) #[cst "a", cst "b", mkAppN (.const ``Prod.snd []) #[cst "a", cst "b", .mvar ⟨`i⟩, cst "x"], cst "p", cst "q"]].map fun e =>
  match Tactic.Do.classifyInvariantUse e ⟨`i⟩ with | .notAnInvariantUse => "none" | .unknownInvariantUse => "unknown" | .success u => s!"{u.cursorSuffix} {u.letMuts}"

-- a table whose rows are longer than the first
#eval WF.GuessLex.formatTable #[#["a"], #["b", "cc", "d"]]
#eval WF.GuessLex.formatTable #[#["a", "bb"], #["b"], #[], #["ééé", "c", "d"]]
#eval WF.GuessLex.formatTable #[]
#eval WF.GuessLex.formatTable #[#[], #["x"]]
-- a group of no types
run_meta do
  let g : Structural.IndGroupInst := { all := #[], numNested := 0, levels := [], params := #[nat] }
  logInfo g.toMessageData
-- patterns whose arguments' information is shorter than their types, and one with a free variable of the names it makes itself
def pattern (types : Array Expr) (infos : Option (Array Bool)) (p : Expr) : Sym.Pattern :=
  { levelParams := [], varTypes := types, varInfos? := infos.map fun is => { argsInfo := is.map fun b => { isProof := false, isInstance := b } }, pattern := p, checkTypeMask? := none, fnInfos := {} }
#eval Sym.mkResultPos (pattern #[nat, nat, nat] (some #[true]) (.bvar 0))
#eval Sym.mkResultPos (pattern #[nat, nat, .app nat (.bvar 0)] (some #[]) (.bvar 9))
#eval Sym.mkResultPos (pattern #[nat, nat] none (.fvar ⟨.num `_sym_pre 7⟩))
#eval Sym.mkResultPos (pattern #[nat, nat] none (.fvar ⟨.num `_sym_pre 1⟩))
#eval Sym.mkResultPos (pattern #[nat, nat] none (.fvar ⟨.num `_sym_pre (2^64)⟩))
-- fewer roles than characters, a pattern longer than the word
open FuzzyMatching in
#eval [fuzzyMatchCore "ab" "aXb" #[] #[], fuzzyMatchCore "ab" "aXb" #[.head] #[.head, .tail], fuzzyMatchCore "abc" "ab" #[.head, .tail, .tail] #[.head, .tail], fuzzyMatchCore "" "ab" #[] #[.head, .tail],
  fuzzyMatchCore "a" "" #[.head] #[], fuzzyMatchCore "éa" "éaé" #[.head, .tail] #[.head, .tail, .separator], fuzzyMatchCore "aé" "xéaéy" #[.head, .tail] #[.head, .tail, .separator]]

-- a header and an import that are none
#eval [(HeaderSyntax.imports ⟨.missing⟩).size, (HeaderSyntax.imports ⟨.node .none ``Parser.Module.header #[mkNullNode, mkNullNode, mkNullNode #[.missing]]⟩).size]

-- where nothing uses the panic's value, Lean's compiled code leaves the panic out and goes on
def pair := mkApp2 (mkConst ``PProd [1, 1]) nat (mkApp2 (mkConst ``PProd [1, 1]) nat nat)
#eval [(0, 0), (1, 1), (2, 1), (2, 5), (0, 3), (3, 2)].map fun (n, i) => PProdN.proj n i pair (mkConst `e)
open Lean.Parser
def show' (s : ParserState) : String :=
  s!"raw {s.stxStack.raw.size} drop {s.stxStack.drop} lhs {s.lhsPrec} pos {s.pos} err {s.errorMsg.map toString} rec {s.recoveredErrors.size} cache {s.cache.parserCache.size}"

def st (n : Nat) (drop : Nat := 0) (pos : Nat := 0) (err : Bool := false) : ParserState :=
  { stxStack := { raw := (Array.range n).map fun i => mkAtom (toString i), drop }, pos := ⟨pos⟩, lhsPrec := 3,
    errorMsg := if err then some { unexpected := "e" } else none,
    cache := initCacheForInput "abc" }

def run (p : ParserFn) (s : ParserState) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  IO.println (show' (p.run (mkInputContext "abc" "<x>") { env, options := {} } (getTokenTable env) s))

-- a parser that grows the stack by any number
def grow (k : Nat) : ParserFn := fun _ s => k.fold (fun i _ s => s.pushSyntax (mkAtom s!"x{i}")) s
def shrinkBy (k : Nat) : ParserFn := fun _ s => { s with stxStack.raw := s.stxStack.raw.shrink (s.stxStack.raw.size - k) }

#eval run (withCacheFn `p (grow 1)) (st 0)
#eval run (withCacheFn `p (grow 0)) (st 0)
#eval run (withCacheFn `p (grow 0)) (st 2)
#eval run (withCacheFn `p (grow 2)) (st 2 1)
#eval run (withCacheFn `p (grow 5)) (st 2 7 1 true)
#eval run (withCacheFn `p (shrinkBy 1)) (st 2)
#eval run (withCacheFn `p (shrinkBy 2)) (st 2 1)
-- and the second call finds what the first kept
#eval run (fun c s => withCacheFn `p (grow 3) c (withCacheFn `p (grow 0) c s)) (st 2)
#eval run (fun c s => withCacheFn `p (grow 0) c (withCacheFn `p (grow 3) c s)) (st 2)
end
