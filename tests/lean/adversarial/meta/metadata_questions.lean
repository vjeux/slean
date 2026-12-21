import Lean
/-!
Adversarial meta test (spec 006 FR16, spec 027 FR42): questions about terms under metadata. An
elaborated `match`, `show`, `no_index` or save-info term is wrapped in `Expr.mdata`, sometimes
twice, around the whole term, its head, an argument or a binder's type. Each function of `Meta`
listed here strips metadata where its Lean definition does (often in its first line) and nowhere
else; every one is asked about each term plain and wrapped at each place, and all answers print.
-/
open Lean Meta Elab Command Term
-- Lean's printer cannot show a matcher whose head is wrapped.
set_option pp.match false
set_option pp.structureInstances false
set_option pp.fieldNotation false

def wrap (e : Expr) : Expr := .mdata (KVMap.empty.insert `adv (.ofBool true)) e
/-- `e` itself, wrapped whole (once and twice), with its head wrapped, and with its last argument
wrapped. -/
def variants (e : Expr) : List (String × Expr) :=
  [("plain", e), ("whole", wrap e), ("twice", wrap (wrap e)), ("head", mkAppN (wrap e.getAppFn) e.getAppArgs)] ++
  match e with | .app f a => [("arg", .app f (wrap a)), ("spine", .app (wrap f) a)] | .proj s i a => [("arg", .proj s i (wrap a))] | _ => []

def optE (o : Option Expr) : MessageData := match o with | some e => m!"some {e}" | none => "none"
/-- `reduceMatcher?`'s answer, the alternatives' variables it leaves in a stuck term named `alt`: the
numbers in their names are no part of the answer. -/
def matcherResult (r : ReduceMatcherResult) : MetaM MessageData := do
  let lctx ← getLCtx
  let name (e : Expr) : Expr := e.replace fun | .fvar id => if lctx.contains id then none else some (.const `alt []) | _ => none
  return match r with
    | .reduced e => m!"reduced {e}" | .stuck e => m!"stuck {name e}" | .notMatcher => "not a matcher" | .partialApp => "partial application"

/-- The metadata a result keeps, printed as a mark. -/
partial def marks (e : Expr) : Expr := e.replace fun | .mdata _ b => some (mkApp2 (.const ``id [1]) (.sort 0) (marks b)) | _ => none

def questions : List (String × (Expr → MetaM MessageData)) := [
  ("whnf", fun e => return m!"{marks (← whnf e)}"), ("whnfR", fun e => return m!"{marks (← whnfR e)}"),
  ("whnfCore", fun e => return m!"{marks (← whnfCore e)}"), ("whnfI", fun e => return m!"{marks (← whnfI e)}"),
  ("unfoldDefinition?", fun e => return optE ((← unfoldDefinition? e).map marks)),
  ("reduceMatcher?", fun e => do matcherResult (← reduceMatcher? e)),
  ("reduceRecMatcher?", fun e => return optE ((← reduceRecMatcher? e).map marks)),
  ("reduceNat?", fun e => return optE (← Meta.reduceNat? e)),
  ("reduceProj?", fun e => return optE ((← reduceProj? e).map marks)), ("unfoldProjInst?", fun e => return optE ((← unfoldProjInst? e).map marks)),
  ("inferType", fun e => return m!"{marks (← inferType e)}"), ("isProp", fun e => return m!"{← isProp e}"), ("isProof", fun e => return m!"{← isProof e}"),
  ("isType", fun e => return m!"{← isType e}"), ("isTypeFormer", fun e => return m!"{← isTypeFormer e}"),
  ("evalNat", fun e => return m!"{← evalNat e}"), ("getNatValue?", fun e => return m!"{← getNatValue? e}"), ("getIntValue?", fun e => return m!"{← getIntValue? e}"),
  ("isMatcherApp", fun e => return m!"{← isMatcherApp e}"), ("matchEq?", fun e => return m!"{(← matchEq? e).map (·.2)}"),
  ("isConstructorApp?", fun e => return m!"{(← isConstructorApp? e).map (·.name)}"), ("isConstructorApp'?", fun e => return m!"{(← isConstructorApp'? e).map (·.name)}"),
  ("reduce", fun e => return m!"{← reduce e}"), ("etaStruct", fun e => return m!"{marks (← instantiateMVars e)}"),
  ("cleanup", fun e => return m!"{marks e.cleanupAnnotations} {e.consumeMData.isMData} {e.getAppFn.isConst} {e.getAppFn'.isConst} {e.getAppNumArgs}"),
  ("projectCore?", fun e => return optE ((← projectCore? e 0).map marks)), ("delta?", fun e => return optE ((← delta? e).map marks)),
  ("headBeta", fun e => return m!"{marks e.headBeta} {e.isHeadBetaTarget} {e.isHeadBetaTarget true}"), ("isInstance", fun e => return m!"{(← isClass? (← inferType e))}"),
  ("isDefEq plain", fun e => return m!"{← isDefEq e e.consumeMData} {← withReducible (isDefEq e.consumeMData e)}")]

elab "#mdata_table " ts:term,+ : command => runTermElabM fun _ => do
  let mut out := #[]
  for t in ts.getElems do
    let e ← withoutErrToSorry (elabTerm t none)
    synthesizeSyntheticMVarsNoPostponing
    -- The term without the elaborator's own metadata.
    let e := (← instantiateMVars e).replace fun | .mdata _ b => some b | _ => none
    let mut lines := #[m!"{e}"]
    for (name, q) in questions do
      let mut answers : Array (String × String × MessageData) := #[]
      for (place, v) in variants e do
        let r ← withNewMCtxDepth (try addMessageContextFull (← q v) catch _ => pure "exception")
        answers := answers.push (place, ← r.toString, r)
      -- Only the places whose answer differs from the plain term's.
      let plain := answers[0]!
      lines := lines.push (answers.toList.drop 1 |>.foldl (fun m (place, s, r) => if s == plain.2.1 then m else m ++ m!"\n    {place}: {r}") m!"  {name}: {plain.2.2}")
    out := out ++ lines
  logInfo (.joinSep out.toList "\n")

structure Pt where
  x : Nat
  y : Nat
def pt : Pt := ⟨3, 4⟩
@[reducible] def ptR : Pt := ⟨5, 6⟩
def f (n : Nat) : Nat := match n with | 0 => 10 | k + 1 => k
section
variable (n : Nat) (o : Option Nat) (p : Pt) (g : Nat → Nat)
#mdata_table (match (5 : Nat) with | 0 => 1 | n + 1 => n), (match o with | none => 1 | some x => x), f 3, f n, 2 + 3, n + 2, (7 : Nat), (-3 : Int), pt.x, ptR.y, p.x, Pt.mk n 2,
  (fun x => x + 1) n, g n, List.map g [n], n = n, (Nat → Nat), Nat, True, some n, (inferInstance : Add Nat), Nat.succ 4, Nat.rec (motive := fun _ => Nat) 0 (fun _ r => r + 1) 2, (rfl : n = n), Quot.lift (r := fun (_ _ : Nat) => True) (fun _ => 5) (fun _ _ _ => rfl) (Quot.mk _ 1)
end
