/-
spec 002 FR36: what `MatcherApp.transform` asks of a monad, in order. This one is `MetaM` with a book in which each of its operations writes
what it was: one `bind` more or less, or one lifted action for two, shows here and nowhere else.
-/
import Lean
open Lean Meta Elab Command

/-- `MetaM` that writes down what it's asked for. -/
def Book (α : Type) := ReaderT (IO.Ref (Array String)) MetaM α
def write (s : String) : Book Unit := fun r => r.modify (·.push s)
/-- `x`, with what it asks for in brackets behind `n`. -/
def inside {α : Type} (n : String) (x : Book α) : Book α := fun r => do
  r.modify (·.push (n ++ "("))
  let a ← try x r catch e => r.modify (·.push "!)"); throw e
  r.modify (·.push ")")
  return a
instance : Monad Book where
  pure a := fun r => do r.modify (·.push "p"); return a
  bind x f := inside "b" fun r => do let a ← x r; r.modify (·.push ","); f a r
  map f x := inside "m" fun r => return f (← x r)
  seqRight x y := inside "r" fun r => do let _ ← x r; y () r
instance : MonadLift MetaM Book := ⟨fun x => inside "meta" fun _ => x⟩
instance : MonadControl MetaM Book where
  stM α := α
  liftWith f := inside "with" fun r => f fun x => x r
  restoreM x := inside "back" fun _ => x
instance : MonadExceptOf Exception Book where
  throw e := inside "throw" fun _ => throw e
  tryCatch x h := inside "try" fun r => tryCatch (x r) fun e => h e r
instance : MonadRef Book := ⟨inside "ref" fun _ => getRef, fun s x => inside "at" fun r => withRef s (x r)⟩
instance : AddMessageContext Book := ⟨fun m => inside "context" fun _ => addMessageContext m⟩
instance : MonadError Book := {}
instance : MonadEnv Book := ⟨inside "env" fun _ => getEnv, fun f => inside "Env" fun _ => modifyEnv f⟩
instance : MonadLog Book := { (inferInstance : MonadRef Book) with
  getFileMap := inside "map" fun _ => getFileMap, getFileName := inside "name" fun _ => getFileName, hasErrors := inside "errors" fun _ => MonadLog.hasErrors
  logMessage := fun m => inside "log" fun _ => logMessage m }
instance : MonadOptions Book := by first
  | exact ⟨inside "options" fun _ => getOptions, inside "all options" fun _ => getOptions⟩
  | exact ⟨inside "options" fun _ => getOptions⟩

/-- A class's field holds the function: called by name, the compiler makes a copy of it for its monad, and slean's own code isn't reached. -/
class Transforms (m : Type → Type) where
  transform : MatcherApp → Bool → Bool → (Expr → m Expr) → (Array Expr → Expr → m Expr) →
    (Nat → Expr → MatcherApp.TransformAltFVars → Expr → m Expr) → (Array Expr → m (Array Expr)) → m MatcherApp
@[noinline, nospecialize] instance transforms {m : Type → Type} [MonadLiftT MetaM m] [MonadControlT MetaM m] [Monad m] [MonadError m] [MonadEnv m] [MonadLog m]
    [AddMessageContext m] [MonadOptions m] : Transforms m :=
  ⟨fun a s e p mo al r => a.transform s e p mo al r⟩
@[noinline, nospecialize] def run (l : Transforms Book) (a : MatcherApp) (splitter equations : Bool) (how : Nat) : Book MatcherApp :=
  let named {α : Type} (s : String) (x : Book α) : Book α := inside s x
  l.transform a splitter equations (fun e => named "on param" (if how == 1 then throwError "no param" else pure e))
    (fun xs e => named s!"on motive {xs.size}" (if how == 2 then return mkConst ``Nat else pure e))
    (fun i t f e => named s!"on alt {i} {f.args.size} {f.fields.size} {f.overlaps.size} {f.discrEqs.size} {f.extraEqs.size}" do
      if how == 3 then throwError "no alternative {t}" else pure e)
    (fun r => named s!"on remaining {r.size}" (pure r))

set_option linter.unusedVariables false
def one (n : Nat) (h : 0 < n) : Nat := match n, h with | k + 1, _ => k
def two (n m : Nat) : Nat := match n, m with | 0, k => k | k + 1, 0 => k | k + 1, l => k + l
def named (n : Nat) : Nat := match h : n with | 0 => 0 | k + 1 => k + n
def over (l : List Nat) (f : Nat → Nat) : Nat := (match l with | [] => fun (g : Nat → Nat) => g 0 | a :: _ => fun g => g a) f
def pairs (x : Option (Nat × Nat)) : Nat := match x with | none => 0 | some (a, b) => a + b
inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons : α → Vec α n → Vec α (n + 1)
def first (v : Vec Nat (n + 1)) : Nat := match v with | .cons a _ => a
def lit (n : Nat) (s : String) : Bool := match n, s with | 5, "a" => true | _, _ => false
def cases (n : Nat) : Nat := @Nat.casesOn (fun _ => Nat) n 0 fun k => k
run_cmd liftTermElabM do
  for n in [``one, ``two, ``named, ``over, ``pairs, ``first, ``lit, ``cases] do
    let some v := (← getConstInfo n).value? | continue
    lambdaTelescope v fun _ e => do
      let some a ← matchMatcherApp? (alsoCasesOn := true) e | IO.println s!"{n}: no matcher"; return
      let odd (a : MatcherApp) : List (String × MatcherApp) := [("", a),
        (" less discriminants", { a with discrs := a.discrs.pop }), (" no infos", { a with discrInfos := #[] }), (" less alternatives", { a with alts := a.alts.pop }),
        (" another matcher", { a with matcherName := `none }), (" a level past the end", { a with uElimPos? := some 7 }), (" less shapes", { a with altInfos := a.altInfos.pop }),
        (" overlaps", { a with altInfos := a.altInfos.map ({ · with numOverlaps := 1 }) }), (" more fields", { a with altInfos := a.altInfos.map ({ · with numFields := 0 }) }),
        (" no motive", { a with motive := mkConst ``Nat }), (" alternatives of others", { a with alts := a.alts.map fun _ => mkConst ``Nat })]
      for (what, a) in odd a do
        for (s, q) in [(false, false), (false, true), (true, false), (true, true)] do
          for how in (if what.isEmpty then [0, 1, 2, 3] else [0]) do
            let book ← IO.mkRef #[]
            let said ← try
                let r ← run inferInstance a s q how book
                pure s!"{← withOptions (·.setBool `pp.match false) (ppExpr r.toExpr)} {r.discrInfos.map (·.hName?)} {r.remaining.size}"
              catch e => pure s!"throws {← e.toMessageData.toString}"
            let steps := "".intercalate (← book.get).toList
            let said := (said.replace "\n" " ").take 300
            IO.println s!"{n}{what} splitter {s} equations {q} {how}: {said} | {steps.take 260}..{steps.length} {hash steps}"
