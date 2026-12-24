-- min-lean: 4.36.0 (Lean has HTML since then)
/-
spec 002 FR36: what `Html.rewritePostM` and `Html.Syntax.Content.view` ask of a monad, in order (as in
monad_steps_of_single_functions.lean).
-/
import Lean
open Lean Meta Elab Command

structure Log (α : Type) where
  log : String
  val : Option α
def cat (n : String) (xs : List String) : String :=
  let s := s!"{n}({",".intercalate xs})"
  if s.length ≤ 300 then s else s!"{s.take 60}..{s.length} {hash s}"
instance : Monad Log where
  pure x := ⟨"p", some x⟩
  bind x f := match x.val with
    | some a => let y := f a; ⟨cat "b" [x.log, y.log], y.val⟩
    | none => ⟨cat "b" [x.log], none⟩
  map f x := ⟨cat "m" [x.log], x.val.map f⟩
  mapConst a x := ⟨cat "c" [x.log], x.val.map fun _ => a⟩
  seq f x := let y := x (); ⟨cat "s" [f.log, y.log], do return (← f.val) (← y.val)⟩
  seqLeft x y := let y := y (); ⟨cat "l" [x.log, y.log], do let a ← x.val; let _ ← y.val; return a⟩
  seqRight x y := let y := y (); ⟨cat "r" [x.log, y.log], do let _ ← x.val; y.val⟩
def step {α : Type} (s : String) (a : α) : Log α := ⟨s, some a⟩
def say [ToString α] (what : String) (x : Log α) : IO Unit := IO.println s!"{what}: {x.val} {x.log}"
instance : ToString PUnit := ⟨fun _ => "()"⟩

-- the monad's other operations, each a step with a name of its own
instance : MonadExceptOf Exception Log := ⟨fun _ => ⟨"throw", none⟩, fun x h => match x.val with
  | some _ => ⟨cat "try" [x.log], x.val⟩
  | none => let y := h default; ⟨cat "try" [x.log, y.log], y.val⟩⟩
instance : MonadRef Log := ⟨step "ref" (.atom .none "r"), fun s x => ⟨cat s!"at {s.getAtomVal}" [x.log], x.val⟩⟩
instance : AddMessageContext Log := ⟨fun m => step "context" m⟩
instance : MonadError Log := {}
instance : MonadOptions Log := by first | exact ⟨step "options" {}, step "all options" {}⟩ | exact ⟨step "options" {}⟩
def param (i : Nat) : FVarId := ⟨.num `x i⟩
instance : MonadLCtx Log := ⟨step "lctx" ((List.range 4).foldl (fun c i => c.mkLocalDecl (param i) (.mkSimple s!"x{i}") (.sort 0)) {})⟩

class Functions (m : Type → Type) [Monad m] [MonadError m] [MonadOptions m] [AddMessageContext m] where
  rewritePostM : (Html → m Html) → Html → m Html
  view : Html.Syntax.Content → m (Array Html.Syntax.ContentItemView)
@[noinline, nospecialize] instance functions {m : Type → Type} [Monad m] [MonadError m] [MonadOptions m] [AddMessageContext m] : Functions m where
  rewritePostM := Html.rewritePostM
  view := Html.Syntax.Content.view

@[noinline, nospecialize] def run (l : Functions Log) (html : Array Syntax) : IO Unit := do
  let page : Html := .seq #[.text "a", .element "e" #[] (.seq #[.raw "r", .text "b"]), .seq #[]]
  let changed := l.rewritePostM (fun h => step (match h with | .seq s => s!"seq {s.size}" | .text t => t | .raw r => r | .element t .. => t)
    (match h with | .text t => .text (t ++ "!") | h => h)) page
  say "rewritePostM" ⟨changed.log, changed.val.map fun h => (toJson h).compress⟩
  for stx in html do
    let r := l.view ⟨stx⟩
    say s!"view {stx.getNumArgs}" ⟨r.log, r.val.map (·.size)⟩

run_cmd do
  let env ← getEnv
  let parse (s : String) : CommandElabM Syntax := do ofExcept (Parser.runParserCategory env `term s)
  let mut html := #[]
  for t in ["a <!-- c --> b", "<b>x</b><i/>", "x<b/><!-- d -->y{3}{... f}z", "{a}"] do
    let some c := (← parse s!"html%\{{t}}").find? (·.isOfKind `Lean.Html.Syntax.content) | throwError "no content"
    html := html.push c
  run inferInstance html
