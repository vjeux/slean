import Lean
/-!
Two places where a port of slean's gave another value than Lean's text: the header of `grind`'s lists of terms with a line break in it (one piece in
Lean), and `visit` of `Sym`'s `replaceS'` on a term without parts, where Lean's `unreachable!` gives the default term and goes on.
(specs/002-port-structure/spec.md, FR36)
-/
open Lean Meta

/-- How a message is put together. -/
partial def shape : MessageData → String
  | .ofFormatWithInfos f => s!"text {repr f.fmt.pretty}"
  | .compose a b => s!"({shape a} + {shape b})"
  | .nest n m => s!"(nest {n} {shape m})"
  | .group m => s!"(group {shape m})"
  | .tagged n m => s!"(tag {n} {shape m})"
  | .trace d m ms => s!"trace {d.cls} {d.collapsed} [{shape m}] {ms.map shape}"
  | .ofLazy .. => "lazy"
  | _ => "other"
@[noinline, nospecialize] def app {α : Type} {β : Type} (f : α → β) (x : α) : β := f x

#eval show IO Unit from do
  for header in ["", "Facts", "x\ny", "\n", "a\n\n b\n", "é\r\n∀"] do
    IO.println (shape (app (fun h => Grind.ppExprArray `a h #[] `b true) header))
    IO.println (shape (app (fun h => Grind.ppExprArray `a h #[.bvar 0, mkNatLit 3] `b false) header))

elab "visit%" : term => return mkConst (mkPrivateNameCore `Lean.Meta.Sym.ReplaceS `Lean.Meta.Sym.visit)
abbrev Known := Std.HashMap (Sym.ExprPtr × Nat) Expr
abbrev Visit := Expr → Nat → (Expr → Nat → Sym.Internal.AlphaShareBuilderM (Option Expr)) → Known → Bool → Sym.AlphaShareCommon.Context → Sym.AlphaShareCommon.State →
  EStateM.Result Sym.AlphaShareCommon.Cache Sym.AlphaShareCommon.State (Expr × Known)
/-- `f` as a value: compiled code calls it by its name otherwise. -/
@[noinline, nospecialize] def answer (f : Visit) (e : Expr) (debug : Bool) (env : Environment) : String :=
  match f e 0 (fun _ _ => pure none) {} debug { env } {} with
  | .ok (r, known) s => s!"{r} {known.size} {s.set.isEmpty}"
  | .error _ s => s!"an error {s.set.isEmpty}"
#eval show MetaM Unit from do
  let env ← mkEmptyEnvironment
  for debug in [false, true] do
    for e in [Expr.sort .zero, .bvar 0, .fvar ⟨`x⟩, .mvar ⟨`m⟩, .const `Nat [], mkNatLit 3] do
      IO.println s!"{e} {debug}: {answer visit% e debug env}"
