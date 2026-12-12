import Lean

/-!
spec 002 FR16: Basic.lean's monad-generic declarations called from Lean through `evalConst`, so
the generic compiled entries run instead of an inlined copy. Each value is read as `NonScalar`
and cast to the monomorphic instance of its type, with `Unit` where an erased argument is passed.
The monad is `StateM (Array String)`, which records what each traversal visits. Covered:
Code.forM and its go, in order through a local function, a `let` and a `cases`;
Alt.forCodeM and Alt.mapCodeM; DeclValue.mapCode, mapCodeM, forCodeM and isCodeAndM (code and
extern values); and Purity.withAssertPurity when the purities agree (a mismatch panics, and the
panic's backtrace is machine-specific).
-/

open Lean Compiler LCNF

abbrev S := StateM (Array String)

def nat : Expr := .const ``Nat []

def kind : Code .pure → String
  | .let d _ => s!"let {d.binderName}"
  | .fun d _ _ => s!"fun {d.binderName}"
  | .jp d _ => s!"jp {d.binderName}"
  | .cases _ => "cases"
  | .return _ => "return"
  | .jmp .. => "jmp"
  | .unreach _ => "unreach"
  | _ => "other"

unsafe def run (forM go altFor altMap mapCode mapCodeM forCodeM isCodeAndM assertPurity : NonScalar) (code : Code .pure) (alt : Alt .pure) : IO Unit := do
  let forM : Unit → Purity → Monad S → Code .pure → (Code .pure → S Unit) → S Unit := unsafeCast forM
  let go : Unit → Purity → Monad S → (Code .pure → S Unit) → Code .pure → S Unit := unsafeCast go
  let altFor : Unit → Purity → Monad S → Alt .pure → (Code .pure → S Unit) → S Unit := unsafeCast altFor
  let altMap : Unit → Purity → Monad S → Alt .pure → (Code .pure → S (Code .pure)) → S (Alt .pure) := unsafeCast altMap
  let mapCode : Purity → (Code .pure → Code .pure) → DeclValue .pure → DeclValue .pure := unsafeCast mapCode
  let mapCodeM : Unit → Purity → Monad S → (Code .pure → S (Code .pure)) → DeclValue .pure → S (DeclValue .pure) := unsafeCast mapCodeM
  let forCodeM : Unit → Purity → Monad S → (Code .pure → S Unit) → DeclValue .pure → S Unit := unsafeCast forCodeM
  let isCodeAndM : Unit → Purity → Monad S → DeclValue .pure → (Code .pure → S Bool) → S Bool := unsafeCast isCodeAndM
  let assertPurity : Unit → Inhabited String → Purity → Purity → (Unit → String) → String := unsafeCast assertPurity
  let record (c : Code .pure) : S Unit := modify (·.push (kind c))
  let ((), s₁) := (forM () .pure inferInstance code record).run #[]
  let ((), s₂) := (go () .pure inferInstance record code).run #[]
  IO.println s!"Code.forM: {s₁}"
  IO.println s!"Code.forM.go: {s₂}"
  let ((), s₃) := (altFor () .pure inferInstance alt record).run #[]
  let (alt', s₄) := (altMap () .pure inferInstance alt (fun c => do record c; return .unreach nat)).run #[]
  IO.println s!"Alt.forCodeM: {s₃}; Alt.mapCodeM: {s₄}, now {kind alt'.getCode}"
  let v : DeclValue .pure := .code code
  let e : DeclValue .pure := .extern { entries := [] }
  let show' : DeclValue .pure → String
    | .code c => s!"code {kind c}"
    | .extern _ => "extern"
  IO.println s!"DeclValue.mapCode: {show' (mapCode .pure (fun _ => .unreach nat) v)}, {show' (mapCode .pure (fun _ => .unreach nat) e)}"
  let (v', s₅) := (mapCodeM () .pure inferInstance (fun c => do record c; return .unreach nat) v).run #[]
  let (e', s₆) := (mapCodeM () .pure inferInstance (fun c => do record c; return .unreach nat) e).run #[]
  IO.println s!"DeclValue.mapCodeM: {show' v'} {s₅}, {show' e'} {s₆}"
  let ((), s₇) := (forCodeM () .pure inferInstance record v).run #[]
  let ((), s₈) := (forCodeM () .pure inferInstance record e).run #[]
  IO.println s!"DeclValue.forCodeM: {s₇} {s₈}"
  let (b₁, _) := (isCodeAndM () .pure inferInstance v (fun _ => pure true)).run #[]
  let (b₂, _) := (isCodeAndM () .pure inferInstance e (fun _ => pure true)).run #[]
  IO.println s!"DeclValue.isCodeAndM: {b₁} {b₂}"
  IO.println s!"Purity.withAssertPurity: {assertPurity () ⟨"default"⟩ .pure .pure (fun _ => "agreed")}"

#eval show CoreM Unit from do
  let get (n : Name) : CoreM NonScalar := unsafe evalConst NonScalar n
  let (code, alt) ← (do
    let x : Param .pure ← mkParam `x nat false
    let p : Param .pure ← mkParam `p nat false
    let f ← mkAuxFunDecl #[p] (.return p.fvarId : Code .pure)
    let a ← mkLetDecl `a nat (.const ``Nat.zero [] #[] : LetValue .pure)
    let alt₁ : Alt .pure := .alt ``Nat.zero #[] (.return a.fvarId)
    let alt₂ : Alt .pure := .default (.unreach nat)
    let cs : Cases .pure := ⟨``Nat, nat, x.fvarId, #[alt₁, alt₂]⟩
    return ((.fun f (.let a (.cases cs)) : Code .pure), alt₁) : CompilerM _).run
  unsafe run (← get ``Lean.Compiler.LCNF.Code.forM)
    (← get (mkPrivateNameCore `Lean.Compiler.LCNF.Basic `Lean.Compiler.LCNF.Code.forM.go))
    (← get ``Lean.Compiler.LCNF.Alt.forCodeM) (← get ``Lean.Compiler.LCNF.Alt.mapCodeM)
    (← get ``Lean.Compiler.LCNF.DeclValue.mapCode) (← get ``Lean.Compiler.LCNF.DeclValue.mapCodeM)
    (← get ``Lean.Compiler.LCNF.DeclValue.forCodeM) (← get ``Lean.Compiler.LCNF.DeclValue.isCodeAndM)
    (← get ``Lean.Compiler.LCNF.Purity.withAssertPurity) code alt
