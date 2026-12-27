import Lean
open Lean

/-! Random terms with metadata whose syntax stands somewhere, which Lean's `==` leaves out, or says something else, which it doesn't: whose
metadata `Kernel.whnf`, `Kernel.check` and the constants of an inductive type have. -/
set_option linter.unusedVariables false
noncomputable section
axiom x0 : Nat
axiom x1 : Nat
axiom P : Nat → Type
axiom mk : (n : Nat) → P n
def idf (n : Nat) (p : P n) : P n := p
@[irreducible] def fst' (n : Nat) (p q : P n) : P n := p
def snd' (n : Nat) (p q : P n) : P n := q
structure S (n : Nat) where
  a : P n
  b : P n
inductive Box (n : Nat) (α : Type) where
  | mk : α → P n → Box n α
  | nil
structure Two (α β : Type) where
  a : α
  b : β
end

structure G where
  s : UInt64
abbrev M := StateM G
def below (n : Nat) : M Nat := do
  let s : UInt64 := (← get).s
  let s := s ^^^ (s >>> 12)
  let s := s ^^^ (s <<< 25)
  let s := s ^^^ (s >>> 27)
  set ({ s } : G)
  return ((s * 0x2545F4914F6CDD1D) >>> 7).toNat % n

/-- A map: its syntax's kind says something, and its place doesn't, to `==`. -/
def map (kind place : Nat) : KVMap :=
  KVMap.empty.insert `k (.ofSyntax (.node (.synthetic ⟨place⟩ ⟨place + 1⟩) (.num `kind kind) #[]))
def at' (e : Expr) : M Expr := do
  match ← below 6 with
  | 0 => return e
  | 1 => return .mdata (map 1 (← below 6)) e
  | _ => return .mdata (map 0 (← below 6)) e

partial def says : Expr → String
  | .mdata m x => s!"[{m.entries.map fun (_, v) => match v with
      | .ofSyntax s => s!"{s.getKind}@{(s.getPos?.map (fun (p : String.Pos.Raw) => p.byteIdx)).getD 99}" | v => toString v}]{says x}"
  | .app f a => s!"({says f} {says a})"
  | .const n _ => toString n
  | .lit (.natVal n) => toString n
  | .lam _ t b _ => s!"(fun {says t} => {says b})"
  | .forallE _ t b _ => s!"(all {says t}, {says b})"
  | .letE _ t v b _ => s!"(let {says t} := {says v}; {says b})"
  | .proj _ i e => s!"{says e}.{i}"
  | .bvar i => s!"#{i}"
  | .sort _ => "Sort"
  | e => toString e

def nat := mkConst ``Nat
def num (i : Nat) := mkConst (if i == 0 then ``x0 else ``x1)
/-- `P n`, and `n`, with metadata somewhere. -/
def n' (i : Nat) : M Expr := at' (num i)
def ty (i : Nat) : M Expr := do at' (.app (mkConst ``P) (← n' i))

/-- A term of type `P n`, `d` steps deep; `vs`: how many variables of that type there are around it. -/
partial def term (i d vs : Nat) : M Expr := do
  if d == 0 then
    if vs > 0 && (← below 2) == 0 then return ← at' (.bvar (← below vs))
    return ← at' (.app (mkConst ``mk) (← n' i))
  let one := do term i (← below d) vs
  let r ← match ← below 14 with
    | 0 => return mkApp2 (mkConst ``idf) (← n' i) (← one)
    | 1 => return mkApp3 (mkConst ``fst') (← n' i) (← one) (← one)
    | 2 => return mkApp3 (mkConst ``snd') (← n' i) (← one) (← one)
    | 3 | 4 => return .app (.lam `z (← ty i) (← term i (← below d) (vs + 1)) .default) (← one)
    | 5 | 6 => return .letE `z (← ty i) (← one) (← term i (← below d) (vs + 1)) false
    | 7 | 8 => return .proj ``S (← below 2) (← at' (mkApp3 (mkConst ``S.mk) (← n' i) (← one) (← one)))
    | 9 =>
      let c := mkConst (if (← below 2) == 0 then ``Bool.false else ``Bool.true)
      return mkApp4 (mkConst ``Bool.rec [1]) (.lam `b (mkConst ``Bool) (← ty i) .default) (← one) (← one) c
    | 10 => return .app (.app (mkConst (if (← below 2) == 0 then ``S.a else ``S.b)) (← n' i)) (mkApp3 (mkConst ``S.mk) (← n' i) (← one) (← one))
    | 11 => return mkApp2 (mkConst ``id [1]) (← ty i) (← one)
    | 12 => return .app (← at' (.lam `z (← ty i) (.bvar 0) .default)) (← one)
    | _ => return .app (mkConst ``mk) (← n' i)
  at' r
/-- A function or a pair, whose type is made of what is inferred. -/
partial def outer (d : Nat) : M Expr := do
  let i ← below 2
  match ← below 5 with
  | 0 => return .lam `z (← ty i) (← term i d 1) .default
  | 1 => return .lam `z (← ty i) (.lam `w (← ty i) (← term i d 2) .default) .default
  | 2 => return mkApp4 (mkConst ``Two.mk) (← ty i) (← ty i) (← term i d 0) (← term i d 0)
  | 3 => return .letE `z (← ty i) (← term i d 0) (.lam `w (← ty i) (← term i d 2) .default) false
  | _ => term i d 0

/-- The type of a field of the types `t` (their names). -/
partial def field (ts : List Name) (d : Nat) : M Expr := do
  let i ← below 2
  let t := mkConst ts[← below ts.length]!
  match ← below 9, d with
  | 0, _ | 1, _ => ty i
  | 2, _ => at' t
  | 3, _ => return .forallE `y (← ty i) (← at' t) .default
  | 4, _ => at' nat
  | 5, d + 1 | 6, d + 1 | 7, d + 1 => at' (mkApp2 (mkConst ``Box) (← n' i) (← field ts d))
  | _, d + 1 => at' (mkApp2 (mkConst ``Two) (← field ts d) (← field ts d))
  | _, _ => at' t

def block (k : Nat) : M Declaration := do
  let names := (List.range (1 + (← below 2))).map fun j => Name.num (.num `T k) j
  let mut types := []
  for n in names do
    let mut ctors := []
    for c in [0:1 + (← below 3)] do
      let mut type := mkConst n
      for f in [0:← below 4] do type := .forallE (.num `f f) (← field names 2) type (if (← below 3) == 0 then .implicit else .default)
      ctors := { name := .num n c, type } :: ctors
    types := { name := n, type := ← at' (mkSort 1), ctors } :: types
  return .inductDecl [] 0 types false

run_meta do
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let first ← num "FIRST" 1
  let count ← num "COUNT" 200
  let env ← getEnv
  let err (e : Kernel.Exception) : CoreM String := return s!"error {((← (e.toMessageData {}).toString).take 60).toString.replace "\n" " "}"
  for i in [first : first + count] do
    let start : G := { s := UInt64.ofNat (i * 2 + 1) * 0x9E3779B97F4A7C15 }
    let ((e, e2), g) := (do return (← outer 5, ← outer 4) : M (Expr × Expr)).run start
    let whnf (env : Environment) (e : Expr) : CoreM String := do match Kernel.whnf env {} e with
      | .ok r => return says r
      | .error e => err e
    IO.println s!"{i} whnf {← whnf env e}"
    match Kernel.check env {} e with
    | .ok t =>
      IO.println s!"{i} type {says t}"
      -- a definition of it, and another one that names it
      let d (n : Name) (type value : Expr) : Declaration := .defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
      match env.addDeclCore 0 0 (d `d1 t e) none with
      | .ok env =>
        IO.println s!"{i} d1 {← whnf env (mkConst `d1)}"
        match Kernel.check env {} e2 with
        | .ok t2 => match env.addDeclCore 0 0 (d `d2 t2 (.app (.lam `z t e2 .default) (mkConst `d1))) none with
          | .ok env => IO.println s!"{i} d2 {← whnf env (mkConst `d2)}; {← whnf env (mkConst `d1)}"
          | .error e => IO.println s!"{i} d2 {← err e}"
        | .error e => IO.println s!"{i} e2 {← err e}"
      | .error e => IO.println s!"{i} d1 {← err e}"
    | .error x => IO.println s!"{i} type {← err x}"
    let (b, _) := (block i).run g
    match env.addDeclCore 0 0 b none with
    | .ok env' =>
      let .inductDecl _ _ types _ := b | continue
      let all := types.flatMap fun t => t.name :: t.ctors.map (·.name)
      let recs := types.map (.str ·.name "rec") ++ ((List.range 12).filterMap fun j => types.head?.map fun t => .str t.name s!"rec_{j + 1}")
      for n in all ++ recs do
        if let some c := env'.toKernelEnv.find? n then
          IO.println s!"{i} {n} : {says c.type}"
          if let .recInfo r := c then for u in r.rules do IO.println s!"{i} {n} {u.ctor} => {says u.rhs}"
    | .error e => IO.println s!"{i} block {← err e}"
