import Lean
open Lean

/-!
Lean's own definitions of these names, with all that they're made of, in the format of `leanexport` (spec 014 FR63): `lean --run own.lean Nat.div
…`. Lean has `leanexport` since v4.35.0; this one runs in every release from v4.20.0 on. A theorem has its statement in the place of its proof,
a recursor no rules, and a type none of its five flags: nobody reads them here. Behind the last definition come the inductive types, and what their recursors alone have.
-/

structure Written where
  names : Std.HashMap Name Nat := (∅ : Std.HashMap Name Nat).insert .anonymous 0
  levels : Std.HashMap Level Nat := (∅ : Std.HashMap Level Nat).insert .zero 0
  terms : Std.HashMap Expr Nat := ∅
  constants : NameSet := {}
  todo : List Name := []
  /-- The blocks' types and constructors, written behind all definitions, with their recursors. -/
  blocks : Array (List Name × String) := #[]

abbrev M := StateT Written IO

def put (s : String) : M Unit := IO.println s

partial def name (n : Name) : M Nat := do
  if let some i := (← get).names[n]? then return i
  let (before, says) ← match n with
    | .str p s => pure (← name p, s!"\"str\":{(Json.str s).compress}")
    | .num p k => pure (← name p, s!"\"i\":{k}")
    | .anonymous => return 0
  let i := (← get).names.size
  let kind := if n.isNum then "num" else "str"
  put s!"\{\"in\":{i},\"{kind}\":\{\"pre\":{before},{says}}}"
  modify fun st => { st with names := st.names.insert n i }
  return i

partial def level (l : Level) : M Nat := do
  if let some i := (← get).levels[l]? then return i
  let says ← match l with
    | .succ a => pure s!"\"succ\":{← level a}"
    | .max a b => pure s!"\"max\":[{← level a},{← level b}]"
    | .imax a b => pure s!"\"imax\":[{← level a},{← level b}]"
    | .param n => pure s!"\"param\":{← name n}"
    | _ => throw (.userError "a level that no constant has")
  let i := (← get).levels.size
  put s!"\{\"il\":{i},{says}}"
  modify fun st => { st with levels := st.levels.insert l i }
  return i

def list (xs : List Nat) : String := "[" ++ ",".intercalate (xs.map toString) ++ "]"

def want (n : Name) : M Unit := modify fun st => { st with todo := n :: st.todo }

partial def term (e : Expr) : M Nat := do
  if let some i := (← get).terms[e]? then return i
  let binder (kind : String) (t b : Expr) : M String := return s!"\"{kind}\":\{\"binderInfo\":\"default\",\"name\":0,\"type\":{← term t},\"body\":{← term b}}"
  let says ← match e with
    | .bvar i => pure s!"\"bvar\":{i}"
    | .sort l => pure s!"\"sort\":{← level l}"
    | .const n ls => want n; pure s!"\"const\":\{\"name\":{← name n},\"us\":{list (← ls.mapM level)}}"
    | .app f a => pure s!"\"app\":\{\"fn\":{← term f},\"arg\":{← term a}}"
    | .lam _ t b _ => binder "lam" t b
    | .forallE _ t b _ => binder "forallE" t b
    | .letE _ t v b _ =>
      pure s!"\"letE\":\{\"name\":0,\"type\":{← term t},\"value\":{← term v},\"body\":{← term b},\"nondep\":false}"
    | .lit (.natVal n) => pure s!"\"natVal\":\"{n}\""
    | .lit (.strVal s) => pure s!"\"strVal\":{(Json.str s).compress}"
    | .mdata _ e => return ← term e
    | .proj s i e => want s; pure s!"\"proj\":\{\"typeName\":{← name s},\"idx\":{i},\"struct\":{← term e}}"
    | _ => throw (.userError "a term that no constant has")
  let i := (← get).terms.size
  put s!"\{\"ie\":{i},{says}}"
  modify fun st => { st with terms := st.terms.insert e i }
  return i

def val (c : ConstantVal) : M String :=
  return s!"\"name\":{← name c.name},\"levelParams\":{list (← c.levelParams.mapM name)},\"type\":{← term c.type}"

def all (xs : Array String) : String := "[" ++ ",".intercalate xs.toList ++ "]"

def block (env : Environment) (names : List Name) : M Unit := do
  let mut types := #[]
  let mut ctors := #[]
  for t in names do
    modify fun st => { st with constants := st.constants.insert t }
    let some (.inductInfo t) := env.find? t | throw (.userError s!"no type {t}")
    types := types.push s!"\{{← val t.toConstantVal},\"numParams\":{t.numParams},\"numIndices\":{t.numIndices},\"all\":{list (← names.mapM name)},\"ctors\":{list (← t.ctors.mapM name)},\"numNested\":0,\"isRec\":{t.isRec},\"isUnsafe\":{t.isUnsafe},\"isImpredicative\":false,\"isK\":false,\"hasProjections\":false,\"hasEta\":false,\"hasLargeElim\":false}"
    for c in t.ctors do
      let some (.ctorInfo c) := env.find? c | throw (.userError s!"no constructor {c}")
      ctors := ctors.push s!"\{{← val c.toConstantVal},\"induct\":{← name t.name},\"cidx\":{c.cidx},\"numParams\":{c.numParams},\"numFields\":{c.numFields},\"isUnsafe\":{c.isUnsafe}}"
  modify fun st => { st with blocks := st.blocks.push (names, s!"\"types\":{all types},\"ctors\":{all ctors}") }

def recursors (env : Environment) : M Unit := do
  for (names, says) in (← get).blocks do
    let mut recs := #[]
    for t in names do
      let some (.recInfo r) := env.find? (.str t "rec") | throw (.userError s!"no recursor of {t}")
      recs := recs.push s!"\{{← val r.toConstantVal},\"all\":{list (← names.mapM name)},\"numParams\":{r.numParams},\"numIndices\":{r.numIndices},\"numMotives\":{r.numMotives},\"numMinors\":{r.numMinors},\"rules\":[],\"k\":{r.k},\"isUnsafe\":{r.isUnsafe}}"
    put s!"\{\"inductive\":\{{says},\"recs\":{all recs}}}"

partial def constants (env : Environment) : M Unit := do
  let n :: rest := (← get).todo | return
  modify fun st => { st with todo := rest }
  unless (← get).constants.contains n do
    modify fun st => { st with constants := st.constants.insert n }
    let one (kind : String) (c : ConstantVal) (value : Expr) (says : String) : M Unit := do
      let value ← term value
      put s!"\{\"{kind}\":\{{← val c},\"all\":[{← name n}],{says}\"value\":{value}}}"
    match env.find? n with
    | some (.defnInfo v) =>
      let safety := match v.safety with | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial"
      one "def" v.toConstantVal v.value s!"\"hints\":\"abbrev\",\"safety\":\"{safety}\","
    | some (.thmInfo v) => one "thm" v.toConstantVal v.type ""
    | some (.inductInfo v) => block env v.all
    | some (.ctorInfo v) => want v.induct
    | some (.recInfo v) => v.all.forM want
    | _ => throw (.userError s!"{n}: no definition, theorem or type")
  constants env

unsafe def main (roots : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {}
  let version := (versionString.splitOn ",").head!
  IO.println s!"\{\"meta\":\{\"exporter\":\{\"name\":\"lean4export\",\"version\":\"3.2.0\"},\"format\":\{\"version\":\"3.2.0\"},\"lean\":\{\"githash\":\"\",\"version\":\"{version}\"}}}"
  -- (one that a release hasn't is left out: `String.ofList` came with v4.26.0)
  let roots := (roots.map String.toName).filter env.contains
  discard <| (do constants env; recursors env : M Unit).run { todo := roots }
