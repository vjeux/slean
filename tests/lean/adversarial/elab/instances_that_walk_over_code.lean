import Lean
/-!
The nine instances of `TraverseFVar`, handed on as values, on each constructor of the compiler's types in both phases: the steps that they ask of a
monad, in their order, what they give, and which declarations the local context has afterwards. A `let` or a function whose arguments or parameters went
through `mapM` gets a place there, also where nothing changed: `mapM` makes another array.
(specs/002-port-structure/spec.md, FR36)
-/
open Lean Compiler LCNF

/-- A monad that writes down its steps. -/
structure Log (α : Type) where
  run : IO.Ref (Array String) → CompilerM α
def Log.say (s : String) : Log Unit := ⟨fun r => r.modify (·.push s)⟩
instance : Monad Log where
  pure a := ⟨fun r => do r.modify (·.push "pure"); return a⟩
  bind x f := ⟨fun r => do r.modify (·.push "bind("); let a ← x.run r; r.modify (·.push ")"); (f a).run r⟩
  map f x := ⟨fun r => do r.modify (·.push "map"); return f (← x.run r)⟩
  seqRight x y := ⟨fun r => do r.modify (·.push "seqRight"); discard <| x.run r; (y ()).run r⟩
instance : MonadLiftT CompilerM Log := ⟨fun x => ⟨fun r => do r.modify (·.push "lift"); x⟩⟩

/-- `f x` with a new name where `rename` says so -/
def named (rename : FVarId → Bool) (x : FVarId) : Log FVarId := ⟨fun r => do r.modify (·.push s!"f {x.name}"); return if rename x then ⟨x.name ++ `new⟩ else x⟩
def visited (x : FVarId) : Log Unit := ⟨fun r => r.modify (·.push s!"f {x.name}")⟩

def lctxOf (ids : List FVarId) : CompilerM String := do
  let c := (← get).lctx
  let f := ids.map fun x => (x.name, (c.funDeclsPure[x]?).isSome, (c.funDeclsImpure[x]?).isSome, (c.letDeclsPure[x]?).isSome, (c.letDeclsImpure[x]?).isSome, (c.paramsPure[x]?).isSome, (c.paramsImpure[x]?).isSome)
  return toString (f.filter fun (_, a, b, c, d, e, g) => a || b || c || d || e || g)

@[noinline, nospecialize] def mapped {α : Type} (i : TraverseFVar α) (rename : FVarId → Bool) (x : α) : Log α := i.mapFVarM (m := Log) (named rename) x
@[noinline, nospecialize] def walked {α : Type} (i : TraverseFVar α) (x : α) : Log Unit := i.forFVarM (m := Log) visited x

def x (n : Name) : FVarId := ⟨n⟩
def var (n : Name) : Lean.Expr := .fvar ⟨n⟩
def types : List Lean.Expr := [
  .const `T [], var `t, .app (var `t) (.const `T []), .app (.const `T []) (var `t), .app (var `t) (var `u), .lam `a (var `t) (.bvar 0) .default, .lam `a (var `t) (var `u) .default,
  .forallE `a (var `t) (var `u) .implicit, .forallE `a (.sort .zero) (.app (.bvar 0) (var `u)) .default, .mdata {} (var `t), .app (.mdata {} (var `t)) (var `u),
  .letE `a (var `t) (var `u) (.bvar 0) false, .proj `S 0 (var `t), .app (.mvar ⟨`m⟩) (var `u), .app (.lit (.natVal 3)) (var `t), .bvar 0]
section
abbrev argsP : List (Arg .pure) := [.erased, .fvar (x `a), .type (var `t), .type (.const `T [])]
abbrev argsI : List (Arg .impure) := [.erased, .fvar (x `a), .fvar (x `b)]
def ci : CtorInfo := { name := `C, cidx := 0, size := 2, usize := 0, ssize := 0 }
def valuesP : List (LetValue .pure) := [.lit (.nat 3), .erased, .proj `S 1 (x `s), .const `c [] #[], .const `c [.zero] argsP.toArray, .fvar (x `g) #[], .fvar (x `g) argsP.toArray]
def valuesI : List (LetValue .impure) := [.lit (.nat 3), .erased, .oproj 1 (x `s), .sproj 1 8 (x `s), .uproj 2 (x `s), .pap `c argsI.toArray, .fap `c #[], .fap `c argsI.toArray, .fvar (x `g) argsI.toArray,
  .ctor ci argsI.toArray, .reset 2 (x `s), .reuse (x `s) ci true argsI.toArray, .box (.const `UInt8 []) (x `s), .unbox (x `s), .isShared (x `s)]
def params (pu : Purity) : Array (LCNF.Param pu) := #[{ fvarId := x `p, binderName := `p, type := .const `T [], borrow := false }, { fvarId := x `q, binderName := `q, type := .app (.const `T []) (var `t), borrow := true }]
def decls {pu : Purity} (vs : List (LetValue pu)) : List (LCNF.LetDecl pu) := vs.map fun value => { fvarId := x `l, binderName := `l, type := .app (.const `T []) (var `t), value }
def declsP := decls valuesP
def declsI := decls valuesI
def last (pu : Purity) : Code pu := .return (x `z)
def funs (pu : Purity) : List (LCNF.FunDecl pu) :=
  [.mk (x `h) `h #[] (.const `T []) (.return (x `a)), .mk (x `h) `h (params pu) (.const `T []) (.return (x `a)), .mk (x `h) `h ((params pu).extract 0 1) (.const `T []) (.return (x `p)), .mk (x `h) `h (params pu) (var `u) (.unreach (var `w))]
def codes {pu : Purity} (args : List (Arg pu)) (ds : List (LCNF.LetDecl pu)) : List (Code pu) :=
  [.return (x `r), .unreach (var `t), .unreach (.const `T []), .jmp (x `j) #[], .jmp (x `j) args.toArray]
  ++ ds.map (fun d => .let d (last pu)) ++ (funs pu).map (fun d => .jp d (last pu))
  ++ [.cases (.mk `C (var `t) (x `d) #[]), .cases (.mk `C (.const `T []) (x `d) #[.default (last pu)])]
def codesP : List (Code .pure) := codes argsP declsP ++ (funs .pure).map (fun d => .fun d (last .pure))
  ++ [.cases (.mk `C (var `t) (x `d) #[.alt `C.mk (params .pure) (.return (x `p)), .alt `C.nil #[] (last .pure), .default (last .pure)])]
def codesI : List (Code .impure) := codes argsI declsI ++ [.cases (.mk `C (var `t) (x `d) #[.ctorAlt ci (last .impure), .default (.return (x `p))]),
  .sset (x `s) 1 8 (x `y) (var `t) (last .impure), .uset (x `s) 1 (x `y) (last .impure), .oset (x `s) 1 (.fvar (x `y)) (last .impure), .oset (x `s) 1 .erased (last .impure),
  .setTag (x `s) 1 (last .impure), .inc (x `s) 2 true false (last .impure), .dec (x `s) 1 false true none (last .impure), .dec (x `s) 1 true false (some 2) (last .impure), .del (x `s) (last .impure)]
def codeDeclsP : List (CodeDecl .pure) := declsP.map (fun d => .let d) ++ (funs .pure).map (fun d => .jp d) ++ (funs .pure).map (fun d => .fun d)
def codeDeclsI : List (CodeDecl .impure) := declsI.map (fun d => .let d) ++ (funs .impure).map (fun d => .jp d) ++
  [.sset (x `s) 1 8 (x `y) (var `t), .uset (x `s) 1 (x `y), .oset (x `s) 1 (.fvar (x `y)), .oset (x `s) 1 .erased, .setTag (x `s) 1, .inc (x `s) 2 true false, .dec (x `s) 1 false true none, .dec (x `s) 1 true false (some 2), .del (x `s)]
def altsP : List (Alt .pure) := [.default (last .pure), .alt `C.mk (params .pure) (.return (x `p)), .alt `C.nil #[] (last .pure)]
def altsI : List (Alt .impure) := [.default (last .impure), .ctorAlt ci (last .impure)]
end

partial def showExpr : Lean.Expr → String
  | .app f a => s!"({showExpr f} {showExpr a})"
  | .lam n t b bi => s!"(fun {n} {showExpr t} {showExpr b} {repr bi})"
  | .forallE n t b bi => s!"(pi {n} {showExpr t} {showExpr b} {repr bi})"
  | .letE n t v b d => s!"(let {n} {showExpr t} {showExpr v} {showExpr b} {d})"
  | .mdata _ e => s!"(mdata {showExpr e})"
  | .proj s i e => s!"(proj {s} {i} {showExpr e})"
  | .fvar x => s!"${x.name}"
  | .mvar m => s!"?{m.name}"
  | e => toString e
def showArg {pu} : Arg pu → String
  | .erased => "◾" | .fvar x => x.name.toString | .type e _ => s!"type {showExpr e}"
def showArgs {pu} (a : Array (Arg pu)) : String := toString (a.map showArg)
def showInfo (i : CtorInfo) : String := s!"{i.name} {i.cidx} {i.size} {i.usize} {i.ssize}"
def showValue {pu} : LetValue pu → String
  | .lit (.nat n) => s!"{n}" | .lit _ => "lit" | .erased => "◾"
  | .proj s i x _ => s!"proj {s} {i} {x.name}" | .const c us a _ => s!"const {c} {us} {showArgs a}" | .fvar f a => s!"fvar {f.name} {showArgs a}"
  | .ctor i a _ => s!"ctor {showInfo i} {showArgs a}" | .oproj i x _ => s!"oproj {i} {x.name}" | .uproj i x _ => s!"uproj {i} {x.name}" | .sproj n o x _ => s!"sproj {n} {o} {x.name}"
  | .fap c a _ => s!"fap {c} {showArgs a}" | .pap c a _ => s!"pap {c} {showArgs a}" | .reset n x _ => s!"reset {n} {x.name}" | .reuse x i u a _ => s!"reuse {x.name} {showInfo i} {u} {showArgs a}"
  | .box t x _ => s!"box {showExpr t} {x.name}" | .unbox x _ => s!"unbox {x.name}" | .isShared x _ => s!"isShared {x.name}"
def showParam {pu} (p : LCNF.Param pu) : String := s!"{p.fvarId.name}:{p.binderName}:{showExpr p.type}:{p.borrow}"
def showLet {pu} (d : LCNF.LetDecl pu) : String := s!"{d.fvarId.name}:{d.binderName}:{showExpr d.type} := {showValue d.value}"
mutual
partial def showFun {pu} (d : LCNF.FunDecl pu) : String := s!"{d.fvarId.name}:{d.binderName}:{d.params.map showParam}:{showExpr d.type} := {showCode d.value}"
partial def showAlt {pu} : Alt pu → String
  | .alt c ps k _ => s!"alt {c} {ps.map showParam} {showCode k}" | .default k => s!"default {showCode k}" | .ctorAlt i k _ => s!"ctorAlt {showInfo i} {showCode k}"
partial def showCode {pu} : Code pu → String
  | .let d k => s!"let {showLet d}; {showCode k}" | .fun d k _ => s!"fun {showFun d}; {showCode k}" | .jp d k => s!"jp {showFun d}; {showCode k}"
  | .jmp j a => s!"jmp {j.name} {showArgs a}" | .cases cs => s!"cases {cs.typeName} {showExpr cs.resultType} {cs.discr.name} {cs.alts.toList.map showAlt}"
  | .return x => s!"return {x.name}" | .unreach t => s!"unreach {showExpr t}"
  | .sset x i o y t k _ => s!"sset {x.name} {i} {o} {y.name} {showExpr t}; {showCode k}" | .uset x i y k _ => s!"uset {x.name} {i} {y.name}; {showCode k}" | .oset x i y k _ => s!"oset {x.name} {i} {showArg y}; {showCode k}"
  | .setTag x c k _ => s!"setTag {x.name} {c}; {showCode k}" | .inc x n c p k _ => s!"inc {x.name} {n} {c} {p}; {showCode k}" | .dec x n c p o k _ => s!"dec {x.name} {n} {c} {p} {o}; {showCode k}" | .del x k _ => s!"del {x.name}; {showCode k}"
end
def showDecl {pu} : CodeDecl pu → String
  | .let d => s!"let {showLet d}" | .fun d _ => s!"fun {showFun d}" | .jp d => s!"jp {showFun d}"
  | .sset x i o y t _ => s!"sset {x.name} {i} {o} {y.name} {showExpr t}" | .uset x i y _ => s!"uset {x.name} {i} {y.name}" | .oset x i y _ => s!"oset {x.name} {i} {showArg y}"
  | .setTag x c _ => s!"setTag {x.name} {c}" | .inc x n c p _ => s!"inc {x.name} {n} {c} {p}" | .dec x n c p o _ => s!"dec {x.name} {n} {c} {p} {o}" | .del x _ => s!"del {x.name}"

def ids : List FVarId := [`h, `l, `p, `q].map x
def run {α : Type} (what : String) (i : TraverseFVar α) (sh : α → String) (xs : List α) : CoreM Unit := do
  let mut n := 0
  for a in xs do
    for (r, rename) in [("same", fun _ => false), ("all", fun _ => true), ("a", fun (x : FVarId) => x.name == `a || x.name == `t)] do
      let line ← CompilerM.run (phase := .mono) do
        let log ← IO.mkRef #[]
        let res ← try sh <$> (mapped i rename a).run log catch e => return s!"throws {← e.toMessageData.toString}"
        return s!"{res} | {(← log.get).toList} | {← lctxOf ids}"
      IO.println s!"{what} {n} map {r}: {line}"
    let line ← CompilerM.run (phase := .mono) do
      let log ← IO.mkRef #[]
      (walked i a).run log
      return s!"{(← log.get).toList}"
    IO.println s!"{what} {n} for: {line}"
    n := n + 1
#eval run "expr" instTraverseFVarExpr showExpr types
#eval run "arg pure" (@instTraverseFVarArg .pure) showArg argsP
#eval run "arg impure" (@instTraverseFVarArg .impure) showArg argsI
#eval run "value pure" (@instTraverseFVarLetValue .pure) showValue valuesP
#eval run "value impure" (@instTraverseFVarLetValue .impure) showValue valuesI
#eval run "let pure" (@instTraverseFVarLetDecl .pure) showLet declsP
#eval run "let impure" (@instTraverseFVarLetDecl .impure) showLet declsI
#eval run "param pure" (@instTraverseFVarParam .pure) showParam (params .pure).toList
#eval run "param impure" (@instTraverseFVarParam .impure) showParam (params .impure).toList
#eval run "fun pure" (@instTraverseFVarFunDecl .pure) showFun (funs .pure)
#eval run "fun impure" (@instTraverseFVarFunDecl .impure) showFun (funs .impure)
#eval run "code pure" (@instTraverseFVarCode .pure) showCode codesP
#eval run "code impure" (@instTraverseFVarCode .impure) showCode codesI
#eval run "decl pure" (@instTraverseFVarCodeDecl .pure) showDecl codeDeclsP
#eval run "decl impure" (@instTraverseFVarCodeDecl .impure) showDecl codeDeclsI
#eval run "alt pure" (@instTraverseFVarAlt .pure) showAlt altsP
#eval run "alt impure" (@instTraverseFVarAlt .impure) showAlt altsI
