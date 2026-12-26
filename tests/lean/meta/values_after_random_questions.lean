import Lean
/-! Random terms with metavariables whose values stand for other metavariables, asked of `Meta` in many ways: what's said, and whether each value was gone
through. Metavariables of an outer depth, so that comparisons wait; every question in a state of its own, and four in a row in the same state. -/
open Lean Meta
set_option Elab.async false
set_option maxHeartbeats 4000000

axiom any {p : Prop} : p
class Of (n : Nat) (m : outParam Nat) : Prop where
  h : n = m
instance : Of 0 4 := ⟨any⟩
instance [Of n m] : Of (n + 1) m := ⟨any⟩
class Wrap (α : Type) where
  w : α → Nat
instance : Wrap Nat := ⟨id⟩
instance [Wrap α] : Wrap (List α) := ⟨fun _ => 1⟩
instance [Wrap α] [Wrap β] : Wrap (α × β) := ⟨fun _ => 2⟩
@[irreducible] def fn (n m : Nat) : Nat := n + m
@[irreducible] def hid (n : Nat) : Nat := n
@[reducible] def red (n : Nat) : Nat := n
def plain (n : Nat) : Nat := n + 1

structure Pool where
  nats : Array Expr
  funs : Array Expr
  types : Array Expr
abbrev Rand := StateM UInt64
def next (k : Nat) : Rand Nat := modifyGet fun (s : UInt64) => let s : UInt64 := s * 6364136223846793005 + 1442695040888963407; ((s >>> 33).toNat % k, s)

def nat := mkConst ``Nat
def lit (n : Nat) : Expr := mkNatLit n
def add (a b : Expr) := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat (mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)) a b

partial def term (p : Pool) (d : Nat) : Rand Expr := do
  if d == 0 then
    let k ← next (p.nats.size + 3)
    return p.nats.getD k (lit (k - p.nats.size))
  let a ← term p (d - 1)
  match ← next 11 with
  | 0 => return add a (← term p (d - 1))
  | 1 => return add a (lit (← next 3))
  | 2 | 3 => return mkApp (p.funs.getD (← next p.funs.size) (mkConst ``hid)) a
  | 4 => return mkApp (mkConst ``hid) a
  | 5 => return mkApp (mkConst ``red) a
  | 6 => return mkApp2 (mkConst ``fn) a (← term p (d - 1))
  | 7 => return mkApp (mkConst ``Nat.succ) a
  | 8 => return mkApp (mkConst ``plain) a
  | 9 => return .headBeta (.app (.lam `n nat (add (.bvar 0) (← term p 0)) .default) a)
  | _ => return mkApp5 (mkConst ``ite [1]) nat (mkApp3 (mkConst ``Eq [1]) nat a (lit 1)) (mkApp2 (mkConst ``instDecidableEqNat) a (lit 1)) (← term p 0) (← term p (d - 1))
partial def type (p : Pool) (d : Nat) : Rand Expr := do
  if d == 0 then
    let k ← next (p.types.size + 2)
    return p.types.getD k nat
  match ← next 3 with
  | 0 => return mkApp (mkConst ``List [0]) (← type p (d - 1))
  | 1 => return mkApp2 (mkConst ``Prod [0, 0]) (← type p (d - 1)) (← type p 0)
  | _ => type p 0

/-- A question, and what it says. -/
def question (p : Pool) : Rand (String × MetaM String) := do
  let (a, b) := (← term p (← next 4), ← term p (← next 4))
  let t ← type p 2
  let yes (x : MetaM Bool) : MetaM String := return toString (← x)
  let shape (x : MetaM Expr) : MetaM String := return toString (← x)
  match ← next 17 with
  | 0 | 1 => return ("isDefEq", yes (isDefEq a b))
  | 2 | 3 => return ("isExprDefEqAux", yes (isExprDefEqAux a b))
  | 4 => return ("whnf", shape (whnf a))
  | 5 => return ("whnfR", shape (whnfR a))
  | 6 => return ("whnfCore", shape (whnfCore a))
  | 7 => return ("inferType", shape (inferType a))
  | 8 => return ("kabstract", shape (kabstract (mkApp2 (mkConst ``fn) a b) b))
  | 9 => return ("synthInstance? Of", return toString (← synthInstance? (mkApp2 (mkConst ``Of) a b)).isSome)
  | 10 => return ("trySynthInstance Of", return match ← trySynthInstance (mkApp2 (mkConst ``Of) a b) with | .some _ => "some" | .none => "none" | .undef => "undef")
  | 11 | 12 => return ("trySynthInstance Wrap", return match ← trySynthInstance (mkApp (mkConst ``Wrap) t) with | .some e => toString e | .none => "none" | .undef => "undef")
  | 13 => return ("getNatValue?", return toString (← getNatValue? a))
  | 14 => return ("isDefEq of types", return toString (← isDefEq t (mkApp (mkConst ``List [0]) nat)))
  | 15 => return ("reduceNat? and evalNat", return s!"{← reduceNat? a} {← (evalNat a).run}")
  | _ => return ("mkOfEqTrue", shape (do mkOfEqTrue (← mkEqRefl a)))

def values (ms : Array Expr) : MetaM String := do
  let mut all := ""
  for m in ms do
    all := all ++ match ← getExprMVarAssignment? m.mvarId! with
      | none => "-"
      | some v => if v.hasExprMVar then "?" else "!"
    if let some v ← getExprMVarAssignment? m.mvarId! then all := all ++ s!"{v.approxDepth}"
  return all

def round (seed : Nat) : MetaM Unit := do
  let hole t := mkFreshExprMVar t
  let nats ← (List.range 7).toArray.mapM fun _ => hole nat
  let funs ← (List.range 3).toArray.mapM fun _ => hole (mkForall `n .default nat nat)
  let types ← (List.range 3).toArray.mapM fun _ => hole (mkSort 1)
  -- chains: each stands for a term about later ones; some have no value
  let mut s : UInt64 := seed.toUInt64 * 0x9e3779b97f4a7c15 + 99
  for i in [0:7] do
    let (k, s') := (next 4).run s; s := s'
    if k != 0 && i < 6 then
      let (v, s') := (term { nats := nats.extract (i + 1) 7, funs, types } 1).run s; s := s'
      nats[i]!.mvarId!.assign v
  for i in [0:3] do
    let (k, s') := (next 5).run s; s := s'
    if k == 0 then funs[i]!.mvarId!.assign (mkConst ``hid)
    if k == 1 && i < 2 then funs[i]!.mvarId!.assign funs[i + 1]!
    if k ≤ 2 && i < 2 then types[i]!.mvarId!.assign (mkApp (mkConst ``List [0]) types[i + 1]!)
  let all := nats ++ funs ++ types
  let body : MetaM Unit := do
    let inner ← (List.range 2).toArray.mapM fun _ => hole nat
    let pool := { nats := nats ++ inner, funs, types }
    let mut s := s
    for j in [0:4] do
      let ((what, ask), s') := (question pool).run s; s := s'
      let said ← try ask catch ex => match ex with
        | .internal id _ => pure (if id == isDefEqStuckExceptionId then "STUCK" else "throws another")
        | ex => pure s!"throws {(← ex.toMessageData.toString).take 40}"
      let mut said := said
      for (d, _) in (← getMCtx).decls.toList do said := said.replace (toString d.name) "m"
      IO.println s!"{seed}.{j} {what}: {hash said} {said.take 60}; {← values (all ++ inner)}, {(← get).postponed.size}"
  let (deep, stuck) := (seed % 2 == 0, seed % 3 != 0)
  withConfig (fun c => { c with isDefEqStuckEx := stuck }) (if deep then withNewMCtxDepth body else body)

run_meta for i in [0:1500] do try withoutModifyingState (round i) catch ex => IO.println s!"{i}: {(← ex.toMessageData.toString).take 80}"
