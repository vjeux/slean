import Lean
/-!
spec 002 FR16 / spec 019: the `implemented_by` targets of LCNF.Basic's `update*!` functions
(`updateLetImp`, `updateContImp`, `LetValue.updateArgsImp`, …), called from Lean. An update that
changes nothing returns the very object (pointer-equal), and one that changes a field builds a new
value (`updateCont!` on a `jp` included). The wrong-constructor case (`unreachable!`) is left out:
Lean's panic prints a machine-specific backtrace after its message.
-/
open Lean Compiler LCNF

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def ty : Expr := .const ``Nat []

unsafe def same (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

def show' : Code .pure → String
  | .return f => s!"return {f.name}"
  | .jmp f args => s!"jmp {f.name} {args.size}"
  | .unreach _ => "unreach"
  | .let d _ => s!"let {d.binderName}"
  | .fun d _ => s!"fun {d.binderName}"
  | .jp d _ => s!"jp {d.binderName}"
  | .cases cs => s!"cases {cs.alts.size}"
  | _ => "other"

unsafe def runTest : IO Unit := do
  let r : Code .pure := .return x
  IO.println s!"updateReturn same: {same (r.updateReturn! x) r}"
  IO.println s!"updateReturn new: {show' (r.updateReturn! y)}"
  let j : Code .pure := .jmp x #[.fvar y]
  IO.println s!"updateJmp same args: {same (j.updateJmp! ⟨`x⟩ (match j with | .jmp _ a => a | _ => #[])) j}"
  IO.println s!"updateJmp new: {show' (j.updateJmp! y #[])}"
  let u : Code .pure := .unreach ty
  IO.println s!"updateUnreach same: {same (u.updateUnreach! ty) u}"
  IO.println s!"updateUnreach new: {same (u.updateUnreach! (.const ``Nat [])) u}"
  let d : LetDecl .pure := { fvarId := y, binderName := `a, type := ty, value := .erased }
  let l : Code .pure := .let d r
  IO.println s!"updateLet same: {same (l.updateLet! d r) l}"
  IO.println s!"updateCont same: {same (l.updateCont! r) l}"
  IO.println s!"updateCont new: {show' (l.updateCont! (.return y))}"
  let f : FunDecl .pure := ⟨y, `g, #[], ty, r⟩
  let jp : Code .pure := .jp f r
  IO.println s!"updateCont jp: {show' (jp.updateCont! (.return y))}"
  IO.println s!"updateFun same: {same (jp.updateFun! f r) jp}"
  let v : LetValue .pure := .fvar x #[.erased]
  IO.println s!"updateArgs same: {same (v.updateArgs! (match v with | .fvar _ a => a | _ => #[])) v}"
  IO.println s!"updateArgs new: {match v.updateArgs! #[] with | .fvar f a => s!"fvar {f.name} {a.size}" | _ => "other"}"
  IO.println s!"updateFVar new: {match v.updateFVar! y #[] with | .fvar f a => s!"fvar {f.name} {a.size}" | _ => "other"}"
  let a : Arg .pure := .fvar x
  IO.println s!"Arg.updateFVar same: {same (a.updateFVar! ⟨`x⟩) a}"
  let p : Param .pure := { fvarId := x, binderName := `p, type := ty, borrow := false }
  IO.println s!"Param.updateCore same: {same (p.updateCore ty) p}"
  IO.println s!"Param.updateCore new: {(p.updateCore (.const ``Bool [])).type}"

#eval runTest
