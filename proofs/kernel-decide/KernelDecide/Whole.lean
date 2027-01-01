import KernelDecide.Read
/-!
# The check of a whole program

The tables of what was written down, as the environment and the program that the proof speaks of; and that each function's code, each first look and each word in the code is by the rules.
-/
open Std
namespace Rules

/-- The masks of a table's terms. -/
def masksOf (ns : Array Node) : Array Nat := (List.range ns.size).foldl (fun ms i => ms.push ((Table.view ⟨ns, ms⟩ i).mask fun j => (ms[j]?).getD 0)) #[]

/-- What the operations on numbers give (`Machine::op`), by their names. -/
def givesOf (name : String) (a b : Nat) : Option (Nat ⊕ Bool) := match name with
  | "Add" => some (.inl (a + b))
  | "Sub" => some (.inl (a - b))
  | "Mul" => some (.inl (a * b))
  | "Div" => some (.inl (a / b))
  | "Mod" => some (.inl (a % b))
  | "Gcd" => some (.inl (Nat.gcd a b))
  | "Beq" => some (.inr (a == b))
  | "Ble" => some (.inr (Nat.ble a b))
  | "Land" => some (.inl (a &&& b))
  | "Lor" => some (.inl (a ||| b))
  | "Xor" => some (.inl (a ^^^ b))
  | "Shl" => some (.inl (a <<< b))
  | "Shr" => some (.inl (a >>> b))
  | "Pow" => some (.inl (a ^ b))
  | _ => none

variable (f : File)

def File.table : Table := ⟨f.nodes, masksOf f.nodes⟩
def File.pre (i : Nat) : Nat := (f.prelude_[i]?).getD 0

/-- A term's number for a closed term's; those behind the maker's own are the constructors by themselves. -/
def File.closedTerm (k : Nat) : Nat := match f.terms[k]? with
  | some (e, _) => e
  | none => match f.cons[k - (f.terms.size + 1)]? with
    | some (_, e) => e
    | none => f.nodes.size

def File.world (t : Table) : World String where
  value c ls := (f.values[(c, ls)]?).map t.tm
  ctor c := match f.infos[c]? with
    | some { kind := .ctor i _ p n, .. } => some (i, p, n)
    | _ => none
  recursor c := match f.infos[c]? with
    | some { kind := .recursor r _, .. } => some r
    | _ => none
  side c j ls := (f.sides[(c, j, ls)]?).map t.tm
  op c := f.ops[c]?
  gives := givesOf
  add := "Add"
  add_gives := by intro m n r h; simp only [givesOf, Option.some.injEq] at h; exact h.symm
  zero := if f.leansNat then some (f.pre 0) else none
  succ := if f.leansNat then some (f.pre 1) else none
  noLevels := 0
  bool b := if b then f.pre 3 else f.pre 2
  text s := (f.texts[s]?).map t.tm
  quot c := match f.infos[c]? with
    | some { kind := .quot, .. } => true
    | _ => false
  quotient := f.pre 5
  type c ls := (f.types[(c, ls)]?).map t.tm
  firstCtor c := match f.infos[c]? with
    | some { kind := .induct (d :: _), .. } => some d
    | _ => none
  isZero l := (f.zeros[l]?).getD 0 != 0
  says c := (f.infos[c]?).map fun i => t.tm i.type
  grounded := f.grounded

/-- Which fields of the constructor `c` are proofs, whatever it's made with. -/
def File.maskOf (t : Table) (c : Nat) : Option (List Bool) := match f.infos[c]? with
  | some { kind := .ctor _ _ p _, type } => some ((t.takesProofs (fun c ls => f.types[(c, ls)]?) (fun l => (f.zeros[l]?).getD 0 == 2) (type + 1) [] type).drop p)
  | _ => none

/-- The same for all constructors of the program, where somebody asks. -/
def File.masks (t : Table) : { m : HashMap Nat (List Bool) // ∀ c l, m[c]? = some l → f.maskOf t c = some l } :=
  if f.grounded then f.cons.toList.foldl (fun m (c, _) => match h : f.maskOf t c with
    | some l => ⟨m.1.insert c l, fun c' l' h' => by
        rw [HashMap.getElem?_insert] at h'
        split at h'
        · rename_i e; have e := eq_of_beq e; subst e; cases h'; exact h
        · exact m.2 c' l' h'⟩
    | none => m) ⟨{}, fun c l h => by simp at h⟩
  else ⟨{}, fun c l h => by simp at h⟩

/-- The program: its code, and what's said of the functions and of the closed terms. -/
def File.program (t : Table) (E : World String) : Program Nat String :=
  let code := (f.code.map f.insOf)
  let masks := (f.masks t).1
  let looks := f.terms.map fun (_, l) => f.lookOf l
  { code := fun pc => code[pc]?
    start := fun g => match f.funs[g]? with
      | some (_, at_, _) => at_
      | none => none
    vars := fun g => match f.funs[g]? with
      | some (n, some _, _) => n
      | some (_, none, .inl (_, _, n)) => n
      | some (_, none, .inr (_, named, lams)) => named.length + lams
      | none => 0
    look := fun k => (looks[k]?).join
    params := fun g => match f.funs[g]? with
      | some (_, _, .inl (_, _, n)) => n
      | some (_, _, .inr (_, named, lams)) => named.length + lams
      | none => 0
    type := fun c => match E.ctor c with
      | some (s, _, _) => s
      | none => 0
    proofs := fun c k => ((masks[c]?).bind (·[k]?)).getD false
    op := givesOf
    bools := fun b => match (List.range f.cons.size).find? fun c => ((f.cons[c]?).getD (0, 0)).1 = E.bool b with
      | some c => .con0 (f.terms.size + 1 + c) (E.bool b)
      | none => .hole }

def File.fnOf (t : Table) (g : Nat) : Fn := match f.funs[g]? with
  | some (_, _, .inl (c, ls, n)) => .const c ls n
  | some (_, _, .inr (e, named, lams)) => .term (t.tm e) named lams
  | none => .const 0 0 0

/-- The functions by what they stand for. -/
def File.termFuns : HashMap (Nat × Nat) Nat := (List.range f.funs.size).foldl (fun (m : HashMap (Nat × Nat) Nat) (g : Nat) => match f.funs[g]? with
  | some (_, _, .inr (e, _, lams)) => m.insert (e, lams) g
  | _ => m) {}

def File.constFuns : HashMap (Nat × Nat) Nat := (List.range f.funs.size).foldl (fun (m : HashMap (Nat × Nat) Nat) (g : Nat) => match f.funs[g]? with
  | some (_, _, .inl (c, ls, _)) => m.insert (c, ls) g
  | _ => m) {}

/-- The tables as the proof's environment and program, where the masks are right and every closed term is closed. -/
def File.bookOf (hg : f.table.good = true) (hc : (List.range (f.terms.size + 1 + f.cons.size)).all (fun k => f.table.isClosed (f.closedTerm k)) = true) : Book String :=
  let t := f.table
  let E := f.world t
  let tf := f.termFuns
  let cf := f.constFuns
  let clo : ∀ k, (t.tm (f.closedTerm k)).Closed := fun k => by
    by_cases h : k < f.terms.size + 1 + f.cons.size
    · exact t.closed hg (List.all_eq_true.1 hc k (List.mem_range.2 h))
    · have e : f.closedTerm k = f.nodes.size := by
        unfold File.closedTerm
        rw [Array.getElem?_eq_none (by omega)]
        dsimp only
        rw [Array.getElem?_eq_none (by omega)]
      have : t.view (f.closedTerm k) = .sort 0 := by
        rw [e]; unfold Table.view
        have : t.nodes[f.nodes.size]? = none := Array.getElem?_eq_none (Nat.le_refl _)
        rw [this]
      rw [view_tm this]; trivial
  {
    t, good := hg, E, P := f.program t E
    terms := fun k => ⟨t.tm (f.closedTerm k), clo k⟩
    termOf := f.closedTerm, termOf_ok := fun _ => rfl
    fns := f.fnOf t
    value := fun c ls => f.values[(c, ls)]?
    value_ok := fun h => by show Option.map _ _ = _; rw [h]; rfl
    side := fun c j ls => f.sides[(c, j, ls)]?
    side_ok := fun h => by show Option.map _ _ = _; rw [h]; rfl
    type := fun c ls => f.types[(c, ls)]?
    type_ok := fun h => by show Option.map _ _ = _; rw [h]; rfl
    whose := fun g => (f.funs[g]?).map fun x => x.2.2
    whose_ok := fun {g w} h => by
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, a, w⟩ := x
      cases w with
      | inl w => simp only [File.fnOf, hx]
      | inr w => simp only [File.fnOf, hx]
    info := fun c => f.infos[c]?
    termFun := fun e lams => tf[(e, lams)]?
    constFun := fun c ls => cf[(c, ls)]?
    string := f.prelude_[4]?
    is0 := fun l => (f.zeros[l]?).getD 0 == 2
    is0_ok := fun {l} h => by show ((f.zeros[l]?).getD 0 != 0) = true; rw [eq_of_beq h]; rfl }

def File.book : Err (Book String) :=
  if hg : f.table.good = true then
    if hc : (List.range (f.terms.size + 1 + f.cons.size)).all (fun k => f.table.isClosed (f.closedTerm k)) = true then .ok (f.bookOf hg hc)
    else .error "a term that's looked up isn't closed"
  else .error "the masks aren't those of the terms"

/-- The numbers of the constants' terms at their levels. -/
def File.constTerms : HashMap (Nat × Nat) Nat := (List.range f.nodes.size).foldl (fun (m : HashMap (Nat × Nat) Nat) (e : Nat) => match f.nodes[e]? with
  | some (.const c ls) => m.insert (c, ls) e
  | _ => m) {}

end Rules
