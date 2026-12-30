import KernelDecide.Checks
import Std.Data.HashMap
/-!
# The run, followed step by step

The machine writes down under test what it does: each instruction that it begins, each word that it sets, each kept call that it takes, each number that gets an object, each copy of its
heap. What's here goes through the program by itself, word by word, and holds that against the log. It's proved that it takes nothing but the steps of `Run.lean`: so where it comes to
`true`, `decides` holds for this very run.
-/
open Std
namespace Rules
variable {O : Type}

deriving instance Hashable for Word

theorem Steps.trans {F O : Type} {P : Program F O} {x y z : State F × Mode} (h : Steps P x y) (h' : Steps P y z) : Steps P x z := by
  induction h with
  | none => exact h'
  | more s _ ih => exact .more s (ih h')

theorem Steps.one {F O : Type} {P : Program F O} {x y : State F × Mode} (h : Step P x y) : Steps P x y := .more h .none

/-- What it holds: the heap by the objects' places, where the next one goes, what calls gave (all that they ever gave, by the function and the words), the closed terms' words. -/
structure Mem where
  heap : HashMap Nat (Obj Nat)
  next : Nat
  kept : HashMap (Nat × List Word) (List Word)
  looked : HashMap Nat Word
  stack : Array Word
  waits : List (Wait Nat)

/-- The state of the proof that this is. -/
def Mem.abs (m : Mem) : State Nat where
  heap a := m.heap[a]?
  kept f as w := ∃ l, m.kept[(f, as)]? = some l ∧ w ∈ l
  looked k := m.looked[k]?
  stack := m.stack.toList
  waits := m.waits

theorem insert_put {h : HashMap Nat (Obj Nat)} {a : Nat} {o : Obj Nat} : (fun b => (h.insert a o)[b]?) = put (fun b => h[b]?) a o := by
  funext b
  simp only [put, HashMap.getElem?_insert, beq_iff_eq]
  by_cases hb : a = b
  · subst hb; simp
  · simp [hb, Ne.symm hb]

theorem insert_upd {h : HashMap Nat Word} {k : Nat} {w : Word} : (fun b => (h.insert k w)[b]?) = upd (fun b => h[b]?) k (some w) := by
  funext b
  simp only [upd, HashMap.getElem?_insert, beq_iff_eq]
  by_cases hb : k = b
  · subst hb; simp
  · simp [hb, Ne.symm hb]

/-- A new object at the next place, which takes `size` words and one for what it is. -/
def Mem.new (m : Mem) (o : Obj Nat) (size : Nat) : Err (Mem × Nat) := do
  need (m.heap[m.next]?.isNone) "something is there already"
  .ok ({ m with heap := m.heap.insert m.next o, next := m.next + 1 + max size 1 }, m.next)

theorem Mem.new_ok {m m' : Mem} {o : Obj Nat} {size a : Nat} (h : m.new o size = .ok (m', a)) :
    m.abs.heap a = none ∧ m'.abs = { m.abs with heap := put m.abs.heap a o } ∧ m'.looked = m.looked ∧ m'.kept = m.kept ∧ m'.stack = m.stack ∧ m'.waits = m.waits := by
  obtain ⟨_, h1, h⟩ := bind_ok h
  cases h
  have := need_ok h1
  refine ⟨by simpa [Mem.abs] using this, ?_, rfl, rfl, rfl, rfl⟩
  simp only [Mem.abs, insert_put]

/-- What's kept or found of more than there was: every object and every closed term's word is as it was. -/
structure Grows (m m' : Mem) : Prop where
  heap : ∀ (a : Nat) (o : Obj Nat), m.heap[a]? = some o → m'.heap[a]? = some o
  looked : ∀ (k : Nat) (w : Word), m.looked[k]? = some w → m'.looked[k]? = some w
  stack : m'.stack = m.stack
  waits : m'.waits = m.waits

theorem Grows.refl (m : Mem) : Grows m m := ⟨fun _ _ h => h, fun _ _ h => h, rfl, rfl⟩

theorem Grows.trans {a b c : Mem} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨fun x o e => h'.heap x o (h.heap x o e), fun k w e => h'.looked k w (h.looked k w e), h'.stack.trans h.stack, h'.waits.trans h.waits⟩

theorem Mem.new_grows {m m' : Mem} {o : Obj Nat} {size a : Nat} (h : m.new o size = .ok (m', a)) : Grows m m' := by
  have := Mem.new_ok h
  obtain ⟨free, e, l, _, s, w⟩ := this
  refine ⟨fun b o' hb => ?_, fun k w h => by rw [l]; exact h, s, w⟩
  have e' : m'.heap[b]? = put (fun b => m.heap[b]?) a o b := congrFun (congrArg State.heap e) b
  rw [e']
  have : b ≠ a := by rintro rfl; have f : m.heap[b]? = none := free; rw [hb] at f; cases f
  simp [put, this, hb]

/-- The word of the closed term `k`: a new object where nobody has met it (`closed_term`). -/
def Mem.closed (m : Mem) (k : Nat) : Err (Mem × Word) := match m.looked[k]? with
  | some w => .ok (m, w)
  | none => do
    let (m', a) ← m.new (.term k false) 1
    .ok ({ m' with looked := m'.looked.insert k (.ref a) }, .ref a)

variable {P : Program Nat O}

theorem Mem.closed_ok {m m' : Mem} {k : Nat} {w : Word} (h : m.closed k = .ok (m', w)) (pc base : Nat) (named : Names P m.abs pc k) :
    Steps P (m.abs, .code pc base) (m'.abs, .code pc base) ∧ Grows m m' ∧ m'.looked[k]? = some w := by
  unfold Mem.closed at h
  split at h
  · rename_i w' e; cases h; exact ⟨.none, .refl m, e⟩
  · rename_i e
    obtain ⟨⟨m1, a⟩, h1, h⟩ := bind_ok h
    cases h
    have g := Mem.new_grows h1
    obtain ⟨free, ab, l, _, s, w⟩ := Mem.new_ok h1
    refine ⟨.one ?_, ⟨g.heap, fun j w hj => ?_, g.stack, g.waits⟩, by simp⟩
    · have : ({ m1 with looked := m1.looked.insert k (.ref a) } : Mem).abs =
          { m.abs with heap := put m.abs.heap a (.term k false), looked := upd m.abs.looked k (some (.ref a)) } := by
        have e1 := congrArg State.heap ab
        simp only [Mem.abs, insert_upd, l, s, w] at e1 ⊢
        rw [e1]
        simp only [Mem.abs] at ab
        have e2 := congrArg State.kept ab
        simp only at e2
        rw [e2]
      rw [this]
      exact .meet named e free
    · have : k ≠ j := by rintro rfl; rw [hj] at e; cases e
      simp only [HashMap.getElem?_insert, beq_iff_eq, this, ite_false]
      exact g.looked j w hj

end Rules
