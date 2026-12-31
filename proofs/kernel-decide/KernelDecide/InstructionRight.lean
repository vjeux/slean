import KernelDecide.Instruction
/-! # Each instruction that's followed is some of the proof's steps -/
open Std
namespace Rules
variable {O : Type} {P : Program Nat O}

theorem Mem.go_ok {m m' : Mem} {base x pc : Nat} {w : Word} {md : Mode} (h : m.go base x w pc = .ok (m', md)) :
    m'.abs = { m.abs with stack := m.abs.stack.set (base + x) w } ∧ md = .code (pc + 1) base := by
  cases h; exact ⟨m.set_abs base x w, rfl⟩

theorem stack_abs {m m' : Mem} (h : m'.stack = m.stack) : m'.abs.stack = m.abs.stack := by simp [Mem.abs, h]

theorem Mem.new_at {m m' : Mem} {o : Obj Nat} {size a : Nat} (h : m.new o size = .ok (m', a)) : a = m.next := by
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h; rfl

theorem Mem.result_ok {m m' : Mem} {o : O} {a b w : Word} (h : m.result P o a b = .ok (m', w)) : ∃ x y, IsNumber m.abs.heap x a ∧ IsNumber m.abs.heap y b ∧
    ((∃ n, P.op o x y = some (.inl n) ∧ m.numeral n = .ok (m', w)) ∨ ∃ r, P.op o x y = some (.inr r) ∧ m' = m ∧ w = P.bools r) := by
  obtain ⟨x, h1, h⟩ := bind_ok h
  obtain ⟨y, h2, h⟩ := bind_ok h
  obtain ⟨r, h3, h⟩ := bind_ok h
  refine ⟨x, y, Mem.number_ok (Rules.get_ok h1), Mem.number_ok (Rules.get_ok h2), ?_⟩
  cases r with
  | inl n => exact .inl ⟨n, Rules.get_ok h3, h⟩
  | inr b => cases h; exact .inr ⟨b, Rules.get_ok h3, rfl, rfl⟩

theorem putA_ok (s : Array Word) : ∀ (ws : List Word) (k : Nat), (Mem.step.putA s k ws).toList = putAll s.toList k ws
  | [], k => rfl
  | w :: ws, k => by
    simp only [Mem.step.putA, putAll]
    rw [putA_ok (s.setIfInBounds k w) ws (k + 1), Array.toList_setIfInBounds]

/-- One instruction, with what the machine said of it. -/
theorem Mem.step_ok {m m' : Mem} {pc base : Nat} {told : Told} {md : Mode} (h : m.step P pc base told = .ok (m', md)) : Steps P (m.abs, .code pc base) (m'.abs, md) := by
  unfold Mem.step at h
  obtain ⟨i, h0, h⟩ := bind_ok h
  have c := Rules.get_ok h0
  cases i with
  | word x w =>
    obtain ⟨e, rfl⟩ := Mem.go_ok h
    rw [e]; exact .one (.word c)
  | closed x k =>
    obtain ⟨⟨m1, w⟩, h1, h⟩ := bind_ok h
    obtain ⟨s, _, l⟩ := Mem.closed_ok (P := P) h1 pc base (.inl ⟨x, c⟩)
    obtain ⟨e, rfl⟩ := Mem.go_ok h
    rw [e]; exact s.trans (.one (.closed c l))
  | con x d xs =>
    obtain ⟨ws, h1, h⟩ := bind_ok h
    obtain ⟨⟨m1, a⟩, h2, h⟩ := bind_ok h
    obtain ⟨free, ab, _⟩ := Mem.new_ok h2
    obtain ⟨e, rfl⟩ := Mem.go_ok h
    rw [e, ab]; exact .one (.con c (Mem.args_ok h1) free)
  | closure x f xs =>
    obtain ⟨ws, h1, h⟩ := bind_ok h
    obtain ⟨⟨m1, a⟩, h2, h⟩ := bind_ok h
    obtain ⟨free, ab, _⟩ := Mem.new_ok h2
    obtain ⟨e, rfl⟩ := Mem.go_ok h
    rw [e, ab]; exact .one (.closure c (Mem.args_ok h1) free)
  | later x f xs =>
    obtain ⟨ws, h1, h⟩ := bind_ok h
    cases told with
    | found w =>
      obtain ⟨_, h2, h⟩ := bind_ok h
      obtain ⟨e, rfl⟩ := Mem.go_ok h
      rw [e]; exact .one (.later_kept c (Mem.args_ok h1) (m.nows ws) (Mem.gave_ok (need_ok h2)))
    | _ =>
      obtain ⟨⟨m1, a⟩, h2, h⟩ := bind_ok h
      obtain ⟨free, ab, _⟩ := Mem.new_ok h2
      obtain ⟨k, kh, kl, ks, kw, kn⟩ := m.keep_ok f ws (.ref m.next)
      obtain rfl : a = m.next := (Mem.new_at h2).trans kn
      obtain ⟨e, rfl⟩ := Mem.go_ok h
      refine .one ?_
      have free' : m.abs.heap m.next = none := by simpa [Mem.abs, kh] using free
      have := Step.later (P := P) (S := m.abs) c (Mem.args_ok h1) free' k
      rw [e, ab]
      simpa [Mem.abs, kh, kl, ks, kw] using this
  | call x f xs =>
    obtain ⟨ws, h1, h⟩ := bind_ok h
    cases told with
    | found w =>
      obtain ⟨_, h2, h⟩ := bind_ok h
      obtain ⟨e, rfl⟩ := Mem.go_ok h
      rw [e]; exact .one (.call_kept c (Mem.args_ok h1) (m.nows ws) (Mem.gave_ok (need_ok h2)))
    | keeps =>
      obtain ⟨to, start, e⟩ := Mem.begin_ok h
      refine .one ?_
      rw [e]
      have := Step.call_keep (P := P) (S := m.abs) c (Mem.args_ok h1) start
      simpa [Mem.abs] using this
    | plain =>
      obtain ⟨to, start, e⟩ := Mem.begin_ok h
      refine .one ?_
      rw [e]
      have := Step.call (P := P) (S := m.abs) (base := base) c (Mem.args_ok h1) start
      simpa [Mem.abs] using this
    | one =>
      obtain ⟨to, start, e⟩ := Mem.begin_ok h
      refine .one ?_
      rw [e]
      have := Step.call (P := P) (S := m.abs) (base := base) c (Mem.args_ok h1) start
      simpa [Mem.abs] using this
    | asked _ =>
      obtain ⟨to, start, e⟩ := Mem.begin_ok h
      refine .one ?_
      rw [e]
      have := Step.call (P := P) (S := m.abs) (base := base) c (Mem.args_ok h1) start
      simpa [Mem.abs] using this
  | apply x y xs =>
    obtain ⟨w, h1, h⟩ := bind_ok h
    obtain ⟨g, h2, h⟩ := bind_ok h
    have v := Mem.value_ok h2
    cases g with
    | runs m1 md1 => cases h; exact v
    | is m1 w1 =>
      obtain ⟨s, fo, hs, _⟩ := v
      obtain ⟨ws, h3, h⟩ := bind_ok h
      have a := Mem.apply_ok h
      refine s.trans (.one ?_)
      have := Step.apply (P := P) (S := m1.abs) c (Mem.args_ok h3) (by rw [stack_abs hs]; exact Mem.get_ok (Rules.get_ok h1)) fo (next := (m'.abs, md))
        (by have hl : m1.abs.stack.length = m1.stack.size := by simp [Mem.abs]
            rw [hl]; simpa [Mem.abs] using a)
      exact this
  | op x o y z =>
    obtain ⟨a, h1, h⟩ := bind_ok h
    obtain ⟨g, h2, h⟩ := bind_ok h
    have v := Mem.value_ok h2
    cases g with
    | runs m1 md1 => cases h; exact v
    | is m1 a1 =>
      obtain ⟨s1, fo1, hs1, _⟩ := v
      obtain ⟨b, h3, h⟩ := bind_ok h
      obtain ⟨g, h4, h⟩ := bind_ok h
      have v := Mem.value_ok h4
      cases g with
      | runs m2 md2 => cases h; exact s1.trans v
      | is m2 b1 =>
        obtain ⟨s2, fo2, hs2, k2⟩ := v
        obtain ⟨⟨m3, w⟩, h5, h⟩ := bind_ok h
        obtain ⟨e, rfl⟩ := Mem.go_ok h
        have ey : (m2.abs.stack.drop base)[y]? = some a := by rw [stack_abs (hs2.trans hs1)]; exact Mem.get_ok (Rules.get_ok h1)
        have ez : (m2.abs.stack.drop base)[z]? = some b := by rw [stack_abs hs2]; exact Mem.get_ok (Rules.get_ok h3)
        have fa : Follow m2.abs.heap a (m2.now a1) := (fo1.still k2).trans (m2.now_ok a1)
        obtain ⟨p, q, na, nb, r⟩ := Mem.result_ok h5
        refine (s1.trans s2).trans (.one ?_)
        rw [e]
        rcases r with ⟨n, hop, hn⟩ | ⟨r, hop, rfl, rfl⟩
        · obtain ⟨h', nu, ab, _⟩ := Mem.numeral_ok hn
          rw [ab]
          exact .op_num c ey ez fa fo2 na nb hop nu
        · exact .op_bit c ey ez fa fo2 na nb hop
  | proj x y t i =>
    obtain ⟨w, h1, h⟩ := bind_ok h
    obtain ⟨g, h2, h⟩ := bind_ok h
    have v := Mem.value_ok h2
    cases g with
    | runs m1 md1 => cases h; exact v
    | is m1 w1 =>
      obtain ⟨s, fo, hs, _⟩ := v
      obtain ⟨⟨d, ws⟩, h3, h⟩ := bind_ok h
      obtain ⟨_, h4, h⟩ := bind_ok h
      obtain ⟨f, h5, h⟩ := bind_ok h
      obtain ⟨e, rfl⟩ := Mem.go_ok h
      have t1 : P.type d = t := of_decide_eq_true (need_ok h4)
      subst t1
      refine s.trans (.one ?_)
      rw [e]
      have co := Mem.con_ok (Rules.get_ok h3)
      have fi := Rules.get_ok h5
      cases co with
      | small => simp at fi
      | object at_ => exact .proj c (by rw [stack_abs hs]; exact Mem.get_ok (Rules.get_ok h1)) fo at_ fi
  | case x ways fields =>
    obtain ⟨w, h1, h⟩ := bind_ok h
    obtain ⟨g, h2, h⟩ := bind_ok h
    have v := Mem.value_ok h2
    cases g with
    | runs m1 md1 => cases h; exact v
    | is m1 w1 =>
      obtain ⟨s, fo, hs, _⟩ := v
      obtain ⟨⟨d, ws⟩, h3, h⟩ := bind_ok h
      obtain ⟨⟨to, n⟩, h4, h⟩ := bind_ok h
      obtain ⟨_, h5, h⟩ := bind_ok h
      cases h
      refine s.trans (.one ?_)
      have := Step.case (P := P) (S := m1.abs) c (by rw [stack_abs hs]; exact Mem.get_ok (Rules.get_ok h1)) fo (Mem.con_ok (Rules.get_ok h3)) (Rules.get_ok h4)
        (of_decide_eq_true (need_ok h5))
      simpa [Mem.abs, putA_ok] using this
  | nat x to before =>
    obtain ⟨w, h1, h⟩ := bind_ok h
    obtain ⟨g, h2, h⟩ := bind_ok h
    have v := Mem.value_ok h2
    cases g with
    | runs m1 md1 => cases h; exact v
    | is m1 w1 =>
      obtain ⟨s, fo, hs, _⟩ := v
      obtain ⟨n, h3, h⟩ := bind_ok h
      have num := Mem.number_ok (Rules.get_ok h3)
      have ex : (m1.abs.stack.drop base)[x]? = some w := by rw [stack_abs hs]; exact Mem.get_ok (Rules.get_ok h1)
      cases n with
      | zero => cases h; exact s.trans (.one (.nat_zero c ex fo num))
      | succ n =>
        obtain ⟨⟨m2, p⟩, h4, h⟩ := bind_ok h
        obtain ⟨h', nu, ab, _⟩ := Mem.numeral_ok h4
        obtain ⟨e, rfl⟩ := Mem.go_ok h
        rw [e, ab]
        exact s.trans (.one (.nat_succ c ex fo num nu))
  | twin x y other =>
    obtain ⟨a, h1, h⟩ := bind_ok h
    obtain ⟨g, h2, h⟩ := bind_ok h
    have v := Mem.value_ok h2
    cases g with
    | runs m1 md1 => cases h; exact v
    | is m1 a1 =>
      obtain ⟨s1, fo1, hs1, _⟩ := v
      obtain ⟨b, h3, h⟩ := bind_ok h
      obtain ⟨g, h4, h⟩ := bind_ok h
      have v := Mem.value_ok h4
      cases g with
      | runs m2 md2 => cases h; exact s1.trans v
      | is m2 b1 =>
        obtain ⟨s2, fo2, hs2, k2⟩ := v
        have ex : (m2.abs.stack.drop base)[x]? = some a := by rw [stack_abs (hs2.trans hs1)]; exact Mem.get_ok (Rules.get_ok h1)
        have ey : (m2.abs.stack.drop base)[y]? = some b := by rw [stack_abs hs2]; exact Mem.get_ok (Rules.get_ok h3)
        have other_ : (Except.ok (m2, Mode.code other base) : Err (Mem × Mode)) = .ok (m', md) → Steps P (m.abs, .code pc base) (m'.abs, md) := fun h => by
          cases h; exact (s1.trans s2).trans (.one (.twin_two c))
        cases told with
        | one =>
          obtain ⟨_, h5, h⟩ := bind_ok h
          obtain ⟨rfl, rfl⟩ : m2 = m' ∧ Mode.code (pc + 1) base = md := by cases h; exact ⟨rfl, rfl⟩
          have e := need_ok h5
          simp only [Bool.and_eq_true, decide_eq_true_eq] at e
          obtain ⟨e, nh⟩ := e
          exact (s1.trans s2).trans (.one (.twin_one c ex ey (e ▸ (fo1.still k2).trans (m2.now_ok a1)) fo2 (by simpa using nh)))
        | plain => exact other_ h
        | keeps => exact other_ h
        | found w => exact other_ h
        | asked ws => exact other_ h
  | same x y =>
    obtain ⟨a, h1, h⟩ := bind_ok h
    obtain ⟨b, h2, h⟩ := bind_ok h
    obtain ⟨g, h3, h⟩ := bind_ok h
    have q := Mem.asks_ok h3
    cases g with
    | runs m1 md1 => cases h; exact q
    | is m1 w1 =>
      obtain ⟨s, hs⟩ := q
      dsimp only at h
      split at h
      · rename_i is _
        cases h
        exact s.trans (.one (.same c (by rw [stack_abs hs]; exact Mem.get_ok (Rules.get_ok h1)) (by rw [stack_abs hs]; exact Mem.get_ok (Rules.get_ok h2)) is.down))
      · cases h
  | ret x =>
    obtain ⟨w, h1, h⟩ := bind_ok h
    exact Mem.ret_ok h c (Mem.get_ok (Rules.get_ok h1))
  | goes f xs =>
    obtain ⟨ws, h1, h⟩ := bind_ok h
    obtain ⟨to, start, e⟩ := Mem.begin_ok h
    refine .one ?_
    rw [e]
    have := Step.goes (P := P) (S := m.abs) c (Mem.args_ok h1) start
    simpa [Mem.abs, extract_take] using this
  | gives y xs =>
    obtain ⟨w, h1, h⟩ := bind_ok h
    obtain ⟨g, h2, h⟩ := bind_ok h
    have v := Mem.value_ok h2
    cases g with
    | runs m1 md1 => cases h; exact v
    | is m1 w1 =>
      obtain ⟨s, fo, hs, _⟩ := v
      obtain ⟨ws, h3, h⟩ := bind_ok h
      have a := Mem.apply_ok h
      refine s.trans (.one ?_)
      exact Step.gives (P := P) (S := m1.abs) c (Mem.args_ok h3) (by rw [stack_abs hs]; exact Mem.get_ok (Rules.get_ok h1)) fo (next := (m'.abs, md))
        (by simpa [Mem.abs, extract_take] using a)
  | leave => cases h

end Rules
