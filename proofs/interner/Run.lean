import Interner

/-! # The model run by one thread at a time, which sees all that was written -/

namespace Interner

variable {N : Type} [DecidableEq N]

/-- What thread `t` does next, if it is in the middle of a call. -/
def next (hash : N → UInt64) (S : Sys N) (t : Nat) : Option (Sys N) :=
  let T := S.thr t
  let M := S.mem
  match T.pc with
  | .idle | .panicked => none
  | .load c => some (S.at t { pc := .get c M.cur, bound := max T.bound (M.curT M.cur), start := T.start })
  | .get c k => match M.tab k with
    | none => some (S.answer t T.bound none c)
    | some s => some (S.at t { pc := .probe c k 0, bound := max T.bound s, start := T.start })
  | .probe c k i =>
    let p := place k (c.ask hash).h i
    let b := max T.bound (M.slotT k p)
    if size k ≤ i ∨ M.slot k p = 0 then some (S.answer t T.bound none c)
    else if hi (M.slot k p) ≠ hi (c.ask hash).h then some (S.at t { pc := .probe c k (i + 1), bound := b, start := T.start })
    else some (S.at t { pc := .check c k i (idOf (M.slot k p)), bound := b, start := T.start })
  | .check c k i id => match M.cell id with
    | none => some (S.at t { T with pc := .panicked })
    | some (m, s) =>
      if (c.ask hash).is m = true then some (S.answer t (max T.bound s) (some id) c)
      else some (S.at t { pc := .probe c k (i + 1), bound := max T.bound s, start := T.start })
  | .lock n => match S.holder with
    | some _ => none
    | none => some { S.at t { pc := .load (.intern n true), bound := max T.bound S.lockB, start := max T.bound S.lockB } with
                     holder := some t }
  | .cell n =>
    if M.len + 1 < 2 ^ 32 then
      some { S.at t { T with pc := .count n M.len, bound := M.now + 1 } with
        mem := { M.tick with cell := upd M.cell M.len (some ((M.cell M.len).getD (n, M.now + 1))) } }
    else none
  | .count n id => some { S.at t { T with pc := .room n id } with mem := { M with len := M.len + 1 } }
  | .room n id => match M.tab M.room with
    | some _ => some (S.at t { T with pc := .put n id M.room M.grows })
    | none => match grown (M.slot (M.room - 1)) M.room with
      | none => some (S.at t { T with pc := .panicked })
      | some new => some { S.at t { T with pc := .put n id M.room M.grows, bound := M.now + 1 } with
          mem := { M.tick with tab := upd M.tab M.room (some (M.now + 1)), slot := upd M.slot M.room new,
                               slotT := upd M.slotT M.room fun _ => M.now + 1 } }
  | .put n id k g => match free k (M.slot k) (entry (hash n) id) (size k) 0, g with
    | none, _ => some (S.at t { T with pc := .panicked })
    | some p, false => some { S.at t { T with pc := .unlock n id, bound := M.now + 1 } with
        mem := { M.tick with slot := upd M.slot k (upd (M.slot k) p (entry (hash n) id)),
                             slotT := upd M.slotT k (upd (M.slotT k) p (M.now + 1)),
                             ins := M.ins + 1, ready := upd M.ready id (M.now + 1) } }
    | some p, true => some { S.at t { T with pc := .store n id k, bound := M.now + 1 } with
        mem := { M.tick with slot := upd M.slot k (upd (M.slot k) p (entry (hash n) id)),
                             slotT := upd M.slotT k (upd (M.slotT k) p (M.now + 1)) } }
  | .store n id k => some { S.at t { T with pc := .unlock n id, bound := M.now + 1 } with
      mem := { M.tick with cur := k, curT := upd M.curT k (M.now + 1), ins := M.ins + 1,
                           ready := upd M.ready id (M.now + 1) } }
  | .unlock n id => some { S.at t { T with pc := .idle } with
      holder := none, lockB := T.bound, log := .gave n id T.bound :: S.log }

/-- That is a step of the model: what is compared with the code is what the proofs are about. -/
theorem next_step {hash : N → UInt64} {S S' : Sys N} {t} (h : next hash S t = some S') : Step hash S t S' := by
  unfold next at h
  simp only at h
  split at h <;> rename_i e
  · cases h
  · cases h
  · cases h; exact .load e (Nat.le_refl _) fun j h1 h2 => by omega
  · split at h <;> rename_i h1 <;> cases h
    · exact .noTable e fun s h2 => by rw [h1] at h2; cases h2
    · exact .table e h1
  · rename_i c k i
    split at h
    · rename_i h1; cases h
      rcases Nat.lt_or_ge i (size k) with h2 | h2
      · exact .freeSlot e h2 (.inl (h1.resolve_left (by omega)))
      · exact .allSlots e h2
    · rename_i h1
      have h2 : i < size k := by omega
      have h3 := fun h3 => h1 (.inr h3)
      split at h <;> rename_i h4 <;> cases h
      · exact .otherHash e h2 h3 h4
      · exact .sameHash e h2 h3 (Decidable.not_not.1 h4)
  · split at h <;> rename_i h1
    · cases h; exact .noName e fun m s h2 => by rw [h1] at h2; cases h2
    · split at h <;> rename_i h2 <;> cases h
      · exact .itsName e h1 h2
      · exact .otherName e h1 (by simpa using h2)
  · split at h <;> rename_i h1 <;> cases h
    exact .lock e h1
  · split at h <;> rename_i h1 <;> cases h
    exact .cell e h1
  · cases h; exact .count e
  · split at h <;> rename_i h1
    · cases h; exact .hasRoom e h1
    · split at h <;> rename_i h2 <;> cases h
      · exact .noRoomToGrow e h1 h2
      · exact .makes e h1 h2
  · split at h <;> rename_i h1 <;> cases h
    · exact .noRoom e h1
    · exact .put e h1
    · exact .putNew e h1
  · cases h; exact .store e
  · cases h; exact .unlock e

end Interner
