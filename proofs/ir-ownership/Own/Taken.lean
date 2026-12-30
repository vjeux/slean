import Own.Apart

/-! # Whether the new code takes out what the old code counts

Lean's compiler counts `y`, a field of `x`, once more before it hands `y` on, for `x` holds it, too, though the function reads that field never again. The new code asks whether anybody else holds
`x`. If not, it takes the reference out of the field:

    P: inc y; REST        Q: jdecl j [] REST'; let f := isShared x; case f of | false → set x i ◾; jmp j | true → inc y; jmp j
-/

namespace Own

/-- One place in the new code: the object, and what's taken out of it: the variable, the field, and who holds the object at each join point from there on (for `hidden`). -/
structure Site where
  x : Nat
  takes : List (Nat × Nat × List (Nat × Nat))

/-- The places, by the number of their join point. -/
abbrev Sites := List (Nat × Site)

def counts (ts : List (Nat × Nat × List (Nat × Nat))) : List Instr := ts.map fun t => .inc t.1 1
def clears (x : Nat) (ts : List (Nat × Nat × List (Nat × Nat))) : List Instr := ts.map fun t => .set x t.2.1 .erased

/-- The same instruction. (Of a join point's declaration nothing is said.) -/
def eqI : Instr → Instr → Bool
  | .vdecl x o ex, .vdecl x' o' ex' => decide (x = x') && decide (o = o') && decide (ex = ex')
  | .set x i y, .set x' i' y' => decide (x = x') && decide (i = i') && decide (y = y')
  | .setTag x k, .setTag x' k' => decide (x = x') && decide (k = k')
  | .sset x k y, .sset x' k' y' => decide (x = x') && decide (k = k') && decide (y = y')
  | .inc x n, .inc x' n' => decide (x = x') && decide (n = n')
  | .dec x n, .dec x' n' => decide (x = x') && decide (n = n')
  | .del x, .del x' => decide (x = x')
  | _, _ => false

theorem eqI_ok {a b} (h : eqI a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [eqI]

def eqIs : List Instr → List Instr → Bool
  | [], [] => true
  | a :: as, b :: bs => eqI a b && eqIs as bs
  | _, _ => false

theorem eqIs_ok : ∀ {as bs}, eqIs as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by simp only [eqIs, Bool.and_eq_true] at h; rw [eqI_ok h.1, eqIs_ok h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- What's left of `is` behind the counts. -/
def behind : List (Nat × Nat × List (Nat × Nat)) → List Instr → Option (List Instr)
  | [], is => some is
  | t :: ts, i :: is => if eqI i (.inc t.1 1) then behind ts is else none
  | _ :: _, [] => none

theorem behind_ok : ∀ {ts is rest}, behind ts is = some rest → is = counts ts ++ rest
  | [], is, rest, h => by cases h; rfl
  | t :: ts, i :: is, rest, h => by
    simp only [behind] at h
    split at h
    · rename_i h1; rw [eqI_ok h1, behind_ok h]; rfl
    · cases h
  | _ :: _, [], _, h => by cases h

/-- What a place asks and does, behind its join point `j`; `F`: the variables that hold such an answer. -/
def asksWho (s : Site) (j : Nat) (F : List Nat) : List Instr → Term → Bool
  | [.vdecl f _ (.isShared x)], .case f' [.ctor k0 r0 (.mk ss (.jmp j0 [])), .ctor k1 r1 (.mk ns (.jmp j1 []))] =>
    decide (f = f') && (F.contains f && !F.contains s.x) && decide (x = s.x) && decide (k0 = (0, 0)) && !r0 && decide (k1 = (1, 0)) && !r1 && decide (j0 = j) && decide (j1 = j) &&
      eqIs ss (clears s.x s.takes) && eqIs ns (counts s.takes)
  | _, _ => false

mutual
/-- Whether the new code `is'; t'` is the old `is; t` but for the places `T`. -/
def tookI (T : Sites) (F : List Nat) : List Instr → Term → List Instr → Term → Bool
  | [], t', is, t => is.isEmpty && tookT T F t' t
  | .jdecl j ps b :: is', t', is, t =>
    match lookup j T with
    | some s => ps.isEmpty && asksWho s j F is' t' && match behind s.takes is with
      | some rest => tookB T F b (.mk rest t)
      | none => false
    | none => match is with
      | .jdecl j0 ps0 b0 :: is0 => decide (j = j0) && decide (ps = ps0) && tookB T F b b0 && tookI T F is' t' is0 t
      | _ => false
  | i' :: is', t', is, t =>
    match is with
    | i :: is0 => eqI i' i && tookI T F is' t' is0 t
    | [] => false
termination_by is' t' => sizeOf is' + sizeOf t'
def tookT (T : Sites) (F : List Nat) : Term → Term → Bool
  | .ret y, t => match t with | .ret z => decide (y = z) | _ => false
  | .unreachable, t => match t with | .unreachable => true | _ => false
  | .jmp j ys, t => match t with | .jmp j0 zs => decide (j = j0) && decide (ys = zs) && (lookup j T).isNone | _ => false
  | .case x as, t => match t with | .case x0 as0 => decide (x = x0) && tookA T F as as0 | _ => false
termination_by t' => sizeOf t'
def tookA (T : Sites) (F : List Nat) : List Alt → List Alt → Bool
  | [], as => as.isEmpty
  | .ctor k r b :: as', as => match as with | .ctor k0 r0 b0 :: as0 => decide (k = k0) && decide (r = r0) && tookB T F b b0 && tookA T F as' as0 | _ => false
  | .default b :: as', as => match as with | .default b0 :: as0 => tookB T F b b0 && tookA T F as' as0 | _ => false
termination_by as' => sizeOf as'
def tookB (T : Sites) (F : List Nat) : Body → Body → Bool
  | .mk is' t', .mk is t => tookI T F is' t' is t
termination_by b => sizeOf b
end

/-- Whether, before a place, each `y` is what's in the field of `x`. -/
def ready (p : St) (s : Site) : Bool :=
  match lookup s.x p.env with
  | some (.ref o) => alive p o && !s.takes.isEmpty && s.takes.all fun (y, i, _) => match lookup y p.env, lookup i (p.get o).slots with
    | some (.ref r), some (.ref r') => r == r'
    | _, _ => false
  | _ => false

/-- Whether, behind a place, the function holds `x` whole and knows nothing of those fields, and each `y` is there and whole. -/
def wholeThere (q : St) (s : Site) : Bool :=
  match holder q s.x with
  | some o => !(q.get o).opened && s.takes.all fun (y, i, _) => (lookup i (q.get o).slots).isNone && other q o y && match lookup y q.env with
    | some (.ref r) => !(q.get r).opened
    | _ => true
  | none => false

mutual
/-- Whether each place on the way is `ready`. -/
def spotsI (c : Ctx) (T : Sites) (p : St) : List Instr → Term → Bool
  | [], t => spotsT c T p t
  | i :: is, t => (match i with
      | .jdecl j _ _ => match lookup j T with | some s => ready p s | none => true
      | _ => true) && match step c.callees findSig p i with
    | .ok q => spotsI c T q is t
    | .error _ => false
termination_by is t => sizeOf is + sizeOf t
def spotsT (c : Ctx) (T : Sites) (p : St) : Term → Bool
  | .case x as => match p.var x with
    | .ok w => spotsA c T p x w (named as) as
    | .error _ => false
  | _ => true
termination_by t => sizeOf t
def spotsA (c : Ctx) (T : Sites) (p : St) (x : Nat) (w : Val) (names : List Nat) : List Alt → Bool
  | [] => true
  | .ctor k r b :: as => (match enter p x w names (some (k, r)) with | .ok (some q) => spotsB c T q b | _ => true) && spotsA c T p x w names as
  | .default b :: as => (match enter p x w names none with | .ok (some q) => spotsB c T q b | _ => true) && spotsA c T p x w names as
termination_by as => sizeOf as
def spotsB (c : Ctx) (T : Sites) (p : St) : Body → Bool
  | .mk is t => spotsI c T p is t
termination_by b => sizeOf b
end

/-- Whether nobody reads the fields taken at a place again, and its join point is entered as it has to be. -/
def siteOk (c : Ctx) (Z : List Nat) (j : Nat) (s : Site) : Bool :=
  decide (s.takes.map (·.2.1)).Nodup && (s.takes.all fun (_, i, C) => decide ((j, s.x) ∈ C) && hidden c C Z i) &&
    c.cert.all fun (k, q) => k != j || wholeThere q s

/-- **The check.** `cert`: the ownership certificate of the new function; `Z`: variables that hold what was in a field and are released at once; `F`: those that hold the answer of a place. -/
def takesOk (T : Sites) (Z F : List Nat) (cert : List (Nat × St)) (new old : Fn) : Bool :=
  let c : Ctx := ⟨new.callees, new.sig.ret, blocksB new.body, cert, new.sig.held⟩
  decide (new.sig = old.sig) && tookB T F new.body old.body &&
    ((blocksB new.body).all fun b => cleanB Z b.body) && cleanB F old.body && ((blocksB old.body).all fun b => cleanB F b.body) &&
    (T.all fun (j, s) => siteOk c Z j s) &&
    spotsB c T (start {} new.sig.params) new.body && cert.all fun (j, q) => match c.blocks.find? (·.j == j) with
      | some b => spotsB c T q b.body
      | none => false

/-! ## Blocks -/

theorem find_mem {bs : List Block} (hd : (bs.map (·.j)).Nodup) {b} (hb : b ∈ bs) : bs.find? (·.j == b.j) = some b := by
  induction bs with
  | nil => cases hb
  | cons a bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hd
    rcases List.mem_cons.1 hb with e | hb
    · subst e; simp
    · have h1 : (a.j == b.j) = false := beq_eq_false_iff_ne.2 fun e => hd.1 b hb e.symm
      rw [List.find?_cons, h1]; exact ih hd.2 hb

mutual
/-- What's declared in a join point's code is declared in the function. -/
theorem blocksI_sub : ∀ {is : List Instr} {b b' : Block}, b ∈ blocksI is → b' ∈ blocksB b.body → b' ∈ blocksI is
  | [], _, _, h, _ => by simp [blocksI] at h
  | .jdecl j ps b0 :: is, b, b', h, h' => by
    simp only [blocksI, List.mem_append, List.mem_cons] at h ⊢
    rcases h with (e | h) | h
    · subst e; exact .inl (.inr h')
    · exact .inl (.inr (blocksB_sub h h'))
    · exact .inr (blocksI_sub h h')
  | .vdecl .. :: is, b, b', h, h' | .set .. :: is, b, b', h, h' | .setTag .. :: is, b, b', h, h' | .sset .. :: is, b, b', h, h'
  | .inc .. :: is, b, b', h, h' | .dec .. :: is, b, b', h, h' | .del .. :: is, b, b', h, h' => by
    simp only [blocksI] at h ⊢; exact blocksI_sub h h'
theorem blocksA_sub : ∀ {as : List Alt} {b b' : Block}, b ∈ blocksA as → b' ∈ blocksB b.body → b' ∈ blocksA as
  | [], _, _, h, _ => by simp [blocksA] at h
  | .ctor _ _ b0 :: as, b, b', h, h' | .default b0 :: as, b, b', h, h' => by
    simp only [blocksA, List.mem_append] at h ⊢
    exact h.imp (fun h => blocksB_sub h h') fun h => blocksA_sub h h'
theorem blocksB_sub : ∀ {b0 : Body} {b b' : Block}, b ∈ blocksB b0 → b' ∈ blocksB b.body → b' ∈ blocksB b0
  | .mk is t, b, b', h, h' => by
    simp only [blocksB, List.mem_append] at h ⊢
    refine h.imp (fun h => blocksI_sub h h') fun h => ?_
    match t, h with
    | .case _ as, h => simp only [blocksT] at h ⊢; exact blocksA_sub h h'
end

theorem blocks_counts (ts is) : blocksI (counts ts ++ is) = blocksI is := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [counts, blocksI] using ih
theorem blocks_clears (x ts) : blocksI (clears x ts) = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [clears, blocksI] using ih

/-- The new code's join point `j` and the old code's. -/
def Paired (T : Sites) (F : List Nat) : Option Block → Option Block → Prop
  | none, none => True
  | some b', some b => b'.params = b.params ∧ tookB T F b'.body b.body = true
  | _, _ => False

theorem asksWho_ok {s : Site} {j F is t} (h : asksWho s j F is t = true) : ∃ f o, is = [.vdecl f o (.isShared s.x)] ∧ (F.contains f = true ∧ F.contains s.x = false) ∧
    t = .case f [.ctor (0, 0) false (.mk (clears s.x s.takes) (.jmp j [])), .ctor (1, 0) false (.mk (counts s.takes) (.jmp j []))] := by
  unfold asksWho at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h2⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h3⟩, h4⟩ := h
    exact ⟨_, _, rfl, h2, by rw [eqIs_ok h3, eqIs_ok h4]⟩
  · cases h

theorem find_app {bs cs bs' cs' : List Block} {T F j} (h1 : Paired T F (bs'.find? (·.j == j)) (bs.find? (·.j == j)))
    (h2 : Paired T F (cs'.find? (·.j == j)) (cs.find? (·.j == j))) : Paired T F ((bs' ++ cs').find? (·.j == j)) ((bs ++ cs).find? (·.j == j)) := by
  rw [List.find?_append, List.find?_append]
  cases h3 : bs'.find? (·.j == j) <;> cases h4 : bs.find? (·.j == j) <;> rw [h3, h4] at h1 <;> simp_all [Paired]

mutual
/-- A join point that's none of the places' is the old code's of that number. -/
theorem tookI_find {T F j} (hj : lookup j T = none) : ∀ {is' : List Instr} {t'} {is t}, tookI T F is' t' is t = true →
    Paired T F ((blocksI is' ++ blocksT t').find? (·.j == j)) ((blocksI is ++ blocksT t).find? (·.j == j))
  | [], t', is, t, h => by
    simp only [tookI, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, h⟩ := h
    simpa [blocksI] using tookT_find hj h
  | .jdecl k ps b :: is', t', is, t, h => by
    unfold tookI at h
    split at h
    · rename_i s hs
      have hk : k ≠ j := fun e => by subst e; rw [hj] at hs; cases hs
      split at h
      · rename_i rest hrest
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨_, h1⟩, h2⟩ := h
        obtain ⟨f, o, rfl, _, rfl⟩ := asksWho_ok h1
        rw [behind_ok hrest, blocks_counts]
        have h3 := tookB_find hj h2
        have h4 := blocks_counts s.takes []
        simp only [List.append_nil] at h4
        simpa [blocksI, blocksT, blocksA, blocksB, blocks_clears, h4, hk] using h3
      · simp at h
    · rename_i hs
      split at h
      · rename_i j0 ps0 b0 is0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
        by_cases hk : k = j
        · subst hk; simpa [blocksI, Paired] using h1
        · have h3 := find_app (tookB_find hj h1) (tookI_find hj h2)
          simpa [blocksI, hk] using h3
      · cases h
  | .vdecl .. :: is', t', is, t, h | .set .. :: is', t', is, t, h | .setTag .. :: is', t', is, t, h | .sset .. :: is', t', is, t, h
  | .inc .. :: is', t', is, t, h | .dec .. :: is', t', is, t, h | .del .. :: is', t', is, t, h => by
    unfold tookI at h
    split at h
    · simp only [Bool.and_eq_true] at h
      have := eqI_ok h.1; subst this
      simp only [blocksI]; exact tookI_find hj h.2
    · cases h
termination_by is' t' => sizeOf is' + sizeOf t'
theorem tookT_find {T F j} (hj : lookup j T = none) : ∀ {t' t : Term}, tookT T F t' t = true → Paired T F ((blocksT t').find? (·.j == j)) ((blocksT t).find? (·.j == j))
  | .ret y, t, h => by cases t <;> simp_all [tookT, blocksT, Paired]
  | .unreachable, t, h => by cases t <;> simp_all [tookT, blocksT, Paired]
  | .jmp _ _, t, h => by cases t <;> simp_all [tookT, blocksT, Paired]
  | .case x as, t, h => by
    cases t with
    | case x0 as0 => simp only [tookT, Bool.and_eq_true] at h; simp only [blocksT]; exact tookA_find hj h.2
    | _ => simp [tookT] at h
termination_by t' => sizeOf t'
theorem tookA_find {T F j} (hj : lookup j T = none) : ∀ {as' as : List Alt}, tookA T F as' as = true → Paired T F ((blocksA as').find? (·.j == j)) ((blocksA as).find? (·.j == j))
  | [], as, h => by cases as <;> simp_all [tookA, blocksA, Paired]
  | .ctor k r b :: as', as, h => by
    cases as with
    | nil => simp [tookA] at h
    | cons a as0 => cases a with
      | default _ => simp [tookA] at h
      | ctor k0 r0 b0 =>
        simp only [tookA, Bool.and_eq_true] at h
        simp only [blocksA]; exact find_app (tookB_find hj h.1.2) (tookA_find hj h.2)
  | .default b :: as', as, h => by
    cases as with
    | nil => simp [tookA] at h
    | cons a as0 => cases a with
      | ctor _ _ _ => simp [tookA] at h
      | default b0 =>
        simp only [tookA, Bool.and_eq_true] at h
        simp only [blocksA]; exact find_app (tookB_find hj h.1) (tookA_find hj h.2)
termination_by as' => sizeOf as'
theorem tookB_find {T F j} (hj : lookup j T = none) : ∀ {b' b : Body}, tookB T F b' b = true → Paired T F ((blocksB b').find? (·.j == j)) ((blocksB b).find? (·.j == j))
  | .mk is' t', .mk is t, h => by simp only [tookB] at h; simp only [blocksB]; exact tookI_find hj h
termination_by b' => sizeOf b'
end

end Own
