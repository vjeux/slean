import Own.Apart

/-! # Whether the new code takes out what the old code counts, or holds elsewhere

Lean's compiler counts `y`, a field of `x`, once more before it hands `y` on, for `x` holds it, too, though the function reads that field never again. The new code asks whether anybody else holds
`x`. If not, it takes the reference out of the field:

    P: inc y; REST        Q: jdecl j [] REST'; let f := isShared x; case f of | false → set x i ◾; jmp j | true → inc y; jmp j

And where a function writes slot `k` of an array `g` before anybody reads it again, what's in the slot until then is held for nobody. The new code asks whether anybody else holds `g`. If not, and
`k` lies in it, it writes a 0 there; behind the place the array has a new name:

    P: REST               Q: jdecl j [e] REST'[e/g]; let f := isShared g; case f of
                               | false → let n := size g; let c := less k n; case c of
                                   | false → jmp j [g]
                                   | true → let z := 0; let h := set g k z; jmp j [h]
                               | true → jmp j [g]
-/

namespace Own

/-- One place in the new code: the object, and what's taken out of it: the variable, the field, and who holds the object at each join point from there on (for `hidden`). -/
structure Site where
  x : Nat
  takes : List (Nat × Nat × List (Nat × Nat))

/-- The places, by the number of their join point. -/
abbrev Sites := List (Nat × Site)

/-- A place where a slot of an array is emptied: the array, by the name that it has before the place, `g`, and by the one behind it, `e`; the variable that holds the index; and the join
points that one can come to before the slot is written (for `hiddenS`). -/
structure Slot where
  g : Nat
  e : Nat
  k : Nat
  before : List Nat

/-- What the check goes by beside the two codes and the certificate. -/
structure Marks where
  /-- The places where fields are taken out, and those where slots are emptied, by the number of their join point. -/
  fields : Sites
  slots : List (Nat × Slot) := []
  /-- The variables that hold a length which the new code asks for before a call, and the old one behind it. -/
  early : List Nat := []
  /-- The variables that only the new code has: those that hold the answer of a place, and those that are bound where a slot is emptied. -/
  flags : List Nat
  /-- Of each join point's code behind which places it is where slots are emptied, the last one first. (Of one that isn't told of: behind none.) -/
  force : List (Nat × List Nat) := []
  /-- And which variables the old code has no more use for there, that hold something else in the new one. -/
  gone : List (Nat × List Nat) := []
  arrays : Arrays := {}

def Marks.behind (T : Marks) (j : Nat) : List Nat := (lookup j T.force).getD []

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

/-! ## The arrays' new names -/

/-- Whether `y` is the new name, and `y0` the old one, of an array at one of the places `ρ`. -/
def renamed (T : Marks) (ρ : List Nat) (y y0 : Arg) : Bool :=
  ρ.any fun j => match lookup j T.slots with
    | some s => decide (y = .var s.e) && decide (y0 = .var s.g)
    | none => false

/-- The same arguments, but for new names behind the places `ρ`. -/
def eqArgs (T : Marks) (ρ : List Nat) : List Arg → List Arg → Bool
  | [], [] => true
  | y :: ys, y0 :: ys0 => (decide (y = y0) || renamed T ρ y y0) && eqArgs T ρ ys ys0
  | _, _ => false

/-- The same instruction, but for new names in a call. -/
def eqN (T : Marks) (ρ : List Nat) : Instr → Instr → Bool
  | .vdecl z o (.call f ys), .vdecl z0 o0 (.call f0 ys0) => decide (z = z0) && decide (o = o0) && decide (f = f0) && eqArgs T ρ ys ys0
  | i, i0 => eqI i i0

/-- Whether none of `xs` is a name of an array at the places `ρ`. -/
def apartFrom (T : Marks) (ρ : List Nat) (xs : List Nat) : Bool :=
  xs.all fun x => ρ.all fun j => match lookup j T.slots with
    | some s => decide (x ≠ s.g) && decide (x ≠ s.e)
    | none => false

/-! ## Lengths that are asked for before a call -/

/-- `let n := f ◾ … ◾ x`, with so many erased arguments: how long what `x` holds is. -/
structure Length where
  x : Nat
  n : Nat
  f : String
  us : Nat
deriving DecidableEq

def Length.args (l : Length) : List Arg := List.replicate l.us .erased ++ [.var l.x]

/-- Whether an instruction asks for a length, and which. -/
def lengthOf (A : Arrays) : Instr → Option Length
  | .vdecl n _ (.call f ys) => match ys.getLast? with
    | some (.var x) => if (A.lens.any fun l => decide (l.1 = f)) && decide (ys = List.replicate (ys.length - 1) .erased ++ [.var x]) then some ⟨x, n, f, ys.length - 1⟩ else none
    | _ => none
  | _ => none

/-- Where the two codes are apart, from a length on that the new code asks for early. -/
structure Aside where
  /-- What it has asked for before the call that comes next. -/
  early : List Length := []
  /-- The variables whose object a call was given in the new code, and that the old one holds on to. -/
  kept : List Nat := []
  /-- The lengths of these that the old code hasn't asked for yet. -/
  ahead : List Length := []
  /-- The variables that the old code has no more use for, or never binds on this way. -/
  gone : List Nat := []

/-- The variables that may hold something else in the new code than in the old one. -/
def Aside.off (σ : Aside) : List Nat := σ.early.map (·.n) ++ (σ.kept ++ (σ.ahead.map (·.n) ++ σ.gone))

/-- What's so behind an instruction that only the old code has: it asks for a length that the new code knows, or lets go of what the new code has given away. -/
def Aside.skip (A : Arrays) (σ : Aside) : Instr → Option Aside
  | .dec x n => if n = 1 ∧ x ∈ σ.kept then some { σ with
      kept := σ.kept.filter (· ≠ x), ahead := σ.ahead.filter (·.x ≠ x), gone := x :: ((σ.ahead.filter (·.x = x)).map (·.n) ++ σ.gone) } else none
  | i => match lengthOf A i with
    | some l => if l ∈ σ.ahead then some { σ with ahead := σ.ahead.filter (· ≠ l) } else none
    | none => none

/-- What's left of the old code behind such instructions, and what's so there. -/
def skips (A : Arrays) (σ : Aside) : List Instr → Aside × List Instr
  | [] => (σ, [])
  | i :: is => match σ.skip A i with
    | some σ' => skips A σ' is
    | none => (σ, i :: is)

/-- Whether an instruction gives `x` to a function. -/
def gives (x : Nat) : Instr → Bool
  | .vdecl _ _ (.call _ ys) => ys.contains (.var x)
  | _ => false

/-- Whether it gives what a length is asked of to a function that takes such a thing there, by its name. (So it is one, or the old code is wrong right there: only where that's so may the
new code ask before it.) -/
def Arrays.wants (A : Arrays) (l : Length) : Instr → Bool
  | .vdecl _ _ (.call f ys) => decide (ys.find? (fun y => decide (y ≠ .erased)) = some (.var l.x)) && A.lens.any fun k => decide (k.1 = l.f) && k.2.contains f
  | _ => false

/-- Whether the old code counts `x` next. -/
def countsNext (x : Nat) : List Instr → Bool
  | .inc y n :: _ => decide (y = x) && decide (n = 1)
  | _ => false

/-- What's left of the old code behind the counterpart of the new code's `i'`: the same instruction, or a count for the call that `i'` is and the call. -/
def pair (T : Marks) (ρ : List Nat) (σ : Aside) (i' : Instr) : List Instr → Option (Aside × List Instr)
  | [] => none
  | i :: is =>
    let same := fun i : Instr => eqN T ρ i' i && apartFrom T ρ i'.binds.toList && (i.vars ++ i'.binds.toList).all fun x => !σ.off.contains x
    match σ.early, i, is with
    | [], _, _ => if same i then some (σ, is) else none
    | l :: _, .inc x n, c :: is => if same c && (decide (n = 1) && decide (x = l.x) && !i'.binds.toList.contains x && !σ.off.contains x && apartFrom T ρ [x] &&
          σ.early.all fun k => decide (k.x = l.x) && T.arrays.wants k c) then
        some ({ early := [], kept := x :: σ.kept, ahead := σ.early ++ σ.ahead, gone := σ.gone }, is) else none
    | _, _, _ => none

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

/-- What a place asks and does where a slot is emptied, if nobody else holds the array: whether the index lies in it, and if so, a 0 is written there. -/
def empties (T : Marks) (ρ : List Nat) (s : Slot) (j f : Nat) : List Instr → Term → Bool
  | [.vdecl n _ (.call size of), .vdecl c _ (.call less than)],
    .case c' [.ctor k2 r2 (.mk [] (.jmp j2 y2)), .ctor k3 r3 (.mk [.vdecl z _ (.num m), .vdecl h o (.call set ys)] (.jmp j3 y3))] =>
    decide (c = c') && decide (k2 = (0, 0)) && !r2 && decide (k3 = (1, 0)) && !r3 && decide (j2 = j) && decide (y2 = [.var s.g]) && decide (j3 = j) && decide (y3 = [.var h]) &&
      T.arrays.size.contains size && decide (of = [.erased, .var s.g]) && T.arrays.less.contains less && decide (than = [.var s.k, .var n]) && decide (m = 0) && o &&
      decide (T.arrays.write set ys = some (s.g, s.k, .var z)) && ([f, n, c, z, h, s.e].all T.flags.contains) && !T.flags.contains s.g && !T.flags.contains s.k &&
      apartFrom T ρ [f, n, c, z, h, s.e]
  | _, _ => false

/-- What a place asks and does where a slot is emptied, behind its join point `j`. -/
def asksRoom (T : Marks) (ρ : List Nat) (s : Slot) (j : Nat) : List Instr → Term → Bool
  | [.vdecl f _ (.isShared g)], .case f' [.ctor k0 r0 (.mk is t), .ctor k1 r1 (.mk [] (.jmp j1 y1))] =>
    decide (f = f') && decide (g = s.g) && decide (k0 = (0, 0)) && !r0 && decide (k1 = (1, 0)) && !r1 && decide (j1 = j) && decide (y1 = [.var s.g]) && empties T ρ s j f is t
  | _, _ => false

/-- Whether a join point has the array's new name as its only parameter, which takes it over. -/
def takesOver (s : Slot) : List Param → Bool
  | [q] => decide (q.x = s.e) && !q.borrow && q.obj
  | _ => false

/-- What's so where join point `j`'s code begins. -/
def Marks.aside (T : Marks) (j : Nat) : Aside := { gone := (lookup j T.gone).getD [] }

/-- Whether no call is between the two codes. -/
def Aside.closed (σ : Aside) : Bool := σ.early.isEmpty && σ.kept.isEmpty && σ.ahead.isEmpty

mutual
/-- Whether the new code `is'; t'` is the old `is; t` but for the places, for the names that arrays have behind the places `ρ`, and for what `σ` says. -/
def tookI (T : Marks) (ρ : List Nat) (σ : Aside) : List Instr → Term → List Instr → Term → Bool
  | [], t', is, t => is.isEmpty && tookT T ρ σ t' t
  | .jdecl j ps b :: is', t', is, t =>
    match lookup j T.fields with
    | some s => ps.isEmpty && ((asksWho s j T.flags is' t' && is'.all fun i => apartFrom T ρ i.binds.toList) && (σ.closed && (s.x :: s.takes.map (·.1)).all fun x => !σ.off.contains x)) &&
        match behind s.takes is with
        | some rest => tookB T ρ σ b (.mk rest t)
        | none => false
    | none => match lookup j T.slots with
      | some s => takesOver s ps && asksRoom T ρ s j is' t' && (cleanI T.flags none is t && (σ.closed && [s.g, s.k].all fun x => !σ.off.contains x)) && tookB T (j :: ρ) σ b (.mk is t)
      | none => match is with
        | .jdecl j0 ps0 b0 :: is0 => decide (j = j0) && decide (ps = ps0) && (decide (T.behind j = ρ) && apartFrom T ρ (ps.map (·.x)) && σ.early.isEmpty) && tookB T ρ (T.aside j) b b0 &&
            tookI T ρ (skips T.arrays σ is0).1 is' t' (skips T.arrays σ is0).2 t
        | _ => false
  | i' :: is', t', is, t =>
    match lengthOf T.arrays i' with
    | some l => if T.early.contains l.n then
        (countsNext l.x is && (σ.early.all fun k => decide (k.x = l.x)) && (l.x :: l.n :: []).all fun x => !σ.off.contains x) && (decide (l.n ≠ l.x) && apartFrom T ρ [l.n]) &&
          tookI T ρ { σ with early := l :: σ.early } is' t' is t
      else match pair T ρ σ i' is with
        | some (σ', is0) => tookI T ρ (skips T.arrays σ' is0).1 is' t' (skips T.arrays σ' is0).2 t
        | none => false
    | none => match pair T ρ σ i' is with
      | some (σ', is0) => tookI T ρ (skips T.arrays σ' is0).1 is' t' (skips T.arrays σ' is0).2 t
      | none => false
termination_by is' t' => sizeOf is' + sizeOf t'
def tookT (T : Marks) (ρ : List Nat) (σ : Aside) : Term → Term → Bool
  | .ret y, t => match t with | .ret z => decide (y = z) && ((argVar z).all fun x => !σ.off.contains x) && σ.kept.isEmpty | _ => false
  | .unreachable, t => match t with | .unreachable => true | _ => false
  | .jmp j ys, t => match t with
    | .jmp j0 zs => decide (j = j0) && decide (ys = zs) && ((lookup j T.fields).isNone && (lookup j T.slots).isNone) && (T.behind j).all ρ.contains &&
        ((zs.flatMap argVar).all (fun x => !σ.off.contains x) && σ.off.all (T.aside j).off.contains) && σ.kept.isEmpty
    | _ => false
  | .case x as, t => match t with | .case x0 as0 => decide (x = x0) && !σ.off.contains x0 && tookA T ρ σ as as0 | _ => false
termination_by t' => sizeOf t'
def tookA (T : Marks) (ρ : List Nat) (σ : Aside) : List Alt → List Alt → Bool
  | [], as => as.isEmpty
  | .ctor k r b :: as', as => match as with | .ctor k0 r0 b0 :: as0 => decide (k = k0) && decide (r = r0) && tookB T ρ σ b b0 && tookA T ρ σ as' as0 | _ => false
  | .default b :: as', as => match as with | .default b0 :: as0 => tookB T ρ σ b b0 && tookA T ρ σ as' as0 | _ => false
termination_by as' => sizeOf as'
def tookB (T : Marks) (ρ : List Nat) (σ : Aside) : Body → Body → Bool
  | .mk is' t', .mk is t => tookI T ρ (skips T.arrays σ is).1 is' t' (skips T.arrays σ is).2 t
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

/-- Whether, behind a place where a slot is emptied, the function holds the array whole and knows nothing of what's in it. -/
def wholeS (q : St) (e : Nat) : Bool :=
  match holder q e with
  | some o => !(q.get o).opened && (q.get o).slots.isEmpty
  | none => false

/-- Whether nobody reads the slot emptied at a place before it's written, and its join point is entered as it has to be. -/
def slotOk (c : Ctx) (A : Arrays) (j : Nat) (s : Slot) : Bool :=
  s.before.contains j && hiddenS c A s.before s.e s.k && c.cert.all fun (k, q) => k != j || wholeS q s.e

/-- Whether those of the functions that are called are declared to take objects where they're given an array, or an index, and take the array over that they write. -/
def arraysOk (sigs : List (String × Sig)) (A : Arrays) : Bool :=
  let all := fun (fs : List String) (is : List Param → Bool) => fs.all fun f => match findSig f sigs with | some σ => is σ.params | none => true
  all A.size (fun | [_, q] => q.obj | _ => false) && all A.less (fun | [q, _] => q.obj | _ => false) &&
    all A.sets (fun | _ :: q :: k :: _ => (q.obj && !q.borrow) && k.obj | _ => false) && all (A.lens.map (·.1)) (fun ps => (ps.getLast?.any (·.obj)) && ps.all fun q => !q.held)

/-- **The check.** `cert`: the ownership certificate of the new function; `Z`: variables that hold what was in a field and are released at once. -/
def takesOk (T : Marks) (Z : List Nat) (cert : List (Nat × St)) (new old : Fn) : Bool :=
  let c : Ctx := ⟨new.callees, new.sig.ret, blocksB new.body, cert, new.sig.held⟩
  decide (new.sig = old.sig) && tookB T [] {} new.body old.body &&
    ((blocksB new.body).all fun b => cleanB Z b.body) && cleanB T.flags old.body && ((blocksB old.body).all fun b => cleanB T.flags b.body) &&
    (T.fields.all fun (j, s) => siteOk c Z j s) && ((T.slots.all fun (j, s) => slotOk c T.arrays j s) && arraysOk new.callees T.arrays) &&
    spotsB c T.fields (start {} new.sig.params) new.body && cert.all fun (j, q) => match c.blocks.find? (·.j == j) with
      | some b => spotsB c T.fields q b.body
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
def Paired (T : Marks) : Option Block → Option Block → Prop
  | none, none => True
  | some b', some b => b'.params = b.params ∧ apartFrom T (T.behind b'.j) (b'.params.map (·.x)) = true ∧ tookB T (T.behind b'.j) (T.aside b'.j) b'.body b.body = true
  | _, _ => False

theorem asksWho_ok {s : Site} {j F is t} (h : asksWho s j F is t = true) : ∃ f o, is = [.vdecl f o (.isShared s.x)] ∧ (F.contains f = true ∧ F.contains s.x = false) ∧
    t = .case f [.ctor (0, 0) false (.mk (clears s.x s.takes) (.jmp j [])), .ctor (1, 0) false (.mk (counts s.takes) (.jmp j []))] := by
  unfold asksWho at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h2⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h3⟩, h4⟩ := h
    exact ⟨_, _, rfl, h2, by rw [eqIs_ok h3, eqIs_ok h4]⟩
  · cases h

/-- The code of a place where a slot is emptied. -/
def roomI (g f : Nat) (o0 : IsObj) : List Instr := [.vdecl f o0 (.isShared g)]
def roomT (g k j f n c z h : Nat) (size less set : String) (o1 o2 o3 : IsObj) (us : List Arg) : Term :=
  .case f [.ctor (0, 0) false (.mk [.vdecl n o1 (.call size [.erased, .var g]), .vdecl c o2 (.call less [.var k, .var n])]
      (.case c [.ctor (0, 0) false (.mk [] (.jmp j [.var g])),
        .ctor (1, 0) false (.mk [.vdecl z o3 (.num 0), .vdecl h true (.call set (.erased :: .var g :: .var k :: .var z :: us))] (.jmp j [.var h]))])),
    .ctor (1, 0) false (.mk [] (.jmp j [.var g]))]

theorem asksRoom_ok {T : Marks} {ρ} {s : Slot} {j is t} (h : asksRoom T ρ s j is t = true) : ∃ f n c z h size less set o0 o1 o2 o3 us,
    is = roomI s.g f o0 ∧ t = roomT s.g s.k j f n c z h size less set o1 o2 o3 us ∧ size ∈ T.arrays.size ∧ less ∈ T.arrays.less ∧ set ∈ T.arrays.sets ∧
      (∀ x, x ∈ [f, n, c, z, h, s.e] → T.flags.contains x = true) ∧ T.flags.contains s.g = false ∧ T.flags.contains s.k = false ∧ apartFrom T ρ [f, n, c, z, h, s.e] = true ∧
      ∀ y, y ∈ us → y = .erased := by
  unfold asksRoom at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h⟩ := h
    unfold empties at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h1⟩, rfl⟩, h2⟩, rfl⟩, rfl⟩, rfl⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
      obtain ⟨h8, us, rfl, h9⟩ := write_some h3
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, us, rfl, rfl, List.contains_iff_mem.1 h1, List.contains_iff_mem.1 h2, h8, h4, h5, h6, h7, h9⟩
    · cases h
  · cases h

theorem find_app {bs cs bs' cs' : List Block} {T j} (h1 : Paired T (bs'.find? (·.j == j)) (bs.find? (·.j == j)))
    (h2 : Paired T (cs'.find? (·.j == j)) (cs.find? (·.j == j))) : Paired T ((bs' ++ cs').find? (·.j == j)) ((bs ++ cs).find? (·.j == j)) := by
  rw [List.find?_append, List.find?_append]
  cases h3 : bs'.find? (·.j == j) <;> cases h4 : bs.find? (·.j == j) <;> rw [h3, h4] at h1 <;> simp only [Option.some_or, Option.none_or]
  · exact h2
  · exact h1.elim
  · exact h1.elim
  · exact h1

theorem skip_blocks {A σ i σ'} (h : Aside.skip A σ i = some σ') (is) : blocksI (i :: is) = blocksI is := by
  cases i with
  | jdecl => simp [Aside.skip, lengthOf] at h
  | _ => rfl

theorem skips_blocks {A} : ∀ {σ is}, blocksI (skips A σ is).2 = blocksI is
  | σ, [] => rfl
  | σ, i :: is => by
    unfold skips; split
    · rename_i σ' h; rw [skip_blocks h]; exact skips_blocks
    · rfl

theorem eqN_jdecl {T ρ i' i} (h : eqN T ρ i' i = true) (is) : blocksI (i :: is) = blocksI is := by
  cases i with
  | jdecl _ _ _ => cases i' <;> simp [eqN, eqI] at h
  | _ => rfl

/-- What's left of the old code behind the counterpart of an instruction has the same join points. -/
theorem pair_blocks {T ρ σ i' is σ' is0} (h : pair T ρ σ i' is = some (σ', is0)) : blocksI is = blocksI is0 := by
  unfold pair at h
  split at h
  · cases h
  · rename_i i is
    simp only at h
    split at h
    · split at h
      · rename_i h1; cases h; simp only [Bool.and_eq_true] at h1; exact eqN_jdecl h1.1.1 _
      · cases h
    · split at h
      · rename_i h1; cases h; simp only [Bool.and_eq_true] at h1
        simp only [blocksI]; exact eqN_jdecl h1.1.1.1 _
      · cases h
    · cases h

mutual
/-- A join point that's none of the places' is the old code's of that number. -/
theorem tookI_find {T : Marks} {j} (hj : lookup j T.fields = none) (hj' : lookup j T.slots = none) : ∀ {is' : List Instr} {t'} {ρ σ is t}, tookI T ρ σ is' t' is t = true →
    Paired T ((blocksI is' ++ blocksT t').find? (·.j == j)) ((blocksI is ++ blocksT t).find? (·.j == j))
  | [], t', ρ, σ, is, t, h => by
    simp only [tookI, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, h⟩ := h
    simpa [blocksI] using tookT_find hj hj' h
  | .jdecl k ps b :: is', t', ρ, σ, is, t, h => by
    unfold tookI at h
    split at h
    · rename_i s hs
      have hk : k ≠ j := fun e => by subst e; rw [hj] at hs; cases hs
      split at h
      · rename_i rest hrest
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨_, ⟨h1, _⟩, _⟩, h2⟩ := h
        obtain ⟨f, o, rfl, _, rfl⟩ := asksWho_ok h1
        rw [behind_ok hrest, blocks_counts]
        have h3 := tookB_find hj hj' h2
        have h4 := blocks_counts s.takes []
        simp only [List.append_nil] at h4
        simpa [blocksI, blocksT, blocksA, blocksB, blocks_clears, h4, hk] using h3
      · simp at h
    · split at h
      · rename_i s hs
        have hk : k ≠ j := fun e => by subst e; rw [hj'] at hs; cases hs
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨_, h1⟩, _⟩, h2⟩ := h
        obtain ⟨f, n, c, z, h', size, less, set, o0, o1, o2, o3, us, rfl, rfl, _⟩ := asksRoom_ok h1
        have h3 := tookB_find hj hj' h2
        simpa [roomI, roomT, blocksI, blocksT, blocksA, blocksB, hk] using h3
      · split at h
        · rename_i j0 ps0 b0 is0
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨rfl, rfl⟩, ⟨h0, h1⟩, _⟩, h2⟩, h3⟩ := h
          by_cases hk : k = j
          · subst hk; subst h0; simpa [blocksI, Paired] using ⟨h1, h2⟩
          · have h4 := find_app (tookB_find hj hj' h2) (tookI_find hj hj' h3)
            rw [skips_blocks] at h4
            simpa [blocksI, hk] using h4
        · cases h
  | .vdecl .. :: is', t', ρ, σ, is, t, h | .set .. :: is', t', ρ, σ, is, t, h | .setTag .. :: is', t', ρ, σ, is, t, h | .sset .. :: is', t', ρ, σ, is, t, h
  | .inc .. :: is', t', ρ, σ, is, t, h | .dec .. :: is', t', ρ, σ, is, t, h | .del .. :: is', t', ρ, σ, is, t, h => by
    unfold tookI at h
    simp only [blocksI]
    split at h
    · split at h
      · simp only [Bool.and_eq_true] at h; exact tookI_find hj hj' h.2
      · split at h
        · rename_i hp; have h2 := tookI_find hj hj' h; rw [skips_blocks, ← pair_blocks hp] at h2; exact h2
        · cases h
    · split at h
      · rename_i hp; have h2 := tookI_find hj hj' h; rw [skips_blocks, ← pair_blocks hp] at h2; exact h2
      · cases h
termination_by is' t' => sizeOf is' + sizeOf t'
theorem tookT_find {T : Marks} {j} (hj : lookup j T.fields = none) (hj' : lookup j T.slots = none) : ∀ {t' t : Term} {ρ σ}, tookT T ρ σ t' t = true → Paired T ((blocksT t').find? (·.j == j)) ((blocksT t).find? (·.j == j))
  | .ret y, t, ρ, σ, h => by cases t <;> simp_all [tookT, blocksT, Paired]
  | .unreachable, t, ρ, σ, h => by cases t <;> simp_all [tookT, blocksT, Paired]
  | .jmp _ _, t, ρ, σ, h => by cases t <;> simp_all [tookT, blocksT, Paired]
  | .case x as, t, ρ, σ, h => by
    cases t with
    | case x0 as0 => simp only [tookT, Bool.and_eq_true] at h; simp only [blocksT]; exact tookA_find hj hj' h.2
    | _ => simp [tookT] at h
termination_by t' => sizeOf t'
theorem tookA_find {T : Marks} {j} (hj : lookup j T.fields = none) (hj' : lookup j T.slots = none) : ∀ {as' as : List Alt} {ρ σ}, tookA T ρ σ as' as = true → Paired T ((blocksA as').find? (·.j == j)) ((blocksA as).find? (·.j == j))
  | [], as, ρ, σ, h => by cases as <;> simp_all [tookA, blocksA, Paired]
  | .ctor k r b :: as', as, ρ, σ, h => by
    cases as with
    | nil => simp [tookA] at h
    | cons a as0 => cases a with
      | default _ => simp [tookA] at h
      | ctor k0 r0 b0 =>
        simp only [tookA, Bool.and_eq_true] at h
        simp only [blocksA]; exact find_app (tookB_find hj hj' h.1.2) (tookA_find hj hj' h.2)
  | .default b :: as', as, ρ, σ, h => by
    cases as with
    | nil => simp [tookA] at h
    | cons a as0 => cases a with
      | ctor _ _ _ => simp [tookA] at h
      | default b0 =>
        simp only [tookA, Bool.and_eq_true] at h
        simp only [blocksA]; exact find_app (tookB_find hj hj' h.1) (tookA_find hj hj' h.2)
termination_by as' => sizeOf as'
theorem tookB_find {T : Marks} {j} (hj : lookup j T.fields = none) (hj' : lookup j T.slots = none) : ∀ {b' b : Body} {ρ σ}, tookB T ρ σ b' b = true → Paired T ((blocksB b').find? (·.j == j)) ((blocksB b).find? (·.j == j))
  | .mk is' t', .mk is t, ρ, σ, h => by
    simp only [tookB] at h; simp only [blocksB]
    have h2 := tookI_find hj hj' h
    rwa [skips_blocks] at h2
termination_by b' => sizeOf b'
end

end Own
