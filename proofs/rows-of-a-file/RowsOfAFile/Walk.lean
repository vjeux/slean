import RowsOfAFile.Objects

/-!
# A module's objects, gone through once

`walk.rs`: each object becomes a row, its parts before it. The functions are those of the code, their loops with so many rounds; the stacks have their last entry first here.
-/

namespace RowsOfAFile

open Out

/-! ## What's there -/

/-- `Walk`: the rows so far (of the ten tables whose rows others refer to), what Lean keeps beside each name, level and expression, by its row (the store has the names' hashes, `level_data` and `expr_data` the words), and what each object is that was asked as one of these. -/
structure Room (K : Beside) (I : Type) where
  table : Tables
  data : Nat → List Nat
  names : I → Option (Option Nat)
  levels : I → Option (Option Nat)
  lists : I → Option (Option (Nat × K.Levels))
  mdatas : I → Option (Option Nat)
  syntaxes : I → Option Nat
  exprs : I → Option Nat
  noExprs : I → Bool
  others : I → Option Ref

/-- What it comes to, and what's there then; `none` where so many rounds aren't enough. -/
def W (K : Beside) (I α : Type) := Room K I → Option (Out (α × Room K I))

namespace W
variable {K : Beside} {I : Type}

def bind {α β : Type} (x : W K I α) (f : α → W K I β) : W K I β := fun s => match x s with
  | none => none
  | some (ok (a, s')) => f a s'
  | some no => some no
  | some panics => some panics
instance : Monad (W K I) where
  pure := fun a s => some (ok (a, s))
  bind := bind
/-- What nobody needs the rows for. -/
def lift {α : Type} (x : Out α) : W K I α := fun s => some (x >>= fun a => ok (a, s))
def stuck {α : Type} : W K I α := fun _ => none
def get : W K I (Room K I) := fun s => some (ok (s, s))
def change (f : Room K I → Room K I) : W K I Unit := fun s => some (ok ((), f s))
/-- `iter.map(f).collect::<Result<Option<Vec<_>>>>()`: it ends with the first that's none. -/
def each {α β : Type} (f : α → W K I (Option β)) : List α → W K I (Option (List β))
  | [] => pure (some [])
  | a :: l => do
    match ← f a with
    | none => pure none
    | some b => do
      match ← each f l with
      | none => pure none
      | some bs => pure (some (b :: bs))
end W

/-- `map.insert(i, v)`. -/
def put {I : Type} [DecidableEq I] {α : Type} (f : I → α) (i : I) (v : α) : I → α := fun j => if j = i then v else f j

section
variable {K : Beside} {I : Type} [DecidableEq I]

/-- `Builder::intern_…`, `Exprs::intern`, `ValueTable::intern`, `ListTable::intern`: the row that has this content, or a new one behind the others (`t` is `x`'s table). -/
def row (t : Nat) (x : RawRow) : W K I Nat := fun s => some (if x.table = t then intern K.full s.table x >>= fun r => ok (r.1, { s with table := r.2 }) else panics)

/-- The same of a name, a level or an expression, whose hash or word `w` is noted with a new one: `NameNode::build`; `if l.0 as usize == self.level_data.len() { self.level_data.push(word) }`; the same in `expr_of`. -/
def rowWith (t : Nat) (x : RawRow) (w : Nat) : W K I Nat := do
  let r ← row t x
  W.change fun s => if r = (s.data t).length then { s with data := fun q => if q = t then s.data t ++ [w] else s.data q } else s
  pure r

/-- `self.terms.name_hash(n)`, `self.level_data[l]`, `self.expr_data[e]`. -/
def besides (t r : Nat) : W K I Nat := do
  match ((← W.get).data t)[r]? with
  | some w => pure w
  | none => W.lift panics

/-! ## Objects of a simple kind -/

variable (g : Graph I)

/-- `Walk::ctor`. -/
def ctor (c : Child I) (n : Nat) : Out (Option (Nat × List (Child I) × Bytes)) := match c with
  | .scalar _ => ok none
  | .obj i => do match ← g.node i with
    | .ctor tag fields scalars => ok (if fields.length = n then some (tag, fields, scalars) else none)
    | _ => ok none

/-- `Walk::text`. -/
def text (K : Beside) (c : Child I) : Out (Option Bytes) := match c with
  | .scalar _ => ok none
  | .obj i => do match ← g.node i with
    | .str b => ok (if K.isText b then some b else none)
    | _ => ok none

/-- `!matches!(limbs[..], [] | [..0x8000_0000_0000_0000] | [.., 0])`. -/
def isNatural (limbs : List Nat) : Bool := match limbs with
  | [] => false
  | [x] => decide (2 ^ 63 ≤ x)
  | l => decide (l.getLast? ≠ some 0)

/-- `Walk::nat`. -/
def nat (c : Child I) : Out (Option Nat) := match c with
  | .scalar n => ok (some n)
  | .obj i => do match ← g.node i with
    | .mpz false limbs => ok (if isNatural limbs then some (numberOf limbs) else none)
    | _ => ok none

/-- `Walk::small`. -/
def smallNat (c : Child I) : Out (Option Nat) := do ok ((← nat g c).filter fun n => decide (n < 2 ^ 64))

/-- `Walk::nat_value`. -/
def natValue (n : Nat) : W K I NatOf := if n < 2 ^ 64 then pure (.small n) else do pure (.big (← row 5 (.nat (natBytes n))))

/-- `flag`: one byte, alone or with the rest of its word, which is 0. -/
def flag : Bytes → Option Bool
  | [] => none
  | x :: rest => if x.toNat ≤ 1 ∧ (rest.length = 0 ∨ rest.length = 7) ∧ rest.all (· = 0) then some (x == 1) else none

/-- `Walk::list`. (A `Vec` that would have 2^64 entries panics.) -/
def list : (rounds : Nat) → Child I → List (Child I) → W K I (Option (List (Child I)))
  | 0, _, _ => W.stuck
  | rounds + 1, c, all => if c = .scalar 0 then (if all.length < 2 ^ 64 then pure (some all) else W.lift panics) else do
    match ← W.lift (ctor g c 2) with
    | some (1, [x, more], []) => list rounds more (all ++ [x])
    | _ => pure none

/-! ## Names -/

/-- A part of a name that's still to be made: the object, its tag, its last part and its hash. -/
abbrev Part_ (I : Type) := I × Nat × Child I × Bytes

/-- The first loop in `Walk::name`: up to a prefix that's known. -/
def nameUp : (rounds : Nat) → Child I → List (Part_ I) → W K I (Option Nat × List (Part_ I))
  | 0, _, _ => W.stuck
  | rounds + 1, c, parts => match c with
    | .scalar n => pure (if n = 0 then some 0 else none, parts)
    | .obj i => do
      match (← W.get).names i with
      | some known => pure (known, parts)
      | none => do
        let its ← W.lift (ctor g c 2)
        let its := its.filter fun x => decide ((x.1 = 1 ∨ x.1 = 2) ∧ x.2.2.length = 8)
        match its with
        | some (tag, [above, last], hash) => nameUp rounds above ((i, tag, last, hash) :: parts)
        | _ => do
          W.change fun s => { s with names := put s.names i (some none) }
          pure (none, parts)

/-- The row of a name, a level or an expression, where what its parts make is what the object has beside it. -/
def hashed (t : Nat) (is : Bool) (x : RawRow) (w : Nat) : W K I (Option Nat) := if is then some <$> rowWith t x w else pure none

/-- What a part makes of the prefix before it: `view.map(|view| self.terms.intern_name(view))`. -/
def nameOf_ (above tag : Nat) (last : Child I) (hash : Bytes) : W K I (Option Nat) := do
  let h ← besides 0 above
  let is := fun part => decide (bytes 8 (K.mix h part) = hash)
  if tag = 1 then
    match (← W.lift (text g K last)).filter fun b => is (K.text b) with
    | none => pure none
    | some b => do
      let s ← row 1 (.str b)
      some <$> rowWith 0 (.name (.str above s)) (K.mix h (K.text b))
  else
    match (← W.lift (nat g last)).filter fun n => is (if n < 2 ^ 64 then n else K.big) with
    | none => pure none
    | some n => if n < 2 ^ 64 then some <$> rowWith 0 (.name (.num above n)) (K.mix h n) else do
      let s ← row 1 (.str (K.digits n))
      some <$> rowWith 0 (.name (.bigNum above s)) (K.mix h K.big)

/-- The second loop in `Walk::name`. -/
def nameDown : List (Part_ I) → Option Nat → W K I (Option Nat)
  | [], soFar => pure soFar
  | (i, tag, last, hash) :: parts, soFar => do
    let made ← (match soFar with
      | none => pure none
      | some above => nameOf_ g above tag last hash)
    W.change fun s => { s with names := put s.names i (some made) }
    nameDown parts made

/-- `Walk::name`. -/
def name (rounds : Nat) (c : Child I) : W K I (Option Nat) := do
  let (soFar, parts) ← nameUp g rounds c []
  nameDown g parts soFar

/-! ## Levels -/

/-- What a constructor's object has: its tag, its fields and its scalars. -/
abbrev Fields (I : Type) := Nat × List (Child I) × Bytes

/-- `Walk::data_of`. -/
def dataOf (scalars : Bytes) : Option Nat := if 8 ≤ scalars.length then some (le (scalars.take 8)) else none

/-- `[1, 2, 2, 1, 1][usize::from(tag) - 1]`, for `1..=5`. -/
def levelFields : Nat → Option Nat
  | 1 | 4 | 5 => some 1
  | 2 | 3 => some 2
  | _ => none

/-- `part` in `Walk::level_of`. -/
def levelPart (c : Child I) : W K I (Option Nat) := match c with
  | .scalar n => pure (if n = 0 then some 0 else none)
  | .obj i => do pure ((← W.get).levels i).join

/-- The last lines of `Walk::level_of`. -/
def levelRow (scalars : Bytes) (view : Level) : (word : Option Nat) → W K I (Option Nat)
  | none => pure none
  | some w => if dataOf scalars = some w then some <$> rowWith 2 (.level view) w else pure none

/-- `Walk::level_of`. -/
def levelOf_ (rounds : Nat) : Fields I → W K I (Option Nat)
  | (1, [a], scalars) => do
    match ← levelPart a with
    | none => pure none
    | some a => do levelRow scalars (.succ a) (K.succ (← besides 2 a))
  | (2, [a, b], scalars) => do
    match ← levelPart a, ← levelPart b with
    | some a, some b => do levelRow scalars (.max a b) (K.max (← besides 2 a) (← besides 2 b))
    | _, _ => pure none
  | (3, [a, b], scalars) => do
    match ← levelPart a, ← levelPart b with
    | some a, some b => do levelRow scalars (.imax a b) (K.imax (← besides 2 a) (← besides 2 b))
    | _, _ => pure none
  | (tag, [n], scalars) => do
    match ← name g rounds n with
    | none => pure none
    | some n => do
      let h ← besides 0 n
      if tag = 4 then levelRow scalars (.param n) (some (K.param h)) else levelRow scalars (.mvar n) (some (K.levelMvar h))
  | _ => W.lift panics

/-- The loop in `Walk::level`: `next`, and the levels whose parts are gone through, each with how many are. -/
def levelLoop (most : Nat) : (rounds : Nat) → Option I → List (I × Fields I × Nat) → W K I Unit
  | 0, _, _ => W.stuck
  | rounds + 1, next, open_ => do
    let none_ := fun i => (do W.change fun s => { s with levels := put s.levels i (some none) }; pure open_ : W K I (List (I × Fields I × Nat)))
    let open_ ← (match next with
      | none => pure open_
      | some i => do
        match (← W.get).levels i with
        | some _ => pure open_
        | none => do
          match ← W.lift (g.node i) with
          | .ctor tag fields scalars => if scalars.length = 8 ∧ levelFields tag = some fields.length then pure ((i, (tag, fields, scalars), 0) :: open_) else none_ i
          | _ => none_ i)
    match open_ with
    | [] => pure ()
    | (i, its, done) :: rest =>
      if its.1 ≤ 3 ∧ done < its.2.1.length then
        levelLoop most rounds (match its.2.1[done]? with | some (.obj j) => some j | _ => none) ((i, its, done + 1) :: rest)
      else do
        let made ← levelOf_ g most its
        W.change fun s => { s with levels := put s.levels i (some made) }
        levelLoop most rounds none rest

/-- `Walk::level`. -/
def level (rounds : Nat) (c : Child I) : W K I (Option Nat) := match c with
  | .scalar n => pure (if n = 0 then some 0 else none)
  | .obj i => do
    levelLoop g rounds rounds (some i) []
    match (← W.get).levels i with
    | some made => pure made
    | none => W.lift panics

/-- `Levels::NONE` and `and`, over the levels' words. -/
def broughtBy : K.Levels → List Nat → W K I K.Levels
  | all, [] => pure all
  | all, l :: ls => do broughtBy (K.and all (← besides 2 l)) ls

/-- What's remembered of an object. -/
def noted {α : Type} (known : Room K I → I → Option α) (note : Room K I → (I → Option α) → Room K I) (c : Child I) (x : W K I α) : W K I α := match c with
  | .scalar _ => x
  | .obj i => do
    match known (← W.get) i with
    | some a => pure a
    | none => do
      let a ← x
      W.change fun s => note s (put (known s) i (some a))
      pure a

/-- `Walk::levels`. -/
def levels (rounds : Nat) (c : Child I) : W K I (Option (Nat × K.Levels)) := noted Room.lists (fun s f => { s with lists := f }) c do
  match ← list g rounds c [] with
  | none => pure none
  | some its => do
    match ← W.each (level g rounds) its with
    | none => pure none
    | some its => do
      let word ← broughtBy K.noLevels its
      pure (some (← row 3 (.levels its), word))

/-! ## Metadata and syntax -/

/-- `Walk::int`. -/
def int (c : Child I) : Out (Option (Bool × Nat)) := match c with
  | .scalar n => ok (if n < 2 ^ 31 then some (false, n) else if n < 2 ^ 32 then some (true, 2 ^ 32 - n) else none)
  | .obj i => do match ← g.node i with
    | .mpz neg limbs => ok (if limbs = [] ∨ limbs.getLast? = some 0 then none else
        if limbs.length = 1 ∧ limbs.headD 0 ≤ 2 ^ 31 - 1 + (if neg then 1 else 0) then none else some (neg, numberOf limbs))
    | _ => ok none

/-- `Walk::substring`. -/
def substring (c : Child I) : W K I (Option Sub) := do
  match ← W.lift (ctor g c 3) with
  | some (0, [a, b, e], []) => do
    match ← W.lift (text g K a), ← W.lift (smallNat g b), ← W.lift (smallNat g e) with
    | some t, some start, some stop => do pure (some ⟨← row 1 (.str t), start, stop⟩)
    | _, _, _ => pure none
  | _ => pure none

/-- `Walk::source_info`. -/
def sourceInfo (c : Child I) : W K I (Option Info) := if c = .scalar 2 then pure (some .none) else do
  match ← W.lift (ctor g c 4) with
  | some (0, [a, b, d, e], []) => do
    match ← substring g a, ← W.lift (smallNat g b), ← substring g d, ← W.lift (smallNat g e) with
    | some leading, some pos, some trailing, some stop => pure (some (.original leading pos trailing stop))
    | _, _, _, _ => pure none
  | _ => do
    match ← W.lift (ctor g c 2) with
    | some (1, [a, b], canonical) => do
      match ← W.lift (smallNat g a), ← W.lift (smallNat g b), flag canonical with
      | some pos, some stop, some canonical => pure (some (.synthetic pos stop canonical))
      | _, _, _ => pure none
    | _ => pure none

/-- `self.text(f)?.map(|f| self.terms.intern_str(f))`. -/
def rowOfText (c : Child I) : W K I (Option Nat) := do
  match ← W.lift (text g K c) with
  | some b => some <$> row 1 (.str b)
  | none => pure none

/-- `Walk::preresolved`. -/
def preresolved (rounds : Nat) (c : Child I) : W K I (Option Pre) := do
  match ← W.lift (ctor g c 1) with
  | some (0, [n], []) => do pure ((← name g rounds n).map .space)
  | _ => do
    match ← W.lift (ctor g c 2) with
    | some (1, [n, l], []) => do
      match ← name g rounds n, ← list g rounds l [] with
      | some n, some l => do pure ((← W.each (rowOfText g) l).map (.decl n))
      | _, _ => pure none
    | _ => pure none

/-- `Walk::syntax_leaf`. -/
def syntaxLeaf (rounds : Nat) (c : Child I) : W K I (Option Syn) := if c = .scalar 0 then pure (some .missing) else do
  match ← W.lift (ctor g c 2) with
  | some (2, [i, v], []) => do
    match ← sourceInfo g i, ← W.lift (text g K v) with
    | some info, some v => do pure (some (.atom info (← row 1 (.str v))))
    | _, _ => pure none
  | _ => do
    match ← W.lift (ctor g c 4) with
    | some (3, [i, r, v, l], []) => do
      let info ← sourceInfo g i
      let raw ← substring g r
      let val ← name g rounds v
      match ← list g rounds l [] with
      | none => pure none
      | some all => do
        match info, raw, val, ← W.each (preresolved g rounds) all with
        | some info, some raw, some val, some pre => pure (some (.ident info raw val pre))
        | _, _, _, _ => pure none
    | _ => pure none

/-- `Open` in `Walk::syntax`: a node whose parts are gone through, those that are done in `args`. -/
structure OpenSyn (I : Type) where
  id : Child I
  info : Info
  kind : Nat
  parts : List (Child I)
  args : List Nat

/-- The object that's asked for next, or what came of the last one: `made`, where nothing was pushed. -/
inductive AtSyn (I : Type) where
  | look (c : Child I)
  | up (made : Option Nat)

/-- The part of `Walk::syntax` that opens a node: what comes of the object `c`, with these fields (`ctor(c, 3)`). It's done where there's nothing to go on with. -/
def syntaxOpen (most : Nat) (c : Child I) (open_ : List (OpenSyn I)) : Option (Fields I) → W K I (Option (AtSyn I × List (OpenSyn I)))
  | some (1, [i, k, l], []) => do
    let info ← sourceInfo g i
    let kind ← name g most k
    match l with
    | .scalar _ => pure none
    | .obj j => do
      match info, kind, ← W.lift (g.node j) with
      | some info, some kind, .array parts => pure (some (.up none, ⟨c, info, kind, parts, []⟩ :: open_))
      | _, _, _ => pure none
  | _ => do
    match ← syntaxLeaf g most c with
    | none => pure none
    | some leaf => do pure (some (.up (some (← row 7 (.syn leaf))), open_))

/-- The loop in `Walk::syntax`. -/
def syntaxLoop (most : Nat) : (rounds : Nat) → AtSyn I → List (OpenSyn I) → W K I (Option Nat)
  | 0, _, _ => W.stuck
  | rounds + 1, .look c, open_ => do
    let known ← (match c with
      | .obj i => do pure ((← W.get).syntaxes i)
      | .scalar _ => pure none)
    match known with
    | some r => syntaxLoop most rounds (.up (some r)) open_
    | none => do
      match ← syntaxOpen g most c open_ (← W.lift (ctor g c 3)) with
      | none => pure none
      | some (now, open_) => syntaxLoop most rounds now open_
  | _ + 1, .up made, [] => pure made
  | rounds + 1, .up made, a :: rest =>
    let args := a.args ++ made.toList
    match a.parts[args.length]? with
    | some c => syntaxLoop most rounds (.look c) ({ a with args := args } :: rest)
    | none => do
      let its ← row 7 (.syn (.node a.info a.kind args))
      (match a.id with
        | .obj i => if g.heldOnce i then pure () else W.change fun s => { s with syntaxes := put s.syntaxes i (some its) }
        | .scalar _ => pure ())
      syntaxLoop most rounds (.up (some its)) rest

/-- `Walk::syntax`. -/
def syntax_ (rounds : Nat) (c : Child I) : W K I (Option Nat) := syntaxLoop g rounds rounds (.look c) []

/-- `Walk::data_value`. -/
def dataValue (rounds : Nat) (c : Child I) : W K I (Option Data) := do
  match ← W.lift (ctor g c 0) with
  | some (1, _, scalars) => pure ((flag scalars).map .bool)
  | _ => do
    match ← W.lift (ctor g c 1) with
    | some (tag, [v], []) => match tag with
      | 0 => do pure ((← rowOfText g v).map .str)
      | 2 => do pure ((← name g rounds v).map .name)
      | 3 => do
        match ← W.lift (nat g v) with
        | some n => do pure (some (.nat (← natValue n)))
        | none => pure none
      | 4 => do
        match ← W.lift (int g v) with
        | some (neg, n) => do pure (some (.int neg (← natValue n)))
        | none => pure none
      | 5 => do pure ((← syntax_ g rounds v).map .syn)
      | _ => pure none
    | _ => pure none

/-- `Walk::entry`. -/
def entry (rounds : Nat) (c : Child I) : W K I (Option (Nat × Data)) := do
  match ← W.lift (ctor g c 2) with
  | some (0, [k, v], []) => do
    match ← name g rounds k with
    | none => pure none
    | some k => do pure ((← dataValue g rounds v).map fun v => (k, v))
  | _ => pure none

/-- `Walk::mdata`. -/
def mdata (rounds : Nat) (c : Child I) : W K I (Option Nat) := noted Room.mdatas (fun s f => { s with mdatas := f }) c do
  match ← list g rounds c [] with
  | none => pure none
  | some pairs => do
    match ← W.each (entry g rounds) pairs with
    | none => pure none
    | some entries => some <$> row 6 (.mdata entries)

/-! ## Expressions -/

/-- `EXPRS`: how many fields an expression's constructor has, and which of these are expressions. -/
def exprKids : Nat → Option (Nat × List Nat)
  | 0 | 1 | 2 | 3 | 9 => some (1, [])
  | 4 => some (2, [])
  | 5 => some (2, [0, 1])
  | 6 | 7 => some (3, [1, 2])
  | 8 => some (4, [1, 2, 3])
  | 10 => some (2, [1])
  | 11 => some (3, [2])
  | _ => none

/-- `is_like_an_expr`. -/
def isLikeAnExpr (tag fields : Nat) (scalars : Bytes) : Bool :=
  decide ((exprKids tag).map Prod.fst = some fields) && if tag = 6 ∨ tag = 7 ∨ tag = 8 then decide (scalars.length = 9 ∨ scalars.length = 16) else decide (scalars.length = 8)

/-- `Open`: an expression's object whose subterms are gone through, those that are done in `kids`. -/
structure OpenExpr (I : Type) where
  id : I
  tag : Nat
  fields : List (Child I)
  scalars : Bytes
  first : Nat
  kids : List Nat

/-- `Walk::open`. -/
def openExpr (rounds : Nat) (i : I) : W K I (Option (OpenExpr I)) := do
  match ← W.lift (g.node i) with
  | .ctor tag fields scalars => if isLikeAnExpr tag fields.length scalars = false then pure none else do
    let first ← (if tag = 6 ∨ tag = 7 ∨ tag = 8 ∨ tag = 11 then
        match fields[0]? with
        | some c => name g rounds c
        | none => W.lift panics
      else if tag = 10 then
        match fields[0]? with
        | some c => mdata g rounds c
        | none => W.lift panics
      else pure (some 0))
    pure (first.map fun first => ⟨i, tag, fields, scalars, first, []⟩)
  | _ => pure none

/-- `Walk::view_of`: what the expression says, and Lean's word for that. -/
def viewOf (rounds : Nat) (a : OpenExpr I) : W K I (Option (Expr × Nat)) := match a.tag, a.fields, a.kids with
  | 0, [i], _ => do
    match ← W.lift (smallNat g i) with
    | none => pure none
    | some i => match K.bvar i with
      | none => pure none
      | some w => pure (if i < 2 ^ 32 then some (.bvar i, w) else none)
  | 1, [n], _ => do
    match ← name g rounds n with
    | none => pure none
    | some n => do pure (some (.fvar n, K.fvar (← besides 0 n)))
  | 2, [n], _ => do
    match ← name g rounds n with
    | none => pure none
    | some n => do pure (some (.mvar n, K.mvar (← besides 0 n)))
  | 3, [l], _ => do
    match ← level g rounds l with
    | none => pure none
    | some l => do pure (some (.sort l, K.sort (← besides 2 l)))
  | 4, [n, ls], _ => do
    match ← name g rounds n with
    | none => pure none
    | some n => do
      match ← levels g rounds ls with
      | none => pure none
      | some (ls, all) => do pure (some (.const n ls, K.const (← besides 0 n) all))
  | 5, _, [f, x] => do pure (some (.app f x, K.app (← besides 4 f) (← besides 4 x)))
  | 6, _, [t, b] => do
    let v ← besides 4 t
    let w ← besides 4 b
    match a.scalars.drop 8 with
    | info :: rest => pure (if info.toNat < 4 ∧ rest.all (· = 0) then some (.lam a.first t b info.toNat, K.lam v w) else none)
    | [] => W.lift panics
  | 7, _, [t, b] => do
    let v ← besides 4 t
    let w ← besides 4 b
    match a.scalars.drop 8 with
    | info :: rest => pure (if info.toNat < 4 ∧ rest.all (· = 0) then some (.pi a.first t b info.toNat, K.pi v w) else none)
    | [] => W.lift panics
  | 8, _, [t, e, b] => do
    let u ← besides 4 t
    let v ← besides 4 e
    let w ← besides 4 b
    pure ((flag (a.scalars.drop 8)).map fun nondep => (.let_ a.first t e b nondep, K.let_ u v w nondep))
  | 9, [l], _ => do
    match ← W.lift (ctor g l 1) with
    | some (0, [n], []) => do
      match ← W.lift (nat g n) with
      | none => pure none
      | some n => do
        match ← natValue n with
        | .small n => pure (some (.nat n, K.lit (K.number n)))
        | .big r => pure (some (.bigNat r, K.lit (K.number n)))
    | some (1, [t], []) => do
      match ← W.lift (text g K t) with
      | none => pure none
      | some b => do pure (some (.str (← row 1 (.str b)), K.lit (K.text b)))
    | _ => pure none
  | 10, _, [e] => do pure (some (.mdata a.first e, K.mdata (← besides 4 e)))
  | 11, [_, i, _], [e] => do
    match ← W.lift (smallNat g i) with
    | none => pure none
    | some i => do
      let v ← besides 4 e
      let h ← besides 0 a.first
      pure (if i < 2 ^ 32 then some (.proj a.first i e, K.proj h i v) else none)
  | _, _, _ => W.lift panics

/-- `Walk::expr_of`. -/
def exprOf_ (rounds : Nat) (a : OpenExpr I) : W K I (Option Nat) := do
  match (← viewOf g rounds a).filter fun its => decide (dataOf a.scalars = some its.2) with
  | none => pure none
  | some (view, w) => some <$> rowWith 4 (.expr view) w

/-- Where the walk is: the object that's asked for next; one was opened (`Some(ExprId(u32::MAX))`: no row has this number); or what came of the last one. -/
inductive Where (I : Type) where
  | look (i : I)
  | opened
  | up (made : Option Nat)

/-- The loop in `Walk::expr`. -/
def exprLoop (most : Nat) : (rounds : Nat) → Where I → List (OpenExpr I) → W K I (Option Nat)
  | 0, _, _ => W.stuck
  | rounds + 1, .look i, open_ => do
    let s ← W.get
    match if g.heldOnce i then none else s.exprs i with
    | some e => exprLoop most rounds (.up (some e)) open_
    | none => if s.noExprs i then exprLoop most rounds (.up none) open_ else do
      match ← openExpr g most i with
      | none => do
        W.change fun s => { s with noExprs := put s.noExprs i true }
        exprLoop most rounds (.up none) open_
      | some its => exprLoop most rounds .opened (its :: open_)
  | _ + 1, .opened, [] => W.lift panics
  | _ + 1, .up made, [] => pure made
  | rounds + 1, .up none, a :: rest => do
    W.change fun s => { s with noExprs := put s.noExprs a.id true }
    exprLoop most rounds (.up none) rest
  | rounds + 1, .up (some e), a :: rest => exprLoop most rounds .opened ({ a with kids := a.kids ++ [e] } :: rest)
  | rounds + 1, .opened, a :: rest =>
    match (((exprKids a.tag).map Prod.snd).getD [])[a.kids.length]? with
    | some k => match a.fields[k]? with
      | some (.obj i) => exprLoop most rounds (.look i) (a :: rest)
      | some (.scalar _) => exprLoop most rounds (.up none) (a :: rest)
      | none => W.lift panics
    | none => do
      let made ← exprOf_ g most a
      (match made with
        | none => W.change fun s => { s with noExprs := put s.noExprs a.id true }
        | some e => if rest = [] ∨ g.heldOnce a.id = false then W.change fun s => { s with exprs := put s.exprs a.id (some e) } else pure ())
      exprLoop most rounds (.up made) rest

/-- `Walk::expr`. -/
def expr (rounds : Nat) (c : Child I) : W K I (Option Nat) := match c with
  | .scalar _ => pure none
  | .obj i => do
    match (← W.get).exprs i with
    | some e => pure (some e)
    | none => exprLoop g rounds rounds (.look i) []

/-! ## Everything else -/

/-- `Walk::known`: what refers to `c`, where it's no object, one that was gone through before, or a name or an expression; else the object. -/
def known (rounds : Nat) (c : Child I) : W K I (Ref ⊕ (I × Node I)) := match c with
  | .scalar n => pure (.inl (.scalar n))
  | .obj i => do
    match (← W.get).others i with
    | some r => pure (.inl r)
    | none => do
      let node ← W.lift (g.node i)
      let aName ← (match node with
        | .ctor tag fields scalars => if (tag = 1 ∨ tag = 2) ∧ fields.length = 2 ∧ scalars.length = 8 then do pure ((← name g rounds c).map Ref.name) else pure none
        | _ => pure none)
      let typed ← (match aName, node with
        | none, .ctor tag fields scalars => if isLikeAnExpr tag fields.length scalars then do pure ((← expr g rounds c).map Ref.expr) else pure none
        | its, _ => pure its)
      match typed with
      | some r => do
        W.change fun s => { s with others := put s.others i (some r) }
        pure (.inl r)
      | none => pure (.inr (i, node))

/-- `Walk::value_of`. -/
def valueOf_ (refs : List Ref) : Node I → W K I Ref
  | .ctor tag _ scalars => Ref.value <$> row 8 (.value CTOR tag (wholeWords scalars) refs)
  | .array _ => Ref.value <$> row 8 (.value ARRAY 0 [] refs)
  | .sarray size data => if isAnElement size then Ref.value <$> row 8 (.value SARRAY size data []) else W.lift no
  | .str b => if K.isText b then Ref.str <$> row 1 (.str b) else W.lift no
  | .mpz neg limbs => Ref.nat <$> row 8 (.value NAT (if neg then 1 else 0) (limbs.map (bytes 8)).flatten [])
  | .thunk _ => Ref.value <$> row 8 (.value THUNK TAG_THUNK [] refs)
  | .task _ => Ref.value <$> row 8 (.value THUNK TAG_TASK [] refs)
  | .other => W.lift no

/-- `Other`: an object whose parts are gone through, those that are done in `refs`. -/
structure OpenOther (I : Type) where
  id : I
  node : Node I
  refs : List Ref

/-- The loop in `Walk::value`: the object that's asked for next, or what came of the last one. -/
def valueLoop (most : Nat) : (rounds : Nat) → Child I ⊕ Option Ref → List (OpenOther I) → W K I Ref
  | 0, _, _ => W.stuck
  | rounds + 1, .inl c, open_ => do
    match ← known g most c with
    | .inl r => valueLoop most rounds (.inr (some r)) open_
    | .inr (i, node) => valueLoop most rounds (.inr none) (⟨i, node, []⟩ :: open_)
  | _ + 1, .inr done, [] => match done with
    | some r => pure r
    | none => W.lift panics
  | rounds + 1, .inr done, a :: rest =>
    let refs := a.refs ++ done.toList
    match a.node.children[refs.length]? with
    | some c => valueLoop most rounds (.inl c) ({ a with refs := refs } :: rest)
    | none => do
      let made ← valueOf_ refs a.node
      (if g.heldOnce a.id then pure () else W.change fun s => { s with others := put s.others a.id (some made) })
      valueLoop most rounds (.inr (some made)) rest

/-- `Walk::value`. -/
def value (rounds : Nat) (c : Child I) : W K I Ref := valueLoop g rounds rounds (.inl c) []

end

end RowsOfAFile
