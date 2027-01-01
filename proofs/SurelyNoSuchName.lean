/-!
# What is surely nobody's is nobody's (`engines/slean-os/src/objects.rs`, `objects/trie.rs`, `engines/slean-ir/src/abi.rs`, spec 015 FR34, FR65)

Where slean looks for a declaration's native code it has thousands of names that no object of the process has. The loader goes through all that is loaded for each, and writes a message that nobody
reads. So slean asks first whether a name is surely nobody's: of its own object by that one's table, and of each other one by a filter, a few bits that say of most names that the object has none of that
name.

What has to hold: **where a name is surely nobody's, the loader would have given nothing that slean takes** (`nothing_lost`). That goes by what each object says of its own names:

* An ELF object (Linux) has its filter with it, which its linker has made. The loader goes by it, too.
* An image of macOS' has its names in a tree of their letters, and a DLL has them in a list. Of either a filter is made that's like ELF's. It **lets each name pass that it was made of** (`Filter.lets`),
  whichever bits stand for which name; and in the walk through the tree **no name is forgotten that's found in it** (`hash_is_there`): a name's hash is made on the way down, letter by letter, from the
  hash of what the name begins with.
* Of a tree that isn't whole nobody makes a filter (`each` gives nothing), and the loader is asked.

| here | in the code | as read |
|---|---|---|
| `Node`, `Image` | `engines/slean-os/src/objects/trie.rs` `Trie::node` | `bd8737fb` |
| `Node.next`, up to what isn't whole; `Node.whole`; `Image.letters`: none without a letter | `engines/slean-os/src/objects/trie.rs` `Trie::goes_on` | `0c31aa91` |
| `find` | `engines/slean-os/src/objects/trie.rs` `Trie::find` | `e3dcb90b` |
| `each` | `engines/slean-os/src/objects/trie.rs` `Trie::each` | `ae56b620` |
| `hash` | `engines/slean-os/src/objects.rs` `gnu_hash` | `0831e187` |
| `add`, `filter`: of a list of hashes | `engines/slean-os/src/objects.rs` `Filter::of` | `33abe5bc` |
| `surely_lacks`: of an image | `engines/slean-os/src/objects.rs` `Filter::of_an_image` | `679c3d26` |
| `passes` | `engines/slean-os/src/objects.rs` `passes` | `25135605` |
| `which` | `engines/slean-os/src/objects.rs` `word_of` | `83fa5ffa` |
| `both` | `engines/slean-os/src/objects.rs` `both` | `42ad6e36` |
| `lets` | `engines/slean-os/src/objects.rs` `Filter::lets` | `815cc4aa` |
| `filter` of a DLL's names | `engines/slean-os/src/objects.rs` `pe::filter` | `1f56daa7` |
| `Process.surely` | `engines/slean-ir/src/abi.rs` `surely_not_native` | `da9d6446` |
| `Process.native` | `engines/slean-ir/src/abi.rs` `lookup_native` | `97a4fe70` |

What's taken for granted: the system's loader finds in an image what `find` finds in its tree, and in a DLL what's in that one's table; an ELF object's filter lets its names pass. What the loader gives
by a name, and what lies in an object that slean takes native code from, one of these objects has by that name. An object's names are the same for as long as it's loaded, and which ones are loaded is
asked anew when that has changed.
-/

namespace SurelyNoSuchName

/-! ## The filter -/

section Filter

variable {H : Type} (which : H → Nat) (both : H → BitVec 64)

/-- Whether the word lets a name pass that has these bits. -/
def passes (word bits : BitVec 64) : Bool := word &&& bits == bits

/-- One hash more: its bits are set in its word. -/
def add (words : Nat → BitVec 64) (h : H) : Nat → BitVec 64 :=
  fun i => if i = which h then words i ||| both h else words i

def filter (hashes : List H) : Nat → BitVec 64 := hashes.foldl (add which both) (fun _ => 0)

/-- Whether the filter lets a name with this hash pass. -/
def lets (words : Nat → BitVec 64) (h : H) : Bool := passes (words (which h)) (both h)

theorem passes_or_right (w b : BitVec 64) : passes (w ||| b) b = true := by
  simp only [passes, beq_iff_eq]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases w[i] <;> cases b[i] <;> rfl

theorem passes_or_left {w b : BitVec 64} (c : BitVec 64) (h : passes w b = true) : passes (w ||| c) b = true := by
  simp only [passes, beq_iff_eq] at h ⊢
  ext i hi
  have := congrArg (·[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or] at this ⊢
  revert this
  cases w[i] <;> cases b[i] <;> cases c[i] <;> simp

/-- What passes goes on passing, whatever comes in besides. -/
theorem lets_add {words : Nat → BitVec 64} {h : H} (k : H) (hw : lets which both words h = true) : lets which both (add which both words k) h = true := by
  unfold lets add
  split
  · exact passes_or_left _ hw
  · exact hw

theorem lets_foldl {h : H} (hashes : List H) {words : Nat → BitVec 64} (hw : lets which both words h = true) :
    lets which both (hashes.foldl (add which both) words) h = true := by
  induction hashes generalizing words with
  | nil => exact hw
  | cons k rest ih => exact ih (lets_add which both k hw)

/-- **A filter lets each name pass that it was made of.** -/
theorem Filter.lets {h : H} {hashes : List H} (hm : h ∈ hashes) : lets which both (filter which both hashes) h = true := by
  unfold filter
  generalize (fun _ => 0 : Nat → BitVec 64) = words
  induction hashes generalizing words with
  | nil => cases hm
  | cons k rest ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · refine lets_foldl which both rest ?_
      simp only [SurelyNoSuchName.lets, add, ite_true]
      exact passes_or_right _ _
    · exact ih hm _

end Filter

/-! ## The tree -/

/-- What a node says: what the name leads to that ends there, and for each way on its letters and the node that they lead to, up to the first that can't be read; and whether all could. -/
structure Node (Letter Leads : Type) where
  ends : Option Leads
  next : List (List Letter × Nat)
  whole : Bool

/-- An image's tree: what's at each of its addresses, if that can be read. Each way on has a letter at the least. -/
structure Image (Letter Leads : Type) where
  node : Nat → Option (Node Letter Leads)
  letters : ∀ {at_ n}, node at_ = some n → ∀ x ∈ n.next, x.1 ≠ []

section Tree

variable {Letter Leads T : Type} [DecidableEq Letter]

omit [DecidableEq Letter] in
theorem shorter {rest letters : List Letter} (h : letters ≠ []) (hr : rest ≠ []) : rest.length - letters.length < rest.length :=
  Nat.sub_lt (List.length_pos_iff.2 hr) (List.length_pos_iff.2 h)

/-- What the letters `rest` lead to from the node at `at_`. -/
def find (image : Image Letter Leads) (at_ : Nat) (rest : List Letter) : Option Leads :=
  match hn : image.node at_ with
  | none => none
  | some n =>
    if hr : rest = [] then n.ends
    else match hf : n.next.find? (fun x => x.1.isPrefixOf rest) with
      | none => none
      | some x =>
        have := shorter (image.letters hn x (List.mem_of_find?_eq_some hf)) hr
        find image x.2 (rest.drop x.1.length)
termination_by rest.length

/-- One step of it. -/
theorem find_step (image : Image Letter Leads) {at_ : Nat} {n : Node Letter Leads} (hn : image.node at_ = some n) (rest : List Letter) :
    find image at_ rest =
      if rest = [] then n.ends else (n.next.find? (fun x => x.1.isPrefixOf rest)).bind fun x => find image x.2 (rest.drop x.1.length) := by
  rw [find]
  split
  · rename_i h; rw [h] at hn; cases hn
  · rename_i n' h
    rw [h] at hn; cases hn
    split
    · rfl
    · split <;> rename_i hx <;> simp [hx]

/-- The walk through all of the tree: what's still to come are nodes, each with what was made of the letters that lead there. `steps` is how many it may take. -/
def each (image : Image Letter Leads) (on : T → List Letter → T) : Nat → List (Nat × T) → Option (List T)
  | 0, _ => none
  | _ + 1, [] => some []
  | steps + 1, (at_, made) :: to_come =>
    match image.node at_ with
    | none => none
    | some n =>
      if n.whole then
        match each image on steps ((n.next.map fun x => (x.2, on made x.1)).reverse ++ to_come) with
        | none => none
        | some all => some (if n.ends.isSome then made :: all else all)
      else none

/-- **The walk misses no name that's found.** `on` makes the same of letters one after the other as of all at once. -/
theorem made_is_there (image : Image Letter Leads) {on : T → List Letter → T} (hon : ∀ made a b, on made (a ++ b) = on (on made a) b) (hnil : ∀ made, on made [] = made)
    {steps : Nat} {to_come : List (Nat × T)} {all : List T} (h : each image on steps to_come = some all) {at_ : Nat} {made : T} (hm : (at_, made) ∈ to_come)
    {rest : List Letter} {leads : Leads} (hf : find image at_ rest = some leads) : on made rest ∈ all := by
  induction steps generalizing to_come all at_ made rest with
  | zero => simp [each] at h
  | succ steps ih =>
    cases to_come with
    | nil => cases hm
    | cons first to_come =>
      obtain ⟨at', made'⟩ := first
      unfold each at h
      split at h
      · cases h
      · rename_i n hn
        split at h
        · split at h
          · cases h
          · rename_i all' h'
            cases h
            -- (what's found in the rest of the walk is there, too)
            have there : ∀ {x}, x ∈ all' → x ∈ (if n.ends.isSome then made' :: all' else all') := by
              intro x hx; split
              · exact .tail _ hx
              · exact hx
            rcases List.mem_cons.1 hm with he | hm
            · cases he
              rw [find_step image hn] at hf
              split at hf
              · rename_i hr; subst hr
                rw [hnil, hf]; exact .head _
              · obtain ⟨x, hx, hf⟩ := Option.bind_eq_some_iff.1 hf
                have begins_so := List.find?_some hx
                obtain ⟨behind, rfl⟩ := List.isPrefixOf_iff_prefix.1 begins_so
                rw [List.drop_left] at hf
                rw [hon]
                refine there (ih h' ?_ hf)
                exact List.mem_append_left _ (List.mem_reverse.2 (List.mem_map.2 ⟨x, List.mem_of_find?_eq_some hx, rfl⟩))
            · exact there (ih h' (List.mem_append_right _ hm) hf)
        · cases h

end Tree

/-! ## An image's filter -/

/-- The hash of `letters` behind what has the hash `begins`. -/
def hash (begins : UInt32) (letters : List UInt8) : UInt32 := letters.foldl (fun h c => h * 33 + c.toUInt32) begins

theorem hash_append (begins : UInt32) (a b : List UInt8) : hash begins (a ++ b) = hash (hash begins a) b := List.foldl_append ..

/-- What a hash begins with, and what the linker has before each name. -/
def begins : UInt32 := 5381
def line : List UInt8 := [95]

/-- **The hash of each name that an image has is one of those that the filter is made of.** -/
theorem hash_is_there {Leads : Type} (image : Image UInt8 Leads) {steps : Nat} {all : List UInt32} (h : each image hash steps [(0, begins)] = some all) {name : List UInt8} {leads : Leads}
    (hf : find image 0 (line ++ name) = some leads) : hash (hash begins line) name ∈ all := by
  rw [← hash_append]
  exact made_is_there image hash_append (fun _ => rfl) h (.head _) hf

/-- **So what its filter stops, the image hasn't.** -/
theorem surely_lacks {Leads : Type} (image : Image UInt8 Leads) (which : UInt32 → Nat) (both : UInt32 → BitVec 64) {steps : Nat} {all : List UInt32}
    (h : each image hash steps [(0, begins)] = some all) {name : List UInt8} (hl : lets which both (filter which both all) (hash (hash begins line) name) = false) :
    find image 0 (line ++ name) = none := by
  cases hf : find image 0 (line ++ name) with
  | none => rfl
  | some leads =>
    rw [Filter.lets which both (hash_is_there image h hf)] at hl
    cases hl

/-! ## The process -/

/-- An object that the loader has: whether slean takes native code from it, what the loader finds there by a name, and of which names slean says without the loader that it hasn't them (by the object's
table or its filter). -/
structure Object (Name : Type) where
  native : Bool
  has : Name → Option Nat
  lacks : Name → Bool
  right : ∀ {n}, lacks n = true → has n = none

structure Process (Name : Type) where
  objects : List (Object Name)
  registered : Name → Option Nat
  /-- Whether it's one of the C library's functions that slean takes wherever they are. -/
  math : Name → Bool
  /-- What a name gives by the loader, or by what was registered: whatever that is. -/
  loader : Name → Option Nat

variable {Name : Type}

/-- What slean takes of that as native code. -/
def Process.native (p : Process Name) (n : Name) : Option Nat :=
  match p.loader n with
  | none => none
  | some at_ => if p.math n || (p.registered n).isSome || p.objects.any (fun o => o.native && o.has n == some at_) then some at_ else none

/-- What's said without the loader. -/
def Process.surely (p : Process Name) (n : Name) : Bool := !p.math n && (p.registered n).isNone && p.objects.all (fun o => !o.native || o.lacks n)

/-- **Where a name is surely nobody's, the loader would have given nothing that slean takes.** -/
theorem nothing_lost (p : Process Name) {n : Name} (h : p.surely n = true) : p.native n = none := by
  simp only [Process.surely, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hm, hr⟩, ho⟩ := h
  unfold Process.native
  split
  · rfl
  · rename_i at_ _
    have : p.objects.any (fun o => o.native && o.has n == some at_) = false := by
      rw [List.any_eq_false]
      intro o hx
      rcases ho o hx with hn | hl
      · simp [hn]
      · simp [o.right hl]
    simp [hm, hr, this]

/-! ## Controls -/

namespace Controls

/-- Two names, one of which begins with the other: `a` and `ab`. -/
def two : Image UInt8 Nat where
  node
    | 0 => some ⟨none, [(line ++ [97], 1)], true⟩
    | 1 => some ⟨some 7, [([98], 2)], true⟩
    | 2 => some ⟨some 8, [], true⟩
    | _ => none
  letters {at_ n} h x hx := by
    match at_, h with
    | 0, h => cases h; cases List.mem_singleton.1 hx; decide
    | 1, h => cases h; cases List.mem_singleton.1 hx; decide
    | 2, h => cases h; cases hx
    | _ + 3, h => cases h

/-- It has both, and no other that begins so. -/
theorem has_both : find two 0 (line ++ [97]) = some 7 ∧ find two 0 (line ++ [97, 98]) = some 8 ∧ find two 0 line = none ∧ find two 0 (line ++ [97, 98, 99]) = none := by
  have h0 := find_step two (at_ := 0) rfl
  have h1 := find_step two (at_ := 1) rfl
  have h2 := find_step two (at_ := 2) rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, h1, h2, line, List.isPrefixOf]

/-- The walk makes two hashes. With the names alone that nothing goes on behind (`ab`), the filter would stop `a`, which the image has. -/
theorem without_what_others_begin_with :
    each two hash 4 [(0, begins)] = some [hash begins (line ++ [97]), hash begins (line ++ [97, 98])] ∧
    lets (fun _ => 0) (fun h => 1#64 <<< (h.toNat % 64)) (filter (fun _ => 0) (fun h => 1#64 <<< (h.toNat % 64)) [hash begins (line ++ [97, 98])]) (hash begins (line ++ [97])) = false := by
  decide

/-- And so it would, were it asked by the hash of the name without the line that the linker has before it. -/
theorem without_the_line : lets (fun _ => 0) (fun h => 1#64 <<< (h.toNat % 64)) (filter (fun _ => 0) (fun h => 1#64 <<< (h.toNat % 64)) [hash begins (line ++ [97])]) (hash begins [97]) = false := by
  decide

end Controls

end SurelyNoSuchName

#print axioms SurelyNoSuchName.Filter.lets
#print axioms SurelyNoSuchName.made_is_there
#print axioms SurelyNoSuchName.hash_is_there
#print axioms SurelyNoSuchName.surely_lacks
#print axioms SurelyNoSuchName.nothing_lost
#print axioms SurelyNoSuchName.Controls.has_both
#print axioms SurelyNoSuchName.Controls.without_what_others_begin_with
#print axioms SurelyNoSuchName.Controls.without_the_line
