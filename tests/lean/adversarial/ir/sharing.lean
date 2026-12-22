/-!
Adversarial IR test (spec 006 FR16, spec 015 FR23): sharing. Compiled code writes a value in place when
nothing else holds it, and must copy it when something does; an optimizer that proves a value
unshared, drops reference counts or reuses a constructor's memory must be right on every path.
Values here are held by several owners at once: in lists, pairs, structures, closures, references
and earlier results; passed down long call chains and used again after the call; updated in one
branch and read in the other; and read again after every update, so a write that reached a shared
copy shows.
-/

/-! A value passed down a chain of calls, updated at the bottom, used again at every level. -/

@[noinline] def bottom (xs : Array Nat) (i : Nat) : Array Nat := xs.setIfInBounds i (i * 100)
@[noinline] def level1 (xs : Array Nat) (i : Nat) : Array Nat × Nat := let ys := bottom xs i; (ys, xs.getD i 0 + ys.getD i 0)
@[noinline] def level2 (xs : Array Nat) (i : Nat) : Array Nat × Nat := let (ys, k) := level1 xs i; (ys.push k, k + xs.size)
@[noinline] def level3 (xs : Array Nat) (i : Nat) : List (Array Nat) × Nat :=
  let (ys, k) := level2 xs i
  let (zs, j) := level2 ys (i + 1)
  ([xs, ys, zs], k * 1000 + j)
@[noinline] def once (xs : Array Nat) (i : Nat) : Array Nat := (level2 (bottom xs (i + 1)) i).1

/-! Structures updated by functional updates while an older version is alive. -/

structure Doc where
  title : String
  lines : Array String
  tags : List (String × Nat)
  rev : Nat
  deriving Repr, BEq
@[noinline] def edit (d : Doc) (k : Nat) : Doc :=
  { d with lines := (d.lines.modify (k % 3) (· ++ toString k)).push s!"L{k}", rev := d.rev + 1 }
@[noinline] def retitle (d : Doc) : Doc := { d with title := d.title ++ "'", tags := ("t", d.rev) :: d.tags }
@[noinline] def history (n : Nat) (d : Doc) : List Doc := Id.run do
  let mut h := [d]
  let mut d := d
  for i in [0:n] do
    d := if i % 2 == 0 then edit d i else retitle d
    if i % 3 != 1 then h := d :: h
  return h

/-! Trees sharing subtrees, updated along one path. -/

inductive Tree where
  | leaf
  | node (l : Tree) (k : Nat) (v : String) (r : Tree)
  deriving Repr, BEq
@[noinline] def Tree.insert (t : Tree) (k : Nat) (v : String) : Tree :=
  match t with
  | .leaf => .node .leaf k v .leaf
  | .node l k' v' r =>
    if k < k' then .node (l.insert k v) k' v' r
    else if k' < k then .node l k' v' (r.insert k v)
    else .node l k (v' ++ v) r
@[noinline] def Tree.rotate : Tree → Tree
  | .node (.node a k v b) k' v' c => .node a k v (.node b k' v' c)
  | .node a k v (.node b k' v' c) => .node (.node a k v b) k' v' c
  | t => t
@[noinline] def Tree.erase (t : Tree) (k : Nat) : Tree :=
  match t with
  | .leaf => .leaf
  | .node l k' v r =>
    if k == k' then (match l with | .leaf => r | l => join l r)
    else if k < k' then .node (l.erase k) k' v r else .node l k' v (r.erase k)
where
  join : Tree → Tree → Tree
    | .leaf, r => r
    | .node a k v b, r => .node a k v (join b r)
def Tree.keys : Tree → List Nat | .leaf => [] | .node l k _ r => l.keys ++ k :: r.keys
def Tree.size : Tree → Nat | .leaf => 0 | .node l _ _ r => l.size + 1 + r.size
@[noinline] def versions (ks : List Nat) : List Tree :=
  ks.foldl (fun ts k => match ts with
    | [] => [Tree.leaf.insert k "a"]
    | t :: _ => (if k % 3 == 0 then t.rotate.insert k "b" else if k % 5 == 0 then t.erase (k - 4) else t.insert k "c") :: ts) []

/-! Sharing through closures, pairs and references; a value taken apart and rebuilt. -/

@[noinline] def closures (xs : Array Nat) : List (Array Nat) :=
  let f := fun i => xs.setIfInBounds i 0
  let g := fun i => (f i).push xs.size
  [f 0, g 1, xs, f 2, g 0, xs.push 1]
@[noinline] def rebuild (p : (Array Nat × String) × Option (Array Nat)) : (Array Nat × String) × Option (Array Nat) × Nat :=
  let ((a, s), o) := p
  let a' := a.push 1
  match o with
  | some b => ((a', s ++ "x"), some (b ++ a), a.size + b.size)
  | none => ((a.pop, s), some a', a'.size)
@[noinline] def twice (f : Array Nat → Array Nat) (xs : Array Nat) : Array Nat × Array Nat := (f xs, f (f xs))
def refs : IO Unit := do
  let r ← IO.mkRef #[1, 2, 3]
  let held ← r.get
  r.modify (·.push 4)
  r.modify (·.setIfInBounds 0 100)
  let before ← r.swap #[0]
  r.modify (· ++ before)
  IO.println s!"{held} {before} {← r.get}"
  let xs ← r.modifyGet fun xs => (xs, xs.pop)
  IO.println s!"{xs} {← r.get}"

/-! Strings and byte arrays written in place. -/

@[noinline] def strs (s : String) (n : Nat) : List String := Id.run do
  let mut t := s
  let mut out := [s]
  for i in [0:n] do
    t := t.push (Char.ofNat (945 + i))
    if i % 2 == 0 then out := t :: out
    t := t ++ s
  return t :: out
@[noinline] def bytes (b : ByteArray) : List (List UInt8) :=
  let c := b.push 7
  let d := c.set! 0 9
  let e := (d.push 1).extract 1 3
  [b, c, d, e, b ++ d].map (·.toList)

/-! The same value on both sides of a branch, in both arguments, and twice in one constructor. -/

@[noinline] def both (xs : Array Nat) (c : Bool) : Array Nat × Array Nat :=
  let ys := if c then xs.push 1 else xs
  let zs := if c then xs else xs.pop
  (ys ++ zs, zs)
@[noinline] def zipSelf (xs : Array Nat) : Array Nat := Id.run do
  let mut a := xs
  for i in [0:a.size] do a := a.setIfInBounds i (a.getD i 0 + a.getD (a.size - 1 - i) 0)
  return a ++ xs

def main : IO Unit := do
  let xs := #[1, 2, 3, 4]
  for i in [0, 2, 3, 9] do
    IO.println s!"{level3 xs i} {once xs i} {xs}"
  let d : Doc := { title := "T", lines := #["a", "b"], tags := [], rev := 0 }
  for n in [0, 1, 6] do IO.println s!"{repr (history n d)} {(history n d).getLast? == some d}"
  let vs := versions [5, 3, 8, 6, 10, 3, 7, 9, 15, 1, 12]
  IO.println s!"{vs.map Tree.keys} {vs.map Tree.size}\n{repr (vs.take 2)}"
  IO.println s!"{closures xs} {xs} {twice (·.push 9) xs} {xs}"
  IO.println s!"{rebuild ((xs, "s"), some #[7])} {rebuild ((xs, "s"), none)} {xs}"
  refs
  IO.println s!"{strs "é" 5} {strs "" 3}"
  IO.println s!"{bytes ⟨#[1, 2, 3]⟩} {bytes ⟨#[]⟩}"
  IO.println s!"{both xs true} {both xs false} {zipSelf xs} {xs}"

#eval main
