/-
Every operation a function that is generic over its monad asks of it, in order, written down by a
`Monad` that keeps no law, for the maps, sets, trees and tries of `Std` and `Lean`, local contexts, messages and syntax (spec 002 FR36).
Compiled code has such a function made for its own monad; these are called as they are.
-/
import Lean
import Std.Data.HashMap
import Std.Data.TreeMap
open Lean Std
/-- A `Monad` that writes down every operation: no law holds. -/
structure Log (α : Type) where
  log : String
  val : α
instance : Monad Log where
  pure x := ⟨"p", x⟩
  bind x f := let y := f x.val; ⟨s!"b({x.log},{y.log})", y.val⟩
  map f x := ⟨s!"m({x.log})", f x.val⟩
  mapConst a x := ⟨s!"c({x.log})", a⟩
  seq f x := let y := x (); ⟨s!"s({f.log},{y.log})", f.val y.val⟩
  seqLeft x y := let y := y (); ⟨s!"l({x.log},{y.log})", x.val⟩
  seqRight x y := let y := y (); ⟨s!"r({x.log},{y.log})", y.val⟩
def t (s : String) (a : α) : Log α := ⟨s, a⟩
class Tick (M : Type → Type) where
  tick {α : Type} : String → α → M α
instance : Tick Log := ⟨t⟩
export Tick (tick)
def say [ToString α] (w : String) (x : Log α) : IO Unit := IO.println s!"{w}: {x.val} {x.log}"
instance : ToString PUnit := ⟨fun _ => "()"⟩
instance [ToString α] [ToString β] : ToString (Except α β) := ⟨fun | .ok a => s!"ok {a}" | .error e => s!"error {e}"⟩

set_option linter.unusedVariables false
set_option linter.unusedVariables false
set_option linter.deprecated false
def parr (n : Nat) : PersistentArray Nat := (List.range n).foldl (·.push ·) {}
def phm (n : Nat) : PersistentHashMap Nat Nat := (List.range n).foldl (fun m k => m.insert (k * 7) k) {}
def phs (n : Nat) : PersistentHashSet Nat := (List.range n).foldl (fun m k => m.insert (k * 7)) {}
def hm (n : Nat) : Std.HashMap Nat Nat := (List.range n).foldl (fun m k => m.insert (k * 7) k) {}
def hs (n : Nat) : Std.HashSet Nat := (List.range n).foldl (fun m k => m.insert (k * 7)) {}
def tm (n : Nat) : Std.TreeMap Nat Nat := (List.range n).foldl (fun m k => m.insert (k * 7 % 11) k) {}
def rb (n : Nat) : Lean.RBMap Nat Nat compare := (List.range n).foldl (fun m k => m.insert (k * 7 % 11) k) {}
def rt (n : Nat) : Lean.RBTree Nat compare := (List.range n).foldl (fun m k => m.insert (k * 7 % 11)) {}
def nm (n : Nat) : NameMap Nat := (List.range n).foldl (fun m k => m.insert (.num `a k) k) {}
def ns (n : Nat) : NameSet := (List.range n).foldl (fun m k => m.insert (.num `a k)) {}
def sm (n : Nat) : SMap Nat Nat := (List.range n).foldl (fun m k => let m := m.insert (k * 7) k; if k == 2 then m.switch else m) {}
def pt (n : Nat) : PrefixTree Nat Nat compare := (List.range n).foldl (fun m k => m.insert [k % 3, k % 2, k] k) (.empty)
def nt (n : Nat) : NameTrie Nat := (List.range n).foldl (fun m k => m.insert (.num (.num `a (k % 3)) k) k) (.empty)
def al (n : Nat) : Lean.AssocList Nat Nat := (List.range n).foldl (fun m k => m.insertNew k (k + 1)) .nil
def lctx (n : Nat) : LocalContext := (List.range n).foldl (fun c k => c.mkLocalDecl ⟨.num `x k⟩ (.num `x k) (mkConst `T)) {}
def msgs (n : Nat) : MessageLog := (List.range n).foldl (fun c k => c.add { fileName := s!"{k}", pos := ⟨k, 0⟩, data := s!"{k}" }) {}
def opts (n : Nat) : Options := (List.range n).foldl (fun c k => c.insert (.num `x k) (.ofNat k)) {}
def tt : Widget.TaggedText Nat := .append #[.text "a", .tag 5 (.append #[.text "b", .tag 6 (.text "c")]), .text "d"]
def stx : Syntax := .node .none `n #[.atom .none "a", .node .none `m #[.ident .none "x".toRawSubstring `x [], .atom .none "b"], .missing]
abbrev Out (M : Type → Type) := List (String × M String)
@[noinline, nospecialize] def all {M : Type → Type} [Monad M] [Tick M] (n : Nat) : Out M := [
  ("PersistentArray.foldlM", (toString ·) <$> (parr n).foldlM (fun s x => tick s!"{x}" (s * 2 + x)) 0),
  ("PersistentArray.foldlM 2", (toString ·) <$> (parr n).foldlM (fun s x => tick s!"{x}" (s * 2 + x)) 0 (start := 2)),
  ("PersistentArray.foldlM 33", (toString ·) <$> (parr n).foldlM (fun s x => tick s!"{x}" (s * 2 + x)) 0 (start := 33)),
  ("PersistentArray.foldrM", (toString ·) <$> (parr n).foldrM (fun x s => tick s!"{x}" (s * 2 + x)) 0),
  ("PersistentArray.forM", do (parr n).forM fun x => tick s!"{x}" ⟨⟩; return ""),
  ("PersistentArray.forM 3", do (parr n).forM (start := 3) fun x => tick s!"{x}" ⟨⟩; return ""),
  ("PersistentArray.forIn", do let mut s := 0; for x in parr n do { if x == 40 then break; s := s * 2 + (← tick s!"{x}" x) }; return s!"{s}"),
  ("PersistentArray.anyM", (toString ·) <$> (parr n).anyM fun x => tick s!"{x}" (x == 3)),
  ("PersistentArray.allM", (toString ·) <$> (parr n).allM fun x => tick s!"{x}" (x != 3)),
  ("PersistentArray.findSomeM?", (toString ·) <$> (parr n).findSomeM? fun x => tick s!"{x}" (if x == 3 then some x else none)),
  ("PersistentArray.findSomeRevM?", (toString ·) <$> (parr n).findSomeRevM? fun x => tick s!"{x}" (if x == 1 then some x else none)),
  ("PersistentArray.mapM", (toString ·.toList) <$> (parr n).mapM fun x => tick s!"{x}" (x + 1)),
  ("PersistentHashMap.foldlM", (toString ·) <$> (phm n).foldlM (fun s k x => tick s!"{x}" (s * 2 + x)) 0),
  ("PersistentHashMap.forM", do (phm n).forM fun k x => tick s!"{x}" ⟨⟩; return ""),
  ("PersistentHashMap.forIn", do let mut s := 0; for (k, x) in phm n do { if x == 5 then break; s := s * 2 + (← tick s!"{x}" x) }; return s!"{s}"),
  ("PersistentHashMap.mapM", (toString ·.toList) <$> (phm n).mapM fun x => tick s!"{x}" (x + 1)),
  ("PersistentHashSet.foldM", (toString ·) <$> (phs n).foldM (fun s x => tick s!"{x}" (s * 2 + x)) 0),
  ("PersistentHashSet.forIn", do let mut s := 0; for x in phs n do { s := s * 2 + (← tick s!"{x}" x) }; return s!"{s}"),
  ("HashMap.foldM", (toString ·) <$> (hm n).foldM (fun s k x => tick s!"{x}" (s * 2 + x)) 0),
  ("HashMap.forM", do (hm n).forM fun k x => tick s!"{x}" ⟨⟩; return ""),
  ("HashMap.forIn", do let mut s := 0; for (k, x) in hm n do { if x == 5 then break; s := s * 2 + (← tick s!"{x}" x) }; return s!"{s}"),
  ("HashMap ForM", do ForM.forM (hm n) fun (k, x) => tick s!"{x}" ⟨⟩; return ""),
  ("HashSet.foldM", (toString ·) <$> (hs n).foldM (fun s x => tick s!"{x}" (s * 2 + x)) 0),
  ("HashSet.forM", do (hs n).forM fun x => tick s!"{x}" ⟨⟩; return ""),
  ("HashSet.forIn", do let mut s := 0; for x in hs n do { s := s * 2 + (← tick s!"{x}" x) }; return s!"{s}"),
  ("TreeMap.foldlM", (toString ·) <$> (tm n).foldlM (fun s k x => tick s!"{x}" (s * 2 + x)) 0),
  ("TreeMap.forM", do (tm n).forM fun k x => tick s!"{x}" ⟨⟩; return ""),
  ("TreeMap.forIn", do let mut s := 0; for (k, x) in tm n do { if x == 5 then break; s := s * 2 + (← tick s!"{x}" x) }; return s!"{s}"),
  ("RBMap.foldM", (toString ·) <$> (rb n).foldM (fun s k x => tick s!"{x}" (s * 2 + x)) 0),
  ("RBMap.forM", do (rb n).forM fun k x => tick s!"{x}" ⟨⟩; return ""),
  ("RBMap.forIn", do let mut s := 0; for (k, x) in rb n do { if x == 5 then break; s := s * 2 + (← tick s!"{x}" x) }; return s!"{s}"),
  ("RBTree.foldM", (toString ·) <$> (rt n).foldM (fun s x => tick s!"{x}" (s * 2 + x)) 0),
  ("RBTree.forM", do (rt n).forM fun x => tick s!"{x}" ⟨⟩; return ""),
  ("RBTree.forIn", do let mut s := 0; for x in rt n do { s := s * 2 + (← tick s!"{x}" x) }; return s!"{s}"),
  ("NameMap.forIn", do let mut s := 0; for (k, x) in nm n do { if x == 5 then break; s := s * 2 + (← tick s!"{x}" x) }; return s!"{s}"),
  ("NameSet.forIn", do let mut s := 0; for x in ns n do { s := s * 2 + (← tick s!"{x}" 1) }; return s!"{s}"),
  ("SMap.foldM", (toString ·) <$> (sm n).foldM (fun s k x => tick s!"{x}" (s * 2 + x)) 0),
  ("SMap.forM", do (sm n).forM fun k x => tick s!"{x}" ⟨⟩; return ""),
  ("PrefixTree.foldM", (toString ·) <$> (pt n).foldM 0 (fun x s => tick s!"{x}" (s * 2 + x))),
  ("PrefixTree.forM", do (pt n).forM fun x => tick s!"{x}" ⟨⟩; return ""),
  ("PrefixTree.foldMatchingM", (toString ·) <$> (pt n).foldMatchingM [1] 0 (fun x s => tick s!"{x}" (s * 2 + x))),
  ("PrefixTree.forMatchingM", do (pt n).forMatchingM [2] fun x => tick s!"{x}" ⟨⟩; return ""),
  ("NameTrie.foldM", (toString ·) <$> (nt n).foldM 0 (fun x s => tick s!"{x}" (s * 2 + x))),
  ("NameTrie.forM", do (nt n).forM fun x => tick s!"{x}" ⟨⟩; return ""),
  ("NameTrie.foldMatchingM", (toString ·) <$> (nt n).foldMatchingM (.num `a 1) 0 (fun x s => tick s!"{x}" (s * 2 + x))),
  ("NameTrie.forMatchingM", do (nt n).forMatchingM (.num `a 2) fun x => tick s!"{x}" ⟨⟩; return ""),
  ("AssocList.foldlM", (toString ·) <$> (al n).foldlM (fun s k x => tick s!"{x}" (s * 2 + x)) 0),
  ("AssocList.forM", do (al n).forM fun k x => tick s!"{x}" ⟨⟩; return ""),
  ("LocalContext.foldlM", (toString ·) <$> (lctx n).foldlM (fun s d => tick s!"{d.userName}" (s + 1)) 0),
  ("LocalContext.foldlM 2", (toString ·) <$> (lctx n).foldlM (fun s d => tick s!"{d.userName}" (s + 1)) 0 (start := 2)),
  ("LocalContext.foldrM", (toString ·) <$> (lctx n).foldrM (fun d s => tick s!"{d.userName}" (s + 1)) 0),
  ("LocalContext.forM", do (lctx n).forM fun d => tick s!"{d.userName}" ⟨⟩; return ""),
  ("LocalContext.findDeclM?", (toString ·) <$> (lctx n).findDeclM? fun d => tick s!"{d.userName}" (if d.userName == .num `x 1 then some 1 else none)),
  ("LocalContext.findDeclRevM?", (toString ·) <$> (lctx n).findDeclRevM? fun d => tick s!"{d.userName}" (if d.userName == .num `x 1 then some 1 else none)),
  ("LocalContext.anyM", (toString ·) <$> (lctx n).anyM fun d => tick s!"{d.userName}" (d.userName == .num `x 1)),
  ("LocalContext.allM", (toString ·) <$> (lctx n).allM fun d => tick s!"{d.userName}" (d.userName != .num `x 1)),
  ("MessageLog.forM", do (msgs n).forM fun d => tick s!"{d.fileName}" ⟨⟩; return ""),
  ("Options.forIn", do let mut s := 0; for (k, x) in opts n do { s := s * 2 + (← tick s!"{k}" 1) }; return s!"{s}"),
  ("TaggedText.mapM", do let r ← tt.mapM fun x => tick s!"{x}" (x + n); return s!"{r.stripTags}"),
  ("TaggedText.forM", do tt.forM fun x t => tick s!"{x}{t.stripTags}" ⟨⟩; return ""),
  ("TaggedText.rewriteM", do let r ← tt.rewriteM fun x t => tick s!"{x}" (Widget.TaggedText.tag (x + n) t); return s!"{r.stripTags}"),
  ("Syntax.replaceM", (toString ·) <$> stx.replaceM fun s => tick s!"{s.getKind}" (if s.isIdent then some .missing else none)),
  ("Syntax.rewriteBottomUpM", (toString ·) <$> stx.rewriteBottomUpM fun s => tick s!"{s.getKind}" (if s.isIdent then .missing else s)),
  ("toLBoolM", (fun b => s!"{b == .true}") <$> toLBoolM (tick "b" (n == 1))),
  ("toLOptionM", (fun | .some x => s!"{x}" | .none => "none" | .undef => "undef") <$> toLOptionM (tick "b" (some n)))]
#eval show IO Unit from do for n in [0, 1, 2, 3, 7, 35, 40, 70] do for (w, x) in all (M := Log) n do say s!"{n} {w}" x
unsafe def port : CoreM Unit := do
  for n in [0, 1, 5] do
  match (← getEnv).evalConst (Nat → Nat) (← getOptions) `Std.HashMap.forM with
  | .ok g =>
    let g : Unit → Unit → BEq Nat → Hashable Nat → Unit → Monad Log → (Nat → Nat → Log PUnit) → HashMap Nat Nat → Log PUnit := unsafeCast g
    say s!"{n} HashMap.forM itself" (g () () inferInstance inferInstance () inferInstance (fun _ v => t s!"{v}" ⟨⟩) (hm n))
  | .error e => throwError e
#eval port
