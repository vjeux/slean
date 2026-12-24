module
public meta import Lean
import Lean.Server.FileWorker.WidgetRequests
import all Lean.Server.FileWorker.WidgetRequests
meta import all Lean.Server.FileWorker.WidgetRequests
open Lean Widget

/-! spec 002 FR35: what a search found in a message is marked where it is, wherever the part of the message begins. -/

meta def part : TaggedText Nat → String
  | TaggedText.text s => s
  | TaggedText.tag _ (TaggedText.text s) => "<" ++ s ++ ">"
  | _ => "?"
meta def shown (t : TaggedText Nat) (s : TaggedTextHighlightState) : String :=
  let parts := match t with | TaggedText.append a => a.toList.map part | t => [part t]
  s!"{parts} {s.p.byteIdx} {s.ms.toList.map (·.byteIdx)} {s.anyHighlight}"
meta def state (p m : Nat) : TaggedTextHighlightState := { query := "bc", ms := #[⟨m⟩], p := ⟨p⟩, anyHighlight := false }
meta def f (n : Nat) (_ : TaggedText Nat → StateM TaggedTextHighlightState (TaggedText Nat)) : StateM TaggedTextHighlightState Nat := pure n
meta def direct (p m : Nat) : String :=
  let (t, s) := (highlightTaggedText.go (α := Nat) (β := Nat) 5 f (TaggedText.text "abcd")).run (state p m)
  shown t s
@[noinline] meta def call (g : Nat → (Nat → (TaggedText Nat → StateM TaggedTextHighlightState (TaggedText Nat)) → StateM TaggedTextHighlightState Nat) → TaggedText Nat → StateM TaggedTextHighlightState (TaggedText Nat)) (p m : Nat) : String :=
  let (t, s) := (g 5 f (TaggedText.text "abcd")).run (state p m)
  shown t s
meta def other (p m : Nat) : String := call (@highlightTaggedText.go Nat Nat) p m
meta def places : List (Nat × Nat) := [(0, 1), (0, 0), (7, 8), (7, 5), (2 ^ 63 - 1, 2 ^ 63), (2 ^ 63, 2 ^ 63 + 1), (2 ^ 64 - 1, 2 ^ 64), (2 ^ 64, 2 ^ 64 + 1), (2 ^ 64, 2 ^ 64 + 2), (2 ^ 70, 2 ^ 70 + 1), (2 ^ 70, 2 ^ 64), (2 ^ 64, 2 ^ 70)]
#eval places.forM fun (p, m) => IO.println (direct p m)
#eval places.forM fun (p, m) => IO.println (other p m)
