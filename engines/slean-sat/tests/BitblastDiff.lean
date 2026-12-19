/-
The Lean side of slean-sat's bitblaster differential test (`tests/bitblast_diff.rs`): reads
`BVLogicalExpr`s, one per line in the prefix format `bitblast_diff.rs` writes, and prints for each
the AIG's size and `Std.Sat.CNF.dimacs` of `AIG.toCNF (BVLogicalExpr.bitblast e)` (the tactic's
CNF), after checking that `AIG.toCNF` of the `relabelNat`ed AIG (`verifyBVExpr`'s CNF) is the same
text; a line `====` after each.
-/
import Std.Tactic.BVDecide.Bitblast
import Std.Sat.AIG.RelabelNat
import Std.Sat.CNF.Dimacs
import Std.Sat.AIG.CNF

open Std.Sat Std.Tactic.BVDecide

instance : Inhabited (Σ w, BVExpr w) := ⟨⟨0, .var 0⟩⟩
instance : Inhabited BVBinOp := ⟨.and⟩
instance : Inhabited Gate := ⟨.and⟩
instance : Inhabited BVUnOp := ⟨.not⟩
instance : Inhabited BVPred := ⟨.getLsbD (w := 0) (.var 0) 0⟩
instance : Inhabited BVLogicalExpr := ⟨.const false⟩

def binOp : String → BVBinOp
  | "0" => .and | "1" => .or | "2" => .xor | "3" => .add | "4" => .mul | "5" => .udiv
  | "6" => .umod | s => panic! s!"bad binop {s}"

def gate : String → Gate
  | "0" => .and | "1" => .xor | "2" => .beq | "3" => .or | s => panic! s!"bad gate {s}"

partial def parseBV : List String → (Σ w, BVExpr w) × List String
  | "v" :: w :: i :: rest => (⟨w.toNat!, .var i.toNat!⟩, rest)
  | "c" :: w :: v :: rest => (⟨w.toNat!, .const (BitVec.ofNat w.toNat! v.toNat!)⟩, rest)
  | "x" :: s :: l :: rest =>
    let (⟨_, e⟩, rest) := parseBV rest
    (⟨l.toNat!, .extract s.toNat! l.toNat! e⟩, rest)
  | "b" :: op :: rest =>
    let (⟨w1, e1⟩, rest) := parseBV rest
    let (⟨w2, e2⟩, rest) := parseBV rest
    if h : w2 = w1 then (⟨w1, .bin e1 (binOp op) (h ▸ e2)⟩, rest) else panic! "bin widths"
  | "u" :: op :: rest =>
    match op with
    | "1" | "2" | "3" =>
      match rest with
      | n :: rest =>
        let (⟨w, e⟩, rest) := parseBV rest
        let n := n.toNat!
        let o : BVUnOp := match op with
          | "1" => .rotateLeft n | "2" => .rotateRight n | _ => .arithShiftRightConst n
        (⟨w, .un o e⟩, rest)
      | [] => panic! "un distance"
    | _ =>
      let (⟨w, e⟩, rest) := parseBV rest
      let o : BVUnOp := match op with
        | "0" => .not | "4" => .reverse | "5" => .clz | "6" => .cpop | s => panic! s!"bad unop {s}"
      (⟨w, .un o e⟩, rest)
  | "a" :: rest =>
    let (⟨l, e1⟩, rest) := parseBV rest
    let (⟨r, e2⟩, rest) := parseBV rest
    (⟨l + r, .append e1 e2 rfl⟩, rest)
  | "r" :: n :: rest =>
    let (⟨w, e⟩, rest) := parseBV rest
    (⟨w * n.toNat!, .replicate n.toNat! e rfl⟩, rest)
  | "l" :: rest =>
    let (⟨m, e1⟩, rest) := parseBV rest
    let (⟨_, e2⟩, rest) := parseBV rest
    (⟨m, .shiftLeft e1 e2⟩, rest)
  | "s" :: rest =>
    let (⟨m, e1⟩, rest) := parseBV rest
    let (⟨_, e2⟩, rest) := parseBV rest
    (⟨m, .shiftRight e1 e2⟩, rest)
  | "t" :: rest =>
    let (⟨m, e1⟩, rest) := parseBV rest
    let (⟨_, e2⟩, rest) := parseBV rest
    (⟨m, .arithShiftRight e1 e2⟩, rest)
  | toks => panic! s!"bad expression at {toks.take 3}"

partial def parsePred : List String → BVPred × List String
  | "P" :: op :: rest =>
    let (⟨w1, e1⟩, rest) := parseBV rest
    let (⟨w2, e2⟩, rest) := parseBV rest
    let o : BVBinPred := if op == "0" then .eq else .ult
    if h : w2 = w1 then (.bin e1 o (h ▸ e2), rest) else panic! "pred widths"
  | "B" :: rest =>
    let (⟨_, e⟩, rest) := parseBV rest
    match rest with
    | i :: rest => (.getLsbD e i.toNat!, rest)
    | [] => panic! "getLsbD index"
  | toks => panic! s!"bad predicate at {toks.take 3}"

partial def parseBool : List String → BVLogicalExpr × List String
  | "L" :: rest => let (p, rest) := parsePred rest; (.literal p, rest)
  | "C" :: b :: rest => (.const (b == "1"), rest)
  | "N" :: rest => let (e, rest) := parseBool rest; (.not e, rest)
  | "G" :: g :: rest =>
    let (l, rest) := parseBool rest
    let (r, rest) := parseBool rest
    (.gate (gate g) l r, rest)
  | "I" :: rest =>
    let (d, rest) := parseBool rest
    let (l, rest) := parseBool rest
    let (r, rest) := parseBool rest
    (.ite d l r, rest)
  | toks => panic! s!"bad boolean at {toks.take 3}"

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let (e, rest) := parseBool ((line.splitOn " ").filter (· ≠ ""))
    unless rest.isEmpty do panic! "trailing tokens"
    let entry := BVLogicalExpr.bitblast e
    let d1 := CNF.dimacs (AIG.toCNF entry)
    let d2 := CNF.dimacs (AIG.toCNF entry.relabelNat)
    unless d1 == d2 do panic! "relabelNat changed the CNF"
    out.putStrLn s!"{entry.aig.decls.size}"
    out.putStr d1
    out.putStrLn "===="
