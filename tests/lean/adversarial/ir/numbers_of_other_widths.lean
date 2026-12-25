/-!
One cell whose numbers are written over by numbers of other widths, and then again (spec 048 FR8, GitHub #61). Each constructor has eight
bytes of numbers: eight of one byte, four of two, two of four, one of eight, floats, and a mixture. Each function takes a value apart,
makes another constructor's in its cell, and then the first one's again, with some of its numbers as they were: what the wider or the
narrower ones have written over has to be written again. Run by `lean`, and as a program.
-/

inductive Cell where
  | b8 (a b c d e f g h : UInt8)
  | w4 (a b c d : UInt16)
  | d2 (a b : UInt32)
  | q1 (a : UInt64)
  | f1 (a : Float)
  | s2 (a b : Float32)
  | mix (a : UInt32) (b : UInt16) (c d : UInt8)

def Cell.show : Cell → String
  | b8 a b c d e f g h => s!"b8 {[a, b, c, d, e, f, g, h]}"
  | w4 a b c d => s!"w4 {[a, b, c, d]}"
  | d2 a b => s!"d2 {a} {b}"
  | q1 a => s!"q1 {a}"
  | f1 a => s!"f1 {a}"
  | s2 a b => s!"s2 {a} {b}"
  | mix a b c d => s!"mix {a} {b} {c} {d}"

@[noinline] def it (c : Cell) : Cell := c

@[noinline] def b8_w4 (n : UInt64) : Cell → Cell
  | .b8 _ b c _ e _ g h => match it (.w4 (n * 257).toUInt16 (n * 557).toUInt16 (n * 857).toUInt16 (n * 1157).toUInt16) with | .w4 .. => .b8 n.toUInt8 b c n.toUInt8 e n.toUInt8 g h | c => c
  | c => c
@[noinline] def b8_d2 (n : UInt64) : Cell → Cell
  | .b8 _ b c _ e _ g h => match it (.d2 (n * 70000).toUInt32 (n * 90001).toUInt32) with | .d2 .. => .b8 n.toUInt8 b c n.toUInt8 e n.toUInt8 g h | c => c
  | c => c
@[noinline] def b8_q1 (n : UInt64) : Cell → Cell
  | .b8 _ b c _ e _ g h => match it (.q1 (n * 0x0123456789ab)) with | .q1 .. => .b8 n.toUInt8 b c n.toUInt8 e n.toUInt8 g h | c => c
  | c => c
@[noinline] def b8_f1 (n : UInt64) : Cell → Cell
  | .b8 _ b c _ e _ g h => match it (.f1 (n.toFloat / 3)) with | .f1 .. => .b8 n.toUInt8 b c n.toUInt8 e n.toUInt8 g h | c => c
  | c => c
@[noinline] def b8_s2 (n : UInt64) : Cell → Cell
  | .b8 _ b c _ e _ g h => match it (.s2 (n.toFloat.toFloat32 / 7) (n.toFloat.toFloat32 / 9)) with | .s2 .. => .b8 n.toUInt8 b c n.toUInt8 e n.toUInt8 g h | c => c
  | c => c
@[noinline] def b8_mix (n : UInt64) : Cell → Cell
  | .b8 _ b c _ e _ g h => match it (.mix (n * 70001).toUInt32 (n * 259).toUInt16 (n + 5).toUInt8 (n + 6).toUInt8) with | .mix .. => .b8 n.toUInt8 b c n.toUInt8 e n.toUInt8 g h | c => c
  | c => c
@[noinline] def w4_b8 (n : UInt64) : Cell → Cell
  | .w4 _ b _ d => match it (.b8 (n + 0).toUInt8 (n + 1).toUInt8 (n + 2).toUInt8 (n + 3).toUInt8 (n + 4).toUInt8 (n + 5).toUInt8 (n + 6).toUInt8 (n + 7).toUInt8) with | .b8 .. => .w4 n.toUInt16 b n.toUInt16 d | c => c
  | c => c
@[noinline] def w4_d2 (n : UInt64) : Cell → Cell
  | .w4 _ b _ d => match it (.d2 (n * 70000).toUInt32 (n * 90001).toUInt32) with | .d2 .. => .w4 n.toUInt16 b n.toUInt16 d | c => c
  | c => c
@[noinline] def w4_q1 (n : UInt64) : Cell → Cell
  | .w4 _ b _ d => match it (.q1 (n * 0x0123456789ab)) with | .q1 .. => .w4 n.toUInt16 b n.toUInt16 d | c => c
  | c => c
@[noinline] def w4_f1 (n : UInt64) : Cell → Cell
  | .w4 _ b _ d => match it (.f1 (n.toFloat / 3)) with | .f1 .. => .w4 n.toUInt16 b n.toUInt16 d | c => c
  | c => c
@[noinline] def w4_s2 (n : UInt64) : Cell → Cell
  | .w4 _ b _ d => match it (.s2 (n.toFloat.toFloat32 / 7) (n.toFloat.toFloat32 / 9)) with | .s2 .. => .w4 n.toUInt16 b n.toUInt16 d | c => c
  | c => c
@[noinline] def w4_mix (n : UInt64) : Cell → Cell
  | .w4 _ b _ d => match it (.mix (n * 70001).toUInt32 (n * 259).toUInt16 (n + 5).toUInt8 (n + 6).toUInt8) with | .mix .. => .w4 n.toUInt16 b n.toUInt16 d | c => c
  | c => c
@[noinline] def d2_b8 (n : UInt64) : Cell → Cell
  | .d2 _ b => match it (.b8 (n + 0).toUInt8 (n + 1).toUInt8 (n + 2).toUInt8 (n + 3).toUInt8 (n + 4).toUInt8 (n + 5).toUInt8 (n + 6).toUInt8 (n + 7).toUInt8) with | .b8 .. => .d2 n.toUInt32 b | c => c
  | c => c
@[noinline] def d2_w4 (n : UInt64) : Cell → Cell
  | .d2 _ b => match it (.w4 (n * 257).toUInt16 (n * 557).toUInt16 (n * 857).toUInt16 (n * 1157).toUInt16) with | .w4 .. => .d2 n.toUInt32 b | c => c
  | c => c
@[noinline] def d2_q1 (n : UInt64) : Cell → Cell
  | .d2 _ b => match it (.q1 (n * 0x0123456789ab)) with | .q1 .. => .d2 n.toUInt32 b | c => c
  | c => c
@[noinline] def d2_f1 (n : UInt64) : Cell → Cell
  | .d2 _ b => match it (.f1 (n.toFloat / 3)) with | .f1 .. => .d2 n.toUInt32 b | c => c
  | c => c
@[noinline] def d2_s2 (n : UInt64) : Cell → Cell
  | .d2 _ b => match it (.s2 (n.toFloat.toFloat32 / 7) (n.toFloat.toFloat32 / 9)) with | .s2 .. => .d2 n.toUInt32 b | c => c
  | c => c
@[noinline] def d2_mix (n : UInt64) : Cell → Cell
  | .d2 _ b => match it (.mix (n * 70001).toUInt32 (n * 259).toUInt16 (n + 5).toUInt8 (n + 6).toUInt8) with | .mix .. => .d2 n.toUInt32 b | c => c
  | c => c
@[noinline] def q1_b8 (n : UInt64) : Cell → Cell
  | .q1 a => match it (.b8 (n + 0).toUInt8 (n + 1).toUInt8 (n + 2).toUInt8 (n + 3).toUInt8 (n + 4).toUInt8 (n + 5).toUInt8 (n + 6).toUInt8 (n + 7).toUInt8) with | .b8 .. => .q1 (a + 1) | c => c
  | c => c
@[noinline] def q1_w4 (n : UInt64) : Cell → Cell
  | .q1 a => match it (.w4 (n * 257).toUInt16 (n * 557).toUInt16 (n * 857).toUInt16 (n * 1157).toUInt16) with | .w4 .. => .q1 (a + 1) | c => c
  | c => c
@[noinline] def q1_d2 (n : UInt64) : Cell → Cell
  | .q1 a => match it (.d2 (n * 70000).toUInt32 (n * 90001).toUInt32) with | .d2 .. => .q1 (a + 1) | c => c
  | c => c
@[noinline] def q1_f1 (n : UInt64) : Cell → Cell
  | .q1 a => match it (.f1 (n.toFloat / 3)) with | .f1 .. => .q1 (a + 1) | c => c
  | c => c
@[noinline] def q1_s2 (n : UInt64) : Cell → Cell
  | .q1 a => match it (.s2 (n.toFloat.toFloat32 / 7) (n.toFloat.toFloat32 / 9)) with | .s2 .. => .q1 (a + 1) | c => c
  | c => c
@[noinline] def q1_mix (n : UInt64) : Cell → Cell
  | .q1 a => match it (.mix (n * 70001).toUInt32 (n * 259).toUInt16 (n + 5).toUInt8 (n + 6).toUInt8) with | .mix .. => .q1 (a + 1) | c => c
  | c => c
@[noinline] def f1_b8 (n : UInt64) : Cell → Cell
  | .f1 a => match it (.b8 (n + 0).toUInt8 (n + 1).toUInt8 (n + 2).toUInt8 (n + 3).toUInt8 (n + 4).toUInt8 (n + 5).toUInt8 (n + 6).toUInt8 (n + 7).toUInt8) with | .b8 .. => .f1 (a + 1) | c => c
  | c => c
@[noinline] def f1_w4 (n : UInt64) : Cell → Cell
  | .f1 a => match it (.w4 (n * 257).toUInt16 (n * 557).toUInt16 (n * 857).toUInt16 (n * 1157).toUInt16) with | .w4 .. => .f1 (a + 1) | c => c
  | c => c
@[noinline] def f1_d2 (n : UInt64) : Cell → Cell
  | .f1 a => match it (.d2 (n * 70000).toUInt32 (n * 90001).toUInt32) with | .d2 .. => .f1 (a + 1) | c => c
  | c => c
@[noinline] def f1_q1 (n : UInt64) : Cell → Cell
  | .f1 a => match it (.q1 (n * 0x0123456789ab)) with | .q1 .. => .f1 (a + 1) | c => c
  | c => c
@[noinline] def f1_s2 (n : UInt64) : Cell → Cell
  | .f1 a => match it (.s2 (n.toFloat.toFloat32 / 7) (n.toFloat.toFloat32 / 9)) with | .s2 .. => .f1 (a + 1) | c => c
  | c => c
@[noinline] def f1_mix (n : UInt64) : Cell → Cell
  | .f1 a => match it (.mix (n * 70001).toUInt32 (n * 259).toUInt16 (n + 5).toUInt8 (n + 6).toUInt8) with | .mix .. => .f1 (a + 1) | c => c
  | c => c
@[noinline] def s2_b8 (n : UInt64) : Cell → Cell
  | .s2 a b => match it (.b8 (n + 0).toUInt8 (n + 1).toUInt8 (n + 2).toUInt8 (n + 3).toUInt8 (n + 4).toUInt8 (n + 5).toUInt8 (n + 6).toUInt8 (n + 7).toUInt8) with | .b8 .. => .s2 (a + 1) b | c => c
  | c => c
@[noinline] def s2_w4 (n : UInt64) : Cell → Cell
  | .s2 a b => match it (.w4 (n * 257).toUInt16 (n * 557).toUInt16 (n * 857).toUInt16 (n * 1157).toUInt16) with | .w4 .. => .s2 (a + 1) b | c => c
  | c => c
@[noinline] def s2_d2 (n : UInt64) : Cell → Cell
  | .s2 a b => match it (.d2 (n * 70000).toUInt32 (n * 90001).toUInt32) with | .d2 .. => .s2 (a + 1) b | c => c
  | c => c
@[noinline] def s2_q1 (n : UInt64) : Cell → Cell
  | .s2 a b => match it (.q1 (n * 0x0123456789ab)) with | .q1 .. => .s2 (a + 1) b | c => c
  | c => c
@[noinline] def s2_f1 (n : UInt64) : Cell → Cell
  | .s2 a b => match it (.f1 (n.toFloat / 3)) with | .f1 .. => .s2 (a + 1) b | c => c
  | c => c
@[noinline] def s2_mix (n : UInt64) : Cell → Cell
  | .s2 a b => match it (.mix (n * 70001).toUInt32 (n * 259).toUInt16 (n + 5).toUInt8 (n + 6).toUInt8) with | .mix .. => .s2 (a + 1) b | c => c
  | c => c
@[noinline] def mix_b8 (n : UInt64) : Cell → Cell
  | .mix a _ c _ => match it (.b8 (n + 0).toUInt8 (n + 1).toUInt8 (n + 2).toUInt8 (n + 3).toUInt8 (n + 4).toUInt8 (n + 5).toUInt8 (n + 6).toUInt8 (n + 7).toUInt8) with | .b8 .. => .mix a n.toUInt16 c n.toUInt8 | c => c
  | c => c
@[noinline] def mix_w4 (n : UInt64) : Cell → Cell
  | .mix a _ c _ => match it (.w4 (n * 257).toUInt16 (n * 557).toUInt16 (n * 857).toUInt16 (n * 1157).toUInt16) with | .w4 .. => .mix a n.toUInt16 c n.toUInt8 | c => c
  | c => c
@[noinline] def mix_d2 (n : UInt64) : Cell → Cell
  | .mix a _ c _ => match it (.d2 (n * 70000).toUInt32 (n * 90001).toUInt32) with | .d2 .. => .mix a n.toUInt16 c n.toUInt8 | c => c
  | c => c
@[noinline] def mix_q1 (n : UInt64) : Cell → Cell
  | .mix a _ c _ => match it (.q1 (n * 0x0123456789ab)) with | .q1 .. => .mix a n.toUInt16 c n.toUInt8 | c => c
  | c => c
@[noinline] def mix_f1 (n : UInt64) : Cell → Cell
  | .mix a _ c _ => match it (.f1 (n.toFloat / 3)) with | .f1 .. => .mix a n.toUInt16 c n.toUInt8 | c => c
  | c => c
@[noinline] def mix_s2 (n : UInt64) : Cell → Cell
  | .mix a _ c _ => match it (.s2 (n.toFloat.toFloat32 / 7) (n.toFloat.toFloat32 / 9)) with | .s2 .. => .mix a n.toUInt16 c n.toUInt8 | c => c
  | c => c

@[noinline] def first (n : UInt64) : Nat → Cell
  | 0 => .b8 (n + 0).toUInt8 (n + 1).toUInt8 (n + 2).toUInt8 (n + 3).toUInt8 (n + 4).toUInt8 (n + 5).toUInt8 (n + 6).toUInt8 (n + 7).toUInt8
  | 1 => .w4 (n * 257).toUInt16 (n * 557).toUInt16 (n * 857).toUInt16 (n * 1157).toUInt16
  | 2 => .d2 (n * 70000).toUInt32 (n * 90001).toUInt32
  | 3 => .q1 (n * 0x0123456789ab)
  | 4 => .f1 (n.toFloat / 3)
  | 5 => .s2 (n.toFloat.toFloat32 / 7) (n.toFloat.toFloat32 / 9)
  | _ => .mix (n * 70001).toUInt32 (n * 259).toUInt16 (n + 5).toUInt8 (n + 6).toUInt8

def all : List (Nat × String × (UInt64 → Cell → Cell)) := [
  (0, "b8_w4", b8_w4), (0, "b8_d2", b8_d2), (0, "b8_q1", b8_q1), (0, "b8_f1", b8_f1), (0, "b8_s2", b8_s2), (0, "b8_mix", b8_mix),
  (1, "w4_b8", w4_b8), (1, "w4_d2", w4_d2), (1, "w4_q1", w4_q1), (1, "w4_f1", w4_f1), (1, "w4_s2", w4_s2), (1, "w4_mix", w4_mix),
  (2, "d2_b8", d2_b8), (2, "d2_w4", d2_w4), (2, "d2_q1", d2_q1), (2, "d2_f1", d2_f1), (2, "d2_s2", d2_s2), (2, "d2_mix", d2_mix),
  (3, "q1_b8", q1_b8), (3, "q1_w4", q1_w4), (3, "q1_d2", q1_d2), (3, "q1_f1", q1_f1), (3, "q1_s2", q1_s2), (3, "q1_mix", q1_mix),
  (4, "f1_b8", f1_b8), (4, "f1_w4", f1_w4), (4, "f1_d2", f1_d2), (4, "f1_q1", f1_q1), (4, "f1_s2", f1_s2), (4, "f1_mix", f1_mix),
  (5, "s2_b8", s2_b8), (5, "s2_w4", s2_w4), (5, "s2_d2", s2_d2), (5, "s2_q1", s2_q1), (5, "s2_f1", s2_f1), (5, "s2_mix", s2_mix),
  (6, "mix_b8", mix_b8), (6, "mix_w4", mix_w4), (6, "mix_d2", mix_d2), (6, "mix_q1", mix_q1), (6, "mix_f1", mix_f1), (6, "mix_s2", mix_s2)]

/-- With the cell held once, and with one that somebody else holds, too. (Two calls that are the same, letter for letter, are one.) -/
def main (args : List String) : IO Unit := do
  for n in [17, 0xAB, 0x1234, 0xFEDCBA98] do
    let n : UInt64 := n + args.length.toUInt64
    for (k, name, over) in all do
      let kept := first (n + 3) k
      let before := kept.show
      let once := (over n (first (3 + n) k)).show
      let shared := (over n kept).show
      IO.println s!"{name}: {before} -> {once} {once == shared} {kept.show == before}"

#eval main []
