/-!
spec 001 FR5: a search of `linarith`'s whose numbers get longer and longer stops at the limit of heartbeats where stock Lean's does. There a number that has no room in a pointer is an
object, so it's a heartbeat each time that it's made. These three goals take stock Lean 5.5, 5.2 and 3.8 million: under a limit of 2.5 million each stops, under one of 8 million each is
proved. (While slean's solver counted its steps by their terms alone it counted 1.4, 1.5 and 1.1 million, and a goal with twenty variables ran for 224 s, where stock Lean
stops after 41.)
-/
variable {α : Type} [Lean.Grind.IntModule α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedAdd α]
set_option linter.unusedVariables false
set_option maxRecDepth 100000

set_option maxHeartbeats 2500 in
example (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : α) (h0 : x4 + x2 + x2 + x13 + x10 ≤ x8 + x7 + x14 + x9 + x1)
    (h1 : x5 + x8 + x14 + x9 + x11 ≤ x6 + x2 + x11 + x7 + x11) (h2 : x6 + x2 + x2 + x3 + x0 ≤ x8 + x13 + x14 + x9 + x1)
    (h3 : x12 + x11 + x6 + x12 + x11 = x14 + x4 + x3 + x10 + x3) (h4 : x11 + x12 + x6 + x14 + x1 ≤ x14 + x3 + x6 + x4 + x5)
    (h5 : x12 + x0 + x3 + x11 + x14 ≤ x6 + x0 + x14 + x6 + x13) (h6 : x7 + x2 + x0 + x3 + x6 ≤ x13 + x1 + x9 + x0 + x1)
    (h7 : x12 + x9 + x3 + x14 + x13 ≤ x0 + x14 + x1 + x2 + x8) (h8 : x14 + x0 + x8 + x1 + x9 ≤ x14 + x3 + x6 + x1 + x6)
    (h9 : x3 + x10 + x12 + x1 + x11 ≤ x2 + x9 + x11 + x0 + x0) (h10 : x4 + x8 + x10 + x9 + x13 ≤ x4 + x11 + x9 + x0 + x1)
    (h11 : x13 + x11 + x6 + x14 + x3 ≤ x8 + x0 + x11 + x5 + x13) (h12 : x10 + x8 + x9 + x9 + x12 ≤ x13 + x5 + x1 + x13 + x14)
    (h13 : x9 + x5 + x7 + x3 + x6 ≤ x9 + x11 + x0 + x6 + x12) (h14 : x9 + x5 + x0 + x6 + x1 ≤ x7 + x4 + x5 + x13 + x1)
    (h15 : x4 + x10 + x4 + x1 + x8 ≤ x0 + x6 + x12 + x8 + x12) (h16 : x6 + x7 + x5 + x11 + x12 ≤ x11 + x1 + x6 + x10 + x3)
    (h17 : x1 + x12 + x6 + x8 + x5 = x8 + x5 + x2 + x10 + x4) (h18 : x2 + x11 + x13 + x14 + x4 ≤ x12 + x2 + x4 + x2 + x1)
    (h19 : x9 + x2 + x0 + x0 + x0 ≤ x12 + x6 + x4 + x9 + x0) (h20 : x12 + x5 + x4 + x2 + x7 ≤ x2 + x1 + x11 + x8 + x4)
    (h21 : x11 + x1 + x1 + x6 + x7 ≤ x8 + x12 + x12 + x6 + x9) (h : x0 < x1) : False := by grind -order

set_option maxHeartbeats 8000 in
example (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : α) (h0 : x4 + x2 + x2 + x13 + x10 ≤ x8 + x7 + x14 + x9 + x1)
    (h1 : x5 + x8 + x14 + x9 + x11 ≤ x6 + x2 + x11 + x7 + x11) (h2 : x6 + x2 + x2 + x3 + x0 ≤ x8 + x13 + x14 + x9 + x1)
    (h3 : x12 + x11 + x6 + x12 + x11 = x14 + x4 + x3 + x10 + x3) (h4 : x11 + x12 + x6 + x14 + x1 ≤ x14 + x3 + x6 + x4 + x5)
    (h5 : x12 + x0 + x3 + x11 + x14 ≤ x6 + x0 + x14 + x6 + x13) (h6 : x7 + x2 + x0 + x3 + x6 ≤ x13 + x1 + x9 + x0 + x1)
    (h7 : x12 + x9 + x3 + x14 + x13 ≤ x0 + x14 + x1 + x2 + x8) (h8 : x14 + x0 + x8 + x1 + x9 ≤ x14 + x3 + x6 + x1 + x6)
    (h9 : x3 + x10 + x12 + x1 + x11 ≤ x2 + x9 + x11 + x0 + x0) (h10 : x4 + x8 + x10 + x9 + x13 ≤ x4 + x11 + x9 + x0 + x1)
    (h11 : x13 + x11 + x6 + x14 + x3 ≤ x8 + x0 + x11 + x5 + x13) (h12 : x10 + x8 + x9 + x9 + x12 ≤ x13 + x5 + x1 + x13 + x14)
    (h13 : x9 + x5 + x7 + x3 + x6 ≤ x9 + x11 + x0 + x6 + x12) (h14 : x9 + x5 + x0 + x6 + x1 ≤ x7 + x4 + x5 + x13 + x1)
    (h15 : x4 + x10 + x4 + x1 + x8 ≤ x0 + x6 + x12 + x8 + x12) (h16 : x6 + x7 + x5 + x11 + x12 ≤ x11 + x1 + x6 + x10 + x3)
    (h17 : x1 + x12 + x6 + x8 + x5 = x8 + x5 + x2 + x10 + x4) (h18 : x2 + x11 + x13 + x14 + x4 ≤ x12 + x2 + x4 + x2 + x1)
    (h19 : x9 + x2 + x0 + x0 + x0 ≤ x12 + x6 + x4 + x9 + x0) (h20 : x12 + x5 + x4 + x2 + x7 ≤ x2 + x1 + x11 + x8 + x4)
    (h21 : x11 + x1 + x1 + x6 + x7 ≤ x8 + x12 + x12 + x6 + x9) (h : x0 < x1) : False := by grind -order

set_option maxHeartbeats 2500 in
example (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : α) (h0 : x9 + x4 + x11 + x7 + x14 + x6 ≤ x2 + x5 + x3 + x8 + x7 + x0)
    (h1 : x6 + x9 + x3 + x11 + x7 + x7 ≤ x3 + x3 + x11 + x9 + x10 + x14) (h2 : x11 + x2 + x11 + x7 + x8 + x5 ≤ x6 + x4 + x0 + x1 + x1 + x10)
    (h3 : x3 + x4 + x6 + x10 + x12 + x14 ≤ x14 + x13 + x12 + x0 + x1 + x3) (h4 : x4 + x10 + x8 + x7 + x0 + x14 = x10 + x12 + x6 + x13 + x8 + x14)
    (h5 : x2 + x4 + x8 + x6 + x2 + x8 ≤ x1 + x3 + x9 + x4 + x3 + x9) (h6 : x11 + x14 + x9 + x2 + x6 + x6 ≤ x11 + x2 + x11 + x1 + x5 + x11)
    (h7 : x10 + x9 + x1 + x9 + x1 + x8 ≤ x12 + x7 + x1 + x7 + x8 + x8) (h8 : x2 + x4 + x1 + x0 + x8 + x11 ≤ x10 + x5 + x14 + x14 + x5 + x4)
    (h9 : x6 + x7 + x5 + x13 + x8 + x3 ≤ x13 + x1 + x1 + x12 + x9 + x2) (h10 : x12 + x14 + x11 + x6 + x6 + x12 ≤ x5 + x6 + x9 + x8 + x12 + x13)
    (h11 : x3 + x6 + x5 + x6 + x5 + x2 ≤ x8 + x5 + x12 + x7 + x0 + x8) (h12 : x12 + x12 + x4 + x4 + x13 + x13 ≤ x13 + x7 + x7 + x13 + x14 + x4)
    (h13 : x10 + x12 + x5 + x13 + x13 + x0 ≤ x14 + x2 + x13 + x12 + x11 + x4) (h14 : x14 + x14 + x7 + x7 + x9 + x6 ≤ x7 + x14 + x2 + x6 + x13 + x3)
    (h15 : x8 + x9 + x7 + x2 + x8 + x4 ≤ x13 + x13 + x4 + x11 + x3 + x3) (h16 : x10 + x2 + x7 + x3 + x5 + x5 ≤ x7 + x3 + x6 + x4 + x8 + x0)
    (h17 : x10 + x11 + x4 + x0 + x1 + x3 ≤ x8 + x3 + x14 + x13 + x11 + x5) (h18 : x14 + x9 + x2 + x10 + x3 + x6 ≤ x6 + x9 + x6 + x10 + x13 + x6)
    (h19 : x1 + x13 + x7 + x3 + x9 + x7 ≤ x8 + x8 + x11 + x1 + x4 + x0) (h20 : x3 + x6 + x10 + x1 + x9 + x1 ≤ x10 + x5 + x0 + x6 + x2 + x10)
    (h21 : x8 + x14 + x5 + x1 + x11 + x5 ≤ x12 + x5 + x1 + x1 + x3 + x12) (h22 : x3 + x5 + x12 + x8 + x1 + x6 = x0 + x1 + x11 + x2 + x10 + x3)
    (h : x0 < x1) : False := by grind -order

set_option maxHeartbeats 8000 in
example (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : α) (h0 : x9 + x4 + x11 + x7 + x14 + x6 ≤ x2 + x5 + x3 + x8 + x7 + x0)
    (h1 : x6 + x9 + x3 + x11 + x7 + x7 ≤ x3 + x3 + x11 + x9 + x10 + x14) (h2 : x11 + x2 + x11 + x7 + x8 + x5 ≤ x6 + x4 + x0 + x1 + x1 + x10)
    (h3 : x3 + x4 + x6 + x10 + x12 + x14 ≤ x14 + x13 + x12 + x0 + x1 + x3) (h4 : x4 + x10 + x8 + x7 + x0 + x14 = x10 + x12 + x6 + x13 + x8 + x14)
    (h5 : x2 + x4 + x8 + x6 + x2 + x8 ≤ x1 + x3 + x9 + x4 + x3 + x9) (h6 : x11 + x14 + x9 + x2 + x6 + x6 ≤ x11 + x2 + x11 + x1 + x5 + x11)
    (h7 : x10 + x9 + x1 + x9 + x1 + x8 ≤ x12 + x7 + x1 + x7 + x8 + x8) (h8 : x2 + x4 + x1 + x0 + x8 + x11 ≤ x10 + x5 + x14 + x14 + x5 + x4)
    (h9 : x6 + x7 + x5 + x13 + x8 + x3 ≤ x13 + x1 + x1 + x12 + x9 + x2) (h10 : x12 + x14 + x11 + x6 + x6 + x12 ≤ x5 + x6 + x9 + x8 + x12 + x13)
    (h11 : x3 + x6 + x5 + x6 + x5 + x2 ≤ x8 + x5 + x12 + x7 + x0 + x8) (h12 : x12 + x12 + x4 + x4 + x13 + x13 ≤ x13 + x7 + x7 + x13 + x14 + x4)
    (h13 : x10 + x12 + x5 + x13 + x13 + x0 ≤ x14 + x2 + x13 + x12 + x11 + x4) (h14 : x14 + x14 + x7 + x7 + x9 + x6 ≤ x7 + x14 + x2 + x6 + x13 + x3)
    (h15 : x8 + x9 + x7 + x2 + x8 + x4 ≤ x13 + x13 + x4 + x11 + x3 + x3) (h16 : x10 + x2 + x7 + x3 + x5 + x5 ≤ x7 + x3 + x6 + x4 + x8 + x0)
    (h17 : x10 + x11 + x4 + x0 + x1 + x3 ≤ x8 + x3 + x14 + x13 + x11 + x5) (h18 : x14 + x9 + x2 + x10 + x3 + x6 ≤ x6 + x9 + x6 + x10 + x13 + x6)
    (h19 : x1 + x13 + x7 + x3 + x9 + x7 ≤ x8 + x8 + x11 + x1 + x4 + x0) (h20 : x3 + x6 + x10 + x1 + x9 + x1 ≤ x10 + x5 + x0 + x6 + x2 + x10)
    (h21 : x8 + x14 + x5 + x1 + x11 + x5 ≤ x12 + x5 + x1 + x1 + x3 + x12) (h22 : x3 + x5 + x12 + x8 + x1 + x6 = x0 + x1 + x11 + x2 + x10 + x3)
    (h : x0 < x1) : False := by grind -order

set_option maxHeartbeats 2500 in
example (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : α) (h0 : x6 + x2 + x3 + x12 + x14 + x10 = x3 + x15 + x2 + x4 + x7 + x0)
    (h1 : x1 + x7 + x3 + x4 + x16 + x9 ≤ x13 + x13 + x7 + x7 + x2 + x11) (h2 : x6 + x6 + x16 + x15 + x8 + x9 = x16 + x14 + x16 + x6 + x16 + x9)
    (h3 : x1 + x15 + x4 + x4 + x13 + x16 ≤ x3 + x15 + x11 + x3 + x2 + x9) (h4 : x15 + x3 + x3 + x12 + x9 + x0 ≤ x12 + x12 + x14 + x8 + x2 + x5)
    (h5 : x14 + x1 + x10 + x9 + x0 + x7 ≤ x7 + x7 + x12 + x4 + x2 + x12) (h6 : x0 + x15 + x14 + x10 + x2 + x4 ≤ x10 + x8 + x7 + x3 + x14 + x9)
    (h7 : x12 + x5 + x5 + x8 + x11 + x16 = x1 + x15 + x11 + x4 + x10 + x2) (h8 : x0 + x12 + x5 + x13 + x13 + x9 ≤ x9 + x10 + x13 + x8 + x8 + x16)
    (h9 : x1 + x12 + x14 + x10 + x13 + x4 ≤ x14 + x0 + x3 + x15 + x0 + x10) (h10 : x4 + x7 + x14 + x12 + x3 + x8 ≤ x3 + x1 + x4 + x4 + x16 + x11)
    (h11 : x1 + x8 + x7 + x8 + x13 + x2 ≤ x12 + x15 + x9 + x6 + x13 + x16) (h12 : x14 + x7 + x10 + x3 + x11 + x9 ≤ x16 + x9 + x2 + x15 + x14 + x12)
    (h13 : x1 + x8 + x15 + x0 + x4 + x5 ≤ x3 + x7 + x10 + x9 + x11 + x12) (h14 : x10 + x6 + x3 + x3 + x2 + x10 ≤ x8 + x4 + x14 + x10 + x10 + x8)
    (h15 : x3 + x12 + x3 + x9 + x9 + x5 = x15 + x10 + x16 + x10 + x14 + x8) (h16 : x1 + x4 + x15 + x5 + x13 + x0 = x11 + x13 + x3 + x8 + x11 + x3)
    (h17 : x8 + x1 + x0 + x14 + x6 + x11 ≤ x10 + x8 + x3 + x11 + x0 + x8) (h18 : x11 + x4 + x6 + x14 + x9 + x13 = x6 + x9 + x6 + x14 + x10 + x2)
    (h19 : x5 + x9 + x13 + x7 + x10 + x5 ≤ x9 + x8 + x5 + x8 + x7 + x3) (h20 : x14 + x15 + x10 + x2 + x6 + x1 ≤ x0 + x10 + x7 + x12 + x4 + x10)
    (h21 : x5 + x10 + x14 + x0 + x4 + x7 ≤ x12 + x6 + x7 + x3 + x3 + x16) (h22 : x13 + x11 + x15 + x4 + x0 + x12 ≤ x12 + x2 + x14 + x13 + x11 + x4)
    (h : x0 < x1) : False := by grind -order

set_option maxHeartbeats 8000 in
example (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : α) (h0 : x6 + x2 + x3 + x12 + x14 + x10 = x3 + x15 + x2 + x4 + x7 + x0)
    (h1 : x1 + x7 + x3 + x4 + x16 + x9 ≤ x13 + x13 + x7 + x7 + x2 + x11) (h2 : x6 + x6 + x16 + x15 + x8 + x9 = x16 + x14 + x16 + x6 + x16 + x9)
    (h3 : x1 + x15 + x4 + x4 + x13 + x16 ≤ x3 + x15 + x11 + x3 + x2 + x9) (h4 : x15 + x3 + x3 + x12 + x9 + x0 ≤ x12 + x12 + x14 + x8 + x2 + x5)
    (h5 : x14 + x1 + x10 + x9 + x0 + x7 ≤ x7 + x7 + x12 + x4 + x2 + x12) (h6 : x0 + x15 + x14 + x10 + x2 + x4 ≤ x10 + x8 + x7 + x3 + x14 + x9)
    (h7 : x12 + x5 + x5 + x8 + x11 + x16 = x1 + x15 + x11 + x4 + x10 + x2) (h8 : x0 + x12 + x5 + x13 + x13 + x9 ≤ x9 + x10 + x13 + x8 + x8 + x16)
    (h9 : x1 + x12 + x14 + x10 + x13 + x4 ≤ x14 + x0 + x3 + x15 + x0 + x10) (h10 : x4 + x7 + x14 + x12 + x3 + x8 ≤ x3 + x1 + x4 + x4 + x16 + x11)
    (h11 : x1 + x8 + x7 + x8 + x13 + x2 ≤ x12 + x15 + x9 + x6 + x13 + x16) (h12 : x14 + x7 + x10 + x3 + x11 + x9 ≤ x16 + x9 + x2 + x15 + x14 + x12)
    (h13 : x1 + x8 + x15 + x0 + x4 + x5 ≤ x3 + x7 + x10 + x9 + x11 + x12) (h14 : x10 + x6 + x3 + x3 + x2 + x10 ≤ x8 + x4 + x14 + x10 + x10 + x8)
    (h15 : x3 + x12 + x3 + x9 + x9 + x5 = x15 + x10 + x16 + x10 + x14 + x8) (h16 : x1 + x4 + x15 + x5 + x13 + x0 = x11 + x13 + x3 + x8 + x11 + x3)
    (h17 : x8 + x1 + x0 + x14 + x6 + x11 ≤ x10 + x8 + x3 + x11 + x0 + x8) (h18 : x11 + x4 + x6 + x14 + x9 + x13 = x6 + x9 + x6 + x14 + x10 + x2)
    (h19 : x5 + x9 + x13 + x7 + x10 + x5 ≤ x9 + x8 + x5 + x8 + x7 + x3) (h20 : x14 + x15 + x10 + x2 + x6 + x1 ≤ x0 + x10 + x7 + x12 + x4 + x10)
    (h21 : x5 + x10 + x14 + x0 + x4 + x7 ≤ x12 + x6 + x7 + x3 + x3 + x16) (h22 : x13 + x11 + x15 + x4 + x0 + x12 ≤ x12 + x2 + x14 + x13 + x11 + x4)
    (h : x0 < x1) : False := by grind -order
