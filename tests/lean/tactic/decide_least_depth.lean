/-! A long computation by `decide` or `rfl` needs the recursion depth it needs in stock Lean, and no more:
each reduction that meets a term reduced before stops there (spec 027 FR49). GitHub issue 35: the first
theorem needs 394 and failed at the default 512. The others run at the least limit stock Lean needs, and
at one less, where both stop. -/

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def matVecMul (A : List (List Int)) (v : List Int) : List Int :=
  A.map (fun row => dotInt row v)

def vecAdd : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + b) :: vecAdd as bs

def isNonnegVec (u : List Int) : Bool :=
  u.all (fun x => decide (x ≥ 0))

def negVec (m : List Int) : List Int :=
  m.map (fun x => -x)

def listContainsVec (xs : List (List Int)) (target : List Int) : Bool :=
  xs.any (fun x => x == target)

def stepExpand (moves : List (List Int)) (visited : List (List Int)) : List (List Int) :=
  visited.foldl (fun acc u =>
    moves.foldl (fun acc2 m =>
      let p := vecAdd u m
      let acc3 := if isNonnegVec p && !listContainsVec acc2 p then p :: acc2 else acc2
      let q := vecAdd u (negVec m)
      if isNonnegVec q && !listContainsVec acc3 q then q :: acc3 else acc3
    ) acc
  ) visited

def reachN (moves : List (List Int)) : Nat → List (List Int) → List (List Int)
  | 0, vis => vis
  | fuel + 1, vis => reachN moves fuel (stepExpand moves vis)

def verifyFiberConnectedCert (A : List (List Int)) (b : List Int)
    (fiber moves : List (List Int)) (fuel : Nat) : Bool :=
  let zeroB := A.map (fun _ => (0 : Int))
  let movesOk := moves.all (fun m => matVecMul A m == zeroB)
  let fiberOk := fiber.all (fun u => isNonnegVec u && matVecMul A u == b)
  match fiber with
  | [] => movesOk
  | u0 :: _ =>
    let reached := reachN moves fuel [u0]
    movesOk && fiberOk && fiber.all (fun u => listContainsVec reached u)

def design2x2 : List (List Int) :=
  [[1, 1, 0, 0], [0, 0, 1, 1], [1, 0, 1, 0], [0, 1, 0, 1]]

def moves2x2 : List (List Int) :=
  [[1, -1, -1, 1]]

def fiber2x2 : List (List Int) :=
  [[2, 0, 0, 2], [1, 1, 1, 1], [0, 2, 2, 0]]

def design2x3 : List (List Int) :=
  [ [1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 1, 1],
    [1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0], [0, 0, 1, 0, 0, 1] ]

def moves2x3 : List (List Int) :=
  [ [1, -1, 0, -1, 1, 0],
    [1, 0, -1, -1, 0, 1],
    [0, 1, -1, 0, -1, 1] ]

def fiber2x3 : List (List Int) :=
  [ [0, 1, 2, 2, 1, 0],
    [0, 2, 1, 2, 0, 1],
    [1, 0, 2, 1, 2, 0],
    [1, 1, 1, 1, 1, 1],
    [1, 2, 0, 1, 0, 2],
    [2, 0, 1, 0, 2, 1],
    [2, 1, 0, 0, 1, 2] ]

/-- The 13 tables of two rows and two columns with sums of 12. -/
def fiberOf12 : List (List Int) :=
  (List.range 13).map fun i => let i := Int.ofNat i; [12 - i, i, i, 12 - i]

theorem fiber_2x2_and_2x3_connected_cert :
    verifyFiberConnectedCert design2x2 [2, 2, 2, 2] fiber2x2 moves2x2 3 = true ∧
    verifyFiberConnectedCert design2x3 [3, 3, 2, 2, 2] fiber2x3 moves2x3 4 = true := by
  decide

set_option maxRecDepth 253
theorem fuel_2 :
    verifyFiberConnectedCert design2x3 [3, 3, 2, 2, 2] fiber2x3 moves2x3 2 = true := by decide

set_option maxRecDepth 252
theorem fuel_2' :
    verifyFiberConnectedCert design2x3 [3, 3, 2, 2, 2] fiber2x3 moves2x3 2 = true := by decide

set_option maxRecDepth 424
theorem fuel_12 :
    verifyFiberConnectedCert design2x3 [3, 3, 2, 2, 2] fiber2x3 moves2x3 12 = true := by decide

set_option maxRecDepth 423
theorem fuel_12' :
    verifyFiberConnectedCert design2x3 [3, 3, 2, 2, 2] fiber2x3 moves2x3 12 = true := by decide

set_option maxRecDepth 176
theorem small_fuel_20 :
    verifyFiberConnectedCert design2x2 [2, 2, 2, 2] fiber2x2 moves2x2 20 = true := by decide

set_option maxRecDepth 175
theorem small_fuel_20' :
    verifyFiberConnectedCert design2x2 [2, 2, 2, 2] fiber2x2 moves2x2 20 = true := by decide

set_option maxRecDepth 368
theorem fiber_of_12 :
    verifyFiberConnectedCert design2x2 [12, 12, 12, 12] fiberOf12 moves2x2 13 = true := by decide

set_option maxRecDepth 367
theorem fiber_of_12' :
    verifyFiberConnectedCert design2x2 [12, 12, 12, 12] fiberOf12 moves2x2 13 = true := by decide

set_option maxRecDepth 454
theorem by_rfl :
    verifyFiberConnectedCert design2x3 [3, 3, 2, 2, 2] fiber2x3 moves2x3 4 = true := rfl

set_option maxRecDepth 453
theorem by_rfl' :
    verifyFiberConnectedCert design2x3 [3, 3, 2, 2, 2] fiber2x3 moves2x3 4 = true := rfl
