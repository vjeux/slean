import Lean
/-! What a symbol of compiled code says to somebody who reads a backtrace (`Lean.Name.Demangle`): each name of up to three of some parts and
longer ones, as a symbol with each prefix that symbols have, and as a line of a backtrace. -/
open Lean Name.Demangle

/-- The words that the compiler puts into names, and others. -/
def strings : Array String :=
  #["a", "b.c", "λ", "", "_private", "_redArg", "_boxed", "_impl", "_lam", "_lam_3", "_lam_x", "_elam_12", "_jp", "_closed", "_at_", "_spec", "_spec_2",
    "spec_7", "spec_", "_@", "_@x", "_hyg", "_hygCtx", "x✝"]

def part (i : Nat) (p : Name) : Name :=
  if h : i < strings.size then .str p strings[i] else .num p #[0, 1, 7, 2 ^ 32, 2 ^ 64][i - strings.size]!

def many : Nat := strings.size + 5

/-- What each symbol with the name `n` says. -/
def said (n : Name) : List (Option String) :=
  let s := n.mangle ""
  ["l_" ++ s, "lp_std_" ++ s, "lp_my__pkg_" ++ s, "_init_l_" ++ s, "_init_lp_x_" ++ s, "initialize_l_" ++ s, "initialize_lp_x_" ++ s, "initialize_" ++ s, s,
    "l_" ++ s ++ ".cold.1"].map demangleSymbol

def add (sum : UInt64) (n : Name) : UInt64 :=
  (said n).foldl (fun h s => mixHash h (hash s)) sum

#eval for n in [`Lean.Meta.Sym.main, `List.map._redArg, `f._lam_0._boxed, `f._lam.«1», .str (.num `f._lam 1) "_boxed", `_private.M.«0».g,
    .str (.num `_private.M.A 0) "g", .str (.str (.num `_private.M.A 0) "g") "_jp", .num (.str (.str (.str `foldl "_at_") "main") "_spec") 3,
    .num (.str (.str (.str (.str (.num (.str (.str (.str `foldl "_at_") "_private") "M") 0) "h") "_lam_4") "_redArg") "_spec") 12,
    .str (.str (.str (.str (.str `m "_at_") "a") "_at_") "b") "_spec_2", .num (.str (.str (.num (.str `x "_@") 5) "_hygCtx") "_hyg") 3, .anonymous,
    .str .anonymous "_boxed", .num (.str .anonymous "_lam") (2 ^ 70)] do
  IO.println s!"{n.mangle}: {said n}"

-- every name of one, two and three parts, by its last
#eval for i in [0:many] do
  let mut sum := add 7 (part i .anonymous)
  for j in [0:many] do
    sum := add sum (part i (part j .anonymous))
    for k in [0:many] do
      sum := add sum (part i (part j (part k .anonymous)))
  IO.println s!"{part i .anonymous}: {sum}"

-- longer ones, of four to eleven parts
#eval show IO Unit from do
  let mut (state, sum) := (20261223, 7)
  for _ in [0:6000] do
    let mut n := Name.anonymous
    for _ in [0:4 + state % 8] do
      state := (state * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
      n := part (state / 2 ^ 33 % many) n
    sum := add sum n
  IO.println sum

#eval for line in ["./lean(l_Lean_Meta_foo___lam__0+0x2a) [0x55]", "./lean(+0x2a) [0x55]", "./lean() [0x55]", "lean(l_a", "3   lean   0x000000010234abcd l_Foo_bar___boxed + 42",
    "3   lean   0x000000010234abcd l_Foo_bar", "0x", "0x1f   ", "", "(", "libleanshared.so(lean_apply_5+0x10)", "x(_lean_main)", "x(l_f.cold+1)", "x(lean_apply_5.cold.2+1)",
    "x(_lean_main.cold.7)", "x(lp_a_b_l_c)", "x(lp__f+1)", "x(lean_apply_x+1)", "é(l_é+1)"] do
  IO.println s!"{repr line}: {demangleBtLine line}"
