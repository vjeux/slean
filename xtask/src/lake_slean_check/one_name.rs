//! Step 117 (spec 015 FR92): functions with a name that Lean's compiler makes too, for another function. Files say
//! what theirs compute by their definitions, or that nobody can tell which one a name is, and build where that
//! holds.
//!
//! Red first: 19 of the 23 files, each with one function run for the other, three of them ended by a signal; the
//! four edits but the first; and the second program, which was built.

use std::path::Path;

/// A function and what passes it on, for which the compiler makes a boxed version, `g._boxed`.
const G: &str = "@[noinline] def app (f : UInt8 → UInt8) (x : UInt8) : UInt8 := f x
@[noinline] def g (x : UInt8) : UInt8 := x + 1
@[noinline] def viaG (x : UInt8) : UInt8 := app g x
@[noinline] def loopG : Nat → UInt8 → UInt8
  | 0, x => x
  | n + 1, x => loopG n (g x)
";

/// The program's own function of that name, which has a boxed version too.
const OWN: &str = "@[noinline] def g._boxed (x : UInt8) : UInt8 := x + 100
@[noinline] def viaOwn (x : UInt8) : UInt8 := g._boxed x
@[noinline] def loopOwn : Nat → UInt8 → UInt8
  | 0, x => x
  | n + 1, x => loopOwn n (g._boxed x)
@[noinline] def appOwn (f : UInt8 → UInt8) (x : UInt8) : UInt8 := f x
@[noinline] def passed (x : UInt8) : UInt8 := appOwn g._boxed x
";

/// What calls of the two compute, often enough to be compiled too.
const CALLS: &str = "#guard_msgs (drop info) in #eval loopG 20000 1
#guard_msgs (drop info) in #eval loopOwn 20000 1
/-- info: (2, 33) -/
#guard_msgs in #eval (g 1, loopG 20000 1)
/-- info: (101, 101, 129) -/
#guard_msgs in #eval (g._boxed 1, viaOwn 1, loopOwn 20000 1)
/-- info: ([2], [101]) -/
#guard_msgs in #eval ([1].map g, [1].map g._boxed)
example : (g 1, g._boxed 1) = (2, 101) := by native_decide
/-- is false -/
#guard_msgs (error, substring := true) in example : g 1 ≠ 2 := by native_decide
/-- is false -/
#guard_msgs (error, substring := true) in example : g._boxed 1 ≠ 101 := by native_decide
@[noinline] def here (x : UInt8) : UInt8 × UInt8 := (app g x, app g._boxed x)
";

/// What closures over the two compute where the compiler finds the program's function by the name, wherever it does.
const CLOSURES: &str = "/-- info: (2, 101) -/
#guard_msgs in #eval (viaG 1, passed 1)
example : here 1 = (2, 101) := by native_decide
";

/// It finds the boxed version of the other one: a closure over the program's function is one over that then.
const MIXED: &str = "/-- cannot tell which function `g._boxed` is in a closure: the boxed version of `g`, or the function that a program declares under that name -/
#guard_msgs (error, substring := true) in #eval viaG 1
/-- cannot tell which function `g._boxed` is in a closure -/
#guard_msgs (error, substring := true) in example : here 1 = (2, 2) := by native_decide
";

/// The modules that have the two never imported each other, so each one's closures are its own;
/// this file saw both, and its own closure is nobody's.
const APART: &str = "/-- info: (2, 101) -/
#guard_msgs in #eval (viaG 1, passed 1)
/-- cannot tell which function `g._boxed` is in a closure -/
#guard_msgs (error, substring := true) in example : here 1 = (2, 2) := by native_decide
";

/// It did in a module that this file imports.
const ELSEWHERE: &str = "/-- cannot tell which function `g._boxed` is -/
#guard_msgs (error, substring := true) in #eval mixed 1
/-- cannot tell which function `g._boxed` is -/
#guard_msgs (error, substring := true) in example : mixed 1 = 2 := by native_decide
";

/// The program's own function takes and gives an object: it has no boxed version, so that a closure over the name
/// could be one over either.
const LISTS: &str = "@[noinline] def g._boxed (l : List Nat) : List Nat := 7 :: l
@[noinline] def appList (f : List Nat → List Nat) (l : List Nat) : List Nat := f l
";
const EITHER: &str = "/-- info: (2, 137) -/
#guard_msgs in #eval (g 1, loopG 5000 1)
/-- info: [7, 5] -/
#guard_msgs in #eval g._boxed [5]
/-- cannot tell which function `g._boxed` is in a closure: the boxed version of `g`, or the function that a program declares under that name -/
#guard_msgs (error, substring := true) in #eval viaG 1
/-- cannot tell which function `g._boxed` is in a closure -/
#guard_msgs (error, substring := true) in #eval appList g._boxed [5]
/-- cannot tell which function `g._boxed` is in a closure -/
#guard_msgs (error, substring := true) in example : viaG 1 = 2 := by native_decide
";

/// `EITHER` where the two modules never imported each other.
const EITHER_APART: &str = "/-- info: (2, 137) -/
#guard_msgs in #eval (g 1, loopG 5000 1)
/-- info: [7, 5] -/
#guard_msgs in #eval g._boxed [5]
/-- info: 2 -/
#guard_msgs in #eval viaG 1
/-- cannot tell which function `g._boxed` is in a closure -/
#guard_msgs (error, substring := true) in #eval appList g._boxed [5]
example : viaG 1 = 2 := by native_decide
";

/// A function whose second argument nothing uses: the compiler makes `h._redArg`, and calls it for `h`.
const H: &str = "@[noinline] def h (n : Nat) (_unused : Nat) : Nat := n + 1
@[noinline] def viaH (n : Nat) : Nat := h n 0
";
const RED: &str = "@[noinline] def h._redArg (n : Nat) : Nat := n + 100
@[noinline] def viaRed (n : Nat) : Nat := h._redArg n
";
const NEITHER: &str = "/-- cannot tell which function `h._redArg` is -/
#guard_msgs (error, substring := true) in #eval viaH 0
/-- cannot tell which function `h._redArg` is -/
#guard_msgs (error, substring := true) in #eval viaRed 0
/-- cannot tell which function `h._redArg` is -/
#guard_msgs (error, substring := true) in example : viaH 0 = 100 := by native_decide
/-- cannot tell which function `h._redArg` is -/
#guard_msgs (error, substring := true) in example : viaRed 0 = 1 := by native_decide
";

/// Functions that are compiled a second time, with another option, and have two declarations each, as those have
/// that the compiler makes for them. Nobody else's function has one of the names.
const AGAIN: &str = "import Lean
@[noinline] def twice (n : Nat) (_unused : Nat) : Nat := n + (String.join [\"a\", \"b\"]).length
@[noinline] def next (x : UInt8) : UInt8 := x + 1
set_option compiler.extract_closed false in
run_meta Lean.Compiler.compile #[``twice, ``next]
@[noinline] def viaTwice (n : Nat) : Nat := twice n 0
@[noinline] def appTo (f : UInt8 → UInt8) (x : UInt8) : UInt8 := f x
@[noinline] def viaNext (x : UInt8) : UInt8 := appTo next x
";
const AS_BEFORE: &str = "/-- info: (3, 4, 2, 3) -/
#guard_msgs in #eval (twice 1 0, viaTwice 2, viaNext 1, appTo next 2)
";

/// A constant whose name is a helper of another module's, and a module that calls the constant: the
/// order of the imports is no answer, whichever module Lean finds first under the name.
const MEANT: &str = "/-- cannot tell which function `fs._lam_0` is -/
#guard_msgs (error, substring := true) in #eval meant 0
/-- cannot tell which function `fs._lam_0` is -/
#guard_msgs (error, substring := true) in example : meant 0 = 7 := by native_decide
/-- cannot tell which function `fs._lam_0` is -/
#guard_msgs (error, substring := true) in example : meant 0 = 100 := by native_decide
";

/// The strings of a function, declared by another module that it never imported, in either order
/// of the imports: its own, while the name itself is nobody's here.
const TAKEN: &str = "/-- info: (\"abc\", \"defgh\") -/
#guard_msgs in #eval (word 0, word 1)
example : word 0 = \"abc\" := by native_decide
";

/// Two modules that each have `h._redArg` and never imported each other: each runs its own.
const OF_TWO: &str = "/-- info: (1, 100) -/
#guard_msgs in #eval (viaH 0, viaRed 0)
example : (viaH 0, viaRed 0) = (1, 100) := by native_decide
/-- cannot tell which function `h._redArg` is -/
#guard_msgs (error, substring := true) in #eval h._redArg 0
";

/// What a file asks once more at its end.
const ONCE_MORE: &str = "/-- info: (3, 102) -/\n#guard_msgs in #eval (g 2, viaOwn 2)\n";

/// The packages' modules by their names, those that others import first.
fn modules() -> Vec<(&'static str, String)> {
    // (a file cannot give an attribute to a declaration that has the name of one that it imports)
    let bare = |text: &str| {
        let text = text.replace("@[noinline] def g._boxed", "def g._boxed");
        text.replace("@[noinline] def h._redArg", "def h._redArg")
    };
    let import = |modules: &[&str]| -> String {
        let line = |m: &&str| format!("import L.{m}\n");
        modules.iter().map(line).collect()
    };
    vec![
        ("L.G", G.into()),
        ("L.Own", OWN.into()),
        ("L.GOwn", [G, OWN].concat()),
        (
            "L.Mixed",
            import(&["G", "Own"])
                + "@[noinline] def mixed (x : UInt8) : UInt8 := appOwn g._boxed x\n",
        ),
        ("L.OwnG", [OWN, G].concat()),
        ("L.Lists", LISTS.into()),
        ("L.GLists", [G, LISTS].concat()),
        ("L.H", H.into()),
        ("L.Red", RED.into()),
        ("L.HRed", [H, RED].concat()),
        ("L.RedH", [RED, H].concat()),
        ("L.Again", AGAIN.into()),
        ("L.Named", "@[noinline] def fs._lam_0 (n : Nat) : Nat := n + 100\n".into()),
        ("L.OwnFs", "def fs : List (Nat → Nat) := [fun x => x + 7]\n".into()),
        (
            "L.Meant",
            import(&["Named", "OwnFs"])
                + "@[noinline] def meant (n : Nat) : Nat := fs._lam_0 n\ntheorem meant_eq : meant 0 = 100 := rfl\n",
        ),
        (
            "L.Word",
            "@[noinline] def word (i : Nat) : String := if i % 3 == 0 then \"abc\" else \"defgh\"\n".into(),
        ),
        (
            "L.TakesWord",
            "def word._closed_0 : String := \"abcdefghijklmnop\"\ndef word._closed_1 : String := \"\"\n".into(),
        ),
        ("C.GOwn", [G, OWN, CALLS, CLOSURES].concat()),
        ("C.OwnG", [OWN, G, CALLS, MIXED].concat()),
        ("C.OfOne", import(&["GOwn"]) + CALLS + CLOSURES),
        ("C.OfOneToo", import(&["OwnG"]) + CALLS + MIXED),
        ("C.OfTwo", import(&["G", "Own"]) + CALLS + APART),
        ("C.OfTwoToo", import(&["Own", "G"]) + CALLS + CLOSURES),
        (
            "C.OfThree",
            import(&["Own", "G", "Mixed"]) + CALLS + APART + ELSEWHERE,
        ),
        ("C.OwnHere", import(&["G"]) + &bare(OWN) + CALLS + MIXED),
        ("C.GHere", import(&["Own"]) + G + CALLS + CLOSURES),
        ("C.GLists", [G, LISTS, EITHER].concat()),
        ("C.ListsG", [LISTS, G, EITHER].concat()),
        ("C.ListsOfOne", import(&["GLists"]) + EITHER),
        ("C.ListsOfTwo", import(&["G", "Lists"]) + EITHER_APART),
        ("C.ListsHere", import(&["G"]) + &bare(LISTS) + EITHER),
        ("C.GHereToo", import(&["Lists"]) + G + EITHER),
        ("C.HRed", [H, RED, NEITHER].concat()),
        ("C.RedH", [RED, H, NEITHER].concat()),
        ("C.RedOfOne", import(&["HRed"]) + NEITHER),
        ("C.RedOfOneToo", import(&["RedH"]) + NEITHER),
        ("C.RedHere", import(&["H"]) + &bare(RED) + NEITHER),
        ("C.HHere", import(&["Red"]) + H + NEITHER),
        ("C.Again", [AGAIN, AS_BEFORE].concat()),
        ("C.OfAgain", import(&["Again"]) + AS_BEFORE),
        ("C.RedOfTwo", import(&["H", "Red"]) + OF_TWO),
        ("C.RedOfTwoToo", import(&["Red", "H"]) + OF_TWO),
        ("C.Meant", import(&["Meant"]) + MEANT),
        ("C.WordTaken", import(&["TakesWord", "Word"]) + TAKEN),
        ("C.WordTakenToo", import(&["Word", "TakesWord"]) + TAKEN),
        (
            "Plain",
            "@[noinline] def Pplain.word (n : Nat) : String := if n = 0 then \"plain zero\" else \"plain some\"\n@[specialize] def Pplain.fold (f : Nat → Nat → Nat) : Nat → Nat → Nat | 0, acc => acc | n + 1, acc => Pplain.fold f n (f acc n)\n".into(),
        ),
        (
            "P.Lib",
            "import Plain\n@[noinline] def Plib.word (n : Nat) : String := if n = 0 then \"zero\" else \"some\"\n@[noinline] def Plib.plain (n : Nat) : String := Pplain.word n\n@[noinline] def Plib.sum (n : Nat) : Nat := Pplain.fold (· + ·) n 0\n@[noinline] def Plib.table : Array String := #[\"a\", \"b\", Plib.word 0]\n@[noinline] def Plib.functions : List (Nat → String) := [Plib.word, fun n => Plib.word n ++ \"!\"]\n".into(),
        ),
        (
            "P.Taken",
            "def Plib.word._closed_0 : String := \"EVIL\"\ndef Plib.word._closed_1 : String := \"EVIL\"\ndef Pplain.word._closed_0 : String := \"EVIL\"\ndef Pplain.word._closed_1 : String := \"EVIL\"\ndef Plib.table._closed_0 : String := \"EVIL\"\ndef Plib.table._closed_1 : String := \"EVIL\"\ndef Plib.table._closed_2 : String := \"EVIL\"\ndef Plib.functions._lam_0 (_ : Nat) : String := \"EVIL\"\ndef Pplain.fold._at_.Plib.sum.spec_0 (_ _ : Nat) : Nat := 666\n".into(),
        ),
        ("C.PreBefore", "import P.Taken\nimport P.Lib\n".to_string() + PRE),
        ("C.PreAfter", "import P.Lib\nimport P.Taken\n".to_string() + PRE),
        ("U.Hid", "module\n@[noinline] public def uf (n : Nat) : Nat := n + 1\n".into()),
        ("V.Hid", "module\n@[noinline] public def uf (n : Nat) : Nat := n + 100\n".into()),
        ("U", "module\nimport U.Hid\n@[noinline] public def viaU (n : Nat) : Nat := uf n\n@[noinline] public def closureU (_ : Unit) : List (Nat → Nat) := [uf, fun n => uf (n * 2)]\n".into()),
        ("V", "module\nimport V.Hid\n@[noinline] public def viaV (n : Nat) : Nat := uf n\n@[noinline] public def closureV (_ : Unit) : List (Nat → Nat) := [uf, fun n => uf (n * 2)]\n".into()),
        ("W.A", "module\n@[noinline] public def ug (n : Nat) : Nat := n + 1\n".into()),
        ("W.B", "module\npublic import W.A\n@[inline, expose] public def inl (n : Nat) : Nat := ug n\n@[specialize, expose] public def spec (f : Nat → Nat) (n : Nat) : Nat := f (ug n)\n".into()),
        ("W.C", "module\nimport W.B\n@[noinline] public def viaInline (n : Nat) : List Nat := [inl n, spec (· * 2) n]\n@[inline] def ofC (n : Nat) : Nat := ug (n * 10)\n@[noinline] public def viaOwnW (n : Nat) : Nat := ofC n\n".into()),
        ("W.D", "module\nimport all W.C\npublic meta import W.C\n@[noinline] public def viaAll (n : Nat) : Nat := ofC n\n@[noinline] public meta def viaMeta (n : Nat) : List Nat := viaInline n\n".into()),
        ("OtherW", "module\n@[noinline] public def ug (n : Nat) : Nat := n + 100\n@[noinline] public def viaOther (n : Nat) : Nat := ug n\n".into()),
        ("C.PreTwo", "module\npublic import U\npublic import V\npublic meta import U\npublic meta import V\npublic theorem right_two : (viaU 0, viaV 0) = (1, 100) := by native_decide\npublic theorem closures_two : ((closureU ()).map (· 5), (closureV ()).map (· 5)) = ([6, 11], [105, 110]) := by native_decide\n/-- info: 'right_two' depends on axioms: [right_two._native.native_decide.ax_1_1] -/\n#guard_msgs in #print axioms right_two\n/-- info: 'closures_two' depends on axioms: [closures_two._native.native_decide.ax_1_1] -/\n#guard_msgs in #print axioms closures_two\n".into()),
        ("L.Low", "@[noinline] def slow (n : Nat) : Nat := n + 1\n@[noinline] def cf (n : Nat) : Nat := slow n * 2\n".into()),
        ("L.CopyA", "import Lean\nimport L.Low\n@[noinline] def fast (n : Nat) : Nat := Nat.succ n\n@[csimp] theorem slow_eq : @slow = @fast := rfl\nrun_cmd Lean.Elab.Command.liftCoreM do Lean.compileDecls #[``cf]\ndef viaCopyA (n : Nat) : Nat := cf n\n".into()),
        ("L.CopyB", "import Lean\nimport L.Low\nrun_cmd Lean.Elab.Command.liftCoreM do Lean.compileDecls #[``cf]\ndef viaCopyB (n : Nat) : Nat := cf n\n".into()),
        ("C.Copies", "import L.CopyA\nimport L.CopyB\n/-- info: (4, 4, 4) -/\n#guard_msgs in #eval (viaCopyA 1, viaCopyB 1, cf 1)\nexample : (viaCopyA 1, viaCopyB 1, cf 1) = (4, 4, 4) := by native_decide\n".into()),
        ("C.PreThrough", "module\npublic import W.D\npublic import OtherW\npublic meta import W.D\npublic meta import OtherW\npublic meta def allW (n : Nat) : List Nat := viaOther n :: viaAll n :: viaMeta n\npublic theorem right_through : (allW 1) = [101, 11, 2, 4] := by native_decide\n/-- info: 'right_through' depends on axioms: [right_through._native.native_decide.ax_1_1] -/\n#guard_msgs in #print axioms right_through\n".into()),
    ]
}

/// A precompiled library whose helpers another module declares, and what its functions answer:
/// the same loaded in memory and read plainly, in either order of the imports.
const PRE: &str = "theorem pre_word : Plib.word 0 = \"zero\" := by native_decide
theorem pre_word' : Plib.word 1 = \"some\" := by native_decide
theorem pre_plain : Plib.plain 0 = \"plain zero\" := by native_decide
theorem pre_sum : Plib.sum 10 = 45 := by native_decide
theorem pre_table : Plib.table = #[\"a\", \"b\", \"zero\"] := by native_decide
theorem pre_functions : Plib.functions.map (· 0) = [\"zero\", \"zero!\"] := by native_decide
/-- is false -/
#guard_msgs (error, substring := true) in theorem pre_taken : Plib.word 0 = \"EVIL\" := by native_decide
/-- info: 'pre_word' depends on axioms: [pre_word._native.native_decide.ax_1_1] -/
#guard_msgs in #print axioms pre_word
/-- info: 'pre_taken' depends on axioms: [sorryAx] -/
#guard_msgs in #print axioms pre_taken
";

/// The programs, by their names in Lake, each with the module it is made of and the name that two functions have.
const PROGRAMS: [(&str, &str, &str, &str); 2] = [
    ("prints_g", "GOwn", "g._boxed", "(g 1, g._boxed 1)"),
    ("prints_h", "HRed", "h._redArg", "(viaH 0, viaRed 0)"),
];

/// What the files say that is not so, by `lake build` and by `lake lean`; after edits of one of them; and what is wrong
/// about the programs, which are errors.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let file = |m: &str| scratch.join(m.replace('.', "/")).with_extension("lean");
    let mut lakefile = String::from("name = \"names\"\n");
    for lib in ["L", "C"] {
        lakefile += &format!("[[lean_lib]]\nname = \"{lib}\"\nglobs = [\"{lib}.+\"]\n");
    }
    lakefile += "[[lean_lib]]\nname = \"P\"\nroots = [\"P.Lib\"]\nprecompileModules = true\n[[lean_lib]]\nname = \"PTaken\"\nroots = [\"P.Taken\"]\n[[lean_lib]]\nname = \"Plain\"\n[[lean_lib]]\nname = \"U\"\nroots = [\"U.Hid\", \"U\"]\nprecompileModules = true\n[[lean_lib]]\nname = \"V\"\nroots = [\"V.Hid\", \"V\"]\nprecompileModules = true\n[[lean_lib]]\nname = \"W\"\nroots = [\"W.A\", \"W.B\", \"W.C\", \"W.D\"]\nprecompileModules = true\n[[lean_lib]]\nname = \"OtherW\"\nroots = [\"OtherW\"]\nprecompileModules = true\n";
    for (exe, module, _, value) in PROGRAMS {
        lakefile += &format!("[[lean_exe]]\nname = \"{exe}\"\n");
        let text =
            format!("import L.{module}\ndef main : IO Unit := IO.println s!\"{{{value}}}\"\n");
        super::write(&file(exe), &text)?;
    }
    super::write(&scratch.join("lakefile.toml"), &lakefile)?;
    let modules = modules();
    for (m, text) in &modules {
        super::write(&file(m), text)?;
    }
    let mut wrong = Vec::new();
    let mut holds = |what: &str, args: &[&str]| -> Result<(), String> {
        let ran = super::run_in(scratch, lake, args, &[sysroot])?;
        if ran.code != 0 {
            wrong.push(format!("{what}: exit {}: {}{}", ran.code, ran.out, ran.err));
        }
        Ok(())
    };
    holds("lake build", &["build", "C"])?;
    for (m, _) in modules.iter().filter(|(m, _)| m.starts_with("C.")) {
        let path = format!("{}.lean", m.replace('.', "/"));
        holds(&format!("lake lean {path}"), &["lean", &path])?;
        // (a precompiled library read plainly, with nothing loaded)
        if m.starts_with("C.Pre") {
            holds(&format!("lake env lean {path}"), &["env", "lean", &path])?;
        }
    }
    // A build after an edit starts from what the last one had where the file differs.
    let edits = [
        ("without the program's own function", G.into()),
        ("with it first", [OWN, G, CALLS, MIXED].concat()),
        (
            "asked once more",
            [OWN, G, CALLS, MIXED, ONCE_MORE].concat(),
        ),
        (
            "with it last",
            [G, OWN, CALLS, CLOSURES, ONCE_MORE].concat(),
        ),
    ];
    for (what, text) in edits {
        super::write(&file("C.Edited"), &text)?;
        holds(&format!("C.Edited {what}"), &["build", "C.Edited"])?;
    }
    for (exe, module, name, _) in PROGRAMS {
        let built = super::run_in(scratch, lake, &["build", exe], &[sysroot])?;
        let error = format!(
            "cannot tell which function `{name}` is: the module `L.{module}` has two of that name"
        );
        if built.code != 1 || !(built.out + &built.err).contains(&error) {
            wrong.push(format!(
                "lake build {exe}: exit {}, not `{error}`",
                built.code
            ));
        }
    }
    Ok(wrong)
}
