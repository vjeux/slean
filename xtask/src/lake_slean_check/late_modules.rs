//! Step 162 (spec 023 FR120): programs whose code reads constants of a module that's there by `meta import all` alone. Lean's compiler takes such
//! code, and official Lean's program has zero for each constant that isn't data in its C: nothing initializes that module. slean's
//! initializes it, and no other: a program whose code reads none of them says what official Lean's says, which begins as few modules.
//! Each program is made of its modules' IR and, by a function that only C can compile, of their C.
//!
//! A program can be linked of its plain imports' modules alone, as Veil's model checkers are. So each object asks for no module's
//! initializer that official Lean's object doesn't ask for, but by a weak name, and two programs are linked so.

use super::{REFERENCE, run_in, write};
use std::path::Path;

/// Its constants are a number that's computed as the module begins, an array, one that's private, and one that an action gives.
const LIMITS: &str = "def maxSize : UInt32 := 2 ^ 12
def table : Array Nat := Array.range 5
def isLarge (n : UInt32) : Bool := n > maxSize
@[noinline] def larger (n : UInt32) : UInt32 := maxSize + n
private def own : Nat := table.size * 2
@[noinline] def ofOwn (n : Nat) : Nat := own + n
initialize counter : IO.Ref Nat ← IO.mkRef 7
@[noinline] def count : IO Nat := counter.modifyGet fun n => (n, n + 1)
initialize IO.println \"Limits begins\"
";

/// All that a program uses of it is data in C, or a function: also the copy of `IO.println` that its initializer calls, and one with a
/// part that's computed where it's first read.
const UNUSED: &str = "def one : Nat := 1
def names : List String := [\"c\"]
def path : Lean.Name := `a.b
def computed : Nat := (Array.range 9).size
@[noinline] def grown (n : Nat) : List Nat := n :: List.range 3
initialize IO.println \"Unused begins\"
";

/// What a program's root module has, and what the program says.
struct Program {
    name: &'static str,
    imports: &'static str,
    says: &'static str,
    prints: &'static str,
    /// Whether official Lean's says the same.
    as_stock: bool,
}

const PROGRAMS: [Program; 13] = [
    Program {
        name: "straight",
        imports: "meta import all Limits\nmeta import Unused",
        says: "{maxSize} {table} {← count} {← count}",
        prints: "Limits begins\n4096 #[0, 1, 2, 3, 4] 7 8",
        as_stock: false,
    },
    // (by functions of that module, and by a function that's handed on, of a module between)
    Program {
        name: "behind",
        imports: "meta import all Limits",
        says: "{isLarge 5000} {ofOwn 1}",
        prints: "Limits begins\ntrue 11",
        as_stock: false,
    },
    Program {
        name: "handed",
        imports: "meta import all Deeper",
        says: "{[1, 2].map deeper}",
        prints: "Limits begins\n[4098, 4099]",
        as_stock: false,
    },
    // (a module that the program imports has the `meta import`)
    Program {
        name: "through",
        imports: "import Lib",
        says: "{ofLib 1}",
        prints: "Limits begins\n4097",
        as_stock: false,
    },
    Program {
        name: "both",
        imports: "import Limits\nmeta import all Limits\nmeta import all Unused",
        says: "{maxSize} {ofOwn 1}",
        prints: "Limits begins\n4096 11",
        as_stock: true,
    },
    Program {
        name: "nothing",
        imports: "meta import all Unused",
        says: "{one} {names} {path}",
        prints: "1 [c] a.b",
        as_stock: true,
    },
    Program {
        name: "grown",
        imports: "meta import all Unused",
        says: "{grown 5}",
        prints: "[5, 0, 1, 2]",
        as_stock: true,
    },
    Program {
        name: "copies",
        imports: "meta import all Unused",
        says: "copies",
        prints: "copies",
        as_stock: true,
    },
    // (a copy that's made for `meta` code reads such a constant)
    Program {
        name: "apart",
        imports: "import Tactics",
        says: "{plain 1}",
        prints: "2",
        as_stock: true,
    },
    // (a function that runs takes the copy that another module has for its `meta` code; or it calls a `meta` function of its module; and a
    // copy without a parameter is computed as the module begins)
    Program {
        name: "takes",
        imports: "import Takes",
        says: "{taken 1}",
        prints: "Limits begins\n8194",
        as_stock: false,
    },
    Program {
        name: "mixed",
        imports: "import Mixed",
        says: "{mixed 1}",
        prints: "Limits begins\n4098",
        as_stock: false,
    },
    Program {
        name: "constant",
        imports: "import Constant",
        says: "{beside 1}",
        prints: "Limits begins\n2",
        as_stock: false,
    },
    // (a function reads one that the program doesn't call)
    Program {
        name: "dropped",
        imports: "import Reads",
        says: "{next 1}",
        prints: "Limits begins\n2",
        as_stock: false,
    },
];

/// Programs that need their plain imports' modules alone: each one's root, the modules, and what it says without the others.
const APART: [(&str, &str, &str); 2] = [("apart", "Tactics", "2"), ("dropped", "Reads", "2")];

/// The packages' modules but the programs' own.
const MODULES: [(&str, &str); 12] = [
    ("Limits", LIMITS),
    ("Unused", UNUSED),
    (
        "Deeper",
        "@[noinline] def deeper (n : UInt32) : UInt32 := larger n + 1\n",
    ),
    (
        "Lib",
        "@[noinline] def ofLib (n : UInt32) : UInt32 := larger n\n",
    ),
    (
        "Walk",
        "@[specialize] def walk [Monad m] (f : Nat → m Nat) : m Nat := do
  let mut s := 0
  for x in table do s := s + (← f x)
  return s
",
    ),
    (
        "Tactics",
        "meta def total (k : Nat) : IO Nat := walk fun x => return x + k
meta def twice (k : Nat) : IO Nat := return (← total k) + (← walk fun x => return x * k)
@[noinline] def plain (n : Nat) : Nat := n + 1
",
    ),
    (
        "Reads",
        "@[noinline] def reads (n : Nat) : Nat := table.size + n\n",
    ),
    (
        "Each",
        "@[specialize, noinline] def each (f : Nat → Nat) (n : Nat) : Nat := f (f n) + n
@[specialize, noinline] def filled (f : Nat → Nat) : List Nat := [f 1, f 2]
",
    ),
    (
        "Copies",
        "meta def forMeta (n : Nat) : Nat := each (fun x => x + maxSize.toNat) n\n",
    ),
    (
        "Takes",
        "@[noinline] def taken (n : Nat) : Nat := each (fun x => x + maxSize.toNat) n\n",
    ),
    (
        "Mixed",
        "set_option compiler.relaxedMetaCheck true
meta def ofMeta (n : Nat) : Nat := n + maxSize.toNat
@[noinline] def mixed (n : Nat) : Nat := ofMeta n + 1
",
    ),
    (
        "Constant",
        "meta def listed (n : Nat) : Nat := (filled fun x => x + table.size).length + n
@[noinline] def beside (n : Nat) : Nat := n + 1
",
    ),
];

/// What each program in the workspace `d` prints that `lake` builds with `env`, or what the build says. `in_c`: with a function that has C
/// code of its own, so that a C compiler makes the module's object, of the C that Lean's compiler gives it.
fn printed(lake: &Path, d: &Path, in_c: bool, env: &[(&str, &str)]) -> Result<Vec<String>, String> {
    let mut lakefile = "name = \"late\"\n".to_string();
    for (m, text) in MODULES {
        let imports = match m {
            "Deeper" => "import all Limits\n",
            "Lib" | "Reads" => "meta import all Limits\n",
            "Walk" => "public import Limits\n",
            "Tactics" => "public meta import Walk\n",
            "Copies" => "public import Each\npublic meta import Each\npublic meta import Limits\n",
            "Takes" => "public import Each\nimport all Copies\nmeta import all Limits\n",
            "Mixed" => "public meta import Limits\n",
            "Constant" => "public meta import Each\npublic meta import Limits\n",
            _ => "",
        };
        let next = format!(
            "@[extern c inline \"#1 + 1\"] def next{m} (n : UInt32) : UInt32 := n + 1
@[noinline] def after{m} (n : UInt32) : UInt32 := next{m} n
"
        );
        let in_c = if in_c { &next[..] } else { "" };
        let text = format!("module\n{imports}public section\n{text}{in_c}");
        write(&d.join(format!("{m}.lean")), &text)?;
        lakefile += &format!("[[lean_lib]]\nname = \"{m}\"\n");
    }
    let next = match in_c {
        true => "@[extern c inline \"#1 + 1\"] def next (n : UInt32) : UInt32 := n + 1\n",
        false => "@[noinline] def next (n : UInt32) : UInt32 := n + 1\n",
    };
    for p in &PROGRAMS {
        let text = format!(
            "module\n{}\n{next}public def main : IO Unit := do\n  IO.println s!\"{}\"\n  if next 1 == 0 then IO.println \"no\"\n",
            p.imports, p.says
        );
        write(&d.join(format!("{}.lean", p.name)), &text)?;
        lakefile += &format!("[[lean_exe]]\nname = \"{}\"\n", p.name);
    }
    write(&d.join("lakefile.toml"), &lakefile)?;
    let names = PROGRAMS.each_ref().map(|p| p.name);
    let build = run_in(d, lake, &[&["build"][..], &names[..]].concat(), env)?;
    if build.code != 0 {
        return Err(format!("{}: {}{}", d.display(), build.out, build.err));
    }
    let run = |p: &Program| {
        let ran = run_in(d, &d.join(".lake/build/bin").join(p.name), &[], &[])?;
        let end = match ran.code {
            0 => String::new(),
            code => format!("\nexit {code}"),
        };
        Ok(format!("{}{}{end}", ran.out.trim_end(), ran.err.trim_end()))
    };
    PROGRAMS.iter().map(run).collect()
}

/// The object that Lake has the module `m` in, in the workspace `d`.
fn object(d: &Path, m: &str) -> std::path::PathBuf {
    d.join(format!(".lake/build/ir/{m}.c.o.export"))
}

/// The modules whose initializers the objects of the workspace `ours` ask for, but by weak names, and those of `stocks` don't: each with the
/// module that asks for it.
fn asked_for(ours: &Path, stocks: &Path) -> Result<Vec<String>, String> {
    let modules = MODULES.iter().map(|(m, _)| *m);
    let mut wrong = Vec::new();
    for m in modules.chain(PROGRAMS.iter().map(|p| p.name)) {
        let of = |d| crate::symbols::object_undefined(&object(d, m));
        let (asked, stock) = (of(ours)?, of(stocks)?);
        let is_one = |s: &&String| s.contains("initialize_late_");
        let more = asked.difference(&stock).filter(is_one);
        wrong.extend(more.map(|s| format!("the object of {m} asks for {s}")));
    }
    Ok(wrong)
}

/// What's wrong with the programs of [`APART`] where `leanc` links the objects of the workspace `d` without the modules that they don't
/// need.
fn linked_apart(d: &Path, leanc: &Path, env: &[(&str, &str)]) -> Result<Vec<String>, String> {
    let mut wrong = Vec::new();
    for (p, m, says) in APART {
        let exe = d.join(format!("{p}-apart"));
        let [exe_, root, module] = [exe.clone(), object(d, p), object(d, m)]
            .map(|p| p.to_str().expect("a path of our own").to_string());
        let linked = run_in(d, leanc, &["-o", &exe_, &root, &module], env)?;
        let said = match linked.code {
            0 => run_in(d, &exe, &[], &[])?.out,
            _ => linked.err,
        };
        if said.trim_end() != says {
            wrong.push(format!("{p} linked without Limits: {said:?}"));
        }
    }
    Ok(wrong)
}

/// What's wrong with the programs that `lake` builds, beside stock Lean's.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    for in_c in [false, true] {
        let of = if in_c { "c" } else { "ir" };
        let (dir, stocks_dir) = (scratch.join(of), scratch.join(format!("stock-{of}")));
        let ours = printed(lake, &dir, in_c, &[sysroot])?;
        let stocks = printed(lake, &stocks_dir, in_c, &[REFERENCE])?;
        wrong.extend(asked_for(&dir, &stocks_dir)?);
        // (elsewhere the linker drops no function, or asks for what's behind a weak name)
        if cfg!(target_os = "linux") {
            wrong.extend(linked_apart(
                &dir,
                &lake.with_file_name("leanc"),
                &[sysroot],
            )?);
        }
        for (p, (ours, stock)) in PROGRAMS.iter().zip(ours.iter().zip(&stocks)) {
            if ours != p.prints {
                wrong.push(format!(
                    "{} of its {of}: {ours:?} for {:?}",
                    p.name, p.prints
                ));
            }
            if (stock == p.prints) != p.as_stock {
                wrong.push(format!("{} of its {of} by stock Lean's: {stock:?}", p.name));
            }
        }
    }
    Ok(wrong)
}
