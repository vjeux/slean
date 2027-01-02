//! spec 017 DEC-15: a library's file says what its modules' own files say, by a reader that goes by the format's description alone (`form/readback.rs`).

#[path = "form/readback.rs"]
mod readback;

use slean_olean::image::Image;
use slean_pack::raw::Pack;
use slean_pack::{adapter, c_text, ilean, merge, records};

/// The `.olean` of the module `name` of the official Lean's library.
fn official(name: &str) -> std::path::PathBuf {
    let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    let module = slean_base::names::printed(name).collect();
    slean_base::modname::path(
        &stock.join("lib/lean"),
        &module,
        slean_base::part::Part::Olean,
    )
}

/// The own file of the module `name` of the official Lean's library, which is called `called` in it; `is_built`: with what else a build leaves there, its C, its
/// `.ilean` and two proofs that are kept.
fn module_file(name: &str, called: &str, is_built: bool) -> Vec<u8> {
    let olean = official(name);
    let image = Image::open_module(&olean).unwrap();
    let code = [olean.with_extension("ir.sig"), olean.with_extension("ir")];
    let code = Image::open_chain(&code).unwrap();
    let called = slean_base::names::printed(called).collect();
    let mut beside = Vec::new();
    if is_built {
        let json = std::fs::read(olean.with_extension("ilean")).unwrap();
        let kept = [[7; 32], [5; 32]].map(|key| (key, vec![key[0]; 300]));
        beside = vec![
            ilean::section(&json),
            c_text::section(b"// Lean compiler output\n"),
            records::section(kept.into()),
        ];
    }
    adapter::module_pack(&called, &image, Some(&code), beside).unwrap()
}

/// The own file of a module outside the module system that official Lean compiles here, `Split`. Its `extraConstNames` name a constant of it: the splitter of its `match`.
fn of_a_split_match() -> Vec<u8> {
    let dir = std::env::temp_dir().join(format!("a-split-match-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let text = "\
def f (n : Nat) (b : Bool) : Nat := match n, b with
  | 0, true => 1
  | 0, false => 2
  | n + 1, _ => n
theorem f_pos (n : Nat) (b : Bool) (h : n = 0) : 0 < f n b := by
  unfold f
  split <;> simp_all
";
    std::fs::write(dir.join("Split.lean"), text).unwrap();
    let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    let lean = std::process::Command::new(stock.join("bin/lean"))
        .args(["Split.lean", "-o", "Split.olean"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(lean.status.success(), "{lean:?}");
    let image = Image::open_module(&dir.join("Split.olean")).unwrap();
    let called = slean_base::names::printed("Split").collect();
    let its = adapter::module_pack(&called, &image, None, Vec::new()).unwrap();
    drop(image);
    std::fs::remove_dir_all(&dir).unwrap();
    its
}

/// spec 017 FR53: every row that somebody can ask for is there once, and says what the module's own file says: of modules with syntax and terms of all kinds,
/// numbers from 2^64 on, long strings, and one outside the module system. (Those files give back official Lean's: `tests/merge.rs`, `tests/toolchain.rs`.)
#[test]
fn a_library_s_file_says_what_its_modules_say() {
    let modules = [
        "Init.Prelude",
        "Init.Coe",
        "Init.Core",
        "Init.Data.UInt.Lemmas",
        "Init.Grind.Ring.CommSolver",
        "Lean.Parser.Term",
        "Lean.Widget.UserWidget",
    ];
    // (two of them with their `.ilean`s, and in the packages `a` and `b.c`)
    let mut own = modules
        .map(|m| module_file(m, m, m.starts_with("Lean")))
        .to_vec();
    own.push(of_a_split_match());
    let packages = ["a", "a", "b.c", "a", "a", "b.c", "b.c", "a"];
    let made = || {
        let packs = own.iter().map(|b| Pack::of_bytes(b.clone()).unwrap());
        merge::packages_of(packages.into_iter().zip(packs)).unwrap()
    };
    let library = made();
    let own = own.iter().map(|b| &b[..]);
    let all: Vec<(&str, &[u8])> = packages.into_iter().zip(own).collect();
    let rows = readback::same(&library, &all);
    assert!(rows > 100_000, "{rows} rows");
    assert!(library == made(), "one file");
}

/// spec 017 DEC-15: what's proved in `proofs/rows-of-a-file` is about the bytes that slean writes. The proof's model opens a file that slean wrote, reads every row
/// of it, and writes a file of these rows: that has to be the same one, byte for byte. So it is of modules' own files and of a library of them, which are packed
/// in two ways, with rows in each of the 18 tables, a natural number from 2^64 on, metadata and syntax among them, and names that two modules have.
///
/// And the model of what makes a module's own file of its objects goes through the official files that official Lean wrote, and comes to the same rows, constants and heads.
#[test]
fn a_file_is_the_proofs_own() {
    use slean_pack::form::layout::module::SHOWN;
    let modules = [
        ("Init.LetFun", "Init.LetFun"),
        ("Init.SizeOfLemmas", "Init.SizeOfLemmas"),
        ("Init.Data.Nat.Sqrt.Basic", "Init.Data.Nat.Sqrt.Basic"),
        ("Init.LetFun", "A.Second"),
    ];
    let mut files: Vec<_> = modules
        .map(|(m, called)| module_file(m, called, true))
        .into();
    let packs: Vec<Pack> = files
        .iter()
        .map(|b| Pack::of_bytes(b.clone()).unwrap())
        .collect();
    files.push(merge::package_of(packs).unwrap());
    let dir = std::env::temp_dir().join(format!("the-proofs-own-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut list = String::new();
    for (i, b) in files.iter().enumerate() {
        let path = dir.join(i.to_string());
        std::fs::write(&path, b).unwrap();
        list += &path.display().to_string();
        // (the module, and its official files in the order in which the file has them)
        if let Some((name, called)) = modules.get(i) {
            list += &format!(" = {called}");
            for level in SHOWN {
                let part =
                    slean_base::part::Part::LEVELS[usize::from(level)].beside(&official(name));
                list += &format!(" {level} {}", part.display());
            }
        }
        list += "\n";
    }
    let (theorems, said) = slean_test_env::tied("rows-of-a-file", &list);
    std::fs::remove_dir_all(&dir).unwrap();
    println!("{said}");
    assert_eq!(said.matches(": the same\n").count(), files.len(), "{said}");
    assert_eq!(
        said.matches(": the same of the objects\n").count(),
        modules.len(),
        "{said}"
    );
    // (how many rows each table has, `rows [16, 13, …]`)
    let mut rows = [0; 18];
    for l in said.lines().filter(|l| l.ends_with(": the same")) {
        let its = l.split_once("rows [").unwrap().1.split_once(']').unwrap().0;
        let its = its.split(", ").map(|n| n.parse::<u32>().unwrap());
        rows.iter_mut().zip(its).for_each(|(all, n)| *all += n);
    }
    assert!(rows.iter().all(|n| *n > 0), "{rows:?}");
    let has = |name: &str| theorems.iter().any(|t| t.contains(name));
    assert!(has("RowsOfAFile.each_row_is_read") && has("RowsOfAFile.any_bytes_do_no_harm"));
    assert!(has("RowsOfAFile.the_same_objects"));
}
