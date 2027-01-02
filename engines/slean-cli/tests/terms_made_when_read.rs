//! spec 017 FR83: which terms of an imported constant are left to be made when somebody reads them; spec 012 FR45: that an import finds its constants by their names. On slean's toolchain.

use std::path::Path;

/// What `lean` says of its imports and what it made of them, by the end of the module `name`, whose text this is, in the directory `dir` of its imports.
fn said(toolchain: &Path, dir: &Path, name: &str, text: &str) -> String {
    let source = format!("{name}.lean");
    std::fs::write(dir.join(&source), text).unwrap();
    let out = slean_test_env::slean_tool(toolchain, "lean")
        .args([&source, "-o", &format!("{name}.slean")])
        .current_dir(dir)
        .env("LEAN_PATH", dir)
        .env("SLEAN_LOG", "env-loader")
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(out.status.success(), "{text}: {said}");
    said
}

/// What it has made of imported constants' types and values when they were read, in KiB ([`said`]).
fn made(toolchain: &Path, dir: &Path, name: &str, text: &str) -> u64 {
    let said = said(toolchain, dir, name, text);
    let of = |l: &str| {
        let its = l.strip_prefix(
            "made when somebody read it, of imported constants' types and values: ",
        )?;
        its.strip_suffix(" KiB")?.parse().ok()
    };
    let all: Vec<u64> = said.lines().filter_map(of).collect();
    let [made] = all[..] else {
        panic!("{said}");
    };
    made
}

/// spec 012 FR45: an import finds its constants by their names, also where one of its modules has a function that's a constant as well: what `split` makes of a `match` was compiled before it became
/// one, and Lean names it among the module's `extraConstNames`. (Red first. 299 of lean-web's 2,391 modules are so, and 1,669 of its imports made maps of all of their constants for these.)
#[test]
fn an_import_of_a_module_with_a_split_match_goes_by_names() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-split-by-name-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let said = |name, text| said(&toolchain, &dir, name, text);
    let split = "\
def f (n : Nat) (b : Bool) : Nat := match n, b with
  | 0, true => 1
  | 0, false => 2
  | n + 1, _ => n
theorem f_pos (n : Nat) (b : Bool) (h : n = 0) : 0 < f n b := by
  unfold f
  split <;> simp_all
";
    said("Split", split);
    // (that it's such a module is asked as well)
    let asks = "\
import Lean
import Split
example : f 0 true = 1 := rfl
run_cmd do
  let last := (← Lean.getEnv).header.moduleData.back!
  unless last.extraConstNames.any last.constNames.contains do throwError \"none\"
";
    let its = said("Asks", asks);
    assert!(!its.contains("constants not by their names"), "{its}");
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 017 FR83: whoever asks for a constant by its name gets one that has its type, a definition's value and a recursor's rules, without a page that's made at a signal for each. A theorem's proof and an opaque
/// constant's value are left until somebody reads them: whoever does so finds them made then. Of a name that two modules have nobody has asked, as the import compares both: its type is left, too.
#[test]
fn a_constant_that_is_asked_for_has_all_but_its_proof() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-made-when-read-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let made = |name, text| made(&toolchain, &dir, name, text);
    let used = "theorem t (a b : Nat) (h : a ≤ b) : a + 0 ≤ b + 1 := Nat.le_succ_of_le (Nat.add_zero a ▸ h)\n\
                example : Nat.pred 3 = 2 := rfl\n\
                def f (xs : List Nat) : Nat := xs.foldl (· + ·) 0\n\
                #print Nat.rec\n#print Nat.pred\n#check @Nat.add_comm\n";
    assert_eq!(made("Used", used), 0, "a file that reads no proof");
    let of_a_proof = made("Read", "#print Nat.add_comm\n");
    assert!(of_a_proof > 0, "one that prints a proof");

    let both = "theorem both (a b c : Nat) : a + b + c = c + (b + a) := by omega\n";
    for module in ["One", "Other"] {
        made(module, both);
    }
    let imports = "import One\nimport Other\n";
    assert_eq!(made("Imports", imports), 0, "a name of two modules");
    let of_its_type = made("Asks", &format!("{imports}#check @both\n"));
    assert!(of_its_type > 0, "its type, once somebody asks for it");
    std::fs::remove_dir_all(&dir).unwrap();
}
