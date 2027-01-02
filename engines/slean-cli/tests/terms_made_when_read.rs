//! spec 017 FR83: which terms of an imported constant are left to be made when somebody reads them. On slean's toolchain.

use std::path::Path;

/// What `lean` has made of imported constants' types and values when they were read, in KiB, by the end of the module `name`, whose text this is, in the directory `dir`; and whether it leaves any for that on this
/// system.
fn made(toolchain: &Path, dir: &Path, name: &str, text: &str) -> (u64, bool) {
    let source = format!("{name}.lean");
    std::fs::write(dir.join(&source), text).unwrap();
    let out = slean_test_env::slean_tool(toolchain, "lean")
        .args([&source, "-o", &format!("{name}.slean")])
        .current_dir(dir)
        .env("LEAN_PATH", dir)
        .env("SLEAN_LOG", "env-loader")
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{text}: {said}");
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
    (made, said.contains("core.slean: made when they're read"))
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
    let (kib, is_late) = made("Used", used);
    assert_eq!(kib, 0, "a file that reads no proof");
    let (kib, _) = made("Read", "#print Nat.add_comm\n");
    assert_eq!(kib > 0, is_late, "one that prints a proof");

    let both = "theorem both (a b c : Nat) : a + b + c = c + (b + a) := by omega\n";
    for module in ["One", "Other"] {
        made(module, both);
    }
    let imports = "import One\nimport Other\n";
    assert_eq!(made("Imports", imports).0, 0, "a name of two modules");
    let (kib, _) = made("Asks", &format!("{imports}#check @both\n"));
    assert_eq!(kib > 0, is_late, "its type, once somebody asks for it");
    std::fs::remove_dir_all(&dir).unwrap();
}
