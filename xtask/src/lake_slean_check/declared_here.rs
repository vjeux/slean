//! Step 115 (spec 015 FR88): a module's own function runs for the module's own code, whatever the environment's index
//! of modules names for that name. A module that declares `helper` itself, while an import's import has a `helper` of
//! its own behind a `meta import`, which the module does not see: `#eval` and `native_decide` run the module's, and a
//! function of that import which calls the other one by its name runs nowhere, rather than with the module's.

use std::path::Path;

/// The workspace's files.
const FILES: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        "name = \"d\"\ndefaultTargets = [\"Lib\"]\n\n[[lean_lib]]\nname = \"Lib\"\nroots = [\"Low\", \"Lib\"]\n\n[[lean_lib]]\nname = \"Uses\"\nroots = [\"Own\", \"Sig\", \"Wrong\", \"Calls\", \"CallsMany\"]\n",
    ),
    (
        "Low.lean",
        "module\npublic def helper (n : Nat) : Nat := n * 3 + 1\npublic def other (n : UInt32) (m : @& Nat) : UInt32 := n * 3 + 1 + m.toUInt32\n",
    ),
    (
        "Lib.lean",
        "module\nimport Low\npublic def uses (n : Nat) : Nat := helper n * 1000\npublic def usesMany (k : Nat) : Nat := (List.range k).foldl (fun s _ => s + helper 5) 0\npublic def usesOther (n : UInt32) : UInt32 := other n 0\n",
    ),
    (
        "Own.lean",
        "module\nmeta import Lib\npublic meta def helper (n : Nat) : Nat := n * 5 + 100\n#eval helper 5\ntheorem right : helper 5 = 125 := by native_decide\n@[noinline] meta def many (k : Nat) : Nat := (List.range k).foldl (fun s _ => s + helper 5) 0\n#eval many 200000\ntheorem manyRight : many 200000 = 25000000 := by native_decide\n",
    ),
    (
        "Sig.lean",
        "module\nmeta import Lib\npublic meta def other (n m : Nat) : Nat := n * 5 + 100 + m\n@[noinline] meta def callIt (k : Nat) : Nat := other k 0\n#eval callIt 5\n",
    ),
    (
        "Wrong.lean",
        "module\nmeta import Lib\npublic meta def helper (n : Nat) : Nat := n * 5 + 100\ntheorem wrong : helper 5 = 16 := by native_decide\n",
    ),
    (
        "Calls.lean",
        "module\nmeta import Lib\npublic meta def helper (n : Nat) : Nat := n * 5 + 100\n#eval uses 5\n",
    ),
    (
        "CallsMany.lean",
        "module\nmeta import Lib\npublic meta def helper (n : Nat) : Nat := n * 5 + 100\n#eval usesMany 200000\n",
    ),
];

/// What is wrong: the builds of `Own`, `Sig`, `Wrong`, `Calls` and `CallsMany` with slean, where one is not as it should be.
/// (`many` and `usesMany` run often enough to be compiled just in time.)
///
/// Red first: the environment's index of modules names the import's module for `helper`, and its code ran for the
/// module's own: `#eval helper 5` printed 16, `wrong` was proved, and `right` refused; `Sig`'s run ended the process.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    for (f, text) in FILES {
        super::write(&scratch.join(f), text)?;
    }
    let build = |target: &str| super::run_in(scratch, lake, &["build", target], &[sysroot]);
    let lib = build("Lib")?;
    if lib.code != 0 {
        return Ok(vec![format!(
            "lake build Lib exits {}: {}",
            lib.code, lib.out
        )]);
    }
    let mut wrong = Vec::new();
    let own = build("Own")?;
    if own.code != 0 || !own.out.contains("125") || !own.out.contains("25000000") {
        wrong.push(format!(
            "Own: exits {}, not with 125 and 25000000: {}",
            own.code, own.out
        ));
    }
    // (another signature than the import's function: compiled with that one's, the module's code ended the process)
    let sig = build("Sig")?;
    if sig.code != 0 || !sig.out.contains("125") {
        wrong.push(format!(
            "Sig: exits {}, not with 125: {}",
            sig.code, sig.out
        ));
    }
    for module in ["Wrong", "Calls", "CallsMany"] {
        let r = build(module)?;
        if r.code == 0 {
            wrong.push(format!("{module}: built: {}", r.out));
        }
    }
    Ok(wrong)
}
