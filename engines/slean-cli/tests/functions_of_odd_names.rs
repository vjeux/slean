//! spec 002 FR45, spec 014 FR78: code that a module brings calls the function that it names, and no other one that reads like it, whatever file the module is read from. On slean's toolchain, beside stock Lean.

use std::path::{Path, PathBuf};
use std::process::Command;

const MODULES: [&str; 3] = ["Names", "Calls", "Runs"];

struct Dir(PathBuf);

impl Dir {
    fn new(of: &str) -> Dir {
        let dir =
            std::env::temp_dir().join(format!("slean-odd-functions-{of}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let data = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/odd_names");
        for file in MODULES.map(|module| format!("{module}.lean")) {
            std::fs::copy(data.join(&file), dir.join(&file)).unwrap();
        }
        Dir(dir)
    }

    fn lean(&self, mut lean: Command, args: &[&str]) -> String {
        lean.current_dir(&self.0).env("LEAN_PATH", ".").args(args);
        let out = lean.output().unwrap();
        let said = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
        assert!(out.status.success(), "{args:?}: {said}");
        said
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Six functions whose names read like `odd.5` or `odd.2147483653`: with that number as Lean makes it, as an object, below zero, and with another hash. A module has code that calls each. Stock Lean writes the
/// module, slean does as an `.olean` and as a pack of its own, and each is run by slean as stock Lean runs its own. (Before the repair of Jan 1, 2027, three of the six calls ran another one's code.)
#[test]
fn code_calls_the_function_that_it_names() {
    let (Some(toolchain), Some(stock)) = (
        slean_test_env::slean_toolchain(),
        slean_test_env::stock_lean(),
    ) else {
        return;
    };
    let (slean, stock_s) = (
        || slean_test_env::slean_tool(&toolchain, "lean"),
        || Command::new(stock.join("bin/lean")),
    );
    let (by_stock, by_slean, packs) = (Dir::new("stock"), Dir::new("slean"), Dir::new("packs"));
    for module in &MODULES[..2] {
        let of = |end| [format!("{module}.{end}"), format!("{module}.lean")];
        let [olean, file] = of("olean");
        assert_eq!(by_stock.lean(stock_s(), &["-o", &olean, &file]), "");
        assert_eq!(by_slean.lean(slean(), &["-o", &olean, &file]), "");
        assert_eq!(packs.lean(slean(), &["-o", &of("slean")[0], &file]), "");
    }
    let right = by_stock.lean(stock_s(), &["Runs.lean"]);
    assert_eq!(right.lines().count(), 6, "{right}");
    for dir in [&by_stock, &by_slean, &packs] {
        assert_eq!(
            dir.lean(slean(), &["Runs.lean"]),
            right,
            "{}",
            dir.0.display()
        );
    }
}
