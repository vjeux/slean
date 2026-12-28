//! spec 016 FR8: writes the C entries of slean-lean's `#[lean_export]` functions, a file for each of its modules.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

fn main() {
    let ports = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let entries = match lean_abi::entries::of_crate(&ports.join("slean-lean")) {
        Ok(entries) => entries,
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    };
    for dir in &entries.read {
        println!("cargo::rerun-if-changed={}", dir.display());
    }
    println!("cargo::rerun-if-changed=build.rs");
    let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    let mut modules = String::new();
    for (module, text) in &entries.by_module {
        let name = format!("of_{}", module.replace("r#", "").replace("::", "__"));
        let file = out.join(format!("{name}.rs"));
        std::fs::write(&file, text).unwrap();
        writeln!(modules, "#[path = {file:?}]\nmod {name};").unwrap();
    }
    std::fs::write(out.join("entries.rs"), modules).unwrap();
}
