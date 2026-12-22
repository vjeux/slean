//! spec 015 FR92: the boxed versions that slean makes are those of Lean's compiler.

use slean_ir::abi;
use slean_ir::boxed::boxed_version;
use slean_ir::code::{Code, compile};
use slean_ir::fileenv::FileEnv;
use slean_ir::name::Name;
use slean_ir::types::Decl;
use std::collections::BTreeMap;

/// Every function of Lean's library that has a boxed version there has one here and no other does; each of
/// Lean's is known for what it is, and has the parameters and the result of the one made here.
#[test]
fn boxed_versions_are_those_of_leans_library() {
    let Some(sysroot) = slean_test_env::stock_lean() else {
        return;
    };
    abi::load_toolchain(&sysroot).unwrap();
    // SAFETY: the loaded runtime's initialization.
    unsafe { abi::lean_initialize_runtime_module() };
    let roots = ["Init", "Std", "Lean", "Lake"].map(Name::from_dotted);
    let env = FileEnv::open_modules(&roots, &[sysroot.join("lib/lean")]).unwrap();
    let names = env.decl_names().unwrap();
    // (a body nests as deep as the function's cases do)
    let decode = |names: &[Name]| -> Vec<(Decl, Code)> {
        let read = |f| {
            let d = env.decl(f).unwrap().unwrap();
            let code = compile(&d).unwrap();
            (d, code)
        };
        names.iter().map(read).collect()
    };
    let decls: Vec<(Decl, Code)> = std::thread::scope(|s| {
        let threads: Vec<_> = (names.chunks(names.len() / 32 + 1))
            .map(|names| {
                let thread = std::thread::Builder::new().stack_size(256 << 20);
                thread.spawn_scoped(s, || decode(names)).unwrap()
            })
            .collect();
        threads
            .into_iter()
            .flat_map(|t| t.join().unwrap())
            .collect()
    });
    let by_name: BTreeMap<&Name, &(Decl, Code)> = decls.iter().map(|d| (d.0.name(), d)).collect();
    let (mut boxed, mut wrong) = (0, Vec::new());
    for (d, code) in &decls {
        // (a boxed version of more than 16 parameters has none of its own)
        let of = by_name.get(&d.name().prefix());
        if of.is_some_and(|(_, of)| code.is_boxed_version_of(of)) {
            continue;
        }
        let leans = by_name.get(&d.name().str("_boxed"));
        let (made, runs) = (boxed_version(d), code.boxed());
        let types = |d: &Decl| {
            let of = |p: &slean_ir::types::Param| (p.ty.clone(), p.borrow);
            (
                d.params().iter().map(of).collect::<Vec<_>>(),
                d.result_type().clone(),
            )
        };
        let right = match (leans, &made, &runs) {
            (None, None, None) => true,
            (Some((leans, its)), Some(made), Some(runs)) => {
                boxed += 1;
                its.is_boxed_version_of(code)
                    && runs.is_boxed_version_of(code)
                    && compile(made).unwrap().is_boxed_version_of(code)
                    && types(leans) == types(made)
                    && [made.name(), &runs.name]
                        .iter()
                        .all(|n| **n != *leans.name() && n.to_string() == leans.name().to_string())
            }
            _ => false,
        };
        if !right {
            wrong.push(format!(
                "{d:?}\nLean's: {leans:?}\nslean's: {made:?} {runs:?}"
            ));
        }
    }
    let shown: Vec<&String> = wrong.iter().take(3).collect();
    assert!(wrong.is_empty(), "{} of {boxed}: {shown:#?}", wrong.len());
    assert!(boxed > 50_000, "{boxed} of {}", decls.len());
}
