//! spec 014 FR16: `closure_infos_lazy` leaves the theorems' proofs out of the store, and the
//! constants a left-out proof refers to (`Decoder::const_refs`, read from the image without
//! decoding the proof, for `order_decls`) are the constants its decoded term refers to
//! (`collect_consts`).

use rustc_hash::FxHashSet;
use slean_olean::closure::{SearchPath, mod_name, open_closure};
use slean_olean::decls::{closure_infos, closure_infos_lazy, collect_consts};
use slean_term::{ExprId, Terms};
use std::path::PathBuf;

fn sysroot() -> PathBuf {
    match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    }
}

#[test]
fn left_out_proofs_refer_to_their_decoded_constants() {
    let search = SearchPath::new(vec![sysroot().join("lib").join("lean")]);
    let closure = open_closure(&search, &[mod_name("Init.Core")]).unwrap();
    let full = closure_infos(&closure).unwrap();
    let lazy = closure_infos_lazy(&closure).unwrap();
    let mut compared = 0;
    for (m, refs) in lazy.proof_refs.iter().enumerate() {
        // Every left-out proof has its references, and only those.
        let left_out: FxHashSet<u32> = lazy.proofs[m].iter().map(|&(i, _)| i).collect();
        assert_eq!(left_out.len(), refs.len());
        for (&i, rs) in refs {
            assert!(left_out.contains(&i));
            assert_eq!(lazy.infos[m][i as usize].value(), Some(ExprId::NONE));
            let value = full.infos[m][i as usize]
                .value()
                .expect("a theorem has a value");
            let mut decoded = FxHashSet::default();
            collect_consts(&full.store, value, &mut FxHashSet::default(), &mut decoded);
            let decoded: FxHashSet<String> = decoded
                .into_iter()
                .map(|n| full.store.name_to_string(n))
                .collect();
            let read: FxHashSet<String> =
                rs.iter().map(|&n| lazy.store.name_to_string(n)).collect();
            assert_eq!(
                read,
                decoded,
                "{}",
                lazy.store.name_to_string(lazy.infos[m][i as usize].name())
            );
            compared += 1;
        }
    }
    assert!(compared > 500, "only {compared} proofs left out");
}
