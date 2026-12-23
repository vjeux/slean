//! Decoding live IR objects: Lean's own loader reads a `.ir` chain into the running process, and
//! the live-object decoder must agree with the file decoder.

use slean_base::toolchain::Toolchain;
use std::path::Path;
use std::sync::Once;

use slean_ir::abi::{self, Obj};
use slean_ir::decode::{Decoder, LiveObj, View};

fn runtime() -> std::path::PathBuf {
    static INIT: Once = Once::new();
    let dir = slean_test_env::stock_toolchain().expect("stock Lean's toolchain");
    INIT.call_once(|| {
        abi::load_toolchain(&Toolchain::at(&dir)).expect("load libleanshared");
        // SAFETY: the runtime is loaded; initialized once.
        unsafe { abi::lean_initialize_runtime_module() };
    });
    dir
}

/// `CompactedRegion.read path deps` through Lean's C++ reader; returns `(ModuleData, region)`.
unsafe fn read_region(path: &Path, deps: &[Obj]) -> (Obj, Obj) {
    unsafe {
        let arr = abi::lean_alloc_array(deps.len(), deps.len());
        for (i, &d) in deps.iter().enumerate() {
            abi::lean_inc(d);
            *abi::lean_array_cptr(arr).add(i) = d;
        }
        let name = abi::mk_string(&path.to_string_lossy());
        let r = abi::lean_compacted_region_read(name, arr, abi::lean_io_mk_world());
        assert!(abi::lean_io_result_is_ok(r), "reading {}", path.display());
        let pair = abi::lean_io_result_get_value(r);
        (abi::lean_ctor_get(pair, 0), abi::lean_ctor_get(pair, 1))
    }
}

#[test]
fn live_decls_match_file_decls() {
    let dir = runtime();
    let ir = dir.join("lib/lean/Lean/Compiler/IR/Basic.ir");
    let from_file = slean_ir::load::read_ir_file(&ir).unwrap();
    // SAFETY: the runtime is initialized; objects come from Lean's reader.
    let live = unsafe {
        let (_, sig_region) = read_region(&ir.with_extension("ir.sig"), &[]);
        let (md, _) = read_region(&ir, &[sig_region]);
        let mut d = Decoder::new();
        let entries = LiveObj(md).field(4).unwrap().array().unwrap();
        let mut decls = Vec::new();
        for e in entries {
            let ext = d.name(e.field(0).unwrap()).unwrap();
            if ext.to_string() == "Lean.IR.declMapExt" {
                for o in e.field(1).unwrap().array().unwrap() {
                    decls.push(d.decl(o, None).unwrap());
                }
            }
        }
        decls
    };
    assert!(!live.is_empty());
    assert_eq!(live, from_file.decls);
}
