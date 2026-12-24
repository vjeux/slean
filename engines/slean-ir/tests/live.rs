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

/// spec 015 FR59: a constructor of more than 1 KiB on Lean's own runtime, whose small allocator takes no more than that: each
/// is an object of its own, with its size and a heartbeat. (Until Dec 23, 2026 slean-ir had `lean.h`'s functions a second
/// time, which gave that allocator up to 4 KiB, as slean's takes: the process ended with a segmentation fault.)
#[test]
fn a_constructor_past_a_kib_on_lean_s_own_runtime() {
    runtime();
    for fields in [127, 128, 200, 255] {
        // SAFETY: the runtime is loaded; each object's fields are set before it's read, and it's released once.
        unsafe {
            let before = abi::heartbeats();
            let all: Vec<Obj> = (0..300usize)
                .map(|k| {
                    let o = abi::lean_alloc_ctor(0, fields, 0);
                    (0..fields)
                        .for_each(|i| abi::lean_ctor_set(o, i, abi::lean_box(k + i as usize)));
                    o
                })
                .collect();
            assert_eq!(abi::heartbeats() - before, 300, "{fields} fields");
            for (k, &o) in all.iter().enumerate() {
                assert_eq!(u32::from((*o).m_cs_sz), 8 + 8 * fields);
                assert!(
                    (0..fields).all(|i| abi::lean_ctor_get(o, i) == abi::lean_box(k + i as usize))
                );
                abi::lean_dec(o);
            }
        }
    }
}

/// spec 015 FR32: a float written as a number past the small ones is that number, and the number is given back once: Lean's
/// conversion takes it. (It was given back twice, so that two others made afterwards were one object. Lean's compiler
/// writes no such literal, but a program can put one into its IR.)
#[test]
fn a_big_number_as_a_float_is_given_back_once() {
    use slean_ir::code::{Ty, literal_bits};
    use slean_ir::types::{LitVal, Nat};
    runtime();
    let big = |n: u64| LitVal::Num(Nat::Big(vec![0, n]));
    let float = literal_bits(&big(1), Ty::Float).unwrap();
    assert_eq!(f64::from_bits(float), 2f64.powi(64));
    let float = literal_bits(&big(4), Ty::Float32).unwrap();
    assert_eq!(f32::from_bits(float as u32), 2f32.powi(66));
    let others: Vec<u64> = (5..13)
        .map(|n| literal_bits(&big(n), Ty::Obj).unwrap())
        .collect();
    let mut apart = others.clone();
    apart.sort_unstable();
    apart.dedup();
    assert_eq!(apart.len(), others.len(), "{others:x?}");
}
