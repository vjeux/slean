//! spec 036 FR3: `Expr.data` recomputed by slean-lean's computed-field overrides from the
//! expressions of the reference toolchain's modules, read through the compacted-region externs
//! (apart from roundtrip.rs: this test links slean-lean, the overrides' crate).

// spec 004 FR54: Lean's CaDiCaL bindings, which slean-lean calls.
use slean_cadical as _;
use slean_olean_abi::externs::lean_compacted_region_read;
use slean_rt::lean::*;
use std::ffi::CStr;
use std::path::{Path, PathBuf};
use std::sync::Once;

fn init() {
    static INIT: Once = Once::new();
    INIT.call_once(|| {
        // A validation record and key of this test process's own (spec 017 FR22).
        let d = std::env::temp_dir().join(format!("slean-expr-data-{}", std::process::id()));
        // SAFETY: before any thread of this process reads the environment.
        unsafe {
            std::env::set_var("XDG_CACHE_HOME", d.join("cache-home"));
            std::env::set_var("XDG_CONFIG_HOME", d.join("config"));
            lean_initialize_runtime_module();
        }
    });
}

fn lib_lean() -> PathBuf {
    let root = match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    };
    root.join("lib").join("lean")
}

unsafe fn mk_str(s: &str) -> *mut lean_object {
    unsafe { mk_string(s) }
}

unsafe fn mk_array(items: &[*mut lean_object]) -> *mut lean_object {
    unsafe {
        let a = lean_alloc_array(items.len(), items.len());
        for (i, &x) in items.iter().enumerate() {
            lean_inc(x);
            *lean_array_cptr(a).add(i) = x;
        }
        a
    }
}

/// The value of an `IO` result (owned), or the error message.
unsafe fn io_value(r: *mut lean_object) -> Result<*mut lean_object, String> {
    unsafe {
        if lean_io_result_is_ok(r) {
            let v = lean_io_result_get_value(r);
            lean_inc(v);
            lean_dec(r);
            Ok(v)
        } else {
            let e = lean_ctor_get(r, 0);
            let msg = lean_ctor_get(e, 0);
            let s = CStr::from_ptr(lean_string_cstr(msg) as *const std::ffi::c_char)
                .to_string_lossy()
                .into_owned();
            lean_dec(r);
            Err(s)
        }
    }
}

/// The part files of a module, in chain order.
fn parts(base: &Path) -> Vec<PathBuf> {
    let mut v = vec![base.to_path_buf()];
    for ext in ["olean.server", "olean.private"] {
        let p = base.with_extension(ext);
        if p.exists() {
            v.push(p);
        }
    }
    v
}

/// Read a module's chain as `readModuleDataPartsOfMod` does: each part with the earlier parts
/// as dependency regions. Returns (root, region) per part.
unsafe fn read_chain(files: &[PathBuf]) -> Vec<(*mut lean_object, *mut lean_object)> {
    unsafe {
        let mut out: Vec<(*mut lean_object, *mut lean_object)> = Vec::new();
        for f in files {
            let regions: Vec<*mut lean_object> = out.iter().map(|p| p.1).collect();
            let deps = mk_array(&regions);
            let name = mk_str(f.to_str().unwrap());
            let pair =
                io_value(lean_compacted_region_read(name, deps)).unwrap_or_else(|e| panic!("{e}"));
            lean_dec(name);
            lean_dec(deps);
            let root = lean_ctor_get(pair, 0);
            let region = lean_ctor_get(pair, 1);
            lean_inc(region);
            lean_dec(pair);
            out.push((root, region));
        }
        out
    }
}

/// spec 036 FR3: every expression of a toolchain's modules (their constants' types and values), its
/// `Expr.data` recomputed by slean-data's computed-field overrides (`Lean.Expr.<c>._override`)
/// from the children it holds: v4.37's 32-bit hashes (`mixHash32` over the children's,
/// `Literal.natHash`) against v4.37's own oleans, v4.36's against v4.36's.
#[test]
fn expression_data_recomputes_exactly() {
    use lean_obj::Value;
    use lean_types::lean::environment::{ModuleData, ModuleDataApi};
    use lean_types::lean::expr::{Expr, ExprApi, ExprView};
    use lean_types::prelude::*;
    use slean_lean::data::vocab::declaration::{ci_type, value_q};
    use slean_lean::data::vocab::expr as x;
    init();
    let lib = lib_lean();
    let mut seen = std::collections::HashSet::new();
    let mut checked = 0usize;
    for m in [
        "Init/Prelude.olean",
        "Init/Core.olean",
        "Init/Data/Nat/Basic.olean",
        "Lean/Expr.olean",
        "Lean/Meta/Basic.olean",
    ] {
        let files = parts(&lib.join(m));
        // SAFETY: reads regions through the externs; their roots stay alive while viewed.
        unsafe {
            let chain = read_chain(&files);
            let mut todo: Vec<Expr> = Vec::new();
            for (root, _) in &chain {
                let md: &ModuleData = lean_obj::ffi::borrow(root);
                for ci in md.constants().iter() {
                    todo.push(ci_type(ci));
                    if let Some(v) = value_q(ci.clone(), true).get() {
                        todo.push(v.clone());
                    }
                }
            }
            while let Some(e) = todo.pop() {
                // `Obj` is a pointer: the object's address names a shared subterm once
                let addr = *(e.as_obj() as *const lean_obj::Obj as *const usize);
                if !seen.insert(addr) {
                    continue;
                }
                let rebuilt = match e.view() {
                    ExprView::Bvar { de_bruijn_index } => x::bvar_override(de_bruijn_index.clone()),
                    ExprView::Fvar { fvar_id } => x::fvar_override(fvar_id.clone()),
                    ExprView::Mvar { mvar_id } => x::mvar_override(mvar_id.clone()),
                    ExprView::Sort { u } => x::sort_override(u.clone()),
                    ExprView::Const { decl_name, us } => {
                        x::const_override(decl_name.clone(), us.clone())
                    }
                    ExprView::App { r#fn, arg } => {
                        todo.push(r#fn.clone());
                        todo.push(arg.clone());
                        x::app_override(r#fn.clone(), arg.clone())
                    }
                    ExprView::Lam {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => {
                        todo.push(binder_type.clone());
                        todo.push(body.clone());
                        x::lam_override(
                            binder_name.clone(),
                            binder_type.clone(),
                            body.clone(),
                            binder_info,
                        )
                    }
                    ExprView::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => {
                        todo.push(binder_type.clone());
                        todo.push(body.clone());
                        x::forall_e_override(
                            binder_name.clone(),
                            binder_type.clone(),
                            body.clone(),
                            binder_info,
                        )
                    }
                    ExprView::LetE {
                        decl_name,
                        r#type,
                        value,
                        body,
                        nondep,
                    } => {
                        todo.push(r#type.clone());
                        todo.push(value.clone());
                        todo.push(body.clone());
                        x::let_e_override(
                            decl_name.clone(),
                            r#type.clone(),
                            value.clone(),
                            body.clone(),
                            nondep,
                        )
                    }
                    ExprView::Lit { a0 } => x::lit_override(a0.clone()),
                    ExprView::Mdata { data_0, expr } => {
                        todo.push(expr.clone());
                        x::mdata_override(data_0.clone(), expr.clone())
                    }
                    ExprView::Proj {
                        type_name,
                        idx,
                        r#struct,
                    } => {
                        todo.push(r#struct.clone());
                        x::proj_override(type_name.clone(), idx.clone(), r#struct.clone())
                    }
                    _ => unreachable!(),
                };
                assert_eq!(
                    rebuilt.data(),
                    e.data(),
                    "{m}: {} rebuilt with another Expr.data",
                    slean_lean::data::vocab::expr::ctor_name(&e).as_str()
                );
                checked += 1;
            }
        }
    }
    assert!(checked > 100_000, "only {checked} expressions");
}

/// slean-frontend's `lean_expr_mk_app_data` (cpp/expr.rs), which this binary does not link: the
/// Expr data test's `Expr.app` override calls it.
#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_expr_mk_app_data(f_data: u64, a_data: u64) -> u64 {
    slean_leanobj::expr::mk_app_data(f_data, a_data)
}

/// slean-frontend's `lean_expr_mk_data` (cpp/expr.rs), likewise: a 32-bit hash from v4.37.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_expr_mk_data(
    hash: slean_leanobj::expr::DataHash,
    bvar_range: *mut lean_object,
    approx_depth: u32,
    has_fvar: u8,
    has_expr_mvar: u8,
    has_level_mvar: u8,
    has_level_param: u8,
) -> u64 {
    use lean_obj::Value;
    // SAFETY: Lean passes the range borrowed.
    let range: &lean_obj::Nat = unsafe { lean_obj::ffi::borrow(&bvar_range) };
    slean_leanobj::expr::mk_data(
        hash,
        range.as_obj(),
        approx_depth,
        has_fvar,
        has_expr_mvar,
        has_level_mvar,
        has_level_param,
    )
    .unwrap()
}

/// slean-frontend's `lean_level_mk_data` (cpp/level.rs), likewise (`Level` constructors).
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_level_mk_data(
    h: u64,
    depth: *mut lean_object,
    has_mvar: u8,
    has_param: u8,
) -> u64 {
    use lean_obj::Value;
    // SAFETY: Lean passes the depth borrowed.
    let depth: &lean_obj::Nat = unsafe { lean_obj::ffi::borrow(&depth) };
    slean_leanobj::level::mk_data(h, depth.as_obj(), has_mvar, has_param).unwrap()
}
