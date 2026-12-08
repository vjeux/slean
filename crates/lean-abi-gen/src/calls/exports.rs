//! The export entries of ported functions (contract (2) with frontend, elaborator core and tactics):
//! for a ported Lean function `X`, the C symbols compiled callers and the interpreter reach, `l_X`,
//! its `___boxed` form, its `_redArg` form and that one's `___boxed`. Each runs the Rust function
//! through the swap and check machinery (`lean_abi::port`, and `lean_abi::crosscheck_m` with the
//! handle's state cells for a monadic one) and forwards to the compiled original when the module's
//! port is switched off (`SLEAN_RUST`). The Rust function has exactly the skeleton forwarder's
//! signature: the monad handle first, then the declaration's own parameters, owned or `&` as the IR
//! borrows them, returning `Result` for an `EIO` result.

use super::sig::signature;
use super::skeleton::{Ret, handle_of, red_args, ret_of, spell};
use crate::types::{RustTy, TypeDb};
use slean_ir::fileenv::FileEnv;
use slean_ir::interp::Env;
use slean_ir::name::Name;
use slean_ir::types::{Decl, IrType};
use slean_term::Local;
use std::fmt::Write as _;

/// One `ports.txt` line: a Lean declaration and the Rust function implementing it (a path from
/// the porting crate's root).
#[derive(Clone, Debug)]
pub struct Port {
    pub lean: String,
    pub rust: String,
}

/// The entries of a `ports.txt` (`Lean.Decl.name = rust::path`, `#` comments).
pub fn read_ports(text: &str) -> Result<Vec<Port>, String> {
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| {
            let (lean, rust) = l
                .split_once('=')
                .ok_or_else(|| format!("ports.txt: `{l}` is not `Lean.Name = rust::path`"))?;
            Ok(Port {
                lean: lean.trim().to_string(),
                rust: rust.trim().to_string(),
            })
        })
        .collect()
}

/// How one parameter of a compiled function crosses into the Rust function.
enum Param {
    /// The world: absent from direct calls.
    Void,
    /// An erased argument (`box(0)`), not passed on.
    Erased,
    /// The `k`-th argument of the monad handle (borrowed, or owned when `owned`).
    Slot { k: usize, ty: String, owned: bool },
    /// An object argument of the declaration's own, of Rust type `ty`; `cell` when it is an
    /// `ST.Ref` (a `StateRefT` cell of a custom monad), whose changes the check compares.
    Object {
        ty: String,
        borrowed: bool,
        cell: bool,
    },
    /// A scalar argument, converted by `conv` (from `x`).
    Scalar { conv: String },
}

/// A type's spelling outside lean-abi: paths from the `lean_abi` crate, type parameters as `Obj`.
fn outside(t: &str) -> String {
    let mut s = t.replace("crate::", "lean_abi::");
    for i in 0..16 {
        s = s.replace(&format!("T{i}"), "lean_abi::Obj");
    }
    s
}

const O: &str = "*mut lean_abi::lean_object";

/// The C type of an IR type, spelled outside lean-abi.
fn c_type(t: &IrType) -> Option<&'static str> {
    super::skeleton::c_type(t).map(|s| if s.contains("lean_object") { O } else { s })
}

/// The nested handle literal of handle type `ty` over slot expressions `slots` (`MetaM { ctx, st,
/// core: CoreM { ctx, st } }`).
fn handle_literal(ty: &str, slots: &[String]) -> String {
    let layers: &[(&str, &str)] = &[
        ("TacticM", "term"),
        ("TermM", "meta"),
        ("MetaM", "core"),
        ("CoreM", ""),
    ];
    let name = ty
        .trim_start_matches("crate::monad::")
        .trim_end_matches("<'_>");
    let start = layers.iter().position(|(l, _)| *l == name).unwrap_or(3);
    fn go(layers: &[(&str, &str)], i: usize, slots: &[String], k: usize) -> String {
        let (l, next) = layers[i];
        let inner = if next.is_empty() {
            String::new()
        } else {
            format!(", {next}: {}", go(layers, i + 1, slots, k + 2))
        };
        format!(
            "lean_abi::monad::{l} {{ ctx: &{}, st: &{}{inner} }}",
            slots[k],
            slots[k + 1]
        )
    }
    go(layers, start, slots, 0)
}

/// The value `x` of C type for IR type `t` unboxed from a `___boxed` argument (consuming it).
fn unboxed(t: &IrType, x: &str) -> String {
    match c_type(t) {
        Some(s @ ("u8" | "u16" | "u32" | "u64" | "usize" | "f64")) => {
            // The caller is in an `unsafe` block.
            format!("<lean_abi::Boxed<{s}> as lean_abi::Handle>::from_raw({x}).get()")
        }
        _ => x.to_string(),
    }
}

/// The boxed result `r` of C type `t`.
fn boxed_result(t: Option<&str>) -> String {
    match t {
        Some(t) if t != O => format!("lean_abi::Handle::into_raw(lean_abi::Boxed::<{t}>::new(r))"),
        _ => "r".into(),
    }
}

/// The generated entries of the ported functions `ports` of one module: their code, and the
/// symbols they define.
pub fn entries(
    tdb: &TypeDb,
    env: &FileEnv,
    st: &mut Local,
    module: &str,
    decls: &[Decl],
    ports: &[Port],
) -> Result<(String, Vec<String>), String> {
    let by_name: rustc_hash::FxHashMap<String, &Decl> =
        decls.iter().map(|d| (d.name().to_string(), d)).collect();
    let reds = red_args(decls);
    let c_name = |n: &Name| env.export_name(n).unwrap_or_else(|| env.symbol_stem(n));
    let mut code = String::new();
    let mut symbols = Vec::new();
    for p in ports {
        let d = *by_name
            .get(&p.lean)
            .ok_or_else(|| format!("{}: not a compiled declaration of {module}", p.lean))?;
        let rec = tdb
            .record(&p.lean)
            .ok_or_else(|| format!("{}: no constant", p.lean))?;
        let ty = slean_term::ExprId(tdb.db.consts()[rec as usize].ty);
        let sig = signature(tdb, st, ty, d.params().len())
            .ok_or_else(|| format!("{}: its type does not unfold to its IR parameters", p.lean))?;
        let handle = handle_of(tdb, &sig, d);
        let arity = d.params().len() as u32;
        // Each IR parameter's role.
        let mut params = Vec::new();
        let mut slot = 0;
        for (sp, q) in sig.params.iter().zip(d.params()) {
            params.push(match &q.ty {
                IrType::Void => Param::Void,
                IrType::Erased => Param::Erased,
                _ if sp.from_monad && handle.is_some() => {
                    let k = slot;
                    slot += 1;
                    Param::Slot {
                        k,
                        ty: outside(&spell(&tdb.rust_type_in(st, sp.ty, sp.depth, arity))),
                        owned: !q.borrow,
                    }
                }
                t => {
                    let rt = super::skeleton::fit(tdb.rust_type_in(st, sp.ty, sp.depth, arity), t);
                    match rt {
                        RustTy::Erased => Param::Erased,
                        RustTy::Bool => Param::Scalar {
                            conv: "{x} != 0".into(),
                        },
                        RustTy::Char => Param::Scalar {
                            conv: "char::from_u32({x}).unwrap_or('\\0')".into(),
                        },
                        RustTy::Enum { .. } => Param::Scalar {
                            conv: format!("{}::from_repr({{x}})", outside(&rt.rust())),
                        },
                        RustTy::Scalar(_) => Param::Scalar { conv: "{x}".into() },
                        _ => Param::Object {
                            ty: outside(&spell(&rt)),
                            borrowed: q.borrow,
                            cell: super::skeleton::spine(tdb, st, sp.ty).0.as_deref()
                                == Some("ST.Ref"),
                        },
                    }
                }
            });
        }
        let ret = ret_of(tdb, st, &sig, d);
        let rty = d.result_type();
        let c_ret = c_type(rty).ok_or_else(|| format!("{}: IR result {rty:?}", p.lean))?;
        let sym = c_name(d.name());
        let lean = &p.lean;
        let rust_fn = format!("crate::{}", p.rust);
        // The body calling the Rust function, given each IR parameter's C expression (`None` for
        // an absent one): handle bindings, the call and the encoded result.
        let call = |args: &[Option<String>]| -> String {
            let mut s = String::new();
            let mut slots = Vec::new();
            let mut rargs = Vec::new();
            for (i, (pp, a)) in params.iter().zip(args).enumerate() {
                let Some(a) = a else { continue };
                match pp {
                    Param::Void | Param::Erased => {}
                    Param::Slot { ty, .. } => {
                        let _ = writeln!(
                            s,
                            "        let s{i} = core::mem::ManuallyDrop::new(unsafe {{ <{ty} as lean_abi::Handle>::from_raw({a}) }});"
                        );
                        slots.push(format!("s{i}"));
                    }
                    Param::Object {
                        ty, borrowed: true, ..
                    } => {
                        let _ = writeln!(
                            s,
                            "        let b{i} = core::mem::ManuallyDrop::new(unsafe {{ <{ty} as lean_abi::Handle>::from_raw({a}) }});"
                        );
                        rargs.push(format!("&b{i}"));
                    }
                    Param::Object {
                        ty,
                        borrowed: false,
                        ..
                    } => {
                        rargs.push(format!(
                            "unsafe {{ <{ty} as lean_abi::Handle>::from_raw({a}) }}"
                        ));
                    }
                    Param::Scalar { conv } => rargs.push(conv.replace("{x}", a)),
                }
            }
            if let Some((_, hty, _)) = handle {
                let _ = writeln!(s, "        let m = {};", handle_literal(hty, &slots));
                rargs.insert(0, "m".into());
            }
            let r = format!("{rust_fn}({})", rargs.join(", "));
            let enc = match &ret {
                Ret::Eio { value, .. } => match value {
                    RustTy::Bool | RustTy::Scalar(_) => {
                        format!("lean_abi::monad::eio_out({r}.map(lean_abi::Boxed::new))")
                    }
                    RustTy::Char => {
                        format!(
                            "lean_abi::monad::eio_out({r}.map(|c| lean_abi::Boxed::new(c as u32)))"
                        )
                    }
                    RustTy::Enum { repr, .. } => format!(
                        "lean_abi::monad::eio_out({r}.map(|v| lean_abi::Boxed::new(v as {})))",
                        repr.rust()
                    ),
                    RustTy::Erased => {
                        format!("lean_abi::monad::eio_out({r}.map(|()| lean_abi::Obj::boxed(0)))")
                    }
                    _ => format!("lean_abi::monad::eio_out({r})"),
                },
                Ret::Plain(RustTy::Erased) => {
                    format!("{{ {r}; lean_abi::Obj::boxed(0).into_raw() }}")
                }
                Ret::Plain(
                    rt @ (RustTy::Bool | RustTy::Char | RustTy::Enum { .. } | RustTy::Scalar(_)),
                ) => rt.to_abi(&r),
                Ret::Plain(_) => format!("lean_abi::Handle::into_raw({r})"),
            };
            let _ = writeln!(s, "        {enc}");
            s
        };
        // An entry of C symbol `esym`: parameters `cps` (C name and type), the original's
        // arguments, the Rust call's per-parameter arguments, the owned and cell arguments.
        let entry = |esym: &str,
                     cps: &[(String, &str)],
                     args: &[Option<String>],
                     owned: &[String],
                     cells: &[String]|
         -> Result<String, String> {
            let mut code = String::new();
            let decl_params: Vec<String> = cps.iter().map(|(n, t)| format!("{n}: {t}")).collect();
            let types: Vec<&str> = cps.iter().map(|(_, t)| *t).collect();
            let names: Vec<&str> = cps.iter().map(|(n, _)| n.as_str()).collect();
            let _ = writeln!(code, "/// `{lean}` → `{rust_fn}`");
            let _ = writeln!(code, "#[unsafe(no_mangle)]");
            let _ = writeln!(
                code,
                "pub unsafe extern \"C\" fn {esym}({}) -> {c_ret} {{",
                decl_params.join(", ")
            );
            let _ = writeln!(
                code,
                "    static ORIGINAL: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);"
            );
            let _ = writeln!(
                code,
                "    type F = unsafe extern \"C\" fn({}) -> {c_ret};",
                types.join(", ")
            );
            let _ = writeln!(
                code,
                "    let lean = move || unsafe {{ lean_abi::port::original_cached::<F>(&ORIGINAL, \"{esym}\")({}) }};",
                names.join(", ")
            );
            let _ = writeln!(
                code,
                "    if !lean_abi::port::enabled(MODULE) {{\n        return lean();\n    }}"
            );
            let _ = writeln!(code, "    let rust = move || {{\n{}    }};", call(args));
            let owned = owned.join(", ");
            // With state cells (the handle's, or `ST.Ref` arguments), the check snapshots them and
            // compares their changes, and the original runs on the restored state.
            if !cells.is_empty() {
                if c_ret != O {
                    return Err(format!(
                        "{lean}: a scalar result with state cells, which crosscheck_m cannot check"
                    ));
                }
                let _ = writeln!(
                    code,
                    "    unsafe {{ lean_abi::crosscheck_m::monadic(MODULE, \"{lean}\", &[{}], &[{owned}], rust, lean) }}",
                    cells.join(", ")
                );
            } else if c_ret == O {
                let _ = writeln!(
                    code,
                    "    lean_abi::port::object(MODULE, \"{lean}\", lean_abi::crosscheck::Shape::Full, &[{owned}], rust, lean)"
                );
            } else {
                let _ = writeln!(
                    code,
                    "    lean_abi::port::scalar(MODULE, \"{lean}\", &[{owned}], rust, lean)"
                );
            }
            let _ = writeln!(code, "}}\n");
            Ok(code)
        };
        // The full form.
        let mut cps = Vec::new();
        let mut args = Vec::new();
        let (mut owned, mut cells) = (Vec::new(), Vec::new());
        for (i, (pp, q)) in params.iter().zip(d.params()).enumerate() {
            if matches!(pp, Param::Void) {
                args.push(None);
                continue;
            }
            let x = format!("x{i}");
            cps.push((x.clone(), c_type(&q.ty).unwrap_or(O)));
            match pp {
                Param::Slot { k, owned: o, .. } => {
                    if *o {
                        owned.push(x.clone());
                    }
                    if k % 2 == 1 {
                        cells.push(x.clone());
                    }
                }
                Param::Object { borrowed, cell, .. } => {
                    if !borrowed {
                        owned.push(x.clone());
                    }
                    if *cell {
                        cells.push(x.clone());
                    }
                }
                _ => {}
            }
            args.push(Some(x));
        }
        code.push_str(&entry(&sym, &cps, &args, &owned, &cells)?);
        symbols.push(sym.clone());
        // The boxed form: every argument owned and boxed; the borrowed ones are released after.
        let boxed = format!("{}._boxed", p.lean);
        if by_name.contains_key(&boxed) {
            let mut cargs = Vec::new();
            let mut release = Vec::new();
            for (i, q) in d.params().iter().enumerate() {
                let x = format!("x{i}");
                if q.ty != IrType::Void {
                    cargs.push(unboxed(&q.ty, &x));
                }
                if q.borrow && !q.ty.is_scalar() {
                    release.push(x);
                }
            }
            let bsym = format!("{sym}___boxed");
            // The world (`void`) is boxed here but absent from the direct call.
            let bparams: Vec<String> = d
                .params()
                .iter()
                .enumerate()
                .map(|(i, q)| {
                    let u = if q.ty == IrType::Void { "_" } else { "" };
                    format!("{u}x{i}: {O}")
                })
                .collect();
            let _ = writeln!(code, "#[unsafe(no_mangle)]");
            let _ = writeln!(
                code,
                "pub unsafe extern \"C\" fn {bsym}({}) -> {O} {{",
                bparams.join(", ")
            );
            let _ = writeln!(
                code,
                "    let r = unsafe {{ {sym}({}) }};",
                cargs.join(", ")
            );
            for x in &release {
                let _ = writeln!(code, "    drop(unsafe {{ lean_abi::Obj::from_raw({x}) }});");
            }
            let res = boxed_result(c_type(rty));
            let _ = writeln!(code, "    {res}\n}}\n");
            symbols.push(bsym);
        }
        // The `_redArg` form: the kept arguments, the dropped slots poisoned with `box(0)`.
        let red_name = format!("{}._redArg", p.lean);
        if let Some(red) = reds.iter().find(|r| r.name.to_string() == red_name)
            && let Some(rd) = by_name.get(&red_name)
        {
            let mut full: Vec<Option<String>> = params
                .iter()
                .map(|pp| match pp {
                    Param::Void => None,
                    Param::Scalar { .. } => Some("0".into()),
                    _ => Some("lean_abi::Obj::boxed(0).into_raw()".into()),
                })
                .collect();
            let mut cps = Vec::new();
            let (mut owned, mut cells) = (Vec::new(), Vec::new());
            for (i, (k, q)) in red.kept.iter().zip(rd.params()).enumerate() {
                if q.ty == IrType::Void {
                    continue;
                }
                let x = format!("x{i}");
                cps.push((x.clone(), c_type(&q.ty).unwrap_or(O)));
                if let Some((j, borrowed)) = k {
                    full[*j] = Some(x.clone());
                    match &params[*j] {
                        Param::Slot { k, .. } => {
                            if !borrowed {
                                owned.push(x.clone());
                            }
                            if k % 2 == 1 {
                                cells.push(x.clone());
                            }
                        }
                        Param::Object { cell, .. } => {
                            if !borrowed {
                                owned.push(x.clone());
                            }
                            if *cell {
                                cells.push(x.clone());
                            }
                        }
                        _ => {}
                    }
                }
            }
            let rsym = c_name(&red.name);
            code.push_str(&entry(&rsym, &cps, &full, &owned, &cells)?);
            symbols.push(rsym.clone());
            let rboxed = format!("{red_name}._boxed");
            if by_name.contains_key(&rboxed) {
                let mut cargs = Vec::new();
                let mut release = Vec::new();
                for (i, q) in rd.params().iter().enumerate() {
                    let x = format!("x{i}");
                    if q.ty != IrType::Void {
                        cargs.push(unboxed(&q.ty, &x));
                    }
                    if q.borrow && !q.ty.is_scalar() {
                        release.push(x);
                    }
                }
                let bsym = format!("{rsym}___boxed");
                let bparams: Vec<String> = rd
                    .params()
                    .iter()
                    .enumerate()
                    .map(|(i, q)| {
                        let u = if q.ty == IrType::Void { "_" } else { "" };
                        format!("{u}x{i}: {O}")
                    })
                    .collect();
                let _ = writeln!(code, "#[unsafe(no_mangle)]");
                let _ = writeln!(
                    code,
                    "pub unsafe extern \"C\" fn {bsym}({}) -> {O} {{",
                    bparams.join(", ")
                );
                let _ = writeln!(
                    code,
                    "    let r = unsafe {{ {rsym}({}) }};",
                    cargs.join(", ")
                );
                for x in &release {
                    let _ = writeln!(code, "    drop(unsafe {{ lean_abi::Obj::from_raw({x}) }});");
                }
                let res = boxed_result(c_type(rd.result_type()));
                let _ = writeln!(code, "    {res}\n}}\n");
                symbols.push(bsym);
            }
        }
    }
    Ok((code, symbols))
}
