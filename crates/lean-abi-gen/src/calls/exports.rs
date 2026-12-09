//! The export entries of ported functions (spec 016 FR1, FR4, FR5): for each `ports.txt` line, the
//! `port` item of the module's `lean_obj::export!` invocation, which defines `l_X`, its `___boxed`
//! form, its `_redArg` form and that one's `___boxed`, running the Rust function through the swap
//! and check machinery and forwarding to the compiled original when the module's port is off
//! (`SLEAN_RUST`). The Rust function takes the monad handle first (lean-types' `&mut` layers),
//! then the declaration's own parameters, owned or `&` as the IR borrows them, returning `Result`
//! for an `EIO` result.

use super::sig::signature;
use super::skeleton::{IMPORT_HANDLES, Ret, lt, red_args, ret_of, spine};
use crate::types::{RustTy, TypeDb};
use slean_ir::fileenv::FileEnv;
use slean_ir::interp::Env;
use slean_ir::name::Name;
use slean_ir::types::{Decl, IrType};
use slean_term::Local;
use std::fmt::Write as _;

/// One `ports.txt` line: a Lean declaration and the Rust function implementing it (a path from
/// the porting crate's root); `unchecked` for an entry whose result the check cannot compare
/// (dictionary forms returning an unrun monadic value), checked by its own harness instead;
/// `value_only` for an entry returning an `EStateM.Result` whose state holds address-keyed
/// containers, whose check compares only the value or error (spec 025 FR4).
#[derive(Clone, Debug)]
pub struct Port {
    pub lean: String,
    pub rust: String,
    pub unchecked: bool,
    pub value_only: bool,
}

/// The entries of a `ports.txt` (`Lean.Decl.name = rust::path [(unchecked)|(value-only)]`, `#`
/// comments).
pub fn read_ports(text: &str) -> Result<Vec<Port>, String> {
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| {
            let (lean, rust) = l
                .split_once('=')
                .ok_or_else(|| format!("ports.txt: `{l}` is not `Lean.Name = rust::path`"))?;
            let rust = rust.trim();
            let (rust, unchecked) = match rust.strip_suffix("(unchecked)") {
                Some(r) => (r.trim(), true),
                None => (rust, false),
            };
            let (rust, value_only) = match rust.strip_suffix("(value-only)") {
                Some(r) => (r.trim(), true),
                None => (rust, false),
            };
            Ok(Port {
                lean: lean.trim().to_string(),
                rust: rust.to_string(),
                unchecked,
                value_only,
            })
        })
        .collect()
}

/// The C type of an IR type, as `export!` spells it (`O` for an object).
fn c_type(t: &IrType) -> Option<&'static str> {
    super::skeleton::c_type(t).map(|s| if s.contains("lean_object") { "O" } else { s })
}

/// A value's lean-types type (`T`/`&T` positions): type parameters read as `Obj`.
fn object_type(rt: &RustTy) -> String {
    let s = lt(crate::safe_views::sty(rt, &[]));
    // Type parameters (`T0`, ...) are polymorphic values: objects.
    s.split_inclusive(|c: char| !c.is_alphanumeric() && c != '_')
        .map(|w| {
            let word = w.trim_end_matches(|c: char| !c.is_alphanumeric() && c != '_');
            let sep = &w[word.len()..];
            if word
                .strip_prefix('T')
                .is_some_and(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()))
            {
                format!("lean_obj::Obj{sep}")
            } else {
                w.to_string()
            }
        })
        .collect()
}

/// A scalar's `export!` spelling (`bool`, `char`, `u8 as Enum`, `u64`, ...), or `None` for an
/// object.
fn scalar_kind(rt: &RustTy) -> Option<String> {
    match rt {
        RustTy::Bool => Some("bool".into()),
        RustTy::Char => Some("char".into()),
        RustTy::Scalar(s) => Some(s.rust().into()),
        RustTy::Enum { repr, path, .. } => Some(format!("{} as lean_types::{path}", repr.rust())),
        _ => None,
    }
}

/// What [`port_items`] generates for a module.
pub struct PortItems {
    /// The `port` and `global` items of the module's `export!` invocation (empty when every port
    /// names an `@[extern]` declaration: the module is then not swapped).
    pub code: String,
    /// The C symbols those items define, which the original's forwarders leave out.
    pub symbols: Vec<String>,
    /// The `native` items of the `@[extern]` declarations named: entries under the extern's C
    /// symbol, with no original and no check (the declaration has no compiled body).
    pub natives: String,
}

/// The `port` items of `ports` (declarations of `module`), and the C symbols they define.
pub fn port_items(
    tdb: &TypeDb,
    env: &FileEnv,
    st: &mut Local,
    module: &str,
    decls: &[Decl],
    ports: &[Port],
) -> Result<PortItems, String> {
    let by_name: rustc_hash::FxHashMap<String, &Decl> =
        decls.iter().map(|d| (d.name().to_string(), d)).collect();
    let reds = red_args(decls);
    let c_name = |n: &Name| env.export_name(n).unwrap_or_else(|| env.symbol_stem(n));
    let mut code = String::new();
    let mut natives = String::new();
    let mut symbols = Vec::new();
    for p in ports {
        let d = *by_name
            .get(&p.lean)
            .ok_or_else(|| format!("{}: not a compiled declaration of {module}", p.lean))?;
        let native = matches!(d, Decl::Extern { .. });
        // A constant: its value defined in Rust, stored into the C-visible global at init.
        if d.params().is_empty() && matches!(d, Decl::Fdecl { .. }) {
            if d.result_type().is_scalar() {
                return Err(format!(
                    "{}: a scalar constant (export!'s `global` holds objects)",
                    p.lean
                ));
            }
            let sym = c_name(d.name());
            let _ = writeln!(code, "    global {sym} = crate::{};", p.rust);
            symbols.push(sym);
            continue;
        }
        let rec = tdb
            .record(&p.lean)
            .ok_or_else(|| format!("{}: no constant", p.lean))?;
        let ty = slean_term::ExprId(tdb.db.consts()[rec as usize].ty);
        let sig = signature(tdb, st, ty, d.params().len())
            .ok_or_else(|| format!("{}: its type does not unfold to its IR parameters", p.lean))?;
        let arity = d.params().len() as u32;
        let monad = sig.monad.map(|m| tdb.name(m));
        let slots = sig
            .params
            .iter()
            .zip(d.params())
            .filter(|(sp, q)| sp.from_monad && q.ty != IrType::Void)
            .count();
        let handle = IMPORT_HANDLES
            .iter()
            .find(|(m, _, n, _)| monad.as_deref() == Some(*m) && *n == slots);
        // Each IR parameter, in compiled order; `k` counts the handle's slots.
        let mut params = Vec::new();
        let mut k = 0;
        for (i, (sp, q)) in sig.params.iter().zip(d.params()).enumerate() {
            let kind = match &q.ty {
                IrType::Void => "void".to_string(),
                IrType::Erased => "_ O".to_string(),
                _ if sp.from_monad && handle.is_some() => {
                    let role = handle.map_or(b'-', |(_, _, _, roles)| roles.as_bytes()[k]);
                    k += 1;
                    if role == b's' {
                        // A scalar reader's value, passed unboxed.
                        params.push(format!("x{i}: slot scalar u8"));
                        continue;
                    }
                    format!(
                        "slot{}{}",
                        if q.borrow { "" } else { " owned" },
                        // A native entry has no check, so no state cells.
                        match role {
                            _ if native => "",
                            b'c' => " cell",
                            b'r' => " restored",
                            _ => "",
                        }
                    )
                }
                t => {
                    let rt = super::skeleton::fit(tdb.rust_type_in(st, sp.ty, sp.depth, arity), t);
                    match rt {
                        RustTy::Erased => format!(
                            "_ {}",
                            c_type(t).ok_or_else(|| format!("{}: IR type {t:?}", p.lean))?
                        ),
                        _ => match scalar_kind(&rt) {
                            Some(s) => s,
                            None => {
                                let cell =
                                    !native && spine(tdb, st, sp.ty).0.as_deref() == Some("ST.Ref");
                                format!(
                                    "{}{}{}",
                                    if cell { "cell " } else { "" },
                                    if q.borrow { "&" } else { "" },
                                    object_type(&rt)
                                )
                            }
                        },
                    }
                }
            };
            params.push(format!("x{i}: {kind}"));
        }
        let value = |rt: &RustTy| -> Result<String, String> {
            Ok(match rt {
                RustTy::Erased | RustTy::Unit => "()".into(),
                _ => match scalar_kind(rt) {
                    Some(s) => s,
                    None => object_type(rt),
                },
            })
        };
        let ret = match ret_of(tdb, st, &sig, d) {
            Ret::Plain(rt) => value(&rt)?,
            Ret::Eio { value: v, .. } => format!("eio {}", value(&v)?),
        };
        let via = match handle {
            Some((_, h, _, _)) => format!(" via lean_types::monad::{h}<'_>"),
            None => String::new(),
        };
        if native && let Decl::Extern { ext, .. } = d {
            let Some(slean_ir::types::ExternEntry::Standard(_, csym)) =
                slean_ir::jit::c_extern_entry(ext)
            else {
                return Err(format!(
                    "{}: an @[extern] declaration without a standard C symbol",
                    p.lean
                ));
            };
            let _ = writeln!(
                natives,
                "    native fn {csym}({}) -> {ret}{via} = crate::{};",
                params.join(", "),
                p.rust
            );
            continue;
        }
        let sym = c_name(d.name());
        let _ = writeln!(
            code,
            "    port \"{}\" = crate::{}{}{} {{\n        fn {sym}({}) -> {ret}{via};",
            p.lean,
            p.rust,
            if p.unchecked { " unchecked" } else { "" },
            if p.value_only { " value_only" } else { "" },
            params.join(", ")
        );
        symbols.push(sym.clone());
        if by_name.contains_key(&format!("{}._boxed", p.lean)) {
            let _ = writeln!(code, "        boxed {sym}___boxed;");
            symbols.push(format!("{sym}___boxed"));
        }
        let red_name = format!("{}._redArg", p.lean);
        if let Some(red) = reds.iter().find(|r| r.name.to_string() == red_name)
            && let Some(rd) = by_name.get(&red_name)
        {
            let mut items = Vec::new();
            for (k, q) in red.kept.iter().zip(rd.params()) {
                if q.ty == IrType::Void {
                    items.push("void".to_string());
                    continue;
                }
                match k {
                    Some((j, borrowed)) => {
                        items.push(format!("x{j}{}", if *borrowed { " borrowed" } else { "" }))
                    }
                    None => {
                        return Err(format!(
                            "{red_name}: an argument that is not one of the full form's"
                        ));
                    }
                }
            }
            let rsym = c_name(&red.name);
            let rboxed = by_name.contains_key(&format!("{red_name}._boxed"));
            let _ = writeln!(
                code,
                "        red_arg {rsym}({}){};",
                items.join(", "),
                if rboxed {
                    format!(" boxed {rsym}___boxed")
                } else {
                    String::new()
                }
            );
            symbols.push(rsym.clone());
            if rboxed {
                symbols.push(format!("{rsym}___boxed"));
            }
        }
        let _ = writeln!(code, "    }}");
    }
    Ok(PortItems {
        code,
        symbols,
        natives,
    })
}
