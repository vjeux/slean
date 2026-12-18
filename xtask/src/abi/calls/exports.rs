//! The export entries of ported functions (spec 016): for each `ports.txt` line, the
//! `port` item of the module's `lean_obj::export!` invocation, which defines `l_X`, its `___boxed`
//! form, its `_redArg` form and that one's `___boxed`, each calling the Rust function directly (spec
//! 004 FR27: no port switch, no check mode). The Rust function takes the monad handle first (lean-types' `&mut` layers),
//! then the declaration's own parameters, owned or `&` as the IR borrows them, returning `Result`
//! for an `EIO` result.

use super::sig::signature;
use super::skeleton::{IMPORT_HANDLES, Ret, lt, red_args, ret_of, spine};
use crate::abi::types::{RustTy, TypeDb};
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
/// containers, whose check compares only the value or error (spec 023 FR57); `via` the monad whose
/// handle a declaration with no kernel constant (a `_lam_N` and other compiler-made declarations,
/// typed from their IR signature alone) takes for its trailing arguments.
#[derive(Clone, Debug)]
pub struct Port {
    pub lean: String,
    pub rust: String,
    pub unchecked: bool,
    pub value_only: bool,
    pub via: Option<String>,
    /// `(ir)`: the port is written from the declaration's IR (spec 002 FR17's derived pass), so
    /// its glue takes the IR signature, as a compiler-made declaration's does, even where the
    /// declaration has a type (a monadic one's typed glue would want a monad handle).
    pub ir: bool,
    /// A `# pending (reason): entry` line: its glue is generated and type-checked, but it is
    /// neither exported nor swapped in (spec 016).
    pub pending: bool,
}

/// A port's Rust path as the generated exports name it: a path relative to the crate under
/// `crate::abi::`, or a `::`-absolute path (another crate's function, e.g. lean-types' derived
/// instances) as it is.
pub fn rust_path(p: &str) -> String {
    if p.starts_with("::") {
        p.to_string()
    } else {
        format!("crate::{p}")
    }
}

/// spec 016: whether a `ports.txt` line is `M = module`, swapping module `M` whole with no
/// ported function.
pub fn is_module_only(p: &Port) -> bool {
    p.rust == "module" && !p.pending
}

/// The entries of a `ports.txt` (`Lean.Decl.name = rust::path [(via Monad)] [(unchecked)|(value-only)]`,
/// `#` comments), with the pending ones (`# pending (reason): entry`, spec 016).
pub fn read_ports(text: &str) -> Result<Vec<Port>, String> {
    text.lines()
        .map(str::trim)
        .filter_map(|l| {
            if l.is_empty() {
                return None;
            }
            let Some(comment) = l.strip_prefix('#') else {
                return Some((l, false));
            };
            // `# pending: entry` or `# pending (reason): entry`; any other comment is skipped.
            let rest = comment.trim_start().strip_prefix("pending")?;
            let entry = match rest.trim_start().strip_prefix('(') {
                Some(r) => r.split_once("):")?.1,
                None => rest.trim_start().strip_prefix(':')?,
            };
            Some((entry.trim(), true))
        })
        .map(|(l, pending)| {
            // At the last ` = `: a declaration's name may hold `=` (a syntax kind's generated
            // parser, `Lean.Parser.Tactic.Grind.grind_filterGen!=_`), a Rust path never does.
            let (lean, rust) = l
                .rsplit_once(" = ")
                .or_else(|| l.split_once('='))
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
            let (rust, ir) = match rust.strip_suffix("(ir)") {
                Some(r) => (r.trim(), true),
                None => (rust, false),
            };
            let (rust, via) = match rust.strip_suffix(')').and_then(|r| r.rsplit_once("(via ")) {
                Some((r, m)) => (r.trim(), Some(m.trim().to_string())),
                None => (rust, None),
            };
            Ok(Port {
                lean: lean.trim().to_string(),
                rust: rust.to_string(),
                unchecked,
                value_only,
                via,
                ir,
                pending,
            })
        })
        .collect::<Result<Vec<Port>, String>>()
        .and_then(one_per_declaration)
}

/// spec 016: one entry per declaration. A repeated identical entry (as a line-union merge
/// leaves) reads as one, a pending line beside the same entry switched on as the switched-on
/// entry; two entries differing in anything else fail with the declaration's name.
fn one_per_declaration(ports: Vec<Port>) -> Result<Vec<Port>, String> {
    let same_but_pending = |a: &Port, b: &Port| {
        a.rust == b.rust
            && a.unchecked == b.unchecked
            && a.value_only == b.value_only
            && a.via == b.via
            && a.ir == b.ir
    };
    let mut first: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    let mut out: Vec<Port> = Vec::with_capacity(ports.len());
    for p in ports {
        match first.get(&p.lean) {
            Some(&i) if same_but_pending(&out[i], &p) => {
                // The switched-on entry wins over a pending line left beside it.
                if out[i].pending && !p.pending {
                    out[i] = p;
                }
            }
            Some(&i) => {
                return Err(format!(
                    "ports.txt: `{}` has two different entries (`{}` and `{}`)",
                    p.lean, out[i].rust, p.rust
                ));
            }
            None => {
                first.insert(p.lean.clone(), out.len());
                out.push(p);
            }
        }
    }
    Ok(out)
}

/// The C type of an IR type, as `export!` spells it (`O` for an object).
fn c_type(t: &IrType) -> Option<&'static str> {
    super::skeleton::c_type(t).map(|s| if s.contains("lean_object") { "O" } else { s })
}

/// A value's lean-types type (`T`/`&T` positions): type parameters read as `Obj`.
fn object_type(rt: &RustTy) -> String {
    let s = lt(crate::abi::safe_views::sty(rt, &[]));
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
/// Whether a declaration name is a closed term EmitC boxes (`f._closed_3._boxed_const_1`): its last
/// component `_boxed_const_N`.
pub fn is_boxed_const(lean: &str) -> bool {
    lean.rsplit('.').next().is_some_and(|c| {
        c.strip_prefix("_boxed_const_")
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    })
}

pub fn port_items(
    tdb: &TypeDb,
    env: &FileEnv,
    st: &mut Local,
    module: &str,
    decls: &[Decl],
    ports: &[Port],
) -> Result<PortItems, String> {
    // Each declaration under its name as Lean prints it (`Lean.Compiler.«term◾»`) and unescaped
    // (`Lean.Compiler.term◾`, the form the constants' lookup takes, spec 016).
    let by_name: rustc_hash::FxHashMap<String, &Decl> = decls
        .iter()
        .flat_map(|d| {
            [
                (d.name().to_string(), d),
                (d.name().to_string_escaped(false), d),
            ]
        })
        .collect();
    let reds = red_args(decls);
    let c_name = |n: &Name| env.export_name(n).unwrap_or_else(|| env.symbol_stem(n));
    let mut code = String::new();
    let mut natives = String::new();
    let mut symbols = Vec::new();
    // The derived instances' constants first (spec 002 FR17): a hand-written constant of the
    // module may read one while the module initializes.
    let mut ordered: Vec<&Port> = ports.iter().collect();
    ordered.sort_by_key(|p| !p.rust.starts_with("derived::"));
    // `--keep-going`: a port refused before any of its items is written is recorded and skipped
    // (`crate::lean_export::defer`), so that the module's other ports are still checked.
    'ports: for p in ordered {
        let Some(&d) = by_name.get(&p.lean) else {
            // spec 016: a constant for a closed term EmitC boxes (`._boxed_const_N`, in a
            // module's `lean_consts`) is no IR declaration on some Lean versions (v4.37): its global
            // is its name's C symbol.
            if p.rust.contains("lean_consts::") && is_boxed_const(&p.lean) {
                let sym = c_name(&Name::parse_escaped(&p.lean));
                let _ = writeln!(code, "    global {sym} = {};", rust_path(&p.rust));
                symbols.push(sym);
                continue;
            }
            crate::lean_export::defer(format!(
                "{}: not a compiled declaration of {module}",
                p.lean
            ))?;
            continue;
        };
        let native = matches!(d, Decl::Extern { .. });
        // A constant: its value defined in Rust, stored into the C-visible global at init.
        if d.params().is_empty() && matches!(d, Decl::Fdecl { .. }) {
            let sym = c_name(d.name());
            if d.result_type().is_scalar() {
                // spec 016: a scalar constant, stored as its C type.
                let Some(t) = super::skeleton::c_type(d.result_type()) else {
                    crate::lean_export::defer(format!(
                        "{}: a scalar constant of no C type",
                        p.lean
                    ))?;
                    continue;
                };
                let _ = writeln!(code, "    global {sym}: {t} = {};", rust_path(&p.rust));
                symbols.push(sym);
                continue;
            }
            let _ = writeln!(code, "    global {sym} = {};", rust_path(&p.rust));
            symbols.push(sym);
            continue;
        }
        let Some(rec) = tdb.record(&p.lean).filter(|_| !p.ir) else {
            // A compiler-made declaration (`_lam_N`, ...): typed from its IR signature alone.
            if native {
                crate::lean_export::defer(format!(
                    "{}: an @[extern] declaration with no constant",
                    p.lean
                ))?;
                continue;
            }
            let (params, ret, via) =
                match ir_only_signature(&p.lean, d.params(), d.result_type(), p.via.as_deref()) {
                    Ok(s) => s,
                    Err(e) => {
                        crate::lean_export::defer(e)?;
                        continue;
                    }
                };
            let sym = c_name(d.name());
            let _ = writeln!(
                code,
                "    port \"{}\" = {}{}{} {{\n        fn {sym}({}) -> {ret}{via};",
                p.lean,
                rust_path(&p.rust),
                if p.unchecked { " unchecked" } else { "" },
                if p.value_only { " value_only" } else { "" },
                params.join(", ")
            );
            symbols.push(sym.clone());
            if let Some(b) = by_name.get(&format!("{}._boxed", p.lean)) {
                // spec 016: the boxed form is its own declaration, named by its C name
                // (mangled for an `@[export]` declaration's, which has no export name).
                let bsym = c_name(b.name());
                let _ = writeln!(code, "        boxed {bsym};");
                symbols.push(bsym);
            }
            let _ = writeln!(code, "    }}");
            continue;
        };
        if p.via.is_some() {
            crate::lean_export::defer(format!(
                "{}: `(via ...)` is for declarations with no constant; this one has a type",
                p.lean
            ))?;
            continue;
        }
        let ty = slean_term::ExprId(tdb.db.consts()[rec as usize].ty);
        let Some(sig) = signature(tdb, st, ty, d.params().len()) else {
            crate::lean_export::defer(format!(
                "{}: its type does not unfold to its IR parameters",
                p.lean
            ))?;
            continue;
        };
        let arity = d.params().len() as u32;
        let monad = sig.monad_name(tdb);
        let slots = sig
            .params
            .iter()
            .zip(d.params())
            .filter(|(sp, q)| sp.from_monad && q.ty != IrType::Void)
            .count();
        // A value-state monad (`MacroM`, spec 016) has no export glue yet: its arguments stay
        // raw, as before it had a handle.
        let handle = IMPORT_HANDLES.iter().find(|(m, _, n, roles)| {
            monad.as_deref() == Some(*m) && *n == slots && !roles.contains('v')
        });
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
                        RustTy::Erased => match c_type(t) {
                            Some(c) => format!("_ {c}"),
                            None => {
                                crate::lean_export::defer(format!("{}: IR type {t:?}", p.lean))?;
                                continue 'ports;
                            }
                        },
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
                crate::lean_export::defer(format!(
                    "{}: an @[extern] declaration without a standard C symbol",
                    p.lean
                ))?;
                continue;
            };
            // spec 016: the boxed form compiled code has for every `@[extern]` declaration
            // with parameters (`ExplicitBoxing.requiresBoxedVersion`), built in Rust over the
            // native (so over a `static inline` lean.h function too, which has no C symbol).
            let boxed = if d.params().is_empty() {
                String::new()
            } else {
                let bsym = format!("{}___boxed", d.name().mangle("l_"));
                symbols.push(bsym.clone());
                format!(" boxed {bsym}")
            };
            let _ = writeln!(
                natives,
                "    native fn {csym}({}) -> {ret}{via} = {}{boxed};",
                params.join(", "),
                rust_path(&p.rust)
            );
            continue;
        }
        let sym = c_name(d.name());
        let _ = writeln!(
            code,
            "    port \"{}\" = {}{}{} {{\n        fn {sym}({}) -> {ret}{via};",
            p.lean,
            rust_path(&p.rust),
            if p.unchecked { " unchecked" } else { "" },
            if p.value_only { " value_only" } else { "" },
            params.join(", ")
        );
        symbols.push(sym.clone());
        if let Some(b) = by_name.get(&format!("{}._boxed", p.lean)) {
            // spec 016: the boxed form is its own declaration, named by its C name (mangled
            // for an `@[export]` declaration's, which has no export name).
            let bsym = c_name(b.name());
            let _ = writeln!(code, "        boxed {bsym};");
            symbols.push(bsym);
        }
        let red_name = format!("{}._redArg", p.lean);
        // A `_redArg` form the crate ports itself (a ports.txt line naming `X._redArg`) is that
        // port's entry, not a `red_arg` of `X`'s (spec 016).
        if let Some(red) = reds.iter().find(|r| r.name.to_string() == red_name)
            && let Some(rd) = by_name.get(&red_name)
            && !ports.iter().any(|q| q.lean == red_name)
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

/// The `export!` parameters, result and handle clause of a declaration with no kernel constant (a
/// `_lam_N` and other compiler-made declarations), from its IR signature alone: objects as
/// `lean_obj::Obj` (`&` where the IR borrows them), scalars unboxed, erased arguments dropped; with
/// `via` a monad of [`IMPORT_HANDLES`], its trailing non-void arguments are the handle's slots and
/// the result is `EIO`'s.
pub fn ir_only_signature(
    lean: &str,
    params: &[slean_ir::types::Param],
    result: &IrType,
    via: Option<&str>,
) -> Result<(Vec<String>, String, String), String> {
    let handle = match via {
        Some(m) => Some(
            IMPORT_HANDLES
                .iter()
                .find(|(name, .., roles)| *name == m && !roles.contains('v'))
                .ok_or_else(|| {
                    format!("{lean}: (via {m}) names no monad handle with export glue")
                })?,
        ),
        None => None,
    };
    // The handle's slots: the last non-void parameters, with their roles in compiled order.
    let mut role_of = vec![None; params.len()];
    if let Some((m, _, n, roles)) = handle {
        let mut left = *n;
        for (i, q) in params.iter().enumerate().rev() {
            if left == 0 {
                break;
            }
            if q.ty != IrType::Void {
                left -= 1;
                role_of[i] = Some(roles.as_bytes()[left]);
            }
        }
        if left > 0 {
            return Err(format!("{lean}: fewer arguments than {m}'s {n} slots"));
        }
    }
    let mut out = Vec::new();
    for (i, q) in params.iter().enumerate() {
        let kind = match (&q.ty, role_of[i]) {
            (IrType::Void, _) => "void".to_string(),
            (_, Some(b's')) => "slot scalar u8".to_string(),
            (_, Some(role)) => format!(
                "slot{}{}",
                if q.borrow { "" } else { " owned" },
                match role {
                    b'c' => " cell",
                    b'r' => " restored",
                    _ => "",
                }
            ),
            (IrType::Erased, None) => "_ O".to_string(),
            (t, None) if t.is_scalar() => c_type(t)
                .ok_or_else(|| format!("{lean}: IR type {t:?}"))?
                .to_string(),
            (_, None) => format!("{}lean_obj::Obj", if q.borrow { "&" } else { "" }),
        };
        out.push(format!("x{i}: {kind}"));
    }
    Ok(match handle {
        Some((_, h, _, _)) => (
            out,
            "eio lean_obj::Obj".to_string(),
            format!(" via lean_types::monad::{h}<'_>"),
        ),
        None => {
            let value = if result.is_scalar() {
                c_type(result)
                    .ok_or_else(|| format!("{lean}: IR result type {result:?}"))?
                    .to_string()
            } else {
                "lean_obj::Obj".to_string()
            };
            (out, value, String::new())
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_ir::types::Param;

    /// spec 016: a closed term EmitC boxes is named `…._boxed_const_N`.
    #[test]
    fn boxed_constants_are_recognized() {
        assert!(super::is_boxed_const(
            "Lean.Compiler.LCNF.Simp.ConstantFold.arithmeticFolders._closed_97._boxed_const_1"
        ));
        assert!(super::is_boxed_const(
            "_private.Lake.CLI.Check.0.Lake.Check.cannotRun._boxed_const_1"
        ));
        assert!(!super::is_boxed_const("Lean.Parser.Term.doReturn"));
        assert!(!super::is_boxed_const("A._boxed_const_"));
    }

    fn param(i: u32, borrow: bool, ty: IrType) -> Param {
        Param { x: i, borrow, ty }
    }

    /// spec 016: a repeated identical entry (as a line-union merge leaves) reads as one
    /// entry, a pending line beside its switched-on entry as the switched-on one; a different
    /// entry for the same declaration fails, naming it.
    #[test]
    fn ports_entries_are_one_per_declaration() {
        let repeated = "A.f = m::f\nA.g = m::g\nA.f = m::f\n";
        let ports = read_ports(repeated).expect("a repeat of the same entry");
        let names: Vec<&str> = ports.iter().map(|p| p.lean.as_str()).collect();
        assert_eq!(names, ["A.f", "A.g"]);
        let switched_on = "# pending (startup): A.f = m::f\nA.f = m::f\n";
        let ports = read_ports(switched_on).expect("a pending line beside its switched-on entry");
        assert_eq!(ports.len(), 1);
        assert!(!ports[0].pending);
        let different = "A.f = m::f\nA.f = m::f2\n";
        let err = read_ports(different).expect_err("two different entries for A.f");
        assert!(err.contains("`A.f`"), "{err}");
        let pending_elsewhere = "# pending: A.f = m::f\nA.f = m::g\n";
        assert!(read_ports(pending_elsewhere).is_err());
    }

    /// spec 016: a `(via Monad)` suffix parses before the check flags.
    #[test]
    fn ports_via_suffix() {
        let ps = read_ports(
            "A.b._lam_0 = m::run (via Lean.Elab.Command.CommandElabM)\nA.c = m::c (via Lean.Core.CoreM) (unchecked)\nA.d = m::d\n",
        )
        .unwrap();
        assert_eq!(ps[0].rust, "m::run");
        assert_eq!(ps[0].via.as_deref(), Some("Lean.Elab.Command.CommandElabM"));
        assert_eq!(ps[1].rust, "m::c");
        assert!(ps[1].unchecked);
        assert_eq!(ps[1].via.as_deref(), Some("Lean.Core.CoreM"));
        assert_eq!(ps[2].via, None);
    }

    /// spec 002 FR17: an `(ir)` suffix (a port the derived pass wrote from the IR) parses beside
    /// the others and sets `ir`; its glue takes the IR signature.
    #[test]
    fn ports_ir_suffix() {
        let ps = read_ports(
            "A.b = derived::b (ir)\n# pending (derived): A.c = derived::c (ir)\nA.d = m::d\n",
        )
        .unwrap();
        assert_eq!(ps[0].rust, "derived::b");
        assert!(ps[0].ir && !ps[0].pending);
        assert_eq!(ps[1].rust, "derived::c");
        assert!(ps[1].ir && ps[1].pending);
        assert!(!ps[2].ir);
        let differing = "A.b = derived::b (ir)\nA.b = derived::b\n";
        assert!(read_ports(differing).is_err());
    }

    /// spec 016: a lambda's entry is typed from its IR signature: captured and explicit
    /// arguments as objects or scalars, the trailing context and state reference as the
    /// `CommandElabM` handle's slots, the world dropped.
    #[test]
    fn ir_only_lambda_signature() {
        let params = [
            param(0, false, IrType::Object),
            param(1, true, IrType::TObject),
            param(2, false, IrType::UInt8),
            param(3, true, IrType::Object),
            param(4, true, IrType::Object),
            param(5, false, IrType::Void),
        ];
        let (ps, ret, via) = ir_only_signature(
            "A.run._lam_0",
            &params,
            &IrType::Object,
            Some("Lean.Elab.Command.CommandElabM"),
        )
        .unwrap();
        assert_eq!(
            ps,
            [
                "x0: lean_obj::Obj",
                "x1: &lean_obj::Obj",
                "x2: u8",
                "x3: slot",
                "x4: slot cell",
                "x5: void"
            ]
        );
        assert_eq!(ret, "eio lean_obj::Obj");
        assert_eq!(via, " via lean_types::monad::CommandM<'_>");
        // No monad: a pure lambda returning a scalar.
        let (ps, ret, via) =
            ir_only_signature("A.f._lam_1", &params[..3], &IrType::UInt8, None).unwrap();
        assert_eq!(ps.len(), 3);
        assert_eq!(ret, "u8");
        assert_eq!(via, "");
        // Too few arguments for the handle.
        assert!(
            ir_only_signature(
                "A.g._lam_2",
                &params[..1],
                &IrType::Object,
                Some("Lean.Meta.MetaM")
            )
            .is_err()
        );
    }

    /// spec 016: `# pending` entries are read as pending ports (a reason may hold colons);
    /// other comments are skipped.
    #[test]
    fn pending_entries_are_read_as_pending_ports() {
        let text = "A.f = crate::f\n\
                    # a comment = not an entry\n\
                    # pending (net loss: core/simp, Dec 9): B.g = crate::g (unchecked)\n\
                    # pending: C.h = crate::h\n";
        let ports = super::read_ports(text).unwrap();
        let got: Vec<(&str, &str, bool, bool)> = ports
            .iter()
            .map(|p| (p.lean.as_str(), p.rust.as_str(), p.pending, p.unchecked))
            .collect();
        assert_eq!(
            got,
            vec![
                ("A.f", "crate::f", false, false),
                ("B.g", "crate::g", true, true),
                ("C.h", "crate::h", true, false),
            ]
        );
    }

    /// spec 016: an entry splits at its last ` = `, so a declaration whose name holds `=`
    /// (the parsers `syntax` generates for `grind_filter`'s comparisons) is read whole.
    #[test]
    fn a_name_holding_an_equals_sign_is_read_whole() {
        let text = "A.gen!=_ = crate::a\n\
                    # pending (gate): A.gen<=_ = crate::b\n";
        let ports = super::read_ports(text).unwrap();
        let got: Vec<(&str, &str)> = ports
            .iter()
            .map(|p| (p.lean.as_str(), p.rust.as_str()))
            .collect();
        assert_eq!(
            got,
            vec![("A.gen!=_", "crate::a"), ("A.gen<=_", "crate::b")]
        );
    }

    /// spec 016: a port path is relative to the crate unless it starts with `::`.
    #[test]
    fn rust_paths_are_crate_relative_or_absolute() {
        assert_eq!(
            super::rust_path("lcnf::to_lcnf::visit"),
            "crate::lcnf::to_lcnf::visit"
        );
        assert_eq!(
            super::rust_path("::lean_types::lean::derived::inst_to_json"),
            "::lean_types::lean::derived::inst_to_json"
        );
    }

    /// spec 016: `M = module` is a module-only line; a function port is not.
    #[test]
    fn module_lines_are_module_only() {
        let ports = super::read_ports("Lean = module\nLean.f = a::f\n").expect("the lines parse");
        assert_eq!(
            ports.iter().map(super::is_module_only).collect::<Vec<_>>(),
            [true, false]
        );
    }
}
