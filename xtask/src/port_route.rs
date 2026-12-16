//! `cargo xtask port-drift --lean-version V --crate C --route` (spec 036 FR2, FR4): the ports
//! held on V (`ports-compat.txt`) whose Rust function Rust code still calls (`--callers`) delegate
//! to their compiled originals there. Holding a port drops its export, so Lean's callers run the
//! original, but a Rust caller still ran the base version's port on V's data; with a route, the
//! port's own function calls the original first thing on V (a line at the top of its body,
//! `slean_version::if_4_V! { … }`), through an `import!` of the original with the port's own
//! signature in a block at the end of its file (`// ---- port-drift --route v4.V … ----`).
//!
//! A route needs the original's ABI on V to be the base version's (same parameters, borrow marks
//! and result, read from both toolchains' `.ir` files): the port's Rust signature is then the
//! original's. The C argument order (values, erased arguments, the monad's slots) comes from the
//! base's export glue, or from the IR for a port without an export (a private helper). A port
//! whose ABI changed, or defined in an inline module, is listed instead.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};

/// A held port that Rust code still calls: its crate, declaration and Rust path (`core::add`).
pub(crate) struct Held {
    pub(crate) krate: String,
    pub(crate) lean: String,
    pub(crate) rust: String,
}

/// A parameter of a port's C entry.
#[derive(Clone, Debug, PartialEq)]
enum CParam {
    /// A Lean value; from the glue, with the Rust type it passes it as (`&T` when borrowed).
    Value(Option<String>),
    /// An erased argument (`box(0)`), or the `IO` world token after the slots.
    Void,
    /// A slot of the monad handle.
    Slot,
}

/// A port's C entry: its symbol and parameters.
#[derive(Clone, Debug)]
struct Entry {
    csym: String,
    params: Vec<CParam>,
    /// The monad handle type the glue names (`lean_types::monad::GoalM<'_>`).
    via: Option<String>,
}

/// Splits `s` at the commas outside `<>`, `()` and `[]`.
fn split_top(s: &str) -> Vec<String> {
    let (mut out, mut cur, mut depth) = (Vec::new(), String::new(), 0i32);
    for c in s.chars() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                out.push(cur.trim().to_owned());
                cur.clear();
                continue;
            }
            _ => {}
        }
        cur.push(c);
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_owned());
    }
    out
}

/// Parses an export glue `fn` line: `fn SYM(x0: T, x1: slot, …) -> eio R via M;`.
fn parse_fn_line(line: &str) -> Option<Entry> {
    let rest = line.trim().strip_prefix("fn ")?;
    let (csym, rest) = rest.split_once('(')?;
    // The parameter list ends at the `)` that closes the first `(`.
    let (mut depth, mut end) = (1i32, None);
    for (i, c) in rest.char_indices() {
        match c {
            '(' | '<' => depth += 1,
            ')' | '>' => {
                depth -= 1;
                if depth == 0 && c == ')' {
                    end = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let end = end?;
    let params = split_top(&rest[..end])
        .into_iter()
        .map(|p| {
            let ty = p.split_once(':').map_or("", |(_, t)| t).trim();
            if ty == "void" {
                CParam::Void
            } else if ty == "slot" || ty.starts_with("slot ") {
                CParam::Slot
            } else {
                CParam::Value(Some(ty.to_owned()))
            }
        })
        .collect();
    let tail = rest[end + 1..].trim().trim_end_matches(';').trim();
    let tail = tail.strip_prefix("->")?.trim();
    let (_ret, via) = match tail.split_once(" via ") {
        Some((r, v)) => (r.trim(), Some(v.trim().to_owned())),
        None => (tail, None),
    };
    Some(Entry {
        csym: csym.trim().to_owned(),
        params,
        via,
    })
}

/// The export glue's ports: declaration → its (first) C entry.
fn glue_entries(text: &str) -> HashMap<String, Entry> {
    let mut out = HashMap::new();
    let mut current: Option<String> = None;
    for line in text.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("port \"")
            && let Some((lean, _)) = rest.split_once('"')
        {
            current = Some(lean.to_owned());
            continue;
        }
        if let Some(lean) = current.take() {
            if let Some(e) = parse_fn_line(t) {
                out.insert(lean, e);
            } else {
                current = Some(lean);
            }
        }
        if t == "}" {
            current = None;
        }
    }
    out
}

/// The slots of each monad handle type, by its last path segment (`GoalM` → 10), as the glue's
/// entries pass them.
fn monad_slots(entries: &HashMap<String, Entry>) -> HashMap<String, usize> {
    let mut out = HashMap::new();
    for e in entries.values() {
        if let Some(via) = &e.via {
            let base = via.split('<').next().unwrap_or(via);
            let name = base.rsplit("::").next().unwrap_or(base).to_owned();
            let n = e.params.iter().filter(|p| **p == CParam::Slot).count();
            out.entry(name).or_insert(n);
        }
    }
    out
}

/// A declaration's IR: its printable ABI (`port_sigs::signature`), C symbol and parameter types.
#[derive(Clone, Debug)]
struct IrSig {
    sig: String,
    csym: String,
    params: Vec<slean_ir::types::IrType>,
}

/// The IR of `names` in the toolchain at `sysroot`.
fn ir_signatures(
    sysroot: &Path,
    names: &BTreeSet<String>,
) -> Result<HashMap<String, IrSig>, String> {
    let lib = sysroot.join("lib").join("lean");
    let found = crate::port_sigs::for_each_ir(&lib, 16, |decls| {
        decls
            .iter()
            .filter(|d| names.contains(&d.name().to_string()))
            .map(|d| {
                (
                    d.name().to_string(),
                    IrSig {
                        sig: crate::port_sigs::signature(d),
                        csym: crate::port_sigs::c_symbol(d),
                        params: d.params().iter().map(|p| p.ty.clone()).collect(),
                    },
                )
            })
            .collect::<Vec<_>>()
    })?;
    Ok(found.into_iter().flatten().collect())
}

/// The C entry of a port without an export (a private helper) from its IR: the values (erased
/// ones `_`), then the slots of `monad` (its Rust handle type's name) and the world token.
fn entry_from_ir(
    ir: &IrSig,
    monad: Option<&str>,
    slots: &HashMap<String, usize>,
) -> Result<Entry, String> {
    use slean_ir::types::IrType;
    let (n, world) = match monad {
        Some(m) => (
            *slots
                .get(m)
                .ok_or_else(|| format!("no glue entry of monad `{m}` tells its slots"))?,
            1,
        ),
        None => (0, 0),
    };
    let total = ir.params.len();
    if total < n + world {
        return Err(format!(
            "its IR has {total} parameters, fewer than {m}'s slots",
            m = monad.unwrap_or("")
        ));
    }
    if world == 1 && ir.params.last() != Some(&IrType::Void) {
        return Err("its IR's last parameter is no world token".into());
    }
    let values = total - n - world;
    let mut params: Vec<CParam> = ir.params[..values]
        .iter()
        .map(|t| match t {
            IrType::Erased | IrType::Void => CParam::Void,
            // A scalar the port may take as an enum (`#[repr(u8)]`): passed as the scalar.
            IrType::UInt8 => CParam::Value(Some("u8".into())),
            IrType::UInt16 => CParam::Value(Some("u16".into())),
            IrType::UInt32 => CParam::Value(Some("u32".into())),
            IrType::UInt64 => CParam::Value(Some("u64".into())),
            IrType::USize => CParam::Value(Some("usize".into())),
            IrType::Float => CParam::Value(Some("f64".into())),
            IrType::Float32 => CParam::Value(Some("f32".into())),
            _ => CParam::Value(None),
        })
        .collect();
    params.extend(std::iter::repeat_n(CParam::Slot, n));
    if world == 1 {
        params.push(CParam::Void);
    }
    Ok(Entry {
        csym: ir.csym.clone(),
        params,
        via: monad.map(str::to_owned),
    })
}

/// A Rust function found in a crate's sources.
struct RustFn {
    file: PathBuf,
    /// Its parameters' names and types (the monad handle first when it has one).
    params: Vec<(String, String)>,
    /// Its result type as written.
    ret: String,
    /// The line of its body's `{`.
    body_line: usize,
}

/// Whether a `slean_version` gate macro (`if_lt_4_N!`, `if_ge_4_N!`, `if_4_N!`) compiles its items
/// on `minor`: `None` for any other macro.
fn gate_active(name: &str, minor: usize) -> Option<bool> {
    let num = |s: &str| s.strip_prefix("4_").and_then(|n| n.parse::<usize>().ok());
    if let Some(n) = name.strip_prefix("if_lt_").and_then(num) {
        Some(minor < n)
    } else if let Some(n) = name.strip_prefix("if_ge_").and_then(num) {
        Some(minor >= n)
    } else {
        name.strip_prefix("if_").and_then(num).map(|n| minor == n)
    }
}

/// Finds `name` at the top of `items` (the ones `minor` compiles: inside the `slean_version`
/// gates active on it).
fn find_fn(items: &[syn::Item], name: &str, minor: usize) -> Option<syn::ItemFn> {
    for i in items {
        match i {
            syn::Item::Fn(f) if f.sig.ident == name => return Some(f.clone()),
            syn::Item::Macro(mac) => {
                let gate = mac.mac.path.segments.last().map(|s| s.ident.to_string());
                if gate.as_deref().and_then(|g| gate_active(g, minor)) == Some(true)
                    && let Ok(inner) = syn::parse2::<syn::File>(mac.mac.tokens.clone())
                    && let Some(f) = find_fn(&inner.items, name, minor)
                {
                    return Some(f);
                }
            }
            _ => {}
        }
    }
    None
}

/// The Rust function at `rust` (`a::b::f`) in crate directory `dir`, at the top of `src/a/b.rs` (or
/// `src/a/b/mod.rs`): its route's import goes at the end of that file, in its scope.
fn locate(dir: &Path, rust: &str, minor: usize) -> Result<RustFn, String> {
    let segs: Vec<&str> = rust.split("::").collect();
    let (name, mods) = segs.split_last().ok_or("empty path")?;
    let rel: PathBuf = mods.iter().collect();
    let candidates = if mods.is_empty() {
        vec![dir.join("src/lib.rs")]
    } else {
        vec![
            dir.join("src").join(&rel).with_extension("rs"),
            dir.join("src").join(&rel).join("mod.rs"),
        ]
    };
    for file in candidates {
        let Ok(text) = std::fs::read_to_string(&file) else {
            continue;
        };
        let ast = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
        let Some(f) = find_fn(&ast.items, name, minor) else {
            continue;
        };
        if !f
            .sig
            .generics
            .params
            .iter()
            .all(|p| matches!(p, syn::GenericParam::Lifetime(_)))
        {
            return Err(format!("{rust}: a generic function"));
        }
        let mut params = Vec::new();
        for input in &f.sig.inputs {
            let syn::FnArg::Typed(pt) = input else {
                return Err(format!("{rust}: a method"));
            };
            let syn::Pat::Ident(pi) = &*pt.pat else {
                return Err(format!("{rust}: a parameter that is a pattern"));
            };
            let ty = &pt.ty;
            params.push((pi.ident.to_string(), quote::quote!(#ty).to_string()));
        }
        let ret = match &f.sig.output {
            syn::ReturnType::Default => String::new(),
            syn::ReturnType::Type(_, t) => quote::quote!(#t).to_string(),
        };
        return Ok(RustFn {
            file,
            params,
            ret,
            body_line: f.block.brace_token.span.open().start().line,
        });
    }
    Err(format!(
        "{rust}: not at the top of its module's file (an inline module, or no such function)"
    ))
}

/// Whether a type is a reference: what the glue's types and the port's own spellings share for
/// sure (the names may differ by an alias, `LOption` for `lean_types::Option`).
fn is_ref(t: &str) -> bool {
    t.trim_start().starts_with('&')
}

/// The monad handle type's name of a parameter type `& mut GoalM < '_ >` (`GoalM`).
fn monad_name(ty: &str) -> Option<String> {
    let t = ty.replace(' ', "");
    let t = t.strip_prefix("&mut")?;
    let base = t.split('<').next().unwrap_or(t);
    Some(base.rsplit("::").next().unwrap_or(base).to_owned())
}

/// A route: the `import!` item of the original (with the port's own signature) and the line
/// calling it from the port.
struct Route {
    item: String,
    file: PathBuf,
    body_line: usize,
    call: String,
}

/// The name of a route's import for version `minor`.
fn import_name(minor: usize, f: &str) -> String {
    format!("held_4_{minor}_{f}")
}

fn route_for(h: &Held, e: &Entry, f: &RustFn, minor: usize) -> Result<Route, String> {
    let fname = h.rust.rsplit("::").next().unwrap_or(&h.rust);
    let name = import_name(minor, fname);
    let mut rust_params = f.params.iter();
    let mut decl: Vec<String> = Vec::new();
    let mut call: Vec<String> = Vec::new();
    let has_monad = e.params.contains(&CParam::Slot);
    if has_monad {
        let (m, mty) = rust_params
            .next()
            .ok_or_else(|| format!("{}: no monad handle parameter", h.rust))?;
        if monad_name(mty).is_none() {
            return Err(format!(
                "{}: its first parameter `{m}: {mty}` is no monad handle",
                h.rust
            ));
        }
        decl.push(format!("{m}: {mty}"));
        call.push(m.clone());
    }
    // The C argument list: values by name, `_` for an erased argument, `m..N` for the monad's
    // slots (the world token after them is implicit).
    let mut c_args: Vec<String> = Vec::new();
    let mut slots = 0usize;
    let last_value = e.params.iter().rposition(|p| matches!(p, CParam::Value(_)));
    for (i, p) in e.params.iter().enumerate() {
        match p {
            CParam::Value(glue_ty) => {
                let (n, rty) = rust_params.next().ok_or_else(|| {
                    format!(
                        "{}: fewer Rust parameters than its C entry's values",
                        h.rust
                    )
                })?;
                if let Some(ty) = glue_ty
                    && (ty.starts_with('_') || is_ref(ty) != is_ref(rty))
                {
                    return Err(format!(
                        "{}: parameter `{n}` is `{rty}` in Rust, `{ty}` in the glue",
                        h.rust
                    ));
                }
                // A scalar passed as an enum the port takes (`u8 as CnstrKind`): the import takes the
                // scalar, the call casts.
                let scalar = glue_ty.as_deref().and_then(|ty| {
                    let c = ty.split(" as ").next().unwrap_or(ty).trim();
                    let prim = ["u8", "u16", "u32", "u64", "usize", "f32", "f64"].contains(&c);
                    let rust_prim = [
                        "bool", "u8", "u16", "u32", "u64", "usize", "f32", "f64", "char",
                    ]
                    .contains(&rty.replace(' ', "").as_str());
                    (prim && !rust_prim).then(|| c.to_owned())
                });
                match scalar {
                    Some(c) => {
                        decl.push(format!("{n}: {c}"));
                        call.push(format!("{n} as {c}"));
                    }
                    None => {
                        decl.push(format!("{n}: {rty}"));
                        call.push(n.clone());
                    }
                }
                c_args.push(n.clone());
            }
            CParam::Void if last_value.is_some_and(|l| i < l) => c_args.push("_".into()),
            CParam::Void => {}
            CParam::Slot => slots += 1,
        }
    }
    if rust_params.next().is_some() {
        return Err(format!(
            "{}: more Rust parameters than its C entry's values",
            h.rust
        ));
    }
    if has_monad {
        c_args.push(format!("{}..{slots}", call[0]));
    }
    let (ret, conv) = if let Some(err) = unit_result_error(&f.ret) {
        // `()` is no boxed value: the import returns the unit object, the call drops it.
        (
            format!("core::result::Result<lean_obj::Obj, {err}>"),
            ".map(drop)",
        )
    } else if f.ret.is_empty() {
        return Err(format!("{}: returns nothing", h.rust));
    } else {
        (f.ret.clone(), "")
    };
    let item = format!(
        "        /// `{}` on v4.{minor}: its compiled original.\n        fn {name}({}) -> {ret} = \"{}\"({});\n",
        h.lean,
        decl.join(", "),
        e.csym,
        c_args.join(", ")
    );
    let call = format!(
        "slean_version::if_4_{minor}! {{ if true {{ return {name}({}){conv}; }} }} {}",
        call.join(", "),
        route_comment(minor)
    );
    Ok(Route {
        item,
        file: f.file.clone(),
        body_line: f.body_line,
        call,
    })
}

/// The comment ending a route line: what `write_routes` finds again to replace or remove it.
fn route_comment(minor: usize) -> String {
    format!("// port-drift --route: held on v4.{minor} (ports-compat.txt)")
}

/// The markers of a file's block of route imports.
fn block_markers(minor: usize) -> (String, String) {
    (
        format!(
            "// ---- port-drift --route v4.{minor}: the compiled originals of this file's ports held there ----"
        ),
        format!("// ---- end of port-drift --route v4.{minor} ----"),
    )
}

/// Writes the routes of `held` (the ports held on `target` that Rust code calls) for each crate:
/// a route line at the top of each port's body and the imports at the end of its file, replacing
/// the version's earlier ones (a port held no more loses its route). Prints the ports it could
/// not route, and why.
pub(crate) fn write_routes(
    root: &Path,
    base: slean_version::LeanMinor,
    target: slean_version::LeanMinor,
    held: &[Held],
) -> Result<(), String> {
    let minor = target.minor();
    let names: BTreeSet<String> = held.iter().map(|h| h.lean.clone()).collect();
    let (base_root, target_root) = (
        crate::abi_gen::resolve_sysroot(base, true)?,
        crate::abi_gen::resolve_sysroot(target, true)?,
    );
    let (bs, ts) = rayon::join(
        || ir_signatures(&base_root, &names),
        || ir_signatures(&target_root, &names),
    );
    let (bs, ts) = (bs?, ts?);
    let mut by_crate: BTreeMap<&str, Vec<&Held>> = BTreeMap::new();
    for h in held {
        by_crate.entry(h.krate.as_str()).or_default().push(h);
    }
    let mut unrouted = 0usize;
    for (krate, hs) in by_crate {
        let dir = root.join("crates").join(krate);
        let glue = std::fs::read_to_string(dir.join("src/gen/exports.rs"))
            .map_err(|e| format!("{krate}: src/gen/exports.rs: {e}"))?;
        let entries = glue_entries(&glue);
        let slots = monad_slots(&entries);
        let mut routes: Vec<Route> = Vec::new();
        for h in hs {
            let r = (|| -> Result<Route, String> {
                let (Some(b), Some(t)) = (bs.get(&h.lean), ts.get(&h.lean)) else {
                    return Err(format!("no IR on v4.{minor} or the base"));
                };
                if b.sig != t.sig || b.csym != t.csym {
                    return Err(format!(
                        "its ABI changed: {} {} on the base, {} {} on v4.{minor}",
                        b.csym, b.sig, t.csym, t.sig
                    ));
                }
                let f = locate(&dir, &h.rust, minor)?;
                let e = match entries.get(&h.lean) {
                    // An argument the port does not take (`_ O`) is erased there when the IR says so
                    // (`box(0)` for the original too); otherwise the original needs a value the port has not.
                    Some(e) => {
                        let mut e = e.clone();
                        for (i, p) in e.params.iter_mut().enumerate() {
                            if let CParam::Value(Some(ty)) = p
                                && ty.starts_with('_')
                                && t.params.get(i) == Some(&slean_ir::types::IrType::Erased)
                            {
                                *p = CParam::Void;
                            }
                        }
                        e
                    }
                    None => {
                        let monad = f.params.first().and_then(|(_, t)| monad_name(t));
                        entry_from_ir(t, monad.as_deref(), &slots)?
                    }
                };
                route_for(h, &e, &f, minor)
            })();
            match r {
                Ok(r) => routes.push(r),
                Err(e) => {
                    unrouted += 1;
                    println!("  not routed: `{}` = {}: {e}", h.lean, h.rust);
                }
            }
        }
        write_files(&dir, minor, &routes)?;
        println!(
            "{krate}: {} route(s) on v4.{minor} (a line at the top of each port, its import at the end of its file)",
            routes.len()
        );
    }
    println!("port-drift --route: {unrouted} held port(s) with Rust callers left unrouted");
    Ok(())
}

/// Each port's route line as the first line of its body and its file's block of imports; the
/// version's other route lines and blocks go.
fn write_files(dir: &Path, minor: usize, routes: &[Route]) -> Result<(), String> {
    let comment = route_comment(minor);
    let (begin, end) = block_markers(minor);
    let mut by_file: BTreeMap<&Path, Vec<&Route>> = BTreeMap::new();
    for r in routes {
        by_file.entry(r.file.as_path()).or_default().push(r);
    }
    // Every source file with an earlier route of this version, routed or not now.
    let mut files: BTreeSet<PathBuf> = by_file.keys().map(|p| p.to_path_buf()).collect();
    let mut all = Vec::new();
    crate::util::walk(&dir.join("src"), &mut all);
    for f in all {
        if f.extension().is_some_and(|e| e == "rs")
            && std::fs::read_to_string(&f).is_ok_and(|t| t.contains(&comment) || t.contains(&begin))
        {
            files.insert(f);
        }
    }
    for file in files {
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        let mine = by_file.get(file.as_path()).cloned().unwrap_or_default();
        let wanted: BTreeMap<usize, &str> = mine
            .iter()
            .map(|r| (r.body_line, r.call.as_str()))
            .collect();
        let mut out = String::with_capacity(text.len());
        let mut inside = false;
        for (i, line) in text.lines().enumerate() {
            if line == begin {
                inside = true;
                continue;
            }
            if inside {
                if line == end {
                    inside = false;
                }
                continue;
            }
            if line.trim_end().ends_with(&comment) {
                continue;
            }
            out.push_str(line);
            out.push('\n');
            if let Some(call) = wanted.get(&(i + 1)) {
                let indent: String = line.chars().take_while(|c| c.is_whitespace()).collect();
                out.push_str(&format!("{indent}    {call}\n"));
            }
        }
        if !mine.is_empty() {
            let mut items: Vec<&str> = mine.iter().map(|r| r.item.as_str()).collect();
            items.sort();
            while out.ends_with("\n\n") {
                out.pop();
            }
            out.push_str(&format!(
                "\n{begin}\nslean_version::if_4_{minor}! {{\n    lean_obj::import! {{\n{}    }}\n}}\n{end}\n",
                items.concat()
            ));
        } else {
            while out.ends_with("\n\n") {
                out.pop();
            }
        }
        if out != text {
            std::fs::write(&file, out).map_err(|e| format!("{}: {e}", file.display()))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn add_fn() -> RustFn {
        RustFn {
            file: PathBuf::from("src/core.rs"),
            params: vec![
                ("g".into(), "& mut GoalM < '_ >".into()),
                ("fact".into(), "Expr".into()),
                ("proof".into(), "Expr".into()),
                ("generation".into(), "Nat".into()),
            ],
            ret: "Res < () >".into(),
            body_line: 10,
        }
    }

    fn add_held() -> Held {
        Held {
            krate: "slean-grind".into(),
            lean: "Lean.Meta.Grind.add".into(),
            rust: "core::add".into(),
        }
    }

    /// spec 036 FR4: a port's route imports its original with the port's own signature (the monad
    /// handle first, its slots as `g..N`, the world token implicit) and calls it from the port.
    #[test]
    fn a_held_port_s_route_calls_its_original_with_its_signature() {
        let e = parse_fn_line(
            "fn l_Lean_Meta_Grind_add(x0: lean_types::lean::expr::Expr, x1: lean_types::lean::expr::Expr, \
             x2: lean_obj::Nat, x3: slot restored, x4: slot, x5: slot cell, x6: void) -> eio () via lean_types::monad::GoalM<'_>;",
        )
        .expect("a glue line");
        assert_eq!(e.csym, "l_Lean_Meta_Grind_add");
        let r = route_for(&add_held(), &e, &add_fn(), 35).expect("a route");
        assert!(
            r.item.contains(
                "fn held_4_35_add(g: & mut GoalM < '_ >, fact: Expr, proof: Expr, generation: Nat)"
            ),
            "{}",
            r.item
        );
        assert!(
            r.item
                .contains("= \"l_Lean_Meta_Grind_add\"(fact, proof, generation, g..3);")
        );
        assert!(r.call.starts_with(
            "slean_version::if_4_35! { if true { return held_4_35_add(g, fact, proof, generation).map(drop); } }"
        ));
        // A parameter passed by reference where the glue passes it by value is refused.
        let mut f = add_fn();
        f.params[1].1 = "& Expr".into();
        assert!(route_for(&add_held(), &e, &f, 35).is_err());
    }

    /// spec 036 FR4: a private helper without an export gets its C entry from its IR: an erased
    /// argument between values is `_`, then the monad's slots (as the glue counts them for that
    /// monad) and the world token.
    #[test]
    fn a_helper_without_an_export_is_routed_from_its_ir() {
        use slean_ir::types::IrType;
        let ir = IrSig {
            sig: String::new(),
            csym: "l_f".into(),
            params: vec![
                IrType::Erased,
                IrType::Object,
                IrType::TObject,
                IrType::Object,
                IrType::Void,
            ],
        };
        let slots: HashMap<String, usize> = [("MetaM".to_owned(), 2)].into_iter().collect();
        let e = entry_from_ir(&ir, Some("MetaM"), &slots).expect("an entry");
        let f = RustFn {
            file: PathBuf::from("src/m.rs"),
            params: vec![
                ("m".into(), "& mut MetaM < '_ >".into()),
                ("n".into(), "Nat".into()),
            ],
            ret: "Res < Nat >".into(),
            body_line: 1,
        };
        let h = Held {
            krate: "c".into(),
            lean: "f".into(),
            rust: "m::f".into(),
        };
        let r = route_for(&h, &e, &f, 35).expect("a route");
        assert!(
            r.item.contains("-> Res < Nat > = \"l_f\"(_, n, m..2);"),
            "{}",
            r.item
        );
        assert!(
            entry_from_ir(&ir, Some("GoalM"), &slots).is_err(),
            "an unknown monad"
        );
    }

    /// spec 036 FR4: a port defined inside a `slean_version` gate is found on the versions the gate
    /// compiles it for, and only there.
    #[test]
    fn a_port_inside_a_version_gate_is_found_where_it_compiles() {
        let file: syn::File = syn::parse_str(
            "slean_version::if_lt_4_37! { pub fn f(m: &mut M<'_>) -> u8 { 1 } }\n\
             slean_version::if_ge_4_37! { pub fn f(m: &mut M<'_>) -> u8 { 2 } }",
        )
        .expect("a file");
        let on = |minor| find_fn(&file.items, "f", minor).map(|f| quote::quote!(#f).to_string());
        assert!(on(35).expect("found on 4.35").contains('1'));
        assert!(on(37).expect("found on 4.37").contains('2'));
        assert_eq!(gate_active("if_4_35", 35), Some(true));
        assert_eq!(gate_active("if_4_35", 36), Some(false));
        assert_eq!(gate_active("forward", 36), None);
    }
}

/// The error type of a result of `()` as a port writes it (`Res<()>`, the crates' alias over
/// `Exception`, or `Result<(), E>`): `None` for any other result.
fn unit_result_error(ret: &str) -> Option<String> {
    let t = ret.replace(' ', "");
    if t == "Res<()>" || t == "crate::handles::Res<()>" {
        return Some("lean_types::lean::exception::Exception".into());
    }
    let inner = t
        .strip_prefix("core::result::Result<")
        .or_else(|| t.strip_prefix("std::result::Result<"))
        .or_else(|| t.strip_prefix("Result<"))?;
    let err = inner.strip_prefix("(),")?.strip_suffix('>')?;
    Some(err.to_owned())
}

#[cfg(test)]
mod result_tests {
    /// spec 036 FR4: a port's result of `()` is imported as the unit object, its error kept.
    #[test]
    fn a_unit_result_keeps_its_error_type() {
        assert_eq!(
            super::unit_result_error("Res < () >").as_deref(),
            Some("lean_types::lean::exception::Exception")
        );
        assert_eq!(
            super::unit_result_error(
                "Result < () , lean_types :: init :: system :: io_error :: Error >"
            )
            .as_deref(),
            Some("lean_types::init::system::io_error::Error")
        );
        assert_eq!(super::unit_result_error("Res < Expr >"), None);
    }
}
