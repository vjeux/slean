//! spec 016: crates whose ports are `#[lean_export]` attributes on their Rust functions.
//! This module reads a crate's port list from those attributes and its `lean_obj::lean_ports!`
//! table, in the port-list text format ([`ports_text`], which every reader of a crate's ports
//! goes through); checks each attribute against the port block abi-gen derives from the
//! declaration's IR ([`check_items`], run by `cargo xtask abi-verify` and `abi-gen --module-init`); and
//! keeps the attributes of the generated files (derived instances, closed constants) canonical.

pub(crate) use lean_abi::scan::{CrateSource, FnSite, not_compiled, scan};
use lean_abi::scan::{DerivedLine, expand_derived, root_of, runtime_of, sources};
use lean_abi::{ExportArgs, RedItem, Skeleton};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

pub const VERIFY_USAGE: &str = "  abi-verify [--crate NAME]... [--init-gaps]
      spec 016: check every #[lean_export] attribute of the attributed crates against its
      declaration's IR, and each crate's module-initializer table (FR67) and the no-op
      initializer list against the module tables derived from the IR (writes nothing; `cargo
      xtask abi-gen --module-init [--crate NAME]...` rewrites what the IR decides). --init-gaps
      also lists each module's computed constants with no Rust behind them.";

/// Whether `dir` is a ported crate: its ports are attributes and its module initializers one
/// `lean_module_init!` table (spec 016).
pub(crate) fn is_attributed(dir: &Path) -> bool {
    dir.join(crate::module_init::FILE).exists()
}

/// A ported crate for other modules' tests: `src/lib.rs` as given (its attributes and table are
/// its port list), and an empty module-initializer table.
#[cfg(test)]
pub(crate) fn attributed_crate_for_test(dir: &Path, lib: &str) {
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join(crate::module_init::FILE), EMPTY_TABLE_FOR_TEST).unwrap();
    std::fs::write(dir.join("src").join("lib.rs"), lib).unwrap();
}

/// An empty module-initializer table, which marks a test's crate as ported.
#[cfg(test)]
pub(crate) const EMPTY_TABLE_FOR_TEST: &str = "lean_obj::lean_module_init! {}\n";

/// `dir`'s port list as written: the text read from its attributes and port table (the writers
/// of a generated section read this); not found for a crate without ports.
pub(crate) fn ports_text_raw(dir: &Path) -> std::io::Result<String> {
    if !is_attributed(dir) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::NotFound,
            format!("{}: no ports", dir.display()),
        ));
    }
    scan(dir)
        .map(|c| render_text(&c))
        .map_err(std::io::Error::other)
}

/// [`ports_text`] of the crate `dir`, which `c` was read from.
pub(crate) fn ports_text_of(dir: &Path, c: &CrateSource) -> Result<String, String> {
    expand_derived(&root_of(dir), &render_text(c), runtime_of(dir))
}

/// `dir`'s port list, every `derived ::module` line expanded into the port lines of the derived
/// instances that module's `#[derive(Lean..)]` items define (spec 016): what every reader of
/// a crate's ports reads.
pub(crate) fn ports_text(dir: &Path) -> std::io::Result<String> {
    let raw = ports_text_raw(dir)?;
    expand_derived(&root_of(dir), &raw, runtime_of(dir)).map_err(std::io::Error::other)
}

/// The declarations that the crates of the tree have in Rust: what stands before the `=` of their lists.
pub(crate) fn ported(root: &Path) -> Result<std::collections::BTreeSet<String>, String> {
    let mut out = std::collections::BTreeSet::new();
    for e in crate::util::read_crate_dirs(&root).map_err(|e| e.to_string())? {
        let dir = e.map_err(|e| e.to_string())?.path();
        if !is_attributed(&dir) {
            continue;
        }
        let text = ports_text(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let entries = text.lines().filter_map(|l| l.trim().split_once(" = "));
        let of_functions = entries.filter(|(n, what)| !n.starts_with('#') && *what != "module");
        out.extend(of_functions.map(|(n, _)| n.to_string()));
    }
    Ok(out)
}

/// spec 016: a `derived ::module` line stands in one crate's port list only: the module's
/// derived functions' C entries are that crate's ports (two would define them twice).
pub(crate) fn check_derived_unique(crates: &[(PathBuf, CrateSource)]) -> Result<(), String> {
    let mut seen: BTreeMap<String, String> = BTreeMap::new();
    let mut errors = Vec::new();
    for (dir, src) in crates.iter().filter(|(dir, _)| is_attributed(dir)) {
        let name = dir.file_name().unwrap_or_default();
        let name = name.to_string_lossy().into_owned();
        let lines = src.table.derived.clone();
        for line in lines {
            // A bare module stands for every item; a listed one for its items (`path "Lean.T"`).
            let DerivedLine { path, items, .. } = DerivedLine::parse(&line);
            let keys: Vec<String> = match items {
                None => vec![path.clone()],
                Some(items) => items.iter().map(|i| format!("{path} {i:?}")).collect(),
            };
            for key in keys {
                if let Some(other) = seen.insert(key.clone(), name.clone())
                    && other != name
                {
                    errors.push(format!(
                        "derived {key}: in {other}'s port list and {name}'s"
                    ));
                }
            }
        }
    }
    // A module listed whole in one crate and by item in another.
    for (key, krate) in &seen {
        if let Some((path, _)) = key.split_once(' ')
            && let Some(other) = seen.get(path)
            && other != krate
        {
            errors.push(format!(
                "derived {key}: in {krate}'s port list, and its whole module in {other}'s"
            ));
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "abi-gen: a module's derived instances belong to one crate (spec 016):\n  {}",
            errors.join("\n  ")
        ))
    }
}

/// A port list line for an attributed function (`[# pending (why): ]Lean.X = path[ (via M)][ (ir)]`).
fn entry_line(f: &FnSite) -> String {
    let a = f.args();
    let mut e = format!("{} = {}", a.lean, f.rust);
    if let Some(v) = &a.via {
        e.push_str(&format!(" (via {v})"));
    }
    if a.ir {
        e.push_str(" (ir)");
    }
    match &a.pending {
        Some(why) => format!("# pending ({why}): {e}\n"),
        None => format!("{e}\n"),
    }
}

/// The port list of an attributed crate, in ports.txt's format: its hand entries, its table, and
/// its generated sections (derived instances, generated constants).
pub(crate) fn render_text(c: &CrateSource) -> String {
    let mut s = String::from(
        "# Read from this crate's #[lean_export] attributes and lean_ports! table (spec 016).\n",
    );
    let (mut derived, mut constants) = (String::new(), String::new());
    for f in c.exports() {
        if f.derived_item.is_some() {
            derived.push_str(&entry_line(f));
        } else if f.rust.contains("lean_consts::") {
            constants.push_str(&entry_line(f));
        } else {
            s.push_str(&entry_line(f));
        }
    }
    for m in &c.table.modules {
        s.push_str(&format!("{m} = module\n"));
    }
    for m in &c.table.owns {
        s.push_str(&format!("# owns: {m}\n"));
    }
    for (d, why) in &c.table.unreferenced {
        s.push_str(&format!("# unreferenced ({why}): {d}\n"));
    }
    // The table's `derived` modules head the derived section, as a ports.txt's do (`ports_text`
    // expands them; abi-gen's derived writer rewrites them).
    let lines: String = c
        .table
        .derived
        .iter()
        .map(|p| format!("derived {p}\n"))
        .collect();
    if !derived.is_empty() || !lines.is_empty() {
        let sec = &crate::abi_gen::DERIVED_SECTION;
        s.push_str(&format!("\n{}\n{lines}{derived}{}\n", sec.begin, sec.end));
    }
    if !constants.is_empty() {
        s.push_str(&format!(
            "\n{}\n{constants}{}\n",
            crate::abi_gen::CONSTANTS_BEGIN,
            crate::abi_gen::CONSTANTS_END
        ));
    }
    s
}

// ---- Checking attributes against the IR

/// A result's class (`()`, a scalar's C type, or an object), with `eio ` for an `EIO` result:
/// what the glue's encoding depends on (export! converts an object result through its type's
/// `Value` impl, whatever the type).
fn ret_class(r: &str) -> String {
    // An `EIO` result is the IO result object whatever its value's type (a scalar's boxed in it:
    // `eio u32` and `eio Boxed<u32>` are one ABI).
    if r.starts_with("eio ") {
        return "eio".to_string();
    }
    // `()` is `box(0)`, an object in C.
    let c = match r {
        "u8" | "u16" | "u32" | "u64" | "usize" | "f32" | "f64" => r,
        _ => "object",
    };
    c.to_string()
}

fn is_object(k: &str) -> bool {
    !matches!(
        k,
        "_ O" | "void" | "slot" | "slot owned" | "slot scalar u8" | "u8" | "u16" | "u32" | "u64"
    ) && !matches!(k, "usize" | "f32" | "f64")
        && !k.contains(" as ")
}

/// Whether an argument's kind matches the IR's (spec 016): equal, or two object views of
/// the same ownership — in C an object argument is a `lean_object*`, borrowed or owned, whatever
/// view of it either side names (`Environment` and `LeanEnvironment`, `Trie` and `Trie<Obj>`).
fn param_matches(expected: &str, actual: &str) -> bool {
    if expected == actual {
        return true;
    }
    let split = |k: &str| match k.strip_prefix('&') {
        Some(k) => (true, k.to_string()),
        None => (false, k.to_string()),
    };
    let ((eb, e), (ab, a)) = (split(expected), split(actual));
    eb == ab && is_object(&e) && is_object(&a)
}

/// What differs between the ABI abi-gen derives from the IR (`expected`) and an attribute's
/// (`actual`); empty when they agree.
pub(crate) fn abi_differences(expected: &Skeleton, actual: &Skeleton) -> Vec<String> {
    let mut d = Vec::new();
    if expected.symbol != actual.symbol {
        d.push(format!(
            "symbol {} (IR: {}): add `symbol = \"{}\"`",
            actual.symbol, expected.symbol, expected.symbol
        ));
    }
    if expected.params.len() != actual.params.len() {
        d.push(format!(
            "C arguments ({}) (IR: ({}))",
            actual.params.join(", "),
            expected.params.join(", ")
        ));
    } else {
        for (i, (e, a)) in expected.params.iter().zip(&actual.params).enumerate() {
            if !param_matches(e, a) {
                d.push(format!("x{i}: {a} (IR: {e})"));
            }
        }
        if expected.reprs != actual.reprs {
            d.push(format!(
                "enumerations passed as their representation: {:?} (IR: {:?})",
                actual.reprs, expected.reprs
            ));
        }
    }
    if ret_class(&expected.ret) != ret_class(&actual.ret) || expected.ret_repr != actual.ret_repr {
        d.push(format!("result {} (IR: {})", actual.ret, expected.ret));
    }
    if expected.via != actual.via {
        d.push(format!(
            "monad handle {:?} (IR: {:?})",
            actual.via, expected.via
        ));
    }
    if expected.boxed != actual.boxed {
        d.push(format!(
            "boxed form {:?} (IR: {:?})",
            actual.boxed, expected.boxed
        ));
    }
    if expected.red_arg != actual.red_arg {
        d.push(format!(
            "_redArg form {:?} (IR: {:?})",
            actual.red_arg, expected.red_arg
        ));
    }
    d
}

/// The skeleton of the port block the attribute on `f` stands for (`None`: a constant).
fn actual_skeleton(f: &FnSite, args: &ExportArgs) -> Result<Option<Skeleton>, String> {
    let rust: proc_macro2::TokenStream = f.rust.parse().map_err(|e| format!("{e}"))?;
    let Some(block) = lean_abi::port_block(args, &f.sig(), &rust)? else {
        return Ok(None);
    };
    Skeleton::parse(&block.to_string(), &f.rename()).map(Some)
}

/// The C symbols an attributed function's glue defines: its full form, `___boxed`, `_redArg` and
/// `_redArg___boxed` forms (none for a constant).
pub(crate) fn entry_symbols(f: &FnSite) -> Vec<String> {
    let Ok(Some(sk)) = actual_skeleton(f, f.args()) else {
        return Vec::new();
    };
    let mut v = vec![sk.symbol];
    v.extend(sk.boxed);
    if let Some((r, _, rb)) = sk.red_arg {
        v.push(r);
        v.extend(rb);
    }
    v
}

/// The handle a function's first argument names (`&mut MetaM<'_>`), if any.
fn first_handle(sig: &syn::Signature) -> Option<String> {
    let syn::FnArg::Typed(pt) = sig.inputs.first()? else {
        return None;
    };
    let syn::Type::Reference(r) = &*pt.ty else {
        return None;
    };
    r.mutability?;
    let syn::Type::Path(p) = &*r.elem else {
        return None;
    };
    p.path.segments.last().map(|s| s.ident.to_string())
}

/// A type as a block's tokens print it, written back as Rust is (`&lean_types::List<…>`).
fn written_type(raw: &str) -> String {
    raw.replace(" :: ", "::")
        .replace(":: ", "::")
        .replace("< ", "<")
        .replace(" >", ">")
        .replace(" <", "<")
        .replace("& ", "&")
        .replace(" ,", ",")
}

/// The attribute that stands for the port block `block` (abi-gen's, from the declaration's IR) on
/// the function `f`: what the C ABI has that `f`'s signature does not say, over `base` (the Lean
/// name, `via`, `ir`, `pending`); checked to expand to the same ABI.
pub(crate) fn args_from_block(
    block: &str,
    f: &FnSite,
    base: &ExportArgs,
) -> Result<ExportArgs, String> {
    let sig = &f.sig();
    let sk = Skeleton::parse(block, &|s: &str| s.to_string())?;
    let mut a = ExportArgs {
        lean: base.lean.clone(),
        via: base.via.clone(),
        ir: base.ir,
        pending: base.pending.clone(),
        slot: base.slot,
        reads: base.reads.clone(),
        ..Default::default()
    };
    if sk.symbol != lean_abi::mangle(&a.lean) {
        a.symbol = Some(sk.symbol.clone());
    }
    let mut slot = 0;
    for (i, p) in sk.params.iter().enumerate() {
        match p.as_str() {
            "_ O" => a.erased.push(i),
            "slot owned" => {
                a.owned_slots.push(slot);
                slot += 1;
            }
            "slot" | "slot scalar u8" => slot += 1,
            _ => {}
        }
    }
    // A world argument with no monad: `io` when the result is `EIO`, `world` (BaseIO) when plain.
    let world = sk.params.iter().any(|p| p == "void") && sk.via.is_none();
    a.io = world && sk.ret.starts_with("eio ");
    a.world = world && !sk.ret.starts_with("eio ");
    // An argument the function takes generically (`P0`, `&A2`) has the block's C type
    // (`types`): the instance the glue calls it at.
    let generics: Vec<String> = sig
        .generics
        .type_params()
        .map(|t| t.ident.to_string())
        .collect();
    // An argument-position `impl Trait` (`impl Borrow<Expr>`) is a type parameter too.
    let has_impl = sig.inputs.iter().any(
        |x| matches!(x, syn::FnArg::Typed(t) if quote::quote!(#t).to_string().contains("impl ")),
    );
    if !generics.is_empty() || has_impl {
        let rust: Vec<&syn::Type> = sig
            .inputs
            .iter()
            .filter_map(|x| match x {
                syn::FnArg::Typed(t) => Some(&*t.ty),
                syn::FnArg::Receiver(_) => None,
            })
            .collect();
        let rust = if first_handle(sig).is_some() {
            &rust[1..]
        } else {
            &rust[..]
        };
        let mentions_generic = |t: &syn::Type| {
            quote::quote!(#t)
                .to_string()
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|w| w == "impl" || generics.iter().any(|g| g == w))
        };
        let mut j = 0;
        for (i, p) in sk.params.iter().enumerate() {
            if p == "_ O" {
                continue;
            }
            if p == "void" || p.starts_with("slot") {
                break;
            }
            let Some(t) = rust.get(j) else {
                break;
            };
            j += 1;
            if mentions_generic(t)
                && let Some(Some(raw)) = sk.tys.get(i)
            {
                a.types.push((i, written_type(raw)));
            }
        }
    }
    if let Some(h) = &sk.via {
        let implied = a
            .via
            .as_deref()
            .and_then(lean_abi::handle_of_monad)
            .map(|x| x.name.to_string());
        if implied.as_deref() != Some(h.as_str()) && first_handle(sig).as_deref() != Some(h) {
            a.monad = Some(h.clone());
        }
    }
    a.boxed = sk.boxed.is_some();
    if let Some((_, items, rb)) = &sk.red_arg {
        let mut red = Vec::new();
        for it in items {
            if it == "void" {
                red.push(RedItem::Void);
                continue;
            }
            let (x, borrowed) = match it.strip_suffix(" borrowed") {
                Some(x) => (x, true),
                None => (it.as_str(), false),
            };
            let index = x
                .strip_prefix('x')
                .and_then(|n| n.parse().ok())
                .ok_or_else(|| format!("{}: red_arg item `{it}`", a.lean))?;
            red.push(RedItem::Param { index, borrowed });
        }
        a.red_arg = Some(red);
        a.red_arg_boxed = rb.is_some();
    }
    a.reprs = sk
        .reprs
        .iter()
        .map(|&i| (i, sk.params[i].clone()))
        .collect();
    if sk.ret_repr {
        a.ret_repr = Some(sk.ret.trim_start_matches("eio ").to_string());
    }
    // An argument (or result) the function takes as another type than the IR's C one, which its
    // port block converted (`impl Borrow<Name>` for `&Name`, an enumeration's view for its
    // `u16`), or names through a type alias the attribute's expansion cannot see (`type R =
    // Result<(), E>`, `type LLVMType = usize`): the attribute names the C type (`types(..)`), so
    // its glue converts as the block's. Compared as the expansion sees the signature, unaliased.
    let rust: proc_macro2::TokenStream = f.rust.parse().map_err(|e| format!("{e}"))?;
    let raw = lean_abi::port_block(&a, sig, &rust)
        .ok()
        .flatten()
        .and_then(|b| Skeleton::parse(&b.to_string(), &|s: &str| s.to_string()).ok());
    if let Some(actual) = raw {
        for (i, (want, got)) in sk.params.iter().zip(&actual.params).enumerate() {
            // What the IR hands over and the function borrows is `lends`: the entry frees it after the call.
            if let Some(lent) = got.strip_prefix('&')
                && !want.starts_with('&')
            {
                if param_matches(want, lent) {
                    a.lends.push(i);
                }
                continue;
            }
            if !param_matches(want, got)
                && !a.types.iter().any(|(j, _)| *j == i)
                && let Some(Some(raw)) = sk.tys.get(i)
            {
                a.types.push((i, written_type(raw)));
            }
        }
        a.types.sort();
        let (want, got) = (sk.ret.as_str(), actual.ret.as_str());
        let differs = match (want.strip_prefix("eio "), got.strip_prefix("eio ")) {
            // An `EIO` value: its class, and whether it is `()` (the glue's unit), must agree.
            (Some(w), Some(g)) => ret_class(w) != ret_class(g) || (w == "()") != (g == "()"),
            _ => ret_class(want) != ret_class(got),
        };
        if differs && let Some(raw) = &sk.ret_ty {
            a.ret_type = Some(written_type(raw));
        }
    }
    match actual_skeleton(f, &a)? {
        Some(actual) => {
            let d = abi_differences(&sk, &actual);
            if !d.is_empty() {
                return Err(format!(
                    "{} ({}): the function's signature does not expand to the IR's ABI: {}",
                    a.lean,
                    f.rust,
                    d.join("; ")
                ));
            }
        }
        None => {
            return Err(format!(
                "{} ({}): a function of no argument, but the IR's has arguments",
                a.lean, f.rust
            ));
        }
    }
    Ok(a)
}

/// A Rust string literal's content (the port block's `"…"`).
fn unescape(s: &str) -> String {
    syn::parse_str::<syn::LitStr>(&format!("\"{s}\""))
        .map(|l| l.value())
        .unwrap_or_else(|_| s.to_string())
}

/// What `check_items` found: generated functions whose attributes to rewrite, and attributes that
/// do not match the IR.
#[derive(Default)]
pub(crate) struct Check {
    pub fixes: Vec<(FnSite, ExportArgs)>,
    pub errors: Vec<String>,
    /// The C entries of the attributed `@[extern]` declarations checked since the last module's
    /// items ([`check_natives`]): the next module's `keep [..]` references them.
    pub native_keep: Vec<String>,
}

/// A crate's attributed functions, by what its modules' items name them by. (Each of 2,000 modules made these maps of 17,000 functions anew: most of
/// the 78 s that `slean-lean` took.)
pub(crate) struct Exports<'a> {
    by_lean: HashMap<&'a str, &'a FnSite>,
    /// A constant's site by its C symbol (a function may carry several constants' attributes).
    by_symbol: HashMap<String, &'a FnSite>,
    by_rust: HashMap<&'a str, &'a FnSite>,
    derived: std::collections::HashSet<&'a str>,
}

impl<'a> Exports<'a> {
    pub(crate) fn of(src: &'a CrateSource) -> Exports<'a> {
        Exports {
            by_lean: src.exports().map(|f| (f.args().lean.as_str(), f)).collect(),
            by_symbol: src.exports().map(|f| (f.args().symbol(), f)).collect(),
            by_rust: src.exports().map(|f| (f.rust.as_str(), f)).collect(),
            derived: src.derived.iter().map(|(l, _)| l.as_str()).collect(),
        }
    }
}

/// spec 016: an attributed crate's module items (`port` blocks and `global` lines abi-gen
/// derived from the IR) of module `module`: each port block checked against its function's
/// attribute (a generated function's attribute set to it) and replaced by the module's
/// `keep [..];`, the symbols the attributes define; each `global` of an attributed function
/// checked to be a function of no argument, its attribute's `module` set to `module` (spec 016
/// FR22: the attribute defines the global and its module's initializer stores it), and left out.
/// The blocks and globals of its table's `derived` entries stay (their glue is the module
/// table's, spec 016); any other block with no attributed function is an error.
pub(crate) fn check_items(
    items: &str,
    exports: &Exports<'_>,
    module: &str,
    check: &mut Check,
) -> String {
    let Exports {
        by_lean,
        by_symbol,
        derived,
        ..
    } = exports;
    let mut blocks = Vec::new();
    let mut out = String::new();
    let mut cur: Option<(String, String)> = None;
    for l in items.lines() {
        if let Some((_, b)) = &mut cur {
            b.push_str(l);
            b.push('\n');
            if l == "    }" {
                let (lean, block) = cur.take().expect("in a block");
                if derived.contains(lean.as_str()) {
                    out.push_str(&block);
                } else {
                    blocks.push((lean, block));
                }
            }
            continue;
        }
        if let Some(rest) = l.strip_prefix("    port \"") {
            let lean = rest.split_once("\" = ").map_or(rest, |(n, _)| n);
            cur = Some((unescape(lean), format!("{l}\n")));
            continue;
        }
        if let Some(rest) = l.trim().strip_prefix("global ") {
            let sym: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if let Some(f) = by_symbol.get(&sym) {
                match actual_skeleton(f, f.args()) {
                    Ok(None) => {
                        if f.args().module.as_deref() != Some(module) {
                            let mut a = f.args().clone();
                            a.module = Some(module.to_string());
                            check.fixes.push(((*f).clone(), a));
                        }
                    }
                    Ok(Some(_)) => check.errors.push(format!(
                        "{} ({}): a constant in the IR, but the function takes arguments",
                        f.args().lean,
                        f.rust
                    )),
                    Err(e) => check.errors.push(format!("{}: {e}", f.args().lean)),
                }
                continue;
            }
        }
        out.push_str(l);
        out.push('\n');
    }
    let mut keep = Vec::new();
    for (lean, block) in &blocks {
        let Some(f) = by_lean.get(lean.as_str()) else {
            check
                .errors
                .push(format!("{lean}: a port with no #[lean_export] function"));
            continue;
        };
        let expected = match Skeleton::parse(block, &|s: &str| s.to_string()) {
            Ok(s) => s,
            Err(e) => {
                check.errors.push(format!("{lean}: {e}"));
                continue;
            }
        };
        if f.args().pending.is_none() {
            keep.push(expected.symbol.clone());
            keep.extend(expected.boxed.clone());
            if let Some((r, _, rb)) = &expected.red_arg {
                keep.push(r.clone());
                keep.extend(rb.clone());
            }
        }
        if f.generated() {
            match args_from_block(block, f, f.args()) {
                Ok(a) if &a != f.args() => check.fixes.push(((*f).clone(), a)),
                Ok(_) => {}
                Err(e) => check.errors.push(e),
            }
            continue;
        }
        match actual_skeleton(f, f.args()) {
            Ok(Some(actual)) => {
                let d = abi_differences(&expected, &actual);
                if !d.is_empty() {
                    check.errors.push(format!(
                        "{}:{}: #[lean_export(\"{lean}\")] on {}: {}",
                        f.file.display(),
                        f.attr.as_ref().map_or(f.line, |a| a.0.0),
                        f.rust,
                        d.join("; ")
                    ));
                }
            }
            Ok(None) => check.errors.push(format!(
                "{lean} ({}): a function of no argument, but the IR's has arguments",
                f.rust
            )),
            Err(e) => check.errors.push(format!("{lean} ({}): {e}", f.rust)),
        }
    }
    keep.append(&mut check.native_keep);
    if !keep.is_empty() {
        out.push_str(&format!("    keep [{}];\n", keep.join(", ")));
    }
    out
}

/// spec 016: an attributed crate's `@[extern]` declarations whose C entry Rust
/// defines (abi-gen's `native fn` items from the IR, one a line): each checked against its
/// function's attribute, whose `symbol = "<the extern's C symbol>"` makes the attribute's glue
/// that entry, its symbols kept by the module's `keep [..]`. The items no attribute covers are
/// returned.
pub(crate) fn check_natives(natives: &str, exports: &Exports<'_>, check: &mut Check) -> String {
    let by_rust = &exports.by_rust;
    let mut out = String::new();
    for l in natives.lines() {
        let Some((sig, path, boxed)) = native_parts(l) else {
            out.push_str(l);
            out.push('\n');
            continue;
        };
        let Some(f) = by_rust.get(path.strip_prefix("crate::").unwrap_or(path)) else {
            out.push_str(l);
            out.push('\n');
            continue;
        };
        let lean = &f.args().lean;
        let block = native_block(lean, sig, path, boxed);
        let expected = match Skeleton::parse(&block, &|s: &str| s.to_string()) {
            Ok(s) => s,
            Err(e) => {
                check.errors.push(format!("{lean}: {e}"));
                continue;
            }
        };
        match actual_skeleton(f, f.args()) {
            Ok(Some(actual)) => {
                let d = abi_differences(&expected, &actual);
                if !d.is_empty() {
                    check.errors.push(format!(
                        "{}:{}: #[lean_export(\"{lean}\")] on {} (an @[extern] declaration): {}",
                        f.file.display(),
                        f.attr.as_ref().map_or(f.line, |a| a.0.0),
                        f.rust,
                        d.join("; ")
                    ));
                }
            }
            Ok(None) => check.errors.push(format!(
                "{lean} ({}): a function of no argument, but the IR's extern has arguments",
                f.rust
            )),
            Err(e) => check.errors.push(format!("{lean} ({}): {e}", f.rust)),
        }
        if f.args().pending.is_none() {
            check.native_keep.push(expected.symbol.clone());
            check.native_keep.extend(expected.boxed.clone());
        }
    }
    out
}

/// A `native fn sym(..) -> R [via H] = path [boxed b];` item's signature, path and boxed form.
fn native_parts(line: &str) -> Option<(&str, &str, Option<&str>)> {
    let item = line.trim().strip_prefix("native fn ")?.strip_suffix(';')?;
    let (sig, tail) = item.rsplit_once(" = ")?;
    Some(match tail.split_once(" boxed ") {
        Some((p, b)) => (sig, p.trim(), Some(b.trim())),
        None => (sig, tail.trim(), None),
    })
}

/// A native item as the port block of declaration `lean` (the same C entry: the extern's symbol,
/// its boxed form), so it reads as a port's [`Skeleton`].
fn native_block(lean: &str, sig: &str, path: &str, boxed: Option<&str>) -> String {
    let mut b = format!("    port {lean:?} = {path} {{\n        fn {sig};\n");
    if let Some(bs) = boxed {
        b.push_str(&format!("        boxed {bs};\n"));
    }
    b.push_str("    }\n");
    b
}

/// spec 016 FR15: the `lean_ports!` table's `unreferenced "D"` marks for a declaration one of the
/// crate's attributes ports (`#[lean_export("D")]`, not pending): stale by construction (the mark
/// says no Rust provides it).
pub(crate) fn stale_marks(src: &CrateSource) -> Vec<String> {
    let ported: std::collections::HashSet<&str> = src
        .exports()
        .filter(|f| f.args().pending.is_none())
        .map(|f| f.args().lean.as_str())
        .collect();
    src.table
        .unreferenced
        .iter()
        .filter(|(d, _)| ported.contains(d.as_str()))
        .map(|(d, _)| {
            format!("lean_ports! unreferenced {d:?}: a #[lean_export] ports it (delete the mark)")
        })
        .collect()
}

/// Rewrites each function's `#[lean_export]` to its new arguments (inserting one where it has
/// none).
/// spec 016: a generated file's regeneration (`grammar-gen --emit …`) keeps the
/// `#[lean_obj::lean_export(..)]` attributes its functions carried: each goes back before the
/// function of the same name in the new text, as written (a generator writes the functions, the
/// attributes are the crate's port list).
pub(crate) fn carry_attributes(old: &str, new: &str) -> String {
    let mut attrs: HashMap<String, Vec<String>> = HashMap::new();
    let mut pending: Vec<String> = Vec::new();
    let mut lines = old.lines();
    while let Some(l) = lines.next() {
        let t = l.trim_start();
        if t.starts_with("#[lean_obj::lean_export(") {
            // The whole attribute, over several lines when rustfmt broke it.
            let mut attr = l.to_string();
            let mut depth: i32 =
                attr.matches('[').count() as i32 - attr.matches(']').count() as i32;
            while depth > 0 {
                let Some(next) = lines.next() else {
                    break;
                };
                attr.push('\n');
                attr.push_str(next);
                depth += next.matches('[').count() as i32 - next.matches(']').count() as i32;
            }
            pending.push(attr);
            continue;
        }
        if pending.is_empty() {
            continue;
        }
        if let Some(name) = fn_name(t) {
            attrs.entry(name).or_default().append(&mut pending);
        } else if !(t.starts_with("#[") || t.starts_with("///") || t.starts_with("//")) {
            // Not this attribute's function after all (an attribute inside a macro's text).
            pending.clear();
        }
    }
    if attrs.is_empty() {
        return new.to_string();
    }
    let mut out = String::with_capacity(new.len());
    for l in new.lines() {
        let t = l.trim_start();
        if let Some(name) = fn_name(t)
            && let Some(list) = attrs.remove(&name)
        {
            // As it was written (its lines' own indentation): the generator writes the function
            // where it was.
            for a in list {
                for al in a.lines() {
                    out.push_str(al);
                    out.push('\n');
                }
            }
        }
        out.push_str(l);
        out.push('\n');
    }
    out
}

/// The name of the function a line starts (`pub fn name(`, `pub(crate) fn name<`), if any.
fn fn_name(t: &str) -> Option<String> {
    let rest = t
        .strip_prefix("pub(crate) ")
        .or_else(|| t.strip_prefix("pub "))
        .unwrap_or(t);
    let rest = rest.strip_prefix("unsafe ").unwrap_or(rest);
    let rest = rest.strip_prefix("fn ")?;
    let name: String = rest
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '#')
        .collect();
    (!name.is_empty()).then_some(name)
}

pub(crate) fn set_attributes(edits: &[(FnSite, ExportArgs)]) -> Result<(), String> {
    for (file, text) in edited_texts(edits)? {
        std::fs::write(&file, text).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    Ok(())
}

/// The end (past its `]`) of the attribute starting at `start` in `text` (`#[…]`, its string
/// literals skipped).
fn attribute_end(text: &str, start: usize) -> Option<usize> {
    let b = text.as_bytes();
    let (mut depth, mut i, mut in_str) = (0i32, start, false);
    while i < b.len() {
        match (in_str, b[i]) {
            (true, b'\\') => i += 1,
            (true, b'"') => in_str = false,
            (false, b'"') => in_str = true,
            (false, b'[' | b'(') => depth += 1,
            (false, b']' | b')') => {
                depth -= 1;
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// The files `set_attributes` writes, with their new text: each function's attribute written in
/// place, whole lines above a written function (above it when it has none yet: a function the
/// derived writer just wrote), inline in the invocation for a macro-written one
/// (`#[lean_obj::lean_export(..)] name => …`).
pub(crate) fn edited_texts(
    edits: &[(FnSite, ExportArgs)],
) -> Result<HashMap<PathBuf, String>, String> {
    let mut by_file: BTreeMap<&Path, Vec<&(FnSite, ExportArgs)>> = BTreeMap::new();
    for e in edits {
        by_file.entry(e.0.file.as_path()).or_default().push(e);
    }
    let mut out = HashMap::new();
    for (file, es) in by_file {
        let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
        // Each line's byte offset; a (line, column) position's.
        let starts: Vec<usize> = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i + 1))
            .collect();
        let at = |(line, col): (usize, usize)| -> usize {
            let s = starts.get(line - 1).copied().unwrap_or(text.len());
            let l = &text[s..];
            s + l.char_indices().nth(col).map_or(l.len(), |(i, _)| i)
        };
        let line_start = |line: usize| starts.get(line - 1).copied().unwrap_or(text.len());
        // (start, end, replacement), applied from the last.
        let mut spans: Vec<(usize, usize, String)> = Vec::new();
        let mut attr_lines: BTreeMap<(usize, usize), Vec<(&FnSite, &ExportArgs)>> = BTreeMap::new();
        for (f, a) in es {
            let missing = || {
                format!(
                    "{}: {} ({}): its macro writes its name itself: its attribute cannot go in the invocation",
                    file.display(),
                    a.lean,
                    f.rust
                )
            };
            match &f.inline {
                Some(inl) => {
                    let attr = format!("#[lean_obj::lean_export({})]", a.render());
                    let Some((s, e)) = inl.attr else {
                        // A function the derived writer just wrote with a macro (`lean_elim!`)
                        // takes its first attribute before its name in the invocation.
                        let p = inl.at.map(at).ok_or_else(missing)?;
                        spans.push((p, p, format!("{attr} ")));
                        continue;
                    };
                    // The meta's span, widened to the `#[` before it and the `]` after.
                    let (s, e) = (at(s), at(e));
                    let open = text[..s]
                        .trim_end()
                        .strip_suffix('[')
                        .map(|t| t.trim_end())
                        .and_then(|t| t.strip_suffix('#'))
                        .map(str::len);
                    let close = text[e..]
                        .find(|c: char| !c.is_whitespace())
                        .filter(|&i| text[e + i..].starts_with(']'));
                    match (open, close) {
                        (Some(o), Some(c)) => spans.push((o, e + c + 1, attr)),
                        _ => {
                            return Err(format!(
                                "{}: no `#[…]` around {}'s attribute in its macro's invocation",
                                file.display(),
                                a.lean
                            ));
                        }
                    }
                }
                None => match &f.attr {
                    // The function's attributes' lines: several when it carries several (a shared
                    // constant's `_auto_N` names, each its own site), rewritten together below.
                    Some(((l0, l1), _)) => attr_lines.entry((*l0, *l1)).or_default().push((f, a)),
                    // A generated function the derived writer just wrote takes its first
                    // attribute above it.
                    None => {
                        let mut new = a.attribute(&f.indent);
                        if !new.ends_with('\n') {
                            new.push('\n');
                        }
                        let p = line_start(f.line);
                        spans.push((p, p, new));
                    }
                },
            }
        }
        // A function's attribute lines: each edited attribute (found by its Lean name) replaced in
        // place, the others kept as they are.
        for ((l0, l1), edits) in attr_lines {
            let (s, e) = (line_start(l0), line_start(l1 + 1));
            let mut block = text[s..e].to_string();
            for (f, a) in edits {
                // The attribute whose first argument is the Lean name (rustfmt may have wrapped it).
                let open = "#[lean_obj::lean_export(";
                let name = format!("{:?}", f.args().lean);
                let found = block.match_indices(open).map(|(i, _)| i).find(|&i| {
                    let rest = block[i + open.len()..].trim_start();
                    rest.strip_prefix(name.as_str()).is_some_and(|r| {
                        let r = r.trim_start();
                        r.starts_with(')') || r.starts_with(',')
                    })
                });
                let Some(i) = found else {
                    return Err(format!(
                        "{}:{l0}: no attribute of {} to rewrite",
                        file.display(),
                        f.args().lean
                    ));
                };
                let Some(end) = attribute_end(&block, i) else {
                    return Err(format!(
                        "{}:{l0}: {}'s attribute does not close",
                        file.display(),
                        f.args().lean
                    ));
                };
                let new = a.attribute(&f.indent);
                block.replace_range(i..end, new.trim_start());
            }
            spans.push((s, e, block));
        }
        spans.sort_by_key(|s| std::cmp::Reverse((s.0, s.1)));
        let mut t = text.clone();
        for (s, e, r) in spans {
            t.replace_range(s..e, &r);
        }
        out.insert(file.to_path_buf(), t);
    }
    Ok(out)
}

// ---- Checking import! against the IR

/// One `lean_obj::import!` item: where it is, its C symbol, and what it passes (the C arguments,
/// or a `pap`'s arity).
#[derive(Clone)]
pub(crate) struct ImportSite {
    file: PathBuf,
    line: usize,
    symbol: String,
    passed: Result<Vec<lean_abi::import::Passed>, usize>,
    /// Marked `#[slot]`: it calls its symbol's slot entry when the symbol has one (spec 016 FR8).
    slot: bool,
}

fn is_import_macro(path: &syn::Path) -> bool {
    path.segments.last().is_some_and(|s| s.ident == "import")
}

fn import_sites_of(
    tokens: proc_macro2::TokenStream,
    file: &Path,
    out: &mut Vec<ImportSite>,
    errors: &mut Vec<String>,
) {
    match syn::parse2::<lean_abi::import::Imports>(tokens) {
        Ok(items) => {
            for item in &items.0 {
                let line = item.sig.ident.span().start().line;
                let passed = match &item.pap {
                    Some(arity) => match arity.base10_parse::<usize>() {
                        Ok(n) => Err(n),
                        Err(e) => {
                            errors.push(format!("{}:{line}: {e}", file.display()));
                            continue;
                        }
                    },
                    None => match lean_abi::import::passed(item) {
                        Ok(p) => Ok(p),
                        Err(e) => {
                            errors.push(format!("{}:{line}: {e}", file.display()));
                            continue;
                        }
                    },
                };
                out.push(ImportSite {
                    file: file.to_path_buf(),
                    line,
                    symbol: item.symbol.value(),
                    passed,
                    slot: item.attrs.iter().any(|a| a.path().is_ident("slot")),
                });
            }
        }
        Err(e) => errors.push(format!(
            "{}:{}: import!: {e}",
            file.display(),
            e.span().start().line
        )),
    }
}

/// Every `import!` item of `items`, wherever it sits: at an item, a statement or an expression
/// position, in a function body's nested blocks and closures, in an `impl`'s or a trait's
/// functions, in inline modules, and in an item macro (`lean_items! { … }`). An import nested in a
/// block was missed once (v4.37's `simpArith` pap in a bare block, with v4.36's arity).
fn walk_imports(
    items: &[syn::Item],
    file: &Path,
    out: &mut Vec<ImportSite>,
    errors: &mut Vec<String>,
) {
    struct Imports<'a> {
        file: &'a Path,
        out: &'a mut Vec<ImportSite>,
        errors: &'a mut Vec<String>,
    }
    impl<'ast> syn::visit::Visit<'ast> for Imports<'_> {
        fn visit_macro(&mut self, m: &'ast syn::Macro) {
            if is_import_macro(&m.path) {
                import_sites_of(m.tokens.clone(), self.file, self.out, self.errors);
            } else if let Ok(f) = syn::parse2::<syn::File>(m.tokens.clone()) {
                // A macro of items (`lean_items! { … }`).
                syn::visit::visit_file(self, &f);
            }
        }
    }
    let mut v = Imports { file, out, errors };
    for item in items {
        syn::visit::Visit::visit_item(&mut v, item);
    }
}

/// Every `import!` item of the workspace's crates, and the files that do not parse.
pub(crate) fn import_sites(root: &Path) -> Result<(Vec<ImportSite>, Vec<String>), String> {
    let mut crates: Vec<PathBuf> = crate::util::read_crate_dirs(root)
        .map_err(|e| e.to_string())?
        .flatten()
        .map(|e| e.path())
        .collect();
    crates.sort();
    let files: Vec<PathBuf> = crates
        .iter()
        .flat_map(|c| sources(&c.join("src")))
        .collect();
    let read = |f: &PathBuf| {
        let (mut sites, mut errors) = (Vec::new(), Vec::new());
        let text = std::fs::read_to_string(f).unwrap_or_default();
        if text.contains("import!") {
            match syn::parse_file(&text) {
                Ok(parsed) => walk_imports(&parsed.items, f, &mut sites, &mut errors),
                Err(e) => errors.push(format!("{}: {e}", f.display())),
            }
        }
        (sites, errors)
    };
    let all: Vec<_> = crate::util::deep(|| files.par_iter().map(read).collect());
    let (sites, errors): (Vec<_>, Vec<_>) = all.into_iter().unzip();
    Ok((sites.concat(), errors.concat()))
}

/// Each crate of the workspace that has sources, by its directory, with what [`scan`] reads of it or why it can't.
pub(crate) fn all_scanned(
    root: &Path,
) -> Result<Vec<(PathBuf, Result<CrateSource, String>)>, String> {
    let mut crates: Vec<PathBuf> = crate::util::read_crate_dirs(root)
        .map_err(|e| e.to_string())?
        .flatten()
        .map(|e| e.path())
        .filter(|d| d.join("src").is_dir())
        .collect();
    crates.sort();
    let read = |d: &PathBuf| (d.clone(), scan(d));
    Ok(crate::util::deep(|| crates.par_iter().map(read).collect()))
}

/// spec 016 FR8: each `#[slot]` import of a symbol a `#[lean_export]` defines names one with a
/// slot entry (`slot`): without it the import would take the C entry, silently.
pub(crate) fn check_slots(sites: &[ImportSite], crates: &[(PathBuf, CrateSource)]) -> Vec<String> {
    let wanted: std::collections::BTreeMap<&str, &ImportSite> = sites
        .iter()
        .filter(|s| s.slot)
        .map(|s| (s.symbol.as_str(), s))
        .collect();
    let mut exports: Vec<(String, bool, PathBuf, usize)> = Vec::new();
    for (_, src) in crates {
        for f in src.exports() {
            let a = f.args();
            if a.pending.is_none() {
                let line = f.attr.as_ref().map_or(f.line, |((l, _), _)| *l);
                exports.push((a.symbol(), a.slot, f.file.clone(), line));
            }
        }
    }
    slot_mismatches(&wanted, &exports)
}

/// The `#[slot]` imports (`wanted`: symbol, site) whose symbol's `#[lean_export]` (`exports`:
/// symbol, has a slot, file, line) has no slot entry.
fn slot_mismatches(
    wanted: &std::collections::BTreeMap<&str, &ImportSite>,
    exports: &[(String, bool, PathBuf, usize)],
) -> Vec<String> {
    exports
        .iter()
        .filter(|(sym, slot, ..)| !slot && wanted.contains_key(sym.as_str()))
        .map(|(sym, _, file, line)| {
            let i = wanted[sym.as_str()];
            format!(
                "{}:{}: the #[slot] import of {sym} calls the C entry: its #[lean_export] at {}:{line} has no `slot` (spec 016 FR8)",
                i.file.display(),
                i.line,
                file.display()
            )
        })
        .collect()
}

/// spec 016: every `lean_obj::import!` item of the workspace checked against its callee's
/// IR: the C arguments it passes (a parameter `T` owned, `&T` borrowed, a scalar, `_` erased, a
/// handle's slots borrowed unless listed `owned`) against the declaration's parameters (a void
/// one is no C argument): their number, and each one's ownership, so that no import borrows what
/// its callee consumes (a double free) or hands over what it only borrows (a leak). A `pap`'s
/// callee takes `arity` owned objects. Returns how many items were checked (an item whose symbol
/// no Lean module of `env` declares, a runtime C function, is not) and the mismatches.
pub(crate) fn check_imports(
    sites: &[ImportSite],
    env: &slean_ir::fileenv::FileEnv,
    search: &[PathBuf],
) -> Result<(usize, Vec<String>), String> {
    use slean_ir::interp::Env as _;
    use slean_ir::types::IrType;
    let mut errors = Vec::new();
    let needed: std::collections::HashSet<&str> = sites.iter().map(|s| s.symbol.as_str()).collect();
    let of_module = |m: &slean_ir::fileenv::ModuleInfo| {
        let mut params: Vec<(String, Vec<(IrType, bool)>)> = Vec::new();
        let Ok(ir) = crate::abi::calls::module_ir(search, &m.name.to_string()) else {
            return params;
        };
        for d in &ir.decls {
            let s = env
                .export_name(d.name())
                .unwrap_or_else(|| env.symbol_stem(d.name()));
            if needed.contains(s.as_str()) {
                let of = d.params().iter().map(|p| (p.ty.clone(), p.borrow));
                params.push((s, of.collect()));
            }
        }
        params
    };
    let modules = env.module_infos()?;
    let all: Vec<_> = crate::util::deep(|| modules.par_iter().map(of_module).collect());
    let params: HashMap<String, Vec<(IrType, bool)>> = all.into_iter().flatten().collect();
    let mut checked = 0;
    for s in sites {
        let Some(ps) = params.get(&s.symbol) else {
            continue;
        };
        checked += 1;
        let at = format!("{}:{}: import of {}", s.file.display(), s.line, s.symbol);
        errors.extend(
            import_mismatches(&s.passed, ps)
                .into_iter()
                .map(|e| format!("{at}: {e}")),
        );
    }
    Ok((checked, errors))
}

/// What differs between what an import passes (its C arguments, or a `pap`'s arity) and its
/// callee's IR parameters (a void one is no C argument); empty when they agree.
fn import_mismatches(
    passed: &Result<Vec<lean_abi::import::Passed>, usize>,
    params: &[(slean_ir::types::IrType, bool)],
) -> Vec<String> {
    use lean_abi::import::Passed;
    use slean_ir::types::IrType;
    let c: Vec<&(IrType, bool)> = params.iter().filter(|(t, _)| *t != IrType::Void).collect();
    let mut errors = Vec::new();
    match passed {
        Err(arity) => {
            if c.len() != *arity {
                errors.push(format!(
                    "pap of arity {arity}, but it takes {} C arguments",
                    c.len()
                ));
            } else if let Some(i) = c.iter().position(|(t, b)| t.is_scalar() || *b) {
                errors.push(format!(
                    "a pap's callee takes owned objects, but argument {i} is {}",
                    if c[i].0.is_scalar() {
                        "a scalar"
                    } else {
                        "borrowed"
                    }
                ));
            }
        }
        Ok(passed) => {
            if passed.len() != c.len() {
                errors.push(format!(
                    "passes {} C arguments, the IR takes {}",
                    passed.len(),
                    c.len()
                ));
                return errors;
            }
            for (i, (p, (t, borrow))) in passed.iter().zip(c.iter().copied()).enumerate() {
                let ok = match t {
                    IrType::Struct(..) | IrType::Union(..) => true,
                    // An irrelevant argument the callee neither reads nor releases: callers pass
                    // `box(0)`, as `_` or an owned `Obj`.
                    IrType::Erased => *p != Passed::Scalar,
                    // A tagged value (a boxed `_boxed` form's world): `box(0)` passes as `_`.
                    IrType::Tagged if *p == Passed::Erased => true,
                    t if t.is_scalar() => matches!(p, Passed::Scalar | Passed::Owned),
                    _ if *borrow => *p == Passed::Borrowed,
                    _ => *p == Passed::Owned,
                };
                if !ok {
                    let ir = match t {
                        IrType::Erased => "erased".to_string(),
                        t if t.is_scalar() => format!("a scalar ({t:?})"),
                        _ if *borrow => "borrowed (@&)".to_string(),
                        _ => "owned".to_string(),
                    };
                    errors.push(format!("C argument {i} is passed {p:?}, the IR's is {ir}"));
                }
            }
        }
    }
    errors
}

/// `cargo xtask abi-verify [--crate <crate>]..`: abi-gen's module tables with nothing written,
/// failing on any attribute whose ABI is not the IR's or any table that does not say what the IR
/// does.
pub fn verify_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut a = vec!["--verify".to_string()];
    a.extend(args);
    crate::abi_gen::run(a.into_iter())
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_abi::scan::{PortsTable, parse_table};
    use quote::ToTokens as _;

    /// spec 016: a source file that no other one names is found, and none of this tree's is one.
    #[test]
    fn each_source_file_is_compiled() {
        let root = std::env::temp_dir().join(format!("slean-not-compiled-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let write = |file: &str, text: &str| {
            let at = root.join("ports/x/src").join(file);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, text).unwrap();
        };
        write(
            "lib.rs",
            "pub mod a; // its\nmod within {\n    pub(crate) mod b;\n}\n#[path = \"d/for_.rs\"]\nmod other;\n\
             include!(\n    \"e.rs\"\n);\nmod f;\n#[cfg_attr(unix, path = \"h.rs\")]\nmod r#for;\n",
        );
        for file in [
            "a.rs",
            "within/b.rs",
            "a/c.rs",
            "d/for_.rs",
            "e.rs",
            "f/mod.rs",
            "for.rs",
            "h.rs",
            "bin/g.rs",
        ] {
            write(file, "");
        }
        assert_eq!(not_compiled(&root), [root.join("ports/x/src/a/c.rs")]);
        // (positive control: named, it's none)
        write("a.rs", "    pub mod c;\n");
        assert!(not_compiled(&root).is_empty());
        std::fs::remove_dir_all(&root).unwrap();

        assert_eq!(
            not_compiled(&crate::util::repo_root()),
            Vec::<PathBuf>::new()
        );
    }

    /// spec 040 FR126: the functions that `oracle ports` asks are those of the tree, constants and derived instances
    /// among them.
    #[test]
    fn the_ported_functions_of_the_tree_are_found() {
        let of = ported(&crate::util::repo_root()).unwrap();
        for f in [
            "Lean.NameMap.filter",
            "Std.Time.PlainDate.instRepr",
            "Lean.Data.AC.instBEqExpr",
        ] {
            assert!(of.contains(f), "{f}");
        }
        assert!(of.len() > 20_000, "{}", of.len());
    }

    /// spec 016 FR8: a `#[slot]` import of a symbol whose `#[lean_export]` has no `slot` is an
    /// error naming both sites; one whose export has it, or whose symbol no export defines (a
    /// runtime C function, an `export!` block's port), is not.
    #[test]
    fn a_slot_import_needs_an_export_with_a_slot() {
        let site = |sym: &str| ImportSite {
            file: PathBuf::from("a.rs"),
            line: 3,
            symbol: sym.into(),
            passed: Ok(Vec::new()),
            slot: true,
        };
        let (f, g, h) = (site("l_f"), site("l_g"), site("lean_c_fn"));
        let wanted: std::collections::BTreeMap<&str, &ImportSite> =
            [("l_f", &f), ("l_g", &g), ("lean_c_fn", &h)]
                .into_iter()
                .collect();
        let exports = vec![
            ("l_f".to_string(), false, PathBuf::from("b.rs"), 10),
            ("l_g".to_string(), true, PathBuf::from("b.rs"), 20),
            ("l_unused".to_string(), false, PathBuf::from("b.rs"), 30),
        ];
        let errors = slot_mismatches(&wanted, &exports);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(
            errors[0].starts_with("a.rs:3: the #[slot] import of l_f"),
            "{errors:?}"
        );
        assert!(errors[0].contains("b.rs:10"), "{errors:?}");
    }

    /// spec 016: a closed constant (`lean_obj::lean_const!`, lean-obj's exported macro) in its
    /// module's `lean_consts` is scanned from its expansion: the function it defines, with its
    /// attributes.
    #[test]
    fn compact_constants_are_functions_of_their_crate() {
        let root = std::env::temp_dir().join(format!("lean-scan-cst-{}", std::process::id()));
        let obj = root.join("engines/lean-obj/src");
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&obj).unwrap();
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(
            obj.join("lib.rs"),
            include_str!("../../engines/lean-obj/src/cst.rs"),
        )
        .unwrap();
        std::fs::write(src.join("lib.rs"), "pub mod m;\n").unwrap();
        std::fs::write(
            src.join("m.rs"),
            "pub mod lean_consts {\n    use lean_obj::cst::boxed;\n    lean_obj::lean_const! { pub c_l_m_x \"M.x\" = { boxed(0) } }\n    lean_obj::lean_const! {\n    /// doc\n    #[lean_obj::lean_export(\"M.y\")]\n    pub(crate) c_l_m_y = { let x_1 = boxed(1); x_1 } }\n}\n",
        )
        .unwrap();
        let c = scan(&root.join("crates/c")).unwrap();
        let fns: Vec<&str> = c.fns.iter().map(|f| f.rust.as_str()).collect();
        assert_eq!(fns, ["m::lean_consts::c_l_m_x", "m::lean_consts::c_l_m_y"]);
        let leans: Vec<&str> = c.exports().map(|f| f.args().lean.as_str()).collect();
        assert_eq!(leans, ["M.y"]);
        assert!(c.fns.iter().all(|f| f.generated()));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: the scanner reads a function's every `#[lean_export]` (one site each, as a
    /// declaration and its `_redArg` may share a function), a `pub use crate::…::f as g;`
    /// re-export (a declaration ported under another name), a module named after a keyword
    /// (`r#impl`), and an alias's target type.
    #[test]
    fn the_scanner_reads_every_way_a_function_is_named() {
        let root = std::env::temp_dir().join(format!("lean-scan-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(
            src.join("lib.rs"),
            "pub mod r#impl;\npub use crate::r#impl::f as g;\n",
        )
        .unwrap();
        std::fs::write(
            src.join("impl.rs"),
            "type Al = AssocList<Obj, Obj>;\n#[lean_obj::lean_export(\"A.f\")]\n#[lean_obj::lean_export(\"A.f._redArg\")]\npub fn f(a: &Al) -> bool { true }\n#[lean_obj::lean_export(\"Float.abs\", symbol = \"fabs\", boxed)]\npub fn abs(x: f64) -> f64 { x.abs() }\npub mod exports {\n    pub use super::{f, abs as fabs};\n}\nmod inner {\n    pub fn h() {}\n}\npub use inner::h;\n",
        )
        .unwrap();
        let c = scan(&root.join("crates/c")).unwrap();
        let leans: Vec<&str> = c.exports().map(|f| f.args().lean.as_str()).collect();
        assert_eq!(leans, ["A.f", "A.f._redArg", "Float.abs"]);
        assert!(
            c.exports()
                .all(|f| f.rust == "r#impl::f" || f.rust == "r#impl::abs")
        );
        let aliases: Vec<(&str, &str)> = c
            .aliases
            .iter()
            .map(|(a, t, ..)| (a.as_str(), t.as_str()))
            .collect();
        assert_eq!(
            aliases,
            [
                ("r#impl::exports::f", "r#impl::f"),
                ("r#impl::exports::fabs", "r#impl::abs"),
                ("r#impl::h", "r#impl::inner::h"),
                ("g", "r#impl::f")
            ]
        );
        assert!(render_text(&c).contains("\nFloat.abs = r#impl::abs\n"));
        let f = c.exports().next().unwrap();
        assert_eq!((f.rename())("Al"), "AssocList");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: a function the crate's own macro writes is scanned from the macro's
    /// expansion, with the attribute its invocation forwards; an inline attribute is rewritten in
    /// place there; a macro that cannot carry one is an error, not a lost port.
    #[test]
    fn a_macro_written_function_takes_its_attribute_in_the_invocation() {
        let root = std::env::temp_dir().join(format!("lean-mbe-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&src).unwrap();
        let lib = src.join("lib.rs");
        std::fs::write(
            &lib,
            "macro_rules! infos {\n    ($($(#[$m:meta])* $f:ident => $v:expr),* $(,)?) => {\n        $( $(#[$m])* pub fn $f(t: &Obj) -> Obj { t.clone() } )*\n    };\n}\n\ninfos!(#[lean_obj::lean_export(\"X.a\")] a => 1, b => 2);\n",
        )
        .unwrap();
        let dir = root.join("crates/c");
        let c = scan(&dir).unwrap();
        let names: Vec<&str> = c.fns.iter().map(|f| f.rust.as_str()).collect();
        assert_eq!(names, ["a", "b"]);
        let a = c.exports().next().unwrap();
        assert_eq!((a.rust.as_str(), a.args().lean.as_str()), ("a", "X.a"));
        let edit = ExportArgs {
            lean: "X.a2".into(),
            ..Default::default()
        };
        let texts = edited_texts(&[(a.clone(), edit)]).unwrap();
        assert!(
            texts[&lib].contains("infos!(#[lean_obj::lean_export(\"X.a2\")] a => 1"),
            "{}",
            texts[&lib]
        );
        // A macro that forwards no attribute: its invocation no longer matches.
        std::fs::write(
            &lib,
            "macro_rules! plain {\n    ($($f:ident),*) => { $( pub fn $f(t: Obj) -> Obj { t } )* };\n}\n\nplain!(#[lean_obj::lean_export(\"X.c\")] c);\n",
        )
        .unwrap();
        let e = scan(&dir).err().expect("an unread port");
        assert!(e.contains("`plain!` carries #[lean_export]"), "{e}");
        std::fs::remove_dir_all(&root).unwrap();
    }

    fn site(src: &str) -> FnSite {
        let f: syn::ItemFn = syn::parse_str(src).unwrap();
        FnSite {
            file: PathBuf::from("x.rs"),
            rust: format!("m::{}", f.sig.ident),
            line: 1,
            indent: String::new(),
            signature: f.sig.to_token_stream().to_string(),
            attr: None,
            renames: Default::default(),
            inline: None,
            derived_item: None,
        }
    }

    /// spec 016: a generated function's attribute is derived from abi-gen's port block, expanding
    /// back to it (here an enumeration argument, an `IO` function's world and a `_redArg` form).
    #[test]
    fn an_attribute_from_a_port_block_expands_back_to_it() {
        let block = "    port \"X.f\" = crate::m::f {\n        fn l_X_f(x0: u8 as lean_types::E, x1: &lean_types::Context, x2: lean_types::State, x3: void) -> eio lean_types::Prod<lean_obj::Nat, lean_types::State>;\n        boxed l_X_f___boxed;\n        red_arg l_X_f___redArg(x1 borrowed, x2, void) boxed l_X_f___redArg___boxed;\n    }\n";
        let f = site("fn f(e: E, c: &Context, s: State) -> M<Nat> { todo!() }");
        let base = ExportArgs {
            lean: "X.f".into(),
            ..Default::default()
        };
        let a = args_from_block(block, &f, &base).unwrap();
        assert_eq!(
            a.render(),
            "\"X.f\", io, boxed, red_arg(x1 borrowed, x2, void), red_arg_boxed, repr(x0 = u8)"
        );
    }

    /// spec 016: an argument or result the function takes as another type than the IR's C one
    /// (`impl Borrow<Name>` for `&Name`, an enumeration's view for its `u16`) gets the block's C type
    /// (`types(x0 = "…", ret = "…")`), so its glue converts as the block's did.
    #[test]
    fn a_converted_argument_takes_the_irs_type() {
        // A monadic function whose `EIO` result is a type alias the expansion cannot see through
        // (`type R = Result<(), Exception>`): the IR's `()` is named.
        let block = "    port \"X.d\" = crate::m::d {\n        fn l_X_d(x0: lean_types::init::prelude::Name, x1: lean_obj::Nat, x2: slot, x3: slot cell, x4: void) -> eio () via lean_types::monad::CoreM<'_>;\n        boxed l_X_d___boxed;\n    }\n";
        let f =
            site("fn d(m: &mut lean_types::monad::CoreM<'_>, a: Name, p: Nat) -> R { todo!() }");
        let base = ExportArgs {
            lean: "X.d".into(),
            ..Default::default()
        };
        let a = args_from_block(block, &f, &base).unwrap();
        assert_eq!(a.ret_type.as_deref(), Some("()"), "{}", a.render());
        let block = "    port \"X.k\" = crate::m::k {\n        fn l_X_k(x0: &lean_types::init::prelude::Name, x1: u16) -> u16;\n    }\n";
        let f = site("fn k(n: impl std::borrow::Borrow<Name>, s: State) -> State { todo!() }");
        let base = ExportArgs {
            lean: "X.k".into(),
            ..Default::default()
        };
        let a = args_from_block(block, &f, &base).unwrap();
        assert_eq!(
            a.types,
            [
                (0, "&lean_types::init::prelude::Name".to_string()),
                (1, "u16".to_string())
            ]
        );
        assert_eq!(a.ret_type.as_deref(), Some("u16"));
        let back: ExportArgs = syn::parse_str(&a.render()).unwrap();
        assert_eq!(back, a);
    }

    /// spec 016: a module declared with `#[path = "…"]` (`#[path = "for_.rs"] pub mod r#for;`)
    /// is scanned under its declared name, not its file's.
    #[test]
    fn a_path_attribute_names_the_module() {
        let root = std::env::temp_dir().join(format!("lean-pathattr-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(src.join("outer")).unwrap();
        std::fs::write(
            src.join("lib.rs"),
            "pub mod outer {\n    #[path = \"for_.rs\"]\n    pub mod r#for;\n}\n",
        )
        .unwrap();
        std::fs::write(
            src.join("outer/for_.rs"),
            "#[lean_obj::lean_export(\"A.f\")]\npub fn f(x: Obj) -> Obj { x }\n",
        )
        .unwrap();
        let c = scan(&root.join("crates/c")).unwrap();
        let rust: Vec<&str> = c.exports().map(|f| f.rust.as_str()).collect();
        assert_eq!(rust, ["outer::r#for::f"]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: a macro invocation carrying a `#[lean_export]` the scanner cannot read (its
    /// macro unknown or unreadable, its tokens no items) is an error, not a port list silently
    /// short of its ports; a generated `lean_globals.rs` that `#[path]` declares stays unscanned.
    #[test]
    fn an_unreadable_invocation_of_a_port_is_an_error() {
        let root = std::env::temp_dir().join(format!("lean-unread-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(src.join("gen")).unwrap();
        std::fs::write(
            src.join("lib.rs"),
            "#[path = \"gen/lean_globals.rs\"]\nmod lean_globals;\nunknown! { #[lean_obj::lean_export(\"A.f\")] f => g }\n",
        )
        .unwrap();
        std::fs::write(
            src.join("gen/lean_globals.rs"),
            "#[lean_obj::lean_export(\"A.g\")]\npub fn g() -> u8 { 0 }\n",
        )
        .unwrap();
        let e = scan(&root.join("crates/c"))
            .err()
            .expect("an unread port is an error");
        assert!(e.contains("`unknown!` carries #[lean_export]"), "{e}");
        // An attribute where none is looked for: on a method, in a function's body, in a `const`'s block. (The macro says nothing in slean-lean.)
        let on = "#[lean_obj::lean_export(\"A.f\")]\n    pub fn f() -> u8 { 0 }";
        let hidden = [
            format!("struct S;\nimpl S {{\n    {on}\n}}\n"),
            format!("fn g() -> u8 {{\n    if true {{ return 1 }}\n    {on}\n    f()\n}}\n"),
            format!("const _: () = {{\n    mod m {{\n    {on}\n    }}\n}};\n"),
        ];
        for (text, line) in hidden.iter().zip([3, 3, 3]) {
            std::fs::write(src.join("lib.rs"), text).unwrap();
            let e = scan(&root.join("crates/c")).err();
            let e = e.unwrap_or_else(|| panic!("an unread port is an error: {text}"));
            assert!(
                e.contains(&format!("lib.rs:{line}: #[lean_export] goes on")),
                "{e}"
            );
        }
        std::fs::write(
            src.join("lib.rs"),
            "#[path = \"gen/lean_globals.rs\"]\nmod lean_globals;\n",
        )
        .unwrap();
        assert!(scan(&root.join("crates/c")).unwrap().fns.is_empty());
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: an argument a function takes generically (`P0`) gets the block's C type
    /// (`types(x0 = "…")`), so its attribute expands to the IR's block — a borrowed list here.
    #[test]
    fn a_generic_argument_takes_the_irs_type() {
        let block = "    port \"Lean.Syntax.instReprTSyntax.repr\" = crate::m::r {\n        fn l_Lean_Syntax_instReprTSyntax_repr(x0: &lean_types::List<lean_types::init::prelude::Name>, x1: lean_types::init::prelude::TSyntax, x2: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format;\n        boxed l_Lean_Syntax_instReprTSyntax_repr___boxed;\n    }\n";
        let f = site("fn r<P0>(_p0: P0, x: TSyntax, prec: &Nat) -> Format { todo!() }");
        let base = ExportArgs {
            lean: "Lean.Syntax.instReprTSyntax.repr".into(),
            ..Default::default()
        };
        let a = args_from_block(block, &f, &base).unwrap();
        assert_eq!(
            a.types,
            [(
                0,
                "&lean_types::List<lean_types::init::prelude::Name>".to_string()
            )]
        );
        assert_eq!(
            a.render(),
            "\"Lean.Syntax.instReprTSyntax.repr\", boxed, types(x0 = \"&lean_types::List<lean_types::init::prelude::Name>\")"
        );
        let back: ExportArgs = syn::parse_str(&a.render()).unwrap();
        assert_eq!(back, a);
    }

    /// spec 016: an `@[extern]` declaration's attribute (`symbol = "<C symbol>"`) is checked
    /// against abi-gen's `native fn` item, which it replaces, its entries kept by the module; one
    /// without the extern's symbol is an error (positive control), and an item no attribute covers
    /// stays.
    #[test]
    fn an_extern_s_attribute_is_checked_against_its_native_item() {
        let natives = "    native fn fabs(x0: f64) -> f64 = crate::m::abs boxed l_Float_abs___boxed;\n    native fn fabsf(x0: f32) -> f32 = crate::m::absf boxed l_Float32_abs___boxed;\n";
        let attributed = |args: &str| {
            let mut f = site("fn abs(x: f64) -> f64 { x.abs() }");
            f.attr = Some(((1, 1), syn::parse_str::<ExportArgs>(args).unwrap()));
            let mut c = CrateSource::default();
            c.fns.push(f);
            c
        };
        let c = attributed("\"Float.abs\", symbol = \"fabs\", boxed");
        let mut check = Check::default();
        let left = check_natives(natives, &Exports::of(&c), &mut check);
        assert!(check.errors.is_empty(), "{:?}", check.errors);
        assert_eq!(left, natives.lines().nth(1).unwrap().to_string() + "\n");
        assert_eq!(check.native_keep, ["fabs", "l_Float_abs___boxed"]);
        let kept = check_items("", &Exports::of(&c), "M", &mut check);
        assert_eq!(kept, "    keep [fabs, l_Float_abs___boxed];\n");
        let c = attributed("\"Float.abs\", boxed");
        let mut check = Check::default();
        check_natives(natives, &Exports::of(&c), &mut check);
        assert!(
            check.errors.iter().any(|e| e.contains("symbol = \"fabs\"")),
            "{:?}",
            check.errors
        );
    }

    /// spec 016 FR15: a `lean_ports!` table's `unreferenced` mark for a declaration an attribute
    /// ports is stale; a pending attribute or another declaration's mark is not (positive control).
    #[test]
    fn a_mark_beside_an_attribute_is_stale() {
        let mut c = CrateSource::default();
        let mut f = site("fn f(x: Name) -> Name { todo!() }");
        f.attr = Some(((1, 1), syn::parse_str::<ExportArgs>("\"A.f\"").unwrap()));
        let mut g = site("fn g(x: Name) -> Name { todo!() }");
        g.attr = Some((
            (1, 1),
            syn::parse_str::<ExportArgs>("\"A.g\", pending = \"why\"").unwrap(),
        ));
        c.fns.extend([f, g]);
        c.table.unreferenced = ["A.f", "A.g", "A.h"]
            .map(|d| (d.to_string(), "oracle refscan: no reference".to_string()))
            .to_vec();
        let stale = stale_marks(&c);
        assert_eq!(stale.len(), 1, "{stale:?}");
        assert!(stale[0].contains("\"A.f\""), "{stale:?}");
    }

    /// spec 016 FR6, FR15: an argument that the function borrows and the IR hands over is one of `lends`, which the attribute that abi-gen
    /// writes names. An attribute without it is refused, loudly (the object would never be freed), and so is one with it where the IR only lends
    /// the object (it would be freed twice).
    #[test]
    fn a_borrow_the_ir_does_not_have_is_refused() {
        let block = |ty: &str| {
            format!(
                "    port \"X.g\" = crate::m::g {{\n        fn l_X_g(x0: {ty}) -> bool;\n        boxed l_X_g___boxed;\n    }}\n"
            )
        };
        let f = site("fn g(n: &Name) -> bool { todo!() }");
        let base = ExportArgs {
            lean: "X.g".into(),
            ..Default::default()
        };
        let lends = |ty: &str| args_from_block(&block(ty), &f, &base).unwrap();
        assert_eq!(lends("lean_types::Name").lends, [0]);
        assert!(lends("&lean_types::Name").lends.is_empty());
        for (ty, other, why) in [
            (
                "lean_types::Name",
                "&lean_types::Name",
                "x0: &Name (IR: Name)",
            ),
            (
                "&lean_types::Name",
                "lean_types::Name",
                "x0: Name (IR: &Name)",
            ),
        ] {
            let expected = Skeleton::parse(&block(ty), &|s: &str| s.to_string()).unwrap();
            let right = actual_skeleton(&f, &lends(ty)).unwrap().unwrap();
            assert!(abi_differences(&expected, &right).is_empty());
            let wrong = actual_skeleton(&f, &lends(other)).unwrap().unwrap();
            assert_eq!(abi_differences(&expected, &wrong), [why]);
        }
    }

    /// spec 016: in C an object argument is a `lean_object*`: two views of one ownership agree
    /// (an alias, a type argument left out), a borrow and an owned one or an object and a scalar do
    /// not; `()` is `box(0)`, an object.
    #[test]
    fn object_views_of_one_ownership_agree() {
        assert!(param_matches("LeanEnvironment", "Environment"));
        assert!(param_matches("&Trie<Obj>", "&Trie"));
        assert!(param_matches(
            "Expr",
            "impl std :: borrow :: Borrow < Expr >"
        ));
        assert!(!param_matches("&Name", "Name"));
        assert!(!param_matches("usize", "Obj"));
        assert!(!param_matches("u8 as Kind", "Kind"));
        assert_eq!(ret_class("eio ()"), ret_class("eio Obj"));
        // An `EIO` result's value is boxed in the result object, whatever its type (`Lake.Script.run`
        // returns `Boxed<u32>` for the IR's `eio u32`); a plain scalar result is no object.
        assert_eq!(ret_class("eio u32"), ret_class("eio Boxed<u32>"));
        assert_ne!(ret_class("u8"), ret_class("Obj"));
    }

    /// spec 016: an import's ownership is checked against its callee's IR: a borrow of what
    /// the callee consumes (`Expr.numObjs e`, Dec 16: a double free), an owned argument it only
    /// borrows (a leak), a missing argument, and a pap's arity are each reported; `_` and an owned
    /// `box(0)` pass an erased argument, `_` a `_boxed` form's world.
    #[test]
    fn an_imports_ownership_is_the_irs() {
        use lean_abi::import::Passed::*;
        use slean_ir::types::IrType;
        let obj = |borrow| (IrType::Object, borrow);
        // `Lean.Expr.numObjs (e : Expr) : IO Nat`: `(Object, Void)`.
        let num_objs = [obj(false), (IrType::Void, false)];
        assert_eq!(
            import_mismatches(&Ok(vec![Borrowed]), &num_objs),
            ["C argument 0 is passed Borrowed, the IR's is owned"]
        );
        assert!(import_mismatches(&Ok(vec![Owned]), &num_objs).is_empty());
        assert_eq!(
            import_mismatches(&Ok(vec![Owned]), &[obj(true)]),
            ["C argument 0 is passed Owned, the IR's is borrowed (@&)"]
        );
        let boxed = [obj(false), obj(false), (IrType::Tagged, false)];
        assert_eq!(
            import_mismatches(&Ok(vec![Owned, Owned]), &boxed),
            ["passes 2 C arguments, the IR takes 3"]
        );
        assert!(import_mismatches(&Ok(vec![Owned, Owned, Erased]), &boxed).is_empty());
        assert!(
            import_mismatches(
                &Ok(vec![Owned, Erased]),
                &[(IrType::Erased, false), obj(false)]
            )
            .len()
                == 1
        );
        assert!(
            import_mismatches(
                &Ok(vec![Owned, Owned]),
                &[(IrType::Erased, false), obj(false)]
            )
            .is_empty()
        );
        assert_eq!(
            import_mismatches(&Err(3), &[obj(false), obj(false), obj(false), obj(false)]),
            ["pap of arity 3, but it takes 4 C arguments"]
        );
    }

    /// spec 016 FR16: every `import!` of a file is checked, wherever it sits: at the top, in a
    /// function's nested block (where v4.37's `simpArith` pap, with v4.36's arity 14 for the IR's
    /// 15, went unchecked), in a closure, in an `impl`'s function and in an item macro the default
    /// version compiles; not in one it does not compile. Positive control: the nested pap's wrong
    /// arity is reported.
    #[test]
    fn imports_are_checked_wherever_they_sit() {
        use slean_ir::types::IrType;
        let src = r#"
            lean_obj::import! { pap fn top() -> Closure = "l_top" / 1; }
            fn f(d: Obj) -> Closure {
                let _ = &d;
                {
                    lean_obj::import! { pap fn p(d: Obj) -> Closure = "l_nested___boxed" / 14; }
                    p(d)
                }
            }
            fn g() -> Obj {
                let h = || {
                    lean_obj::import! { fn c(x: Obj) -> Obj = "l_in_closure"; }
                    c(Obj::boxed(0))
                };
                h()
            }
            struct S;
            impl S {
                fn m() {
                    lean_obj::import! { fn i(x: &Obj) -> Obj = "l_in_impl"; }
                }
            }
            lean_items! { lean_obj::import! { fn v(x: Obj) -> Obj = "l_in_items"; } }
        "#;
        let parsed = syn::parse_file(src).unwrap();
        let (mut sites, mut errors) = (Vec::new(), Vec::new());
        walk_imports(&parsed.items, Path::new("f.rs"), &mut sites, &mut errors);
        assert!(errors.is_empty(), "{errors:?}");
        let symbols: Vec<&str> = sites.iter().map(|s| s.symbol.as_str()).collect();
        assert_eq!(
            symbols,
            [
                "l_top",
                "l_nested___boxed",
                "l_in_closure",
                "l_in_impl",
                "l_in_items"
            ]
        );
        let nested = &sites[1];
        assert_eq!(nested.passed, Err(14));
        let params = vec![(IrType::Object, false); 15];
        assert_eq!(
            import_mismatches(&nested.passed, &params),
            ["pap of arity 14, but it takes 15 C arguments"]
        );
    }

    /// spec 016: a crate's table names another crate's attributed function (`export`): it is
    /// this crate's port, read from that function's attribute, and not its own crate's.
    #[test]
    fn an_export_entry_names_another_crates_function() {
        let root = std::env::temp_dir().join(format!("lean-export-{}", std::process::id()));
        let a = root.join("crates/a/src");
        let b = root.join("crates/b/src");
        std::fs::create_dir_all(a.join("m")).unwrap();
        std::fs::create_dir_all(&b).unwrap();
        std::fs::write(
            a.join("lib.rs"),
            "pub mod m;\n#[lean_obj::lean_export(\"A.own\")]\npub fn own(n: Name) -> Name { n }\n",
        )
        .unwrap();
        std::fs::write(
            a.join("m.rs"),
            "#[lean_obj::lean_export(\"X.f\", boxed)]\npub fn f(n: &Name) -> bool { true }\n",
        )
        .unwrap();
        std::fs::write(
            b.join("lib.rs"),
            "lean_obj::lean_ports! {\n    export \"X.f\" = ::a::m::f;\n}\n",
        )
        .unwrap();
        std::fs::write(b.join("module_init.rs"), EMPTY_TABLE_FOR_TEST).unwrap();
        let sb = scan(&root.join("crates/b")).unwrap();
        let t = render_text(&sb);
        assert!(t.contains("X.f = ::a::m::f\n"), "{t}");
        let f = sb.exports().find(|f| f.args().lean == "X.f").unwrap();
        assert_eq!(f.args().render(), "\"X.f\", boxed");
        let sa = scan(&root.join("crates/a")).unwrap();
        let own: Vec<&str> = sa.exports().map(|f| f.args().lean.as_str()).collect();
        assert_eq!(own, ["A.own"]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: the functions `#[derive(LakeConfig)]` writes are scanned from the
    /// item's description, attributed under the item's `export` flag (with its options) only.
    #[test]
    fn a_lake_configuration_s_functions_take_the_export_flag() {
        let root = std::env::temp_dir().join(format!("lean-lakecfg-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&src).unwrap();
        let lib = src.join("lib.rs");
        let item = |flag: &str| {
            format!(
                "#[derive(lean_derive::LakeConfig)]\n#[lake({flag}config = \"Lake.XConfig\", to_toml(x_1: Name, cfg: Obj, acc: Obj))]\nstruct XConfig {{}}\n"
            )
        };
        let dir = root.join("crates/c");
        std::fs::write(&lib, item("")).unwrap();
        let c = scan(&dir).unwrap();
        assert_eq!(c.fns.len(), 1);
        assert_eq!(c.fns[0].rust, "x_config_to_toml");
        assert!(c.fns[0].attr.is_none());
        let lean = "_private.Lake.CLI.Translate.Toml.0.Lake.XConfig.toToml";
        std::fs::write(&lib, item("export(to_toml(boxed)), ")).unwrap();
        let c = scan(&dir).unwrap();
        let boxed = ExportArgs {
            lean: lean.into(),
            boxed: true,
            ..Default::default()
        };
        assert_eq!(c.exports().next().map(|f| f.args()), Some(&boxed));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: an attribute the invocation writes before the function's visibility
    /// (`lean_const! { #[..] pub c "X" = … }`) is read where a matcher's
    /// `$(#[$m:meta])* $vis:vis $name:ident` forwards it.
    #[test]
    fn an_attribute_goes_before_the_invocations_visibility() {
        let root = std::env::temp_dir().join(format!("lean-vis-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(
            src.join("lib.rs"),
            "macro_rules! k {\n    ($(#[$m:meta])* $vis:vis $name:ident $lean:literal = $body:expr) => {\n        $(#[$m])* $vis fn $name() -> Obj { $body }\n    };\n}\n\nk! { #[lean_obj::lean_export(\"X.c\")] pub c \"X.c\" = { todo!() } }\n",
        )
        .unwrap();
        let c = scan(&root.join("crates/c")).unwrap();
        let leans: Vec<(&str, &str)> = c
            .exports()
            .map(|f| (f.rust.as_str(), f.args().lean.as_str()))
            .collect();
        assert_eq!(leans, [("c", "X.c")]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: a port list's `derived ::module` line reads as one port line per function that
    /// module's `#[derive(Lean..)]` items define, instantiated with the crate's runtime (an instance
    /// that is the closure over its method stays a generated derived function); a pending line's
    /// entries are pending.
    #[test]
    fn a_derived_line_reads_as_its_modules_derived_exports() {
        let root = std::env::temp_dir().join(format!("lean-derived-{}", std::process::id()));
        let lt = root.join("ports/lean-types/src/lean");
        std::fs::create_dir_all(&lt).unwrap();
        std::fs::write(
            lt.join("message.rs"),
            "#[lean_obj::lean_enum(\"Lean.MessageSeverity\")]\n#[derive(LeanBEq)]\npub enum MessageSeverity { Information, Warning, Error }\n",
        )
        .unwrap();
        let rt = "crate::derive_rt::Rt";
        let text = "Lean.Foo = foo\n# --- derived ---\nderived ::lean_types::lean::message\n";
        // The instance's method, then the enumeration's eliminators: `.elim` per constructor,
        // generic in its minor premise (its motive erased), and `ctorElim`.
        let entries = "Lean.instBEqMessageSeverity.beq = ::lean_types::lean::message::lean_inst_beq_message_severity_beq::<crate::derive_rt::Rt>\nLean.MessageSeverity.information.elim = ::lean_types::lean::message::lean_message_severity_information_elim::<crate::derive_rt::Rt, _>\nLean.MessageSeverity.warning.elim = ::lean_types::lean::message::lean_message_severity_warning_elim::<crate::derive_rt::Rt, _>\nLean.MessageSeverity.error.elim = ::lean_types::lean::message::lean_message_severity_error_elim::<crate::derive_rt::Rt, _>\nLean.MessageSeverity.ctorElim = ::lean_types::lean::message::lean_message_severity_ctor_elim::<crate::derive_rt::Rt, _, _>\n";
        assert_eq!(
            expand_derived(&root, text, rt).unwrap(),
            format!("Lean.Foo = foo\n# --- derived ---\n{entries}")
        );
        let pending = "# pending (why): derived ::lean_types::lean::message\n";
        let pending_entries: String = entries
            .lines()
            .map(|l| format!("# pending (why): {l}\n"))
            .collect();
        assert_eq!(expand_derived(&root, pending, rt).unwrap(), pending_entries);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: a table's `derived ::lean_types::m::{"Lean.T"}` line instantiates the listed
    /// items by their macros where the table sits: their functions are the crate's attributed
    /// ports (in the derived section), the line expands to no port line, its text (the
    /// `in "Lean.M"` tail included) reads and renders back, and an item belongs to one crate's
    /// list.
    #[test]
    fn a_listed_derived_item_is_its_instantiation_s_attributes() {
        let root = std::env::temp_dir().join(format!("lean-derived-list-{}", std::process::id()));
        let lt = root.join("ports/lean-types/src/lean");
        std::fs::create_dir_all(&lt).unwrap();
        std::fs::write(
            lt.join("message.rs"),
            "#[lean_obj::lean_enum(\"Lean.MessageSeverity\")]\n#[derive(LeanBEq)]\npub enum MessageSeverity { Information, Warning, Error }\n",
        )
        .unwrap();
        let c = root.join("crates/c");
        std::fs::create_dir_all(c.join("src")).unwrap();
        std::fs::write(c.join("src/module_init.rs"), EMPTY_TABLE_FOR_TEST).unwrap();
        std::fs::write(
            c.join("src/lib.rs"),
            "lean_obj::lean_ports! {\n    derived ::lean_types::lean::message::{\"Lean.MessageSeverity\"};\n}\n",
        )
        .unwrap();
        let src = scan(&c).unwrap();
        assert_eq!(
            src.table.derived,
            ["::lean_types::lean::message::{\"Lean.MessageSeverity\"}"]
        );
        assert!(src.derived.is_empty());
        let beq = src
            .exports()
            .find(|f| f.args().lean == "Lean.instBEqMessageSeverity.beq")
            .expect("the instance's method, from its instantiation");
        assert_eq!(beq.rust, "lean_inst_beq_message_severity_beq");
        assert_eq!(beq.derived_item.as_deref(), Some("Lean.MessageSeverity"));
        let text = render_text(&src);
        let section = text
            .split_once(crate::abi_gen::DERIVED_SECTION.begin)
            .unwrap()
            .1;
        assert!(
            section
                .contains("Lean.instBEqMessageSeverity.beq = lean_inst_beq_message_severity_beq"),
            "{text}"
        );
        assert!(
            !expand_derived(&root, &text, "crate::derive_rt::Rt")
                .unwrap()
                .contains("::lean_types::lean::message::lean_inst_beq")
        );
        // The Lean module of the listed items' nullary exports (`in "Lean.M"`) round-trips through
        // the table, its text canonical.
        let mut with_module = PortsTable::default();
        parse_table(
            "derived ::lean_types::lean::message::{\"Lean.MessageSeverity\"} in \"Lean.Message\";"
                .parse()
                .unwrap(),
            &mut with_module,
        )
        .unwrap();
        let line = DerivedLine::parse(&with_module.derived[0]);
        assert_eq!(
            line,
            DerivedLine {
                path: "::lean_types::lean::message".into(),
                items: Some(vec!["Lean.MessageSeverity".into()]),
                module: Some("Lean.Message".into()),
            }
        );
        assert_eq!(
            line.render(),
            "::lean_types::lean::message::{\"Lean.MessageSeverity\"} in \"Lean.Message\""
        );
        // A second crate listing the same item.
        let d = root.join("crates/d");
        std::fs::create_dir_all(d.join("src")).unwrap();
        std::fs::write(d.join("src/module_init.rs"), EMPTY_TABLE_FOR_TEST).unwrap();
        std::fs::write(
            d.join("src/lib.rs"),
            std::fs::read_to_string(c.join("src/lib.rs")).unwrap(),
        )
        .unwrap();
        let read = |(dir, of): (PathBuf, Result<CrateSource, String>)| (dir, of.unwrap());
        let all = all_scanned(&root).unwrap().into_iter().map(read);
        let e = check_derived_unique(&all.collect::<Vec<_>>()).unwrap_err();
        assert!(e.contains("\"Lean.MessageSeverity\""), "{e}");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: an attributed crate's port list reads as ports.txt did: hand entries, the
    /// table, then the derived section.
    #[test]
    fn the_port_list_reads_from_attributes() {
        let mut c = CrateSource::default();
        let mut f = site("fn f(x: Name) -> Name { todo!() }");
        f.attr = Some((
            (1, 1),
            ExportArgs {
                lean: "Lean.f".into(),
                pending: Some("why".into()),
                ..Default::default()
            },
        ));
        let mut d = site("fn lean_inst() -> Obj { todo!() }");
        d.rust = "lean_inst".into();
        d.derived_item = Some("Lean.T".into());
        d.attr = Some((
            (1, 1),
            ExportArgs {
                lean: "Lean.inst".into(),
                ..Default::default()
            },
        ));
        c.fns = vec![f, d];
        c.table.modules.push("Lean.M".into());
        let t = render_text(&c);
        let ports = crate::abi::calls::exports::read_ports(&t).unwrap();
        assert_eq!(ports.len(), 3);
        assert!(t.contains("# pending (why): Lean.f = m::f\n"));
        assert!(t.contains("Lean.M = module\n"));
        assert!(t.contains(&format!(
            "{}\nLean.inst = lean_inst\n{}",
            crate::abi_gen::DERIVED_SECTION.begin,
            crate::abi_gen::DERIVED_SECTION.end
        )));
        // The table's `derived` modules head the derived section, as a ports.txt's.
        c.table.derived.push("::lean_types::lean::message".into());
        assert!(render_text(&c).contains(&format!(
            "{}\nderived ::lean_types::lean::message\nLean.inst = lean_inst\n",
            crate::abi_gen::DERIVED_SECTION.begin
        )));
    }

    /// spec 016: the abi module reads an attributed crate's port list through xtask's reader
    /// (its attributes rendered), not through its ports.txt, which it no longer has.
    #[test]
    fn the_generators_read_an_attributed_crates_port_list() {
        let root = std::env::temp_dir().join(format!("lean-plist-{}", std::process::id()));
        let dir = root.join("crates/c");
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(dir.join("src/module_init.rs"), EMPTY_TABLE_FOR_TEST).unwrap();
        std::fs::write(
            dir.join("src/lib.rs"),
            "#[lean_obj::lean_export(\"Lean.f\")]\npub fn f(x: u8) -> u8 { x }\n",
        )
        .unwrap();
        let text = crate::abi::port_list(&dir).unwrap();
        assert!(text.contains("\nLean.f = f\n"), "{text}");
        std::fs::remove_dir_all(&root).unwrap();
    }
}
