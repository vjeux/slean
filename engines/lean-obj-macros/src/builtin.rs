//! spec 002 FR19: the attributes that register a ported builtin, written on its Rust function:
//!
//! ```text
//! /// The doc string (the `///` lines, each without its first space, joined by newlines).
//! #[builtin_tactic("Lean.Parser.Tactic.as_aux_lemma", decl = "Lean.Elab.Tactic.elabAsAuxLemma",
//!     lean_src = "Lean/Elab/Tactic/AsAuxLemma.lean:17", doc, range = "17:0-27:43", selection = "18:4-18:18")]
//! pub fn elab_as_aux_lemma(..) { .. }
//! ```
//!
//! Each expands to the function and its registry entries (lean-obj's `builtin`, data only;
//! slean-core's `rt::builtin::run` performs them): the attribute's own registration (`addBuiltin`
//! into the attribute's table, the value the closure of the declaration's boxed entry), the doc
//! string (`addBuiltinDocString`) when the attribute says `doc` (the function's `///` lines), and
//! the declaration ranges (`addBuiltinDeclarationRanges`) when `range` and `selection` are given
//! (`line:col` or `line:col:utf16col`, `start-end`). The module is the one of `lean_src`. A
//! module's `init!` steps run each entry in place of the original's `_regBuiltin…` init entry.

use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::{ItemFn, LitStr, Token};

/// A keyed builtin attribute: its table (lean-obj's `BuiltinTable`) and the arity of its values'
/// compiled functions (their explicit arguments, the monad's context and the world).
fn keyed(attr: &str) -> Option<(Tokens, u32)> {
    Some(match attr {
        "builtin_term_elab" => (quote!(::lean_obj::builtin::BuiltinTable::TermElab), 9),
        "builtin_tactic" => (quote!(::lean_obj::builtin::BuiltinTable::Tactic), 10),
        "builtin_command_elab" => (quote!(::lean_obj::builtin::BuiltinTable::CommandElab), 4),
        "builtin_grind_tactic" => (quote!(::lean_obj::builtin::BuiltinTable::GrindTactic), 10),
        "builtin_macro" => (quote!(::lean_obj::builtin::BuiltinTable::Macro), 3),
        "builtin_sym_simproc" => (quote!(::lean_obj::builtin::BuiltinTable::SymSimproc), 10),
        "builtin_sym_dsimproc" => (quote!(::lean_obj::builtin::BuiltinTable::SymDSimproc), 10),
        "builtin_sym_discharger" => (quote!(::lean_obj::builtin::BuiltinTable::SymDischarger), 10),
        "builtin_formatter" => (quote!(::lean_obj::builtin::BuiltinTable::Formatter), 5),
        "builtin_parenthesizer" => (quote!(::lean_obj::builtin::BuiltinTable::Parenthesizer), 5),
        "builtin_category_parenthesizer" => (
            quote!(::lean_obj::builtin::BuiltinTable::CategoryParenthesizer),
            6,
        ),
        // `Delab := DelabM Term`: the delaborator's and MetaM's contexts and states, the world.
        "builtin_delab" => (quote!(::lean_obj::builtin::BuiltinTable::Delab), 7),
        // `Precheck := Syntax → PrecheckM Unit` over `TermElabM`.
        "builtin_quot_precheck" => (quote!(::lean_obj::builtin::BuiltinTable::QuotPrecheck), 9),
        "builtin_do_elem_elab" => (quote!(::lean_obj::builtin::BuiltinTable::DoElem), 10),
        "builtin_do_elem_control_info" => (
            quote!(::lean_obj::builtin::BuiltinTable::ControlInfoElem),
            8,
        ),
        // `TryTactic := TSyntax `tactic → TryTacticM (TSyntax `tactic)`.
        "builtin_try_tactic" => (quote!(::lean_obj::builtin::BuiltinTable::TryTactic), 11),
        // Descriptors, not closures: the declaration's constant (arity 0).
        "builtin_inductive_elab" => (quote!(::lean_obj::builtin::BuiltinTable::InductiveElab), 0),
        _ => return None,
    })
}

/// The attribute's arguments: the key, `decl`, `lean_src`, and optionally `range` and
/// `selection`.
struct Args {
    /// The attribute's key (none for `builtin_doc`).
    key: Option<LitStr>,
    decl: LitStr,
    lean_src: LitStr,
    range: Option<LitStr>,
    selection: Option<LitStr>,
    /// `doc`: the function's `///` lines are the builtin's doc string (Lean registers one only
    /// for a declaration with a doc comment).
    doc: bool,
    /// Optional trailing suffix appended to `doc` (e.g. `doc_end = "\n"` or `doc_end = " "`),
    /// preserving the raw trailing whitespace Lean <= v4.35.0 keeps before `-/` without fighting
    /// rustfmt on `///` lines (spec 002 FR19, spec 036 FR5).
    doc_end: Option<LitStr>,
    /// A simproc's discrimination-tree keys, space-separated (`builtin_simproc`, `builtin_dsimproc`,
    /// `builtin_cbv_simproc`).
    keys: Option<LitStr>,
    /// A simproc's simp sets, space-separated: `simp` and/or `seval` (default `simp`).
    sets: Option<LitStr>,
    /// `pre`: the simproc runs before visiting subterms (Lean's `↓`; default post).
    pre: bool,
    /// A cbv simproc's phase: `pre`, `eval` or `post` (`builtin_cbv_simproc`).
    phase: Option<LitStr>,
    /// A grind propagator's directions: `up` (↑) and/or `down` (↓) (`builtin_grind_propagator`).
    up: bool,
    down: bool,
    /// A parser's `trailing` (`addBuiltinTrailingParser`; default leading) and priority
    /// (`builtin_parser`; default 1000, Lean's `eval_prio default`).
    trailing: bool,
    prio: Option<LitStr>,
    /// The constant whose global a parser's registration passes (`builtin_parser`; default the
    /// declaration itself): another constant when the declaration is an alias of it
    /// (`def nestedTactic := tacticSeqBracketed`), whose `_regBuiltin` passes that global. For
    /// `builtin_registrar`, the declaration whose closure (or constant) the registration passes
    /// (a doc-string extension's `D.getArgs` wrapper), with that declaration's `arity`.
    value: Option<LitStr>,
    /// Which of the declaration's Declare steps the attribute's key is, from 0 (default 0): a
    /// declaration Lean registers under several keys carries one attribute per key.
    ordinal: Option<LitStr>,
    /// A registrar's name arguments, space-separated, and its value's closure arity (`0`: the
    /// declaration's constant; absent: no value) (`builtin_registrar`).
    names: Option<LitStr>,
    arity: Option<LitStr>,
    /// The wrapper a registrar's value is applied to (`builtin_registrar`; a Lean name), and
    /// its arity: the registered value is the wrapper's closure with the value fixed
    /// (`SimpleHandler.toHandler D`).
    wrap: Option<LitStr>,
    wrap_arity: Option<LitStr>,
}

impl Parse for Args {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let key: Option<LitStr> = if input.peek(LitStr) {
            Some(input.parse()?)
        } else {
            None
        };
        let (mut decl, mut lean_src, mut range, mut selection) = (None, None, None, None);
        let (mut doc, mut pre, mut up, mut down) = (false, false, false, false);
        let mut doc_end = None;
        let mut trailing = false;
        let (mut keys, mut sets, mut phase, mut prio, mut value) = (None, None, None, None, None);
        let mut ordinal = None;
        let (mut names, mut arity) = (None, None);
        let (mut wrap, mut wrap_arity) = (None, None);
        let mut first = key.is_none();
        while !input.is_empty() {
            if !first {
                input.parse::<Token![,]>()?;
                if input.is_empty() {
                    break;
                }
            }
            first = false;
            let name: syn::Ident = input.parse()?;
            let flag = match name.to_string().as_str() {
                "doc" => Some(&mut doc),
                "pre" => Some(&mut pre),
                "up" => Some(&mut up),
                "down" => Some(&mut down),
                "trailing" => Some(&mut trailing),
                _ => None,
            };
            if let Some(f) = flag {
                *f = true;
                continue;
            }
            input.parse::<Token![=]>()?;
            let v: LitStr = input.parse()?;
            match name.to_string().as_str() {
                "decl" => decl = Some(v),
                "lean_src" => lean_src = Some(v),
                "range" => range = Some(v),
                "selection" => selection = Some(v),
                "doc_end" => doc_end = Some(v),
                "keys" => keys = Some(v),
                "sets" => sets = Some(v),
                "phase" => phase = Some(v),
                "prio" => prio = Some(v),
                "value" => value = Some(v),
                "ordinal" => ordinal = Some(v),
                "names" => names = Some(v),
                "arity" => arity = Some(v),
                "wrap" => wrap = Some(v),
                "wrap_arity" => wrap_arity = Some(v),
                n => {
                    return Err(syn::Error::new(
                        name.span(),
                        format!("unknown argument `{n}`"),
                    ));
                }
            }
        }
        let need = |v: Option<LitStr>, what: &str| {
            v.ok_or_else(|| input.error(format!("a builtin attribute needs `{what} = \"…\"`")))
        };
        if range.is_some() != selection.is_some() {
            return Err(input.error("`range` and `selection` go together"));
        }
        if doc_end.is_some() && !doc {
            return Err(input.error("`doc_end` requires `doc`"));
        }
        Ok(Args {
            key,
            decl: need(decl, "decl")?,
            lean_src: need(lean_src, "lean_src")?,
            range,
            selection,
            doc,
            doc_end,
            keys,
            sets,
            pre,
            phase,
            up,
            down,
            trailing,
            prio,
            value,
            ordinal,
            names,
            arity,
            wrap,
            wrap_arity,
        })
    }
}

/// A name's components: a component of digits only is a number (how Lean prints one).
enum Part {
    Str(String),
    Num(u64),
}

fn parts(name: &str) -> Vec<Part> {
    name.split('.')
        .map(|p| match p.parse::<u64>() {
            Ok(n) if !p.is_empty() => Part::Num(n),
            _ => Part::Str(p.to_string()),
        })
        .collect()
}

/// `String.Internal.mangle`.
fn mangle_str(s: &str, out: &mut String) {
    for c in s.chars() {
        if c.is_ascii_alphanumeric() {
            out.push(c);
        } else if c == '_' {
            out.push_str("__");
        } else if (c as u32) < 0x100 {
            out.push_str(&format!("_x{:02x}", c as u32));
        } else if (c as u32) < 0x10000 {
            out.push_str(&format!("_u{:04x}", c as u32));
        } else {
            out.push_str(&format!("_U{:08x}", c as u32));
        }
    }
}

/// `Lean.checkDisambiguation`: whether a mangled component could be read as an escape.
fn check_disambiguation(s: &str) -> bool {
    let hex = |k: usize, rest: &str| {
        rest.len() >= k
            && rest[..k]
                .chars()
                .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c))
    };
    let mut rest = s;
    loop {
        let Some(b) = rest.chars().next() else {
            return true;
        };
        let after = &rest[b.len_utf8()..];
        match b {
            '_' => rest = after,
            'x' => return hex(2, after),
            'u' => return hex(4, after),
            'U' => return hex(8, after),
            _ => return b.is_ascii_digit(),
        }
    }
}

/// `Lean.Name.mangle n "l_"`: the C symbol of the declaration `name`, a constant's global.
fn symbol(name: &str) -> String {
    let mut out = String::from("l_");
    let mut prev: Option<String> = None;
    for (i, p) in parts(name).into_iter().enumerate() {
        match p {
            Part::Str(s) => {
                let mut m = String::new();
                mangle_str(&s, &mut m);
                if i == 0 {
                    if check_disambiguation(&m) {
                        out.push_str("00");
                    }
                } else {
                    let prev_underscore = prev.as_ref().is_some_and(|p| p.ends_with('_'));
                    out.push_str(if prev_underscore || check_disambiguation(&m) {
                        "_00"
                    } else {
                        "_"
                    });
                }
                out.push_str(&m);
                prev = Some(s);
            }
            Part::Num(k) => {
                if i == 0 {
                    out.push_str(&format!("{k}_"));
                } else {
                    out.push_str(&format!("_{k}_"));
                }
                prev = None;
            }
        }
    }
    out
}

/// [`symbol`], then `mkMangledBoxedName`: the C symbol of the declaration's boxed entry, which the
/// export of its port defines.
fn boxed_symbol(name: &str) -> String {
    let mut out = symbol(name);
    if out.ends_with("__") {
        out.push_str("_00__boxed");
    } else {
        out.push_str("___boxed");
    }
    out
}

/// A position `line:col` or `line:col:utf16col`.
fn position(s: &str, lit: &LitStr) -> syn::Result<(u64, u64, u64)> {
    let nums: Vec<u64> = s
        .split(':')
        .map(|n| n.trim().parse::<u64>())
        .collect::<Result<_, _>>()
        .map_err(|_| {
            syn::Error::new(
                lit.span(),
                "a position is `line:col` or `line:col:utf16col`",
            )
        })?;
    match nums.as_slice() {
        [l, c] => Ok((*l, *c, *c)),
        [l, c, u] => Ok((*l, *c, *u)),
        _ => Err(syn::Error::new(
            lit.span(),
            "a position is `line:col` or `line:col:utf16col`",
        )),
    }
}

/// The doc string of the function's `///` lines: each without its first space, joined by
/// newlines.
fn doc_string(f: &ItemFn) -> Option<String> {
    let lines: Vec<String> = f
        .attrs
        .iter()
        .filter(|a| a.path().is_ident("doc"))
        .filter_map(|a| match &a.meta {
            syn::Meta::NameValue(nv) => match &nv.value {
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(s),
                    ..
                }) => {
                    let v = s.value();
                    Some(v.strip_prefix(' ').map(str::to_string).unwrap_or(v))
                }
                _ => None,
            },
            _ => None,
        })
        .collect();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// The data of a range `start-end` (lean-obj's `(BuiltinPos, BuiltinPos)`).
fn range_data(lit: &LitStr) -> syn::Result<Tokens> {
    let v = lit.value();
    let (a, b) = v
        .split_once('-')
        .ok_or_else(|| syn::Error::new(lit.span(), "a range is `start-end`"))?;
    let (l0, c0, u0) = position(a, lit)?;
    let (l1, c1, u1) = position(b, lit)?;
    Ok(quote!(((#l0, #c0, #u0), (#l1, #c1, #u1))))
}

/// The arities of the declared registrations' closures: their boxed entries' arguments, as the
/// compiled registrations build them (`lean_alloc_closure(X___boxed, N, 0)` in Lean's C): a
/// simproc (`Expr → SimpM Step`) 9, a cbv simproc 11, a grind propagator (`Expr → GoalM Unit`) 12.
const SIMPROC_ARITY: u32 = 9;
const CBV_SIMPROC_ARITY: u32 = 11;
const GRIND_PROPAGATOR_ARITY: u32 = 12;

/// Whether `k` is a key of the registry's simproc form: `*`, `o` (other), `->` (arrow),
/// `c:<name>:<arity>`, `n:<nat>`, `s:<string>` or `p:<structure>:<index>:<arity>`.
fn simproc_key_ok(k: &str) -> bool {
    let num = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    match k {
        "*" | "o" | "->" => true,
        _ => match k.split_once(':') {
            Some(("c", rest)) => rest
                .rsplit_once(':')
                .is_some_and(|(n, a)| !n.is_empty() && num(a)),
            Some(("n", rest)) => num(rest),
            Some(("s", _)) => true,
            Some(("p", rest)) => {
                let mut it = rest.rsplitn(3, ':');
                let (a, i, n) = (it.next(), it.next(), it.next());
                matches!((n, i, a), (Some(n), Some(i), Some(a)) if !n.is_empty() && num(i) && num(a))
            }
            _ => false,
        },
    }
}

/// A simproc's keys, checked.
fn simproc_keys(args: &Args, attr: &str) -> syn::Result<Vec<String>> {
    let lit = args.keys.as_ref().ok_or_else(|| {
        syn::Error::new(
            proc_macro2::Span::call_site(),
            format!(
                "`#[{attr}]` needs `keys = \"…\"` (its discrimination-tree keys, space-separated)"
            ),
        )
    })?;
    let keys: Vec<String> = lit.value().split_whitespace().map(str::to_string).collect();
    if let Some(bad) = keys.iter().find(|k| !simproc_key_ok(k)) {
        return Err(syn::Error::new(
            lit.span(),
            format!(
                "key `{bad}`: a key is `*`, `o`, `->`, `c:<name>:<arity>`, `n:<nat>`, `s:<string>` or `p:<structure>:<index>:<arity>`"
            ),
        ));
    }
    Ok(keys)
}

/// A simproc's entries: its declaration (`registerBuiltinSimproc`/`registerBuiltinDSimproc` with
/// its keys) and one attribute entry per simp set (`addSimprocBuiltinAttr`,
/// `addSEvalprocBuiltinAttr`, and Lean v4.33's `bv_normalize`: `addBVNormalizeProcBuiltinAttr`).
fn simproc_entries(
    args: &Args,
    decl: &str,
    dsimproc: bool,
    entry: &dyn Fn(&str, Tokens) -> Tokens,
) -> syn::Result<Tokens> {
    let keys = simproc_keys(
        args,
        if dsimproc {
            "builtin_dsimproc"
        } else {
            "builtin_simproc"
        },
    )?;
    let boxed = boxed_symbol(decl);
    let arity = SIMPROC_ARITY;
    let mut out = entry(
        "SIMPROC",
        quote!(::lean_obj::builtin::BuiltinData::SimprocDecl {
            dsimproc: #dsimproc,
            keys: &[#(#keys),*],
            boxed: #boxed,
            arity: #arity,
        }),
    );
    let sets = args.sets.as_ref().map_or("simp".to_string(), |s| s.value());
    let post = !args.pre;
    let span = args
        .sets
        .as_ref()
        .map_or(proc_macro2::Span::call_site(), |s| s.span());
    for set in sets.split_whitespace() {
        let (seval, suffix) = match set {
            "simp" => (false, "SIMP"),
            "seval" => (true, "SEVAL"),
            "bv_normalize" => {
                if dsimproc {
                    return Err(syn::Error::new(
                        span,
                        "`bv_normalize` takes simprocs only (`unexpected type at bv_normalize simproc`)",
                    ));
                }
                out.extend(entry(
                    "BV_NORMALIZE",
                    quote!(::lean_obj::builtin::BuiltinData::BvNormalizeProcAttr {
                        post: #post,
                        boxed: #boxed,
                        arity: #arity,
                    }),
                ));
                continue;
            }
            other => {
                return Err(syn::Error::new(
                    span,
                    format!(
                        "simp set `{other}`: the registry has `simp`, `seval` and `bv_normalize`"
                    ),
                ));
            }
        };
        out.extend(entry(
            suffix,
            quote!(::lean_obj::builtin::BuiltinData::SimprocAttr {
                seval: #seval,
                post: #post,
                dsimproc: #dsimproc,
                boxed: #boxed,
                arity: #arity,
            }),
        ));
    }
    Ok(out)
}

/// A cbv simproc's entries: its declaration with its keys (`registerBuiltinCbvSimproc`) and its
/// attribute (`addCbvSimprocBuiltinAttr` with its phase).
fn cbv_simproc_entries(
    args: &Args,
    decl: &str,
    entry: &dyn Fn(&str, Tokens) -> Tokens,
) -> syn::Result<Tokens> {
    let keys = simproc_keys(args, "builtin_cbv_simproc")?;
    let lit = args.phase.as_ref().ok_or_else(|| {
        syn::Error::new(
            proc_macro2::Span::call_site(),
            "`#[builtin_cbv_simproc]` needs `phase = \"pre\"`, `\"eval\"` or `\"post\"`",
        )
    })?;
    let phase: u8 = match lit.value().as_str() {
        "pre" => 0,
        "eval" => 1,
        "post" => 2,
        other => {
            return Err(syn::Error::new(
                lit.span(),
                format!("phase `{other}`: `pre`, `eval` or `post`"),
            ));
        }
    };
    let boxed = boxed_symbol(decl);
    let arity = CBV_SIMPROC_ARITY;
    let mut out = entry(
        "CBV_SIMPROC",
        quote!(::lean_obj::builtin::BuiltinData::CbvSimprocDecl {
            keys: &[#(#keys),*],
            boxed: #boxed,
            arity: #arity,
        }),
    );
    out.extend(entry(
        "CBV_ATTR",
        quote!(::lean_obj::builtin::BuiltinData::CbvSimprocAttr {
            phase: #phase,
            boxed: #boxed,
            arity: #arity,
        }),
    ));
    Ok(out)
}

/// A grind propagator's entries: one per direction (`registerBuiltinUpwardPropagator`,
/// `registerBuiltinDownwardPropagator`).
fn grind_propagator_entries(
    args: &Args,
    decl: &str,
    entry: &dyn Fn(&str, Tokens) -> Tokens,
) -> syn::Result<Tokens> {
    if !args.up && !args.down {
        return Err(syn::Error::new(
            proc_macro2::Span::call_site(),
            "`#[builtin_grind_propagator]` needs `up` and/or `down`",
        ));
    }
    // Lean registers a propagator under the function symbol its attribute names
    // (`builtin_grind_propagator propagateAndUp ↑And`: `registerBuiltinUpwardPropagator ``And`),
    // not under its own name.
    let key = args.key.as_ref().ok_or_else(|| {
        syn::Error::new(
            proc_macro2::Span::call_site(),
            "`#[builtin_grind_propagator(\"<function symbol>\", ..)]` needs the function symbol it propagates for (the key it is registered under)",
        )
    })?;
    let boxed = boxed_symbol(decl);
    let arity = GRIND_PROPAGATOR_ARITY;
    let mut out = Tokens::new();
    for (up, wanted, suffix) in [(true, args.up, "UP"), (false, args.down, "DOWN")] {
        if wanted {
            out.extend(entry(
                suffix,
                quote!(::lean_obj::builtin::BuiltinData::GrindPropagator {
                    up: #up,
                    key: #key,
                    boxed: #boxed,
                    arity: #arity,
                }),
            ));
        }
    }
    Ok(out)
}

pub(crate) fn expand(attr: &str, args: Tokens, item: Tokens) -> syn::Result<Tokens> {
    let keyed = keyed(attr);
    // The registrations of spec 002 FR19 (hygienic `declare_N` init entries).
    let declared = matches!(
        attr,
        "builtin_simproc"
            | "builtin_dsimproc"
            | "builtin_cbv_simproc"
            | "builtin_grind_propagator"
            | "builtin_parser"
            | "builtin_registrar"
    );
    if keyed.is_none() && !declared && attr != "builtin_doc" {
        return Err(syn::Error::new(
            proc_macro2::Span::call_site(),
            format!("unknown builtin attribute {attr}"),
        ));
    }
    let args: Args = syn::parse2(args)?;
    let mut f: ItemFn = syn::parse2(item)?;
    let src = args.lean_src.value();
    let path = src.split(':').next().unwrap_or_default();
    let module = path
        .strip_suffix(".lean")
        .ok_or_else(|| {
            syn::Error::new(
                args.lean_src.span(),
                "`lean_src` is `Path/To/Module.lean:line`",
            )
        })?
        .replace('/', ".");
    let decl = args.decl.value();
    let fn_ident = &f.sig.ident;
    let upper = fn_ident.to_string().to_uppercase();
    let ordinal: u32 = match &args.ordinal {
        Some(o) => o
            .value()
            .parse()
            .map_err(|_| syn::Error::new(o.span(), "`ordinal` is a number"))?,
        None => 0,
    };
    // A Declare entry is the attribute's `ordinal`-th Declare step of the declaration; its doc
    // string and ranges are the declaration's only ones (ordinal 0).
    let entry = |suffix: &str, data: Tokens| {
        let ord = if suffix == "DECLARE" { ordinal } else { 0 };
        let name = if ord == 0 {
            format_ident!("__BUILTIN_{}_{}", suffix, upper)
        } else {
            format_ident!("__BUILTIN_{}{}_{}", suffix, ord, upper)
        };
        quote! {
            ::lean_obj::builtin_entry!(#name = ::lean_obj::builtin::BuiltinEntry {
                module: #module,
                decl: #decl,
                ordinal: #ord,
                data: #data,
            });
        }
    };
    let doc = if args.doc {
        let mut doc = doc_string(&f).ok_or_else(|| {
            syn::Error::new(
                proc_macro2::Span::call_site(),
                "`doc`: the function's `///` lines are the doc string, and it has none",
            )
        })?;
        if let Some(end) = &args.doc_end {
            doc.push_str(&end.value());
        }
        // Lean's doc, not the function's: rustdoc must not read it (its code blocks would be
        // doctests).
        f.attrs.retain(|a| !a.path().is_ident("doc"));
        Some(doc)
    } else {
        None
    };
    let mut out = quote!(#f);
    let only = |ok: bool, what: &str| -> syn::Result<()> {
        if ok {
            Ok(())
        } else {
            Err(syn::Error::new(
                proc_macro2::Span::call_site(),
                format!("`{what}` is not an argument of `#[{attr}]`"),
            ))
        }
    };
    let simproc = matches!(attr, "builtin_simproc" | "builtin_dsimproc");
    only(!args.pre || simproc, "pre")?;
    only(args.sets.is_none() || simproc, "sets")?;
    only(
        args.keys.is_none() || simproc || attr == "builtin_cbv_simproc",
        "keys",
    )?;
    only(
        args.phase.is_none() || attr == "builtin_cbv_simproc",
        "phase",
    )?;
    only(
        !(args.up || args.down) || attr == "builtin_grind_propagator",
        "up/down",
    )?;
    only(!args.trailing || attr == "builtin_parser", "trailing")?;
    only(args.prio.is_none() || attr == "builtin_parser", "prio")?;
    only(
        args.value.is_none()
            || attr == "builtin_parser"
            || attr == "builtin_registrar"
            || keyed.is_some(),
        "value",
    )?;
    only(
        (args.names.is_none()
            && args.arity.is_none()
            && args.wrap.is_none()
            && args.wrap_arity.is_none())
            || attr == "builtin_registrar",
        "names/arity/wrap",
    )?;
    if attr == "builtin_registrar" {
        let registrar = args.key.as_ref().ok_or_else(|| {
            syn::Error::new(
                proc_macro2::Span::call_site(),
                "`#[builtin_registrar]` needs the registrar first (its Lean name, a string)",
            )
        })?;
        let names: Vec<String> = args
            .names
            .as_ref()
            .map(|n| n.value().split_whitespace().map(str::to_string).collect())
            .unwrap_or_default();
        // No `arity`: the call takes no value; `0`: the declaration's constant (its global);
        // else the closure of its boxed entry.
        // The registered value: of the declaration itself, or of `value` when the registration
        // passes another declaration's (a doc-string extension's `D.getArgs` wrapper).
        let of = args
            .value
            .as_ref()
            .map_or_else(|| decl.clone(), LitStr::value);
        let (boxed, arity) = match &args.arity {
            None => (String::new(), 0u32),
            Some(a) => {
                let n: u32 = a
                    .value()
                    .parse()
                    .map_err(|_| syn::Error::new(a.span(), "`arity` is a number"))?;
                if n == 0 {
                    (symbol(&of), 0)
                } else {
                    (boxed_symbol(&of), n)
                }
            }
        };
        // A wrapper applied to the value: the wrapper's boxed entry and arity.
        let (wrap, wrap_arity) = match (&args.wrap, &args.wrap_arity) {
            (None, None) => (String::new(), 0u32),
            (Some(w), Some(a)) => (
                boxed_symbol(&w.value()),
                a.value()
                    .parse()
                    .map_err(|_| syn::Error::new(a.span(), "`wrap_arity` is a number"))?,
            ),
            _ => {
                return Err(syn::Error::new(
                    proc_macro2::Span::call_site(),
                    "`wrap` and `wrap_arity` go together",
                ));
            }
        };
        out.extend(entry(
            "DECLARE",
            quote!(::lean_obj::builtin::BuiltinData::Call {
                registrar: #registrar,
                names: &[#(#names),*],
                boxed: #boxed,
                arity: #arity,
                wrap: #wrap,
                wrap_arity: #wrap_arity,
            }),
        ));
    }
    if attr == "builtin_parser" {
        let category = args.key.as_ref().ok_or_else(|| {
            syn::Error::new(
                proc_macro2::Span::call_site(),
                "`#[builtin_parser]` needs its category first (a string)",
            )
        })?;
        let prio: u32 = match &args.prio {
            Some(p) => p
                .value()
                .parse()
                .map_err(|_| syn::Error::new(p.span(), "`prio` is a number"))?,
            None => 1000,
        };
        let leading = !args.trailing;
        let global = symbol(
            &args
                .value
                .as_ref()
                .map_or_else(|| decl.clone(), LitStr::value),
        );
        out.extend(entry(
            "DECLARE",
            quote!(::lean_obj::builtin::BuiltinData::Parser {
                category: #category,
                leading: #leading,
                global: #global,
                prio: #prio,
            }),
        ));
    }
    match attr {
        "builtin_simproc" => out.extend(simproc_entries(&args, &decl, false, &entry)?),
        "builtin_dsimproc" => out.extend(simproc_entries(&args, &decl, true, &entry)?),
        "builtin_cbv_simproc" => out.extend(cbv_simproc_entries(&args, &decl, &entry)?),
        "builtin_grind_propagator" => out.extend(grind_propagator_entries(&args, &decl, &entry)?),
        _ => {}
    }
    match (keyed, &args.key) {
        (Some((table, arity)), Some(key)) => {
            // The value's declaration: this one, or `value` when the registration passes another
            // declaration's (one body for several keys: `delabNameMkNum` registers
            // `delabNameMkStr`'s closure). Arity 0 (a descriptor table): its global, its constant.
            let of = args
                .value
                .as_ref()
                .map_or_else(|| decl.clone(), LitStr::value);
            let boxed = if arity == 0 {
                symbol(&of)
            } else {
                boxed_symbol(&of)
            };
            out.extend(entry(
                "DECLARE",
                quote!(::lean_obj::builtin::BuiltinData::Keyed {
                    table: #table,
                    key: #key,
                    boxed: #boxed,
                    arity: #arity,
                }),
            ));
        }
        (Some(_), None) => {
            return Err(syn::Error::new(
                proc_macro2::Span::call_site(),
                format!("`#[{attr}]` needs its key first (the full name, a string)"),
            ));
        }
        (None, Some(_))
            if matches!(
                attr,
                "builtin_grind_propagator" | "builtin_parser" | "builtin_registrar"
            ) => {}
        (None, Some(key)) => {
            return Err(syn::Error::new(
                key.span(),
                format!("`#[{attr}]` takes no key"),
            ));
        }
        (None, None) => {}
    }
    if let Some(doc) = doc {
        out.extend(entry(
            "DOC",
            quote!(::lean_obj::builtin::BuiltinData::DocString { doc: #doc }),
        ));
    }
    if let (Some(range), Some(selection)) = (&args.range, &args.selection) {
        let r = range_data(range)?;
        let s = range_data(selection)?;
        out.extend(entry(
            "RANGE",
            quote!(::lean_obj::builtin::BuiltinData::DeclRange {
                range: #r,
                selection: #s,
            }),
        ));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR19: each keyed attribute adds to its table, with its values' compiled arity
    /// (the closures the compiled registrations build).
    #[test]
    fn keyed_attributes_name_their_table_and_arity() {
        let arity = |a: &str| keyed(a).map(|(_, n)| n);
        assert_eq!(arity("builtin_term_elab"), Some(9));
        assert_eq!(arity("builtin_tactic"), Some(10));
        assert_eq!(arity("builtin_command_elab"), Some(4));
        // `GrindTactic := Syntax → GrindTacticM Unit` over `TermElabM`, as a tactic.
        assert_eq!(arity("builtin_grind_tactic"), Some(10));
        // `Macro := Syntax → MacroM Syntax`: the syntax, `Macro.Context` and `Macro.State`.
        assert_eq!(arity("builtin_macro"), Some(3));
        // `SymSimprocElab := Syntax → GrindTacticM Simproc` (and the DSimproc/Discharger forms).
        assert_eq!(arity("builtin_sym_simproc"), Some(10));
        // The tables FR19 added on Dec 12: arities read from each sample declaration's IR
        // parameters (coeDelaborator 7, precheckArrow 9, elabDoIdbg 10, controlInfoIdbg 8,
        // evalSuggestAttemptAllParTac 11); an inductive-elaborator descriptor is a constant (0).
        assert_eq!(arity("builtin_delab"), Some(7));
        assert_eq!(arity("builtin_quot_precheck"), Some(9));
        assert_eq!(arity("builtin_do_elem_elab"), Some(10));
        assert_eq!(arity("builtin_do_elem_control_info"), Some(8));
        assert_eq!(arity("builtin_try_tactic"), Some(11));
        assert_eq!(arity("builtin_inductive_elab"), Some(0));
        assert_eq!(arity("builtin_sym_dsimproc"), Some(10));
        assert_eq!(arity("builtin_sym_discharger"), Some(10));
        // A parser's formatter and parenthesizer; a category parenthesizer takes the precedence.
        assert_eq!(arity("builtin_formatter"), Some(5));
        assert_eq!(arity("builtin_parenthesizer"), Some(5));
        assert_eq!(arity("builtin_category_parenthesizer"), Some(6));
        assert_eq!(arity("builtin_doc"), None);
        assert_eq!(arity("builtin_simproc"), None);
        let table = |a: &str| keyed(a).map(|(t, _)| t.to_string());
        assert!(
            table("builtin_grind_tactic")
                .unwrap()
                .ends_with("GrindTactic")
        );
        assert!(table("builtin_macro").unwrap().ends_with("Macro"));
        assert!(
            table("builtin_category_parenthesizer")
                .unwrap()
                .ends_with("CategoryParenthesizer")
        );
    }

    /// spec 002 FR19: a grind propagator registers under the function symbol its attribute
    /// names (`builtin_grind_propagator propagateAndUp ↑And` registers under `And`), so the
    /// attribute's key is that symbol, and it is required.
    #[test]
    fn grind_propagators_register_under_their_function_symbol() {
        let item = quote!(
            pub fn propagate_and_up(e: &Obj) -> Obj {
                e.clone()
            }
        );
        let out = expand(
            "builtin_grind_propagator",
            quote!(
                "And",
                decl = "Lean.Meta.Grind.propagateAndUp",
                lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:51",
                up
            ),
            item.clone(),
        )
        .unwrap()
        .to_string();
        assert!(out.contains("key : \"And\""), "{out}");
        assert!(out.contains("up : true"), "{out}");
        assert!(!out.contains("up : false"), "{out}");
        let missing = expand(
            "builtin_grind_propagator",
            quote!(
                decl = "Lean.Meta.Grind.propagateAndUp",
                lean_src = "Lean/Meta/Tactic/Grind/Propagate.lean:51",
                up
            ),
            item,
        );
        assert!(missing.is_err());
    }

    /// spec 002 FR19: a simproc's keys are checked at compile time against the registry's form.
    #[test]
    fn simproc_keys_are_checked() {
        for k in [
            "*",
            "o",
            "->",
            "c:HAdd.hAdd:6",
            "c:Nat:0",
            "n:42",
            "s:abc",
            "p:Prod:0:2",
        ] {
            assert!(simproc_key_ok(k), "{k}");
        }
        for k in ["", "c:Nat", "c::0", "n:x", "p:Prod:0", "x:1", "star"] {
            assert!(!simproc_key_ok(k), "{k}");
        }
    }

    /// spec 002 FR19: a parser registration reads the declaration's global, `l_` and its mangled
    /// name (no `_boxed`).
    #[test]
    fn parser_globals_mangle_like_lean() {
        assert_eq!(
            symbol("Lean.Parser.Command.register_tactic_tag"),
            "l_Lean_Parser_Command_register__tactic__tag"
        );
        assert_eq!(symbol("Lean.Parser.Term.app"), "l_Lean_Parser_Term_app");
    }

    /// spec 002 FR19: a registrar's value is the declaration's closure, another declaration's
    /// (`value`: a doc-string extension's `D.getArgs`), or a wrapper's closure with it fixed
    /// (`wrap`: `SimpleHandler.toHandler D`).
    #[test]
    fn registrar_values_take_their_declaration_or_wrapper() {
        let item = quote!(
            pub fn check_decl() {}
        );
        let wrapped = quote!(
            "Lean.Linter.MissingDocs.addBuiltinHandler",
            names = "Lean.Parser.Command.declaration",
            arity = "4",
            wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
            wrap_arity = "6",
            decl = "Lean.Linter.MissingDocs.checkDecl",
            lean_src = "Lean/Linter/MissingDocs.lean:196"
        );
        let out = expand("builtin_registrar", wrapped, item.clone())
            .unwrap()
            .to_string();
        assert!(
            out.contains("\"l_Lean_Linter_MissingDocs_checkDecl___boxed\""),
            "{out}"
        );
        assert!(
            out.contains("\"l_Lean_Linter_MissingDocs_SimpleHandler_toHandler___boxed\""),
            "{out}"
        );
        let other = quote!(
            "Lean.Doc.addBuiltinRoleExpander",
            names = "Lean.Doc.assert",
            arity = "9",
            value = "Lean.Doc.assert.getArgs",
            decl = "Lean.Doc.assert",
            lean_src = "Lean/Elab/DocString/Builtin.lean:10"
        );
        let out = expand("builtin_registrar", other, item.clone())
            .unwrap()
            .to_string();
        assert!(
            out.contains("\"l_Lean_Doc_assert_getArgs___boxed\""),
            "{out}"
        );
        let half = quote!(
            "Lean.Linter.MissingDocs.addBuiltinHandler",
            names = "Lean.Parser.Command.declaration",
            arity = "4",
            wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
            decl = "Lean.Linter.MissingDocs.checkDecl",
            lean_src = "Lean/Linter/MissingDocs.lean:196"
        );
        assert!(expand("builtin_registrar", half, item).is_err());
    }

    /// spec 002 FR19: an alias parser (`def nestedTactic := tacticSeqBracketed`) registers the global
    /// its `_regBuiltin` passes, the aliased constant's (`value`), not its own (which its module may
    /// initialize after the registration).
    #[test]
    fn alias_parsers_register_the_aliased_global() {
        let item = quote!(
            pub fn tactic_nested_tactic() -> Parser {
                Parser::default()
            }
        );
        let args = |value: bool| {
            let mut a = quote!(
                "tactic",
                decl = "Lean.Parser.Tactic.nestedTactic",
                lean_src = "Lean/Parser/Tactic.lean:35"
            );
            if value {
                a.extend(quote!(, value = "Lean.Parser.Tactic.tacticSeqBracketed"));
            }
            a
        };
        let own = expand("builtin_parser", args(false), item.clone())
            .unwrap()
            .to_string();
        assert!(
            own.contains("\"l_Lean_Parser_Tactic_nestedTactic\""),
            "{own}"
        );
        let aliased = expand("builtin_parser", args(true), item.clone())
            .unwrap()
            .to_string();
        assert!(
            aliased.contains("\"l_Lean_Parser_Tactic_tacticSeqBracketed\""),
            "{aliased}"
        );
        let elsewhere = quote!(
            decl = "Lean.Parser.Tactic.nestedTactic.formatter",
            lean_src = "Lean/Parser/Tactic.lean:35",
            value = "Lean.Parser.Tactic.tacticSeqBracketed"
        );
        // `value` belongs to registrations (parsers, keyed tables, registrars), not doc strings.
        assert!(expand("builtin_doc", elsewhere, item.clone()).is_err());
        // A keyed registration of another declaration's closure (one body for two keys).
        let shared = quote!(
            "Lean.Name.num",
            decl = "Lean.PrettyPrinter.Delaborator.delabNameMkNum",
            lean_src = "Lean/PrettyPrinter/Delaborator/Builtins.lean:10",
            value = "Lean.PrettyPrinter.Delaborator.delabNameMkStr"
        );
        let shared = expand("builtin_delab", shared, item).unwrap().to_string();
        assert!(
            shared.contains("\"l_Lean_PrettyPrinter_Delaborator_delabNameMkStr___boxed\""),
            "{shared}"
        );
    }

    /// spec 002 FR19: the boxed entry's symbol is Lean's mangling of the declaration's name.
    #[test]
    fn boxed_symbols_mangle_like_lean() {
        assert_eq!(
            boxed_symbol("Lean.Elab.Tactic.elabAsAuxLemma"),
            "l_Lean_Elab_Tactic_elabAsAuxLemma___boxed"
        );
        assert_eq!(
            boxed_symbol("_private.Lean.Compiler.IR.UnboxResult.0.Lean.IR.x"),
            "l___private_Lean_Compiler_IR_UnboxResult_0__Lean_IR_x___boxed"
        );
        assert_eq!(
            boxed_symbol("Lean.Expr.app!"),
            "l_Lean_Expr_app_x21___boxed"
        );
    }

    /// spec 002 FR19: the doc string is the `///` lines without their first space, joined by
    /// newlines (Lean stores a doc comment's text without the newlines after `/--` and before
    /// `-/`).
    #[test]
    fn doc_strings_join_the_doc_lines() {
        let f: ItemFn = syn::parse_quote! {
            /// Foo `bar`,
            ///
            ///  indented.
            fn f() {}
        };
        assert_eq!(doc_string(&f).as_deref(), Some("Foo `bar`,\n\n indented."));
    }

    /// spec 002 FR19, spec 036 FR5: `doc_end` appends trailing whitespace (such as v4.35.0's
    /// trailing `"\n"` or `" "` before `-/`) without requiring `#[doc = "... "]` workarounds, and
    /// is rejected without `doc`.
    #[test]
    fn doc_end_appends_trailing_whitespace() {
        let item = quote!(
            /// Change the main goal.
            pub fn eval_change() {}
        );
        let with_space = expand(
            "builtin_doc",
            quote!(
                decl = "Lean.Elab.Tactic.evalChange",
                lean_src = "Lean/Elab/Tactic/Basic.lean:1",
                doc,
                doc_end = " "
            ),
            item.clone(),
        )
        .unwrap()
        .to_string();
        assert!(
            with_space.contains("\"Change the main goal. \""),
            "{with_space}"
        );
        let with_nl = expand(
            "builtin_doc",
            quote!(
                decl = "Lean.Elab.Tactic.evalChange",
                lean_src = "Lean/Elab/Tactic/Basic.lean:1",
                doc,
                doc_end = "\n"
            ),
            item.clone(),
        )
        .unwrap()
        .to_string();
        assert!(
            with_nl.contains("\"Change the main goal.\\n\""),
            "{with_nl}"
        );
        assert!(
            expand(
                "builtin_doc",
                quote!(
                    decl = "Lean.Elab.Tactic.evalChange",
                    lean_src = "Lean/Elab/Tactic/Basic.lean:1",
                    doc_end = " "
                ),
                item,
            )
            .is_err()
        );
    }
}
