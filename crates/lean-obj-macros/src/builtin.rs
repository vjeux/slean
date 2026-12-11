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
}

impl Parse for Args {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let key: Option<LitStr> = if input.peek(LitStr) {
            Some(input.parse()?)
        } else {
            None
        };
        let (mut decl, mut lean_src, mut range, mut selection) = (None, None, None, None);
        let mut doc = false;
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
            if name == "doc" {
                doc = true;
                continue;
            }
            input.parse::<Token![=]>()?;
            let v: LitStr = input.parse()?;
            match name.to_string().as_str() {
                "decl" => decl = Some(v),
                "lean_src" => lean_src = Some(v),
                "range" => range = Some(v),
                "selection" => selection = Some(v),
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
        Ok(Args {
            key,
            decl: need(decl, "decl")?,
            lean_src: need(lean_src, "lean_src")?,
            range,
            selection,
            doc,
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

/// `Lean.Name.mangle n "l_"`, then `mkMangledBoxedName`: the C symbol of the declaration's boxed
/// entry, which the export of its port defines.
fn boxed_symbol(name: &str) -> String {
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

pub(crate) fn expand(attr: &str, args: Tokens, item: Tokens) -> syn::Result<Tokens> {
    let keyed = keyed(attr);
    if keyed.is_none() && attr != "builtin_doc" {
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
    let entry = |suffix: &str, data: Tokens| {
        let name = format_ident!("__BUILTIN_{}_{}", suffix, upper);
        quote! {
            ::lean_obj::builtin_entry!(#name = ::lean_obj::builtin::BuiltinEntry {
                module: #module,
                decl: #decl,
                data: #data,
            });
        }
    };
    let doc = if args.doc {
        let doc = doc_string(&f).ok_or_else(|| {
            syn::Error::new(
                proc_macro2::Span::call_site(),
                "`doc`: the function's `///` lines are the doc string, and it has none",
            )
        })?;
        // Lean's doc, not the function's: rustdoc must not read it (its code blocks would be
        // doctests).
        f.attrs.retain(|a| !a.path().is_ident("doc"));
        Some(doc)
    } else {
        None
    };
    let mut out = quote!(#f);
    match (keyed, &args.key) {
        (Some((table, arity)), Some(key)) => {
            let boxed = boxed_symbol(&decl);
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
        (None, Some(key)) => {
            return Err(syn::Error::new(key.span(), "`#[builtin_doc]` takes no key"));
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
}
