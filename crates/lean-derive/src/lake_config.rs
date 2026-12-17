//! spec 016 FR50/FR51: `#[derive(LakeConfig)]`, a Lake configuration type's Lean fields
//! (`T.mkDeclFields`, `Lake.CLI.Translate.Lean`), TOML table (`T.toToml`, `Lake.CLI.Translate.Toml`)
//! and TOML decoder (`T.decodeToml`, `Lake.Load.Toml`), the functions Lake's `gen_lean_encoders%`,
//! `gen_toml_encoders%` and `gen_toml_decoders%` elaborate: one step per field, in Lake's canonical
//! field order, whose strategy and instances are the field's `#[lake(..)]` (written once from
//! Lake's elaborated definitions; abi-verify checks the imports they name). The item is a
//! description: its fields are `()`, one per configuration field.
//!
//! ```ignore
//! #[derive(lean_derive::LakeConfig)]
//! #[lake(
//!     config = "Lake.InputFileConfig",
//!     mk_decl_fields(x_1: Name, cfg: Obj, acc: LArray<TSyntax>),
//!     to_toml(x_1: Name, cfg: Obj, acc: Obj),
//!     decode_toml(x_1: Name, t: Obj, es: LArray<Obj>),
//!     named(inst = NAME_TO_TOML, value = x_1.clone()),  // the table starts with `name := x_1`
//!     empty = input_file_config_empty(x_1.clone()),  // the decoder's starting configuration
//! )]
//! struct InputFileConfig {
//!     #[lake(
//!         get = rt::field(&cfg, 0),           // the field's value, read off `cfg`
//!         field = path_inst_config_field(x_1.clone()),  // its `ConfigField` (its default)
//!         decl = d(enc = .., eq = ..),        // `addDeclFieldD`
//!         toml = d(enc = .., eq = ..),        // `insertD`
//!         decode = set(dec = .., field = ..), // `decodeField`
//!     )]
//!     path: (),
//! }
//! ```
//!
//! In these expressions `_` is an erased argument (`box(0)`), and a name in upper case alone a
//! `lean_obj::global!` (its value: `G.get().clone()`).
//!
//! Field strategies: `decl = d(enc, eq) | not_empty(enc) | opt(enc) | to_lean_opt(enc)`
//! (`addDeclFieldD`, `addDeclFieldNotEmpty`, `addDeclField?`, the `ToLean?` instance), `toml =
//! d(enc, eq) | smart(inst)` (`insertD`, `smartInsert`), `decode = set(dec, field) | custom(f)`. A
//! field's Lean name is its Rust name in lower camel case unless `name = ".."` says otherwise.
//! The functions are `<config>_mk_decl_fields`, `<config>_to_toml` and `<config>_decode_toml`
//! (snake case of the type's last component), each written when its signature is given; the
//! encoders read `rt` as `encode_rt = ..`'s path, the decoder as `decode_rt = ..`'s.

use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::{DeriveInput, Expr, FnArg, Ident, LitStr, Path, Token, Type};

/// A function's parameters as written (`x_1: Name, cfg: Obj, acc: Obj`).
struct Params(Punctuated<FnArg, Token![,]>);

impl Parse for Params {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        Ok(Params(Punctuated::parse_terminated(input)?))
    }
}

#[derive(Default)]
struct ItemOpts {
    config: Option<String>,
    mk_decl_fields: Option<Params>,
    to_toml: Option<Params>,
    decode_toml: Option<Params>,
    /// The TOML table's first entry, `name := value` through `inst`.
    named: Option<(Expr, Expr)>,
    empty: Option<Expr>,
    encode_rt: Option<Path>,
    decode_rt: Option<Path>,
}

enum Decl {
    D { enc: Expr, eq: Expr },
    NotEmpty { enc: Expr },
    Opt { enc: Expr },
    ToLeanOpt { enc: Expr },
}

enum Toml {
    D { enc: Expr, eq: Expr },
    Smart { inst: Expr },
}

enum Decode {
    /// `field` defaults to the field's `field`.
    Set {
        dec: Expr,
        field: Option<Expr>,
    },
    Custom {
        f: Expr,
    },
}

#[derive(Default)]
struct FieldOpts {
    name: Option<String>,
    get: Option<Expr>,
    field: Option<Expr>,
    decl: Option<Decl>,
    toml: Option<Toml>,
    decode: Option<Decode>,
}

/// `_` (an erased argument) as `box(0)`.
struct Erased;

/// Whether `e` is a global's name (upper case alone).
fn is_global(e: &Expr) -> bool {
    matches!(e, Expr::Path(p) if p.path.get_ident().is_some_and(|i| {
        let s = i.to_string();
        s.chars().any(|c| c.is_ascii_uppercase()) && !s.chars().any(|c| c.is_ascii_lowercase())
    }))
}

impl syn::visit_mut::VisitMut for Erased {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        match e {
            Expr::Infer(_) => *e = syn::parse_quote!(::lean_obj::Obj::boxed(0)),
            // Already its value.
            Expr::MethodCall(m) if m.method == "get" && is_global(&m.receiver) => {}
            _ if is_global(e) => {
                let p = e.clone();
                *e = syn::parse_quote!(#p.get().clone());
            }
            _ => syn::visit_mut::visit_expr_mut(self, e),
        }
    }
}

/// An instance expression, `_` read as an erased argument.
fn inst_expr(input: ParseStream) -> syn::Result<Expr> {
    let mut e: Expr = input.parse()?;
    syn::visit_mut::VisitMut::visit_expr_mut(&mut Erased, &mut e);
    Ok(e)
}

/// `key = expr` pairs inside a strategy's parentheses (`d(enc = a, eq = b)`).
fn kv(input: ParseStream) -> syn::Result<Vec<(String, Expr)>> {
    let c;
    syn::parenthesized!(c in input);
    let mut out = Vec::new();
    while !c.is_empty() {
        let k: Ident = c.parse()?;
        c.parse::<Token![=]>()?;
        out.push((k.to_string(), inst_expr(&c)?));
        if !c.is_empty() {
            c.parse::<Token![,]>()?;
        }
    }
    Ok(out)
}

fn take(kvs: &mut Vec<(String, Expr)>, k: &str, what: &Ident) -> syn::Result<Expr> {
    let i = kvs
        .iter()
        .position(|(x, _)| x == k)
        .ok_or_else(|| syn::Error::new(what.span(), format!("`{what}` needs `{k} = ..`")))?;
    Ok(kvs.remove(i).1)
}

impl Parse for ItemOpts {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut o = ItemOpts::default();
        while !input.is_empty() {
            let k: Ident = input.parse()?;
            match k.to_string().as_str() {
                "mk_decl_fields" | "to_toml" | "decode_toml" => {
                    let c;
                    syn::parenthesized!(c in input);
                    let p: Params = c.parse()?;
                    match k.to_string().as_str() {
                        "mk_decl_fields" => o.mk_decl_fields = Some(p),
                        "to_toml" => o.to_toml = Some(p),
                        _ => o.decode_toml = Some(p),
                    }
                }
                "config" => {
                    input.parse::<Token![=]>()?;
                    o.config = Some(input.parse::<LitStr>()?.value());
                }
                "named" => {
                    let mut a = kv(input)?;
                    o.named = Some((take(&mut a, "inst", &k)?, take(&mut a, "value", &k)?));
                }
                "empty" => {
                    input.parse::<Token![=]>()?;
                    o.empty = Some(inst_expr(input)?);
                }
                // lean-export-abi's (`lake_config::exported`, with its options).
                "export" => {
                    if input.peek(syn::token::Paren) {
                        let _c;
                        syn::parenthesized!(_c in input);
                        let _: Tokens = _c.parse()?;
                    }
                }
                "encode_rt" | "decode_rt" => {
                    input.parse::<Token![=]>()?;
                    let p: Path = input.parse()?;
                    if k == "encode_rt" {
                        o.encode_rt = Some(p);
                    } else {
                        o.decode_rt = Some(p);
                    }
                }
                _ => return Err(syn::Error::new(k.span(), "an unknown `lake` option")),
            }
            if !input.is_empty() {
                input.parse::<Token![,]>()?;
            }
        }
        Ok(o)
    }
}

impl Parse for FieldOpts {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut o = FieldOpts::default();
        while !input.is_empty() {
            let k: Ident = input.parse()?;
            match k.to_string().as_str() {
                "name" => {
                    input.parse::<Token![=]>()?;
                    o.name = Some(input.parse::<LitStr>()?.value());
                }
                "get" | "field" => {
                    input.parse::<Token![=]>()?;
                    let e = inst_expr(input)?;
                    if k == "get" {
                        o.get = Some(e);
                    } else {
                        o.field = Some(e);
                    }
                }
                "decl" | "toml" | "decode" => {
                    input.parse::<Token![=]>()?;
                    let s: Ident = input.parse()?;
                    let mut a = kv(input)?;
                    match (k.to_string().as_str(), s.to_string().as_str()) {
                        ("decl", "d") => {
                            o.decl = Some(Decl::D {
                                enc: take(&mut a, "enc", &s)?,
                                eq: take(&mut a, "eq", &s)?,
                            })
                        }
                        ("decl", "not_empty") => {
                            o.decl = Some(Decl::NotEmpty {
                                enc: take(&mut a, "enc", &s)?,
                            })
                        }
                        ("decl", "opt") => {
                            o.decl = Some(Decl::Opt {
                                enc: take(&mut a, "enc", &s)?,
                            })
                        }
                        ("decl", "to_lean_opt") => {
                            o.decl = Some(Decl::ToLeanOpt {
                                enc: take(&mut a, "enc", &s)?,
                            })
                        }
                        ("toml", "d") => {
                            o.toml = Some(Toml::D {
                                enc: take(&mut a, "enc", &s)?,
                                eq: take(&mut a, "eq", &s)?,
                            })
                        }
                        ("toml", "smart") => {
                            o.toml = Some(Toml::Smart {
                                inst: take(&mut a, "inst", &s)?,
                            })
                        }
                        ("decode", "set") => {
                            o.decode = Some(Decode::Set {
                                dec: take(&mut a, "dec", &s)?,
                                field: take(&mut a, "field", &s).ok(),
                            })
                        }
                        ("decode", "custom") => {
                            o.decode = Some(Decode::Custom {
                                f: take(&mut a, "f", &s)?,
                            })
                        }
                        _ => return Err(syn::Error::new(s.span(), "an unknown strategy")),
                    }
                    if let Some((x, _)) = a.first() {
                        return Err(syn::Error::new(s.span(), format!("an unknown `{x} = ..`")));
                    }
                }
                _ => return Err(syn::Error::new(k.span(), "an unknown `lake` field option")),
            }
            if !input.is_empty() {
                input.parse::<Token![,]>()?;
            }
        }
        Ok(o)
    }
}

/// `srcDir` from `src_dir` (a trailing `_q` is Lean's `?`).
fn lower_camel(s: &str) -> String {
    let (s, q) = match s.strip_suffix("_q") {
        Some(b) => (b, "?"),
        None => (s, ""),
    };
    let mut out = String::new();
    let mut up = false;
    for c in s.trim_start_matches("r#").chars() {
        if c == '_' {
            up = true;
        } else if up {
            out.extend(c.to_uppercase());
            up = false;
        } else {
            out.push(c);
        }
    }
    out + q
}

/// The parameters' conversions to the objects the steps read: a reference is cloned, an `Obj`
/// stays, another handle becomes its object (`mut` for the decoder's error array).
fn conversions(p: &Params, mutable: &[&str]) -> Tokens {
    let mut out = Tokens::new();
    for a in &p.0 {
        let FnArg::Typed(t) = a else { continue };
        let syn::Pat::Ident(pi) = &*t.pat else {
            continue;
        };
        let n = &pi.ident;
        let m = if mutable.iter().any(|x| n == x) {
            quote!(mut)
        } else {
            quote!()
        };
        match &*t.ty {
            Type::Reference(_) => {
                out.extend(quote!(let #m #n = ::lean_obj::Value::as_obj(#n).clone();))
            }
            Type::Path(tp) if tp.path.segments.last().is_some_and(|s| s.ident == "Obj") => {
                if !m.is_empty() {
                    out.extend(quote!(let #m #n = #n;));
                }
            }
            _ => out.extend(quote!(let #m #n = ::lean_obj::Value::into_obj(#n);)),
        }
    }
    out
}

pub(crate) fn lake_config(input: &DeriveInput) -> syn::Result<Tokens> {
    let mut o = ItemOpts::default();
    for a in input.attrs.iter().filter(|a| a.path().is_ident("lake")) {
        let x: ItemOpts = a.parse_args()?;
        o.config = x.config.or(o.config);
        o.mk_decl_fields = x.mk_decl_fields.or(o.mk_decl_fields);
        o.to_toml = x.to_toml.or(o.to_toml);
        o.decode_toml = x.decode_toml.or(o.decode_toml);
        o.named = x.named.or(o.named);
        o.empty = x.empty.or(o.empty);
        o.encode_rt = x.encode_rt.or(o.encode_rt);
        o.decode_rt = x.decode_rt.or(o.decode_rt);
    }
    let config = o
        .config
        .ok_or_else(|| syn::Error::new_spanned(&input.ident, "`#[lake(config = \"Lake.T\")]`"))?;
    // The functions' declarations and names, as xtask's scanner reads them (lean-export-abi), and
    // whether each carries its `#[lean_export]`.
    let exports = lean_export_abi::lake_config::exports(input)?;
    let export = lean_export_abi::lake_config::exported(input)?;
    let attrs = |f: &Ident| -> Tokens {
        let Some(e) = exports.iter().find(|e| e.sig.ident == *f) else {
            return quote!();
        };
        let doc = &e.doc;
        if export {
            // The options `export(..)` gives it (the declaration alone by default).
            let args: Tokens = e.args.render().parse().expect("rendered export arguments");
            quote!(#[doc = #doc] #[::lean_obj::lean_export(#args)])
        } else {
            quote!(#[doc = #doc])
        }
    };
    let last = config.rsplit('.').next().unwrap_or(&config).to_string();
    let base = lean_export_abi::lake_config::snake(&last);
    let syn::Data::Struct(s) = &input.data else {
        return Err(syn::Error::new_spanned(
            &input.ident,
            "a struct of the configuration's fields",
        ));
    };
    let mut fields = Vec::new();
    for f in &s.fields {
        let mut fo = FieldOpts::default();
        for a in f.attrs.iter().filter(|a| a.path().is_ident("lake")) {
            let x: FieldOpts = a.parse_args()?;
            fo.name = x.name.or(fo.name);
            fo.get = x.get.or(fo.get);
            fo.field = x.field.or(fo.field);
            fo.decl = x.decl.or(fo.decl);
            fo.toml = x.toml.or(fo.toml);
            fo.decode = x.decode.or(fo.decode);
        }
        let ident = f
            .ident
            .as_ref()
            .ok_or_else(|| syn::Error::new_spanned(f, "a named field"))?;
        let name = fo
            .name
            .clone()
            .unwrap_or_else(|| lower_camel(&ident.to_string()));
        fields.push((ident.clone(), name, fo));
    }
    let encode_rt = o
        .encode_rt
        .map_or(quote!(crate::cli::encode_rt), |p| quote!(#p));
    let decode_rt = o
        .decode_rt
        .map_or(quote!(crate::load::decode_rt), |p| quote!(#p));
    let need = |f: &Ident, n: &str, what: &str, e: &Option<Expr>| -> syn::Result<Expr> {
        e.clone().ok_or_else(|| {
            syn::Error::new(
                f.span(),
                format!("field `{n}`: its {what} needs `{what} = ..`"),
            )
        })
    };
    let mut out = Tokens::new();
    if let Some(p) = &o.mk_decl_fields {
        let f = format_ident!("{base}_mk_decl_fields");
        let attrs = attrs(&f);
        let conv = conversions(p, &[]);
        let mut steps = Tokens::new();
        for (id, n, fo) in &fields {
            let Some(decl) = &fo.decl else { continue };
            let get = need(id, n, "get", &fo.get)?;
            steps.extend(match decl {
                Decl::D { enc, eq } => {
                    let field = need(id, n, "field", &fo.field)?;
                    quote!(let acc = rt::add_decl_field_d(acc, #n, #get, rt::mk_default(&#field, &cfg), &#enc, &#eq);)
                }
                Decl::NotEmpty { enc } => {
                    quote!(let acc = rt::add_decl_field_not_empty(acc, #n, #get, &#enc);)
                }
                Decl::Opt { enc } => quote!(let acc = rt::add_decl_field_q(acc, #n, #get, &#enc);),
                Decl::ToLeanOpt { enc } => {
                    quote!(let acc = rt::add_decl_field_to_lean_q(acc, #n, #get, &#enc);)
                }
            });
        }
        let ps = &p.0;
        out.extend(quote! {
            #attrs
            pub fn #f(#ps) -> ::lean_obj::LArray<::lean_types::init::prelude::TSyntax> {
                #[allow(unused_imports)]
                use #encode_rt as rt;
                #conv
                #steps
                ::lean_obj::Value::from_obj(acc)
            }
        });
    }
    if let Some(p) = &o.to_toml {
        let f = format_ident!("{base}_to_toml");
        let attrs = attrs(&f);
        let conv = conversions(p, &[]);
        let mut steps = Tokens::new();
        if let Some((inst, value)) = &o.named {
            steps.extend(quote!(let acc = rt::insert_value(acc, "name", #inst, #value);));
        }
        for (id, n, fo) in &fields {
            let Some(toml) = &fo.toml else { continue };
            let get = need(id, n, "get", &fo.get)?;
            steps.extend(match toml {
                Toml::D { enc, eq } => {
                    let field = need(id, n, "field", &fo.field)?;
                    quote!(let acc = rt::insert_d(acc, #n, #get, rt::mk_default(&#field, &cfg), #enc, #eq);)
                }
                Toml::Smart { inst } => quote!(let acc = rt::smart_insert(acc, #n, #get, #inst);),
            });
        }
        let ps = &p.0;
        out.extend(quote! {
            #attrs
            pub fn #f(#ps) -> ::lean_obj::Obj {
                #[allow(unused_imports)]
                use #encode_rt as rt;
                #conv
                #steps
                acc
            }
        });
    }
    if let Some(p) = &o.decode_toml {
        let f = format_ident!("{base}_decode_toml");
        let attrs = attrs(&f);
        let conv = conversions(p, &["es"]);
        let empty = o.empty.clone().ok_or_else(|| {
            syn::Error::new_spanned(&input.ident, "`decode_toml` needs `empty = ..`")
        })?;
        let mut arms = Vec::new();
        for (id, n, fo) in &fields {
            arms.push(match &fo.decode {
                None => continue,
                Some(Decode::Set { dec, field }) => {
                    let field = match field {
                        Some(f) => f.clone(),
                        None => need(id, n, "field", &fo.field)?,
                    };
                    quote!(Some(#n) => rt::decode_set(#dec, #field, v, cfg, &mut es),)
                }
                Some(Decode::Custom { f }) => {
                    quote!(Some(#n) => rt::decode_custom(#f, &t, v, cfg, &mut es),)
                }
            });
        }
        let ps = &p.0;
        out.extend(quote! {
            #attrs
            pub fn #f(#ps) -> ::lean_obj::Obj {
                #[allow(unused_imports)]
                use #decode_rt as rt;
                #conv
                let mut cfg = #empty;
                for (k, v) in rt::items(&t) {
                    cfg = match rt::key(&k).as_deref() {
                        #(#arms)*
                        _ => cfg,
                    };
                }
                rt::ok(cfg, es)
            }
        });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR50/FR51: a configuration's description gives its three functions, one step per
    /// field in order, with each field's strategy and instances.
    #[test]
    fn a_configuration_s_fields_give_its_encoders_and_decoder() {
        let input: DeriveInput = syn::parse_quote! {
            #[lake(
                config = "Lake.InputDirConfig",
                mk_decl_fields(x_1: Name, cfg: Obj, acc: LArray<TSyntax>),
                to_toml(x_1: Name, cfg: Obj, acc: Obj),
                decode_toml(x_1: Name, t: Obj, es: LArray<Obj>),
                named(inst = NAME, value = x_1.clone()),
                empty = empty_dir(x_1.clone()),
            )]
            struct InputDirConfig {
                #[lake(get = rt::field(&cfg, 0), field = path_field(x_1.clone()),
                       decl = d(enc = ENC, eq = EQ.get().clone()),
                       toml = d(enc = TENC.get().clone(), eq = TEQ.get().clone()),
                       decode = set(dec = DEC))]
                path: (),
                #[lake(get = rt::field(&cfg, 1), decl = to_lean_opt(enc = pat(_, PAT.get().clone())),
                       toml = smart(inst = SMART.get().clone()), decode = custom(f = custom_filter(x_1.clone())))]
                filter: (),
                #[lake(name = "moreServerArgs", decode = set(dec = D2.get().clone(), field = F2.get().clone()))]
                old_alias: (),
            }
        };
        let s = lake_config(&input).unwrap().to_string().replace(' ', "");
        assert!(
            s.contains(
                "pubfninput_dir_config_mk_decl_fields(x_1:Name,cfg:Obj,acc:LArray<TSyntax>)"
            ),
            "{s}"
        );
        assert!(
            s.contains("letx_1=::lean_obj::Value::into_obj(x_1);"),
            "{s}"
        );
        assert!(s.contains("letacc=rt::add_decl_field_d(acc,\"path\",rt::field(&cfg,0),rt::mk_default(&path_field(x_1.clone()),&cfg),&ENC.get().clone(),&EQ.get().clone());"), "{s}");
        assert!(s.contains("letacc=rt::add_decl_field_to_lean_q(acc,\"filter\",rt::field(&cfg,1),&pat(::lean_obj::Obj::boxed(0),PAT.get().clone()));"), "{s}");
        assert!(s.contains("letacc=rt::insert_value(acc,\"name\",NAME.get().clone(),x_1.clone());letacc=rt::insert_d(acc,\"path\""), "{s}");
        assert!(
            s.contains(
                "letacc=rt::smart_insert(acc,\"filter\",rt::field(&cfg,1),SMART.get().clone());acc}"
            ),
            "{s}"
        );
        assert!(
            s.contains(
                "letmutes=::lean_obj::Value::into_obj(es);letmutcfg=empty_dir(x_1.clone());"
            ),
            "{s}"
        );
        assert!(
            s.contains(
                "Some(\"filter\")=>rt::decode_custom(custom_filter(x_1.clone()),&t,v,cfg,&mutes),"
            ),
            "{s}"
        );
        assert!(s.contains("Some(\"path\")=>rt::decode_set(DEC.get().clone(),path_field(x_1.clone()),v,cfg,&mutes),"), "{s}");
        assert!(s.contains("Some(\"moreServerArgs\")=>rt::decode_set(D2.get().clone(),F2.get().clone(),v,cfg,&mutes),"), "{s}");
        assert!(!s.contains("\"moreServerArgs\",rt::"), "{s}");
        assert!(!s.contains("lean_export"), "no `export`: no attribute: {s}");
    }

    /// spec 016 FR50/FR51: `#[lake(.., export)]` attributes each function with its declaration
    /// (lean-export-abi's `lake_config::exports`), for a crate whose ports are attributes.
    #[test]
    fn an_exported_configuration_s_functions_carry_their_declarations() {
        let input: DeriveInput = syn::parse_quote! {
            #[lake(
                config = "Lake.CacheConfig",
                to_toml(cfg: Obj, acc: Obj),
                decode_toml(t: Obj, es: LArray<Obj>),
                empty = empty_cache(),
                export,
            )]
            struct CacheConfig {
                #[lake(get = rt::field(&cfg, 0), toml = smart(inst = S.get().clone()), decode = custom(f = c()))]
                dir: (),
            }
        };
        let s = lake_config(&input).unwrap().to_string().replace(' ', "");
        assert!(
            s.contains("#[::lean_obj::lean_export(\"_private.Lake.CLI.Translate.Toml.0.Lake.CacheConfig.toToml\")]pubfncache_config_to_toml(cfg:Obj,acc:Obj)"),
            "{s}"
        );
        assert!(
            s.contains("#[::lean_obj::lean_export(\"Lake.CacheConfig.decodeToml\")]pubfncache_config_decode_toml("),
            "{s}"
        );
        // `export(..)`'s options, the IR block's.
        let input: DeriveInput = syn::parse_quote! {
            #[lake(
                config = "Lake.PackageConfig",
                decode_toml(x_1: &Name, t: Obj, es: LArray<Obj>),
                empty = empty_pkg(),
                export(decode_toml(boxed)),
            )]
            struct PackageConfig {}
        };
        let s = lake_config(&input).unwrap().to_string().replace(' ', "");
        assert!(
            s.contains("#[::lean_obj::lean_export(\"Lake.PackageConfig.decodeToml\",boxed)]pubfnpackage_config_decode_toml("),
            "{s}"
        );
    }
}
