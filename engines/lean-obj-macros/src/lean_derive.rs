//! spec 016 (DEC-7): `#[derive(LeanBEq, LeanHashable, LeanRepr, LeanToJson, LeanFromJson,
//! LeanInhabited, LeanOrd, LeanDecidableEq, LeanConfig, LeanRpcEncodable, LeanToExpr)]` on a `#[lean_struct]`
//! or `#[lean_enum]`: the instances Lean's deriving handlers generate, written by lean-derive's
//! derives (spec 002 FR17) over the item's own fields and constructors.
//!
//! The item macro takes the derives off the item (a `#[lean_struct]` becomes a type alias, which
//! derives cannot go on) and hands them to lean-derive with the `#[lean(..)]` description it
//! derives from the item: the type (`name`, `rust`, kind), each field (`field`, `raw`,
//! `reprfield`) and the constructor (`mk`) of a structure, each constructor (`ctor`, `reprctor`)
//! of an inductive. lean-derive's own items on the item (`#[lean(default = ..)]`, LeanConfig's
//! `proj`/`arg`/…) pass through, and an item of a described kind (`field`, `raw`, `reprfield`,
//! `mk`, `ctor`, `reprctor`) replaces that kind's derived ones: a structure whose JSON flattens
//! its parent's fields (`Lean.SerialMessage`), or whose `Repr` shows a proof field, says so.

use crate::lean_enum::Ctor;
use crate::lean_struct::Field;
use proc_macro2::{Span, TokenStream as Tokens};
use quote::{format_ident, quote};
use syn::{Attribute, Ident, Path};

/// spec 016: the derived instances' functions of the item (`#[lean_struct(args)] item`), as
/// lean-export-abi's `derived` lists them for xtask too: each over the type's lean-derive impl,
/// generic over the runtime, so the crate that swaps the module compiles it there (its port,
/// `f::<crate::derive_rt::Rt>`); an instance that is the closure over its method is that crate's.
pub(crate) fn exports_of(macro_name: Tokens, args: Tokens, item: Tokens) -> syn::Result<Tokens> {
    let item: syn::Item = syn::parse2(quote!(#[#macro_name(#args)] #item))?;
    let mut out = Tokens::new();
    for e in lean_abi::derived::exports(&item)? {
        if let lean_abi::derived::DerivedKind::Fn { .. } = e.kind {
            let (sig, body, doc) = (&e.sig, &e.body, &e.doc);
            out.extend(quote! {
                #[doc = #doc]
                pub #sig #body
            });
        }
    }
    // Their instantiation over a crate's runtime, for the crate that swaps the module.
    if let Some(m) = lean_abi::derived::instantiation(&item)? {
        out.extend(m);
    }
    Ok(out)
}

/// The derives of an item and lean-derive's `#[lean(..)]` items on it.
pub(crate) struct Derives {
    /// lean-derive's derive macros (`ToJson`).
    names: Vec<Ident>,
    items: Vec<Attribute>,
}

impl Derives {
    pub(crate) fn is_empty(&self) -> bool {
        self.names.is_empty()
    }
    /// Whether one of the derives `names` (lean-derive's) is asked for.
    fn wants(&self, names: &[&str]) -> bool {
        self.names.iter().any(|n| names.iter().any(|m| n == m))
    }
    /// Whether an item of kind `k` (`field`, `mk`, …) is given.
    fn has(&self, k: &str) -> bool {
        self.items.iter().any(|a| {
            a.parse_args_with(|input: syn::parse::ParseStream| {
                let id: Ident = input.parse()?;
                let _: proc_macro2::TokenStream = input.parse()?;
                Ok(id)
            })
            .is_ok_and(|id| id == k)
        })
    }
}

/// lean-derive's macro for a `Lean*` derive name.
fn lean_derive_name(p: &Path) -> Option<&'static str> {
    let id = p.get_ident()?.to_string();
    Some(match id.as_str() {
        "LeanBEq" => "BEq",
        "LeanHashable" => "Hashable",
        "LeanRepr" => "Repr",
        "LeanToJson" => "ToJson",
        "LeanFromJson" => "FromJson",
        "LeanInhabited" => "Inhabited",
        "LeanOrd" => "Ord",
        "LeanDecidableEq" => "DecidableEq",
        "LeanConfig" => "LeanConfig",
        "LeanRpcEncodable" => "RpcEncodable",
        "LeanToExpr" => "ToExpr",
        _ => return None,
    })
}

/// Takes the `#[derive(Lean..)]` attributes and lean-derive's `#[lean(..)]` items off `attrs`.
pub(crate) fn take(attrs: &mut Vec<Attribute>) -> syn::Result<Derives> {
    let mut d = Derives {
        names: Vec::new(),
        items: Vec::new(),
    };
    let mut rest = Vec::new();
    for a in attrs.drain(..) {
        if a.path().is_ident("derive") {
            let paths = a.parse_args_with(
                syn::punctuated::Punctuated::<Path, syn::Token![,]>::parse_terminated,
            )?;
            for p in paths {
                let Some(n) = lean_derive_name(&p) else {
                    return Err(syn::Error::new_spanned(
                        &p,
                        "a Lean type derives `LeanBEq`, `LeanHashable`, `LeanRepr`, `LeanToJson`, `LeanFromJson`, `LeanInhabited`, `LeanOrd`, `LeanDecidableEq`, `LeanConfig`, `LeanRpcEncodable` or `LeanToExpr` (Lean's instances; its Rust traits come with the handle)",
                    ));
                };
                d.names.push(Ident::new(n, Span::call_site()));
            }
        } else if lean_abi::derived::is_override(&a) {
            // The derived exports' options (lean-export-abi's `derived`), not lean-derive's.
        } else if a.path().is_ident("lean") {
            d.items.push(a);
        } else {
            rest.push(a);
        }
    }
    *attrs = rest;
    if d.names.is_empty()
        && let Some(a) = d.items.first()
    {
        return Err(syn::Error::new_spanned(
            a,
            "lean-derive's `#[lean(..)]` items describe a `#[derive(Lean..)]`, and there is none",
        ));
    }
    Ok(d)
}

fn generic_ty(name: &Ident, gs: &[Ident]) -> Tokens {
    if gs.is_empty() {
        quote!(#name)
    } else {
        quote!(#name<#(#gs),*>)
    }
}

/// The hidden item carrying the derives and their description (lean-derive implements its traits
/// for `rust`, the handle; the item itself is never used).
fn carrier(d: &Derives, name: &Ident, gs: &[Ident], described: Tokens) -> Tokens {
    let names = &d.names;
    let items = &d.items;
    let carrier = format_ident!("__LeanDerive{}", name);
    let def = if gs.is_empty() {
        quote!(struct #carrier;)
    } else {
        quote!(struct #carrier<#(#gs),*>(::core::marker::PhantomData<fn() -> (#(#gs,)*)>);)
    };
    quote! {
        #[derive(#(::lean_obj_macros::#names),*)]
        #described
        #(#items)*
        #[doc(hidden)]
        #[allow(non_camel_case_types, dead_code)]
        #def
    }
}

/// A `#[lean_struct]`'s derives. `inductive`: the constructor (its full name) of a type that is an
/// `inductive` of one constructor, whose handle is its only field: its `Repr` is the constructor
/// applied; JSON and the like would name the constructor too, which no such type has.
pub(crate) fn structure_carrier(
    d: &Derives,
    name: &Ident,
    api: &Ident,
    gs: &[Ident],
    lean: &str,
    fields: &[Field],
    trivial: bool,
    mk_fn: &Ident,
    inductive: Option<&str>,
) -> syn::Result<Tokens> {
    if d.is_empty() {
        return Ok(Tokens::new());
    }
    let naming = ["ToJson", "FromJson", "RpcEncodable", "ToExpr", "LeanConfig"];
    if inductive.is_some() && d.wants(&naming) {
        return Err(syn::Error::new_spanned(
            name,
            "an inductive of one constructor, kept as its field, derives no class that names its constructor but `LeanRepr`",
        ));
    }
    let rust = generic_ty(name, gs);
    // A trivial structure's configuration descriptor (`LeanConfig`) is its field's, under its own
    // name (lean-derive's kind `trivial`); its other instances are a structure's.
    let config = trivial && d.wants(&["LeanConfig"]);
    let kind = if config {
        quote!(trivial)
    } else {
        quote!(structure)
    };
    let mut described = quote!(#[lean(name = #lean, rust = #rust, #kind)]);
    // Each kind of item for the derives that read it (lean-derive: `fields` for the JSON,
    // configuration and RPC instances, `mk` for those that build, `raw` for the comparisons and
    // hashes, `repr` for `Repr`).
    if !config {
        if d.wants(&["ToJson", "FromJson", "LeanConfig", "RpcEncodable"]) && !d.has("field") {
            for f in fields {
                let (n, g, t) = (&f.lean, &f.ident, &f.ty);
                described.extend(quote!(#[lean(field = #n, get = #g, ty = #t)]));
            }
        }
        if d.wants(&["FromJson", "RpcEncodable"]) && !d.has("mk") {
            let fids = fields.iter().map(|f| &f.ident);
            let api_ty = generic_ty(api, gs);
            described.extend(quote!(#[lean(mk = <#rust as #api_ty>::#mk_fn(#(#fids),*))]));
        }
        if d.wants(&["BEq", "Hashable", "DecidableEq", "Ord"]) && !d.has("raw") {
            for f in fields {
                let g = &f.ident;
                described.extend(quote!(#[lean(raw = #g)]));
            }
        }
        if let Some(ctor) = inductive
            && d.wants(&["Repr"])
            && !d.has("reprctor")
        {
            let args = fields.iter().map(|f| {
                let id = &f.ident;
                if f.char {
                    quote!(#id = char)
                } else {
                    quote!(#id)
                }
            });
            described.extend(quote!(#[lean(reprctor = #ctor, args(#(#args),*))]));
        } else if d.wants(&["Repr"]) && !d.has("reprfield") {
            for f in fields {
                let (n, g) = (&f.lean, &f.ident);
                if f.char {
                    described.extend(quote!(#[lean(reprfield = #n, get = #g, char)]));
                } else {
                    described.extend(quote!(#[lean(reprfield = #n, get = #g)]));
                }
            }
        }
    }
    Ok(carrier(d, name, gs, described))
}

/// A `#[lean_enum]` inductive's derives.
pub(crate) fn inductive_carrier(
    d: &Derives,
    name: &Ident,
    api: &Ident,
    gs: &[Ident],
    lean: &str,
    ctors: &[Ctor],
) -> syn::Result<Tokens> {
    if d.is_empty() {
        return Ok(Tokens::new());
    }
    let rust = generic_ty(name, gs);
    let api_ty = generic_ty(api, gs);
    let mut described = quote!(#[lean(name = #lean, rust = #rust, inductive)]);
    if !d.has("ctor") {
        for k in ctors {
            let (short, v, fun) = (&k.lean, &k.variant, &k.func);
            let proofs = (k.proofs > 0).then(|| {
                let n = k.proofs;
                quote!(proofs = #n,)
            });
            let fs: &[Field] = k.fields.as_ref().map(|(f, _)| f.as_slice()).unwrap_or(&[]);
            let fids: Vec<&Ident> = fs.iter().map(|f| &f.ident).collect();
            let args = fs.iter().map(|f| {
                let (a, t) = (&f.ident, &f.ty);
                if k.tuple && !f.lean_given {
                    quote!(#a: #t = _)
                } else {
                    let u = &f.lean;
                    quote!(#a: #t = #u)
                }
            });
            described.extend(quote!(
                #[lean(ctor = #short, variant = #v, mk = <#rust as #api_ty>::#fun(#(#fids),*), #proofs fields(#(#args),*))]
            ));
        }
    }
    if d.wants(&["Repr"]) && !d.has("reprctor") {
        for k in ctors {
            let full = crate::lean_struct::ctor_full(lean, &k.lean);
            let v = &k.variant;
            // A `Char` argument shows as `Char.quote`'s.
            let fids: Vec<Tokens> = k
                .fields
                .as_ref()
                .map(|(f, _)| {
                    f.iter()
                        .map(|f| {
                            let id = &f.ident;
                            if f.char {
                                quote!(#id = char)
                            } else {
                                quote!(#id)
                            }
                        })
                        .collect()
                })
                .unwrap_or_default();
            described.extend(quote!(#[lean(reprctor = #full, variant = #v, args(#(#fids),*))]));
        }
    }
    Ok(carrier(d, name, gs, described))
}

/// A `#[lean_enum]` enumeration's derives, on the enum itself (its variants carry `ctor`).
pub(crate) fn enumeration_attrs(d: &Derives, name: &Ident, lean: &str) -> syn::Result<Tokens> {
    if d.is_empty() {
        return Ok(Tokens::new());
    }
    let names = &d.names;
    let items = &d.items;
    Ok(quote! {
        #[derive(#(::lean_obj_macros::#names),*)]
        #(#items)*
        #[lean(name = #lean, rust = #name, enumeration)]
    })
}
