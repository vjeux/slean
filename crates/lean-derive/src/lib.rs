//! Derive macros for the instances Lean's deriving handlers generate (spec 002 FR17,
//! Lean/Elab/Deriving/*.lean). `cargo xtask abi-gen --safe` puts them on the generated
//! lean-types, with `#[lean(..)]` attributes describing the Lean type; they are never written by
//! hand. The derived code follows the handler's: field order, JSON keys, `?` fields, error texts.
//! It runs over the traits and base instances of lean-types' `derive` module.
//!
//! Attributes (one item per attribute):
//! - `#[lean(name = "Lean.Lsp.Location", rust = Location, structure)]` (or `inductive`, or
//!   `enumeration` on a Rust enum, whose variants carry `#[lean(ctor = "error")]`);
//! - structures: `#[lean(field = "range?", get = range_q, ty = T)]` per flattened field, in order
//!   (`get` a dotted path of getters through parent structures), then
//!   `#[lean(mk = <expr>)]`, the constructor over the fields' `get` names' last segments;
//! - inductives: `#[lean(ctor = "baz", variant = Baz, mk = <expr>, fields(a: T = "x", b: U = _))]`
//!   per constructor: the view variant, its fields (view field, type, binder name or `_` for a
//!   macro-scoped one) and the constructor over them.

#![forbid(unsafe_code)]

use proc_macro::TokenStream;
use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::{DeriveInput, Expr, Ident, LitStr, Path, Token, Type, parenthesized};

/// One flattened structure field.
struct Field {
    /// The Lean field name (`range?`).
    name: String,
    /// The getters from the structure to the field.
    get: Vec<Ident>,
    ty: Type,
}
/// One constructor argument.
struct Arg {
    ident: Ident,
    ty: Type,
    /// The binder's user name, `None` when macro-scoped.
    user: Option<String>,
}
struct Ctor {
    name: String,
    variant: Ident,
    mk: Expr,
    args: Vec<Arg>,
}
enum Shape {
    Structure {
        fields: Vec<Field>,
        mk: Expr,
    },
    Inductive {
        ctors: Vec<Ctor>,
    },
    /// A Rust enum (every constructor nullary): variant and constructor name.
    Enumeration {
        ctors: Vec<(Ident, String)>,
    },
}
struct Info {
    name: String,
    rust: Path,
    shape: Shape,
}

/// The items of one `#[lean(..)]` attribute.
enum Item {
    Type {
        name: String,
        rust: Path,
        kind: Ident,
    },
    Field(Field),
    Mk(Expr),
    Ctor(Ctor),
    EnumCtor(String),
}

fn key(input: ParseStream, k: &str) -> syn::Result<()> {
    let id: Ident = input.parse()?;
    if id != k {
        return Err(syn::Error::new(id.span(), format!("expected `{k}`")));
    }
    input.parse::<Token![=]>()?;
    Ok(())
}
fn comma(input: ParseStream) -> syn::Result<()> {
    input.parse::<Token![,]>().map(|_| ())
}

impl Parse for Arg {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let ident: Ident = input.parse()?;
        input.parse::<Token![:]>()?;
        let ty: Type = input.parse()?;
        input.parse::<Token![=]>()?;
        let user = if input.peek(Token![_]) {
            input.parse::<Token![_]>()?;
            None
        } else {
            Some(input.parse::<LitStr>()?.value())
        };
        Ok(Arg { ident, ty, user })
    }
}

impl Parse for Item {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let head: Ident = input.fork().parse()?;
        match head.to_string().as_str() {
            "name" => {
                key(input, "name")?;
                let name = input.parse::<LitStr>()?.value();
                comma(input)?;
                key(input, "rust")?;
                let rust: Path = input.parse()?;
                comma(input)?;
                let kind: Ident = input.parse()?;
                Ok(Item::Type { name, rust, kind })
            }
            "field" => {
                key(input, "field")?;
                let name = input.parse::<LitStr>()?.value();
                comma(input)?;
                key(input, "get")?;
                let get: Punctuated<Ident, Token![.]> =
                    Punctuated::parse_separated_nonempty(input)?;
                comma(input)?;
                key(input, "ty")?;
                let ty: Type = input.parse()?;
                Ok(Item::Field(Field {
                    name,
                    get: get.into_iter().collect(),
                    ty,
                }))
            }
            "mk" => {
                key(input, "mk")?;
                Ok(Item::Mk(input.parse()?))
            }
            "ctor" => {
                key(input, "ctor")?;
                let name = input.parse::<LitStr>()?.value();
                if input.is_empty() {
                    return Ok(Item::EnumCtor(name));
                }
                comma(input)?;
                key(input, "variant")?;
                let variant: Ident = input.parse()?;
                comma(input)?;
                key(input, "mk")?;
                let mk: Expr = input.parse()?;
                comma(input)?;
                let f: Ident = input.parse()?;
                if f != "fields" {
                    return Err(syn::Error::new(f.span(), "expected `fields`"));
                }
                let content;
                parenthesized!(content in input);
                let args: Punctuated<Arg, Token![,]> = Punctuated::parse_terminated(&content)?;
                Ok(Item::Ctor(Ctor {
                    name,
                    variant,
                    mk,
                    args: args.into_iter().collect(),
                }))
            }
            _ => Err(syn::Error::new(
                head.span(),
                "unknown `lean` attribute item",
            )),
        }
    }
}

fn info(input: &DeriveInput) -> syn::Result<Info> {
    let mut ty: Option<(String, Path, Ident)> = None;
    let mut fields = Vec::new();
    let mut mk = None;
    let mut ctors = Vec::new();
    for a in input.attrs.iter().filter(|a| a.path().is_ident("lean")) {
        match a.parse_args::<Item>()? {
            Item::Type { name, rust, kind } => ty = Some((name, rust, kind)),
            Item::Field(f) => fields.push(f),
            Item::Mk(e) => mk = Some(e),
            Item::Ctor(c) => ctors.push(c),
            Item::EnumCtor(_) => {
                return Err(syn::Error::new_spanned(
                    a,
                    "`ctor = \"..\"` alone goes on a variant",
                ));
            }
        }
    }
    let Some((name, rust, kind)) = ty else {
        return Err(syn::Error::new_spanned(
            &input.ident,
            "missing #[lean(name = ..)]",
        ));
    };
    let shape = match kind.to_string().as_str() {
        "structure" => Shape::Structure {
            fields,
            mk: mk
                .ok_or_else(|| syn::Error::new_spanned(&input.ident, "missing #[lean(mk = ..)]"))?,
        },
        "inductive" => Shape::Inductive { ctors },
        "enumeration" => {
            let syn::Data::Enum(e) = &input.data else {
                return Err(syn::Error::new_spanned(
                    &input.ident,
                    "`enumeration` needs an enum",
                ));
            };
            let mut cs = Vec::new();
            for v in &e.variants {
                let mut ctor = None;
                for a in v.attrs.iter().filter(|a| a.path().is_ident("lean")) {
                    if let Item::EnumCtor(n) = a.parse_args::<Item>()? {
                        ctor = Some(n);
                    }
                }
                let n =
                    ctor.ok_or_else(|| syn::Error::new_spanned(v, "missing #[lean(ctor = ..)]"))?;
                cs.push((v.ident.clone(), n));
            }
            Shape::Enumeration { ctors: cs }
        }
        k => return Err(syn::Error::new(kind.span(), format!("unknown kind `{k}`"))),
    };
    Ok(Info { name, rust, shape })
}

fn lit(s: &str) -> LitStr {
    LitStr::new(s, proc_macro2::Span::call_site())
}
/// The variable a structure field binds: its getter path's last segment.
fn var(f: &Field) -> Ident {
    f.get.last().expect("a getter").clone()
}
/// `self.a().b()` for the getter path `a.b`.
fn access(this: Tokens, f: &Field) -> Tokens {
    let mut e = this;
    for g in &f.get {
        e = quote!(#e.#g());
    }
    e
}

fn to_json(info: &Info) -> Tokens {
    let rust = &info.rust;
    let rt = quote!(crate::derive);
    let json = quote!(crate::lean::data::json::basic::Json);
    let body = match &info.shape {
        Shape::Structure { fields, .. } => {
            let pushes = fields.iter().map(|f| {
                let (key, opt) = match f.name.strip_suffix('?') {
                    Some(k) => (k.trim_end_matches('?').to_string(), true),
                    None => (f.name.clone(), false),
                };
                let k = lit(&key);
                let get = access(quote!(self), f);
                if opt {
                    quote!(pairs.extend(#rt::opt::<R, _>(#k, #get));)
                } else {
                    quote!(pairs.push((lean_obj::LString::new(#k), (#get).to_json::<R>()));)
                }
            });
            quote! {
                let mut pairs = Vec::new();
                #(#pushes)*
                R::mk_obj(pairs)
            }
        }
        Shape::Inductive { ctors } => {
            let mut view = rust.clone();
            if let Some(s) = view.segments.last_mut() {
                s.ident = format_ident!("{}View", s.ident);
            }
            let arms = ctors.iter().map(|c| {
                let variant = &c.variant;
                let name = lit(&c.name);
                let ids: Vec<&Ident> = c.args.iter().map(|a| &a.ident).collect();
                let pat = if ids.is_empty() {
                    quote!(#view::#variant { .. })
                } else {
                    quote!(#view::#variant { #(#ids,)* .. })
                };
                let jsons: Vec<Tokens> = c
                    .args
                    .iter()
                    .map(|a| {
                        let id = &a.ident;
                        quote!((#id).to_json::<R>())
                    })
                    .collect();
                let named = c.args.iter().all(|a| a.user.is_some());
                let rhs = if c.args.is_empty() {
                    quote!(<#json as crate::lean::data::json::basic::JsonApi>::str(lean_obj::LString::new(#name)))
                } else if !named && c.args.len() == 1 {
                    let j = &jsons[0];
                    quote!(R::mk_obj(vec![(lean_obj::LString::new(#name), #j)]))
                } else if !named {
                    quote!(R::mk_obj(vec![(
                        lean_obj::LString::new(#name),
                        <#json as crate::lean::data::json::basic::JsonApi>::arr(lean_obj::LArray::from_vec(vec![#(#jsons),*])),
                    )]))
                } else {
                    let users: Vec<LitStr> = c.args.iter().map(|a| lit(a.user.as_deref().unwrap_or(""))).collect();
                    quote!(R::mk_obj(vec![(
                        lean_obj::LString::new(#name),
                        R::mk_obj(vec![#((lean_obj::LString::new(#users), #jsons)),*]),
                    )]))
                };
                quote!(#pat => #rhs,)
            });
            quote! {
                match self.view() {
                    #(#arms)*
                    #[allow(unreachable_patterns)]
                    _ => unreachable!(),
                }
            }
        }
        Shape::Enumeration { ctors } => {
            let arms = ctors.iter().map(|(v, n)| {
                let n = lit(n);
                quote!(#rust::#v => #n,)
            });
            quote! {
                <#json as crate::lean::data::json::basic::JsonApi>::str(lean_obj::LString::new(match self { #(#arms)* }))
            }
        }
    };
    quote! {
        impl #rt::ToJson for #rust {
            fn to_json<R: #rt::JsonRt>(&self) -> #json {
                #[allow(unused_imports)]
                use crate::prelude::*;
                #[allow(unused_imports)]
                use #rt::ToJson as _;
                #body
            }
        }
    }
}

fn from_json(info: &Info) -> Tokens {
    let rust = &info.rust;
    let rt = quote!(crate::derive);
    let json = quote!(crate::lean::data::json::basic::Json);
    let tyname = lit(&info.name);
    let body = match &info.shape {
        Shape::Structure { fields, mk } => {
            let lets = fields.iter().map(|f| {
                let v = var(f);
                let ty = &f.ty;
                let key = lit(f.name.trim_end_matches('?'));
                let fname = lit(&f.name);
                quote! {
                    let #v = #rt::field_error(#rt::get_obj_val_as::<R, #ty>(j, #key), #tyname, #fname)?;
                }
            });
            quote! {
                #(#lets)*
                Ok(#mk)
            }
        }
        Shape::Inductive { ctors } => {
            let arms = ctors.iter().map(|c| {
                let name = lit(&c.name);
                let mk = &c.mk;
                if c.args.is_empty() {
                    return quote!(#name => Ok(#mk),);
                }
                let n = c.args.len();
                let names = if c.args.iter().all(|a| a.user.is_some()) {
                    let users: Vec<LitStr> = c
                        .args
                        .iter()
                        .map(|a| lit(a.user.as_deref().unwrap_or("")))
                        .collect();
                    quote!(Some(&[#(#users),*][..]))
                } else {
                    quote!(None)
                };
                let lets = c.args.iter().enumerate().map(|(i, a)| {
                    let id = &a.ident;
                    let ty = &a.ty;
                    quote!(let #id = <#ty as #rt::FromJson>::from_json::<R>(&jsons[#i])?;)
                });
                quote! {
                    #name => {
                        let jsons = R::parse_ctor_fields(j, #name, #n, #names)?;
                        #(#lets)*
                        Ok(#mk)
                    }
                }
            });
            quote! {
                match R::get_tag_q(j) {
                    Some(tag) => match tag.as_str() {
                        #(#arms)*
                        _ => Err(lean_obj::LString::new("no inductive constructor matched")),
                    },
                    None => Err(lean_obj::LString::new("no inductive tag found")),
                }
            }
        }
        Shape::Enumeration { ctors } => {
            let arms = ctors.iter().map(|(v, n)| {
                let n = lit(n);
                quote!(#n => Ok(#rust::#v),)
            });
            quote! {
                match R::get_tag_q(j) {
                    Some(tag) => match tag.as_str() {
                        #(#arms)*
                        _ => Err(lean_obj::LString::new("no inductive constructor matched")),
                    },
                    None => Err(lean_obj::LString::new("no inductive tag found")),
                }
            }
        }
    };
    quote! {
        impl #rt::FromJson for #rust {
            fn from_json<R: #rt::JsonRt>(j: &#json) -> Result<Self, lean_obj::LString> {
                #[allow(unused_imports)]
                use crate::prelude::*;
                #body
            }
        }
    }
}

fn run(input: TokenStream, f: fn(&Info) -> Tokens) -> TokenStream {
    let input = syn::parse_macro_input!(input as DeriveInput);
    match info(&input) {
        Ok(i) => f(&i).into(),
        Err(e) => e.to_compile_error().into(),
    }
}

/// `deriving ToJson` (Lean/Elab/Deriving/FromToJson.lean, `mkToJsonBody`).
#[proc_macro_derive(ToJson, attributes(lean))]
pub fn derive_to_json(input: TokenStream) -> TokenStream {
    run(input, to_json)
}
/// `deriving FromJson` (Lean/Elab/Deriving/FromToJson.lean, `mkFromJsonBody`).
#[proc_macro_derive(FromJson, attributes(lean))]
pub fn derive_from_json(input: TokenStream) -> TokenStream {
    run(input, from_json)
}
