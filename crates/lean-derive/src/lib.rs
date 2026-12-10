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
        /// `Repr`: each direct field's name, and its getter unless it is a type or a proof.
        repr: Vec<(String, Option<Ident>)>,
        fields: Vec<Field>,
        /// The constructor over the fields' variables (`FromJson`).
        mk: Option<Expr>,
        /// The constructor's own fields (subobjects whole), by getter, for `BEq` and `Hashable`.
        raw: Vec<Ident>,
    },
    Inductive {
        ctors: Vec<Ctor>,
        /// `Repr`: each constructor's full name, variant, and explicit arguments (`None` for a type
        /// or a proof).
        repr: Vec<(String, Ident, Vec<Option<Ident>>)>,
    },
    /// A Rust enum (every constructor nullary): variant, constructor name, and full constructor
    /// name (`Repr`).
    Enumeration {
        ctors: Vec<(Ident, String, Option<String>)>,
    },
}
struct Info {
    name: String,
    rust: Path,
    shape: Shape,
    /// `Inhabited`: the expression of the default value.
    default: Option<Expr>,
}

/// The items of one `#[lean(..)]` attribute.
enum Item {
    Type {
        name: String,
        rust: Path,
        kind: Ident,
    },
    Field(Field),
    Raw(Ident),
    Mk(Expr),
    Ctor(Ctor),
    EnumCtor(String, Option<String>),
    ReprField(String, Option<Ident>),
    ReprCtor(String, Ident, Vec<Option<Ident>>),
    Default(Expr),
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
            "raw" => {
                key(input, "raw")?;
                Ok(Item::Raw(input.parse()?))
            }
            "ctor" => {
                key(input, "ctor")?;
                let name = input.parse::<LitStr>()?.value();
                if input.is_empty() {
                    return Ok(Item::EnumCtor(name, None));
                }
                if input.peek2(Ident) && input.fork().parse::<Token![,]>().is_ok() {
                    let fork = input.fork();
                    fork.parse::<Token![,]>()?;
                    let k: Ident = fork.parse()?;
                    if k == "full" {
                        comma(input)?;
                        key(input, "full")?;
                        let full = input.parse::<LitStr>()?.value();
                        return Ok(Item::EnumCtor(name, Some(full)));
                    }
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
            "default" => {
                key(input, "default")?;
                Ok(Item::Default(input.parse()?))
            }
            "reprfield" => {
                key(input, "reprfield")?;
                let name = input.parse::<LitStr>()?.value();
                if input.is_empty() {
                    return Ok(Item::ReprField(name, None));
                }
                comma(input)?;
                key(input, "get")?;
                Ok(Item::ReprField(name, Some(input.parse()?)))
            }
            "reprctor" => {
                key(input, "reprctor")?;
                let full = input.parse::<LitStr>()?.value();
                comma(input)?;
                key(input, "variant")?;
                let variant: Ident = input.parse()?;
                comma(input)?;
                let f: Ident = input.parse()?;
                if f != "args" {
                    return Err(syn::Error::new(f.span(), "expected `args`"));
                }
                let content;
                parenthesized!(content in input);
                let mut args = Vec::new();
                while !content.is_empty() {
                    if content.peek(Token![_]) {
                        content.parse::<Token![_]>()?;
                        args.push(None);
                    } else {
                        args.push(Some(content.parse::<Ident>()?));
                    }
                    if !content.is_empty() {
                        content.parse::<Token![,]>()?;
                    }
                }
                Ok(Item::ReprCtor(full, variant, args))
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
    let mut raw = Vec::new();
    let mut mk = None;
    let mut ctors = Vec::new();
    let mut repr_fields = Vec::new();
    let mut repr_ctors = Vec::new();
    let mut default = None;
    for a in input.attrs.iter().filter(|a| a.path().is_ident("lean")) {
        match a.parse_args::<Item>()? {
            Item::Type { name, rust, kind } => ty = Some((name, rust, kind)),
            Item::Field(f) => fields.push(f),
            Item::Raw(r) => raw.push(r),
            Item::Mk(e) => mk = Some(e),
            Item::Ctor(c) => ctors.push(c),
            Item::ReprField(n, g) => repr_fields.push((n, g)),
            Item::ReprCtor(full, v, args) => repr_ctors.push((full, v, args)),
            Item::Default(e) => default = Some(e),
            Item::EnumCtor(..) => {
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
            repr: repr_fields,
            fields,
            raw,
            mk,
        },
        "inductive" => Shape::Inductive {
            ctors,
            repr: repr_ctors,
        },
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
                    if let Item::EnumCtor(n, full) = a.parse_args::<Item>()? {
                        ctor = Some((n, full));
                    }
                }
                let (n, full) =
                    ctor.ok_or_else(|| syn::Error::new_spanned(v, "missing #[lean(ctor = ..)]"))?;
                cs.push((v.ident.clone(), n, full));
            }
            Shape::Enumeration { ctors: cs }
        }
        k => return Err(syn::Error::new(kind.span(), format!("unknown kind `{k}`"))),
    };
    Ok(Info {
        name,
        rust,
        shape,
        default,
    })
}

/// An identifier of the derived code itself, apart from the type's field names (`mixed_site`).
fn hyg(s: &str) -> Ident {
    Ident::new(s, proc_macro2::Span::mixed_site())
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
    let pairs = hyg("pairs");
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
                    quote!(#pairs.extend(#rt::opt::<R, _>(#k, #get));)
                } else {
                    quote!(#pairs.push((lean_obj::LString::new(#k), (#get).to_json::<R>()));)
                }
            });
            quote! {
                let mut #pairs = Vec::new();
                #(#pushes)*
                R::mk_obj(#pairs)
            }
        }
        Shape::Inductive { ctors, .. } => {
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
            let arms = ctors.iter().map(|(v, n, _)| {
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
    let (j, jsons, tag) = (hyg("j"), hyg("jsons"), hyg("tag"));
    let rust = &info.rust;
    let rt = quote!(crate::derive);
    let json = quote!(crate::lean::data::json::basic::Json);
    let tyname = lit(&info.name);
    let body = match &info.shape {
        Shape::Structure { fields, mk, .. } => {
            let Some(mk) = mk else {
                return syn::Error::new(proc_macro2::Span::call_site(), "missing #[lean(mk = ..)]")
                    .to_compile_error();
            };
            let lets = fields.iter().map(|f| {
                let v = var(f);
                let ty = &f.ty;
                let key = lit(f.name.trim_end_matches('?'));
                let fname = lit(&f.name);
                quote! {
                    let #v = #rt::field_error(#rt::get_obj_val_as::<R, #ty>(#j, #key), #tyname, #fname)?;
                }
            });
            quote! {
                #(#lets)*
                Ok(#mk)
            }
        }
        Shape::Inductive { ctors, .. } => {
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
                    quote!(let #id = <#ty as #rt::FromJson>::from_json::<R>(&#jsons[#i])?;)
                });
                quote! {
                    #name => {
                        let #jsons = R::parse_ctor_fields(#j, #name, #n, #names)?;
                        #(#lets)*
                        Ok(#mk)
                    }
                }
            });
            quote! {
                match R::get_tag_q(#j) {
                    Some(#tag) => match #tag.as_str() {
                        #(#arms)*
                        _ => Err(lean_obj::LString::new("no inductive constructor matched")),
                    },
                    None => Err(lean_obj::LString::new("no inductive tag found")),
                }
            }
        }
        Shape::Enumeration { ctors } => {
            let arms = ctors.iter().map(|(v, n, _)| {
                let n = lit(n);
                quote!(#n => Ok(#rust::#v),)
            });
            quote! {
                match R::get_tag_q(#j) {
                    Some(#tag) => match #tag.as_str() {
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
            fn from_json<R: #rt::JsonRt>(#j: &#json) -> Result<Self, lean_obj::LString> {
                #[allow(unused_imports)]
                use crate::prelude::*;
                #body
            }
        }
    }
}

/// `deriving Repr` (Lean/Elab/Deriving/Repr.lean): a structure as `{ f := v, .. }` (a type or a
/// proof as `_`), a constructor as its full name applied to its explicit arguments.
fn repr(info: &Info) -> Tokens {
    let (fields, rhs, nn, prec) = (hyg("fields"), hyg("rhs"), hyg("n"), hyg("prec"));
    let rust = &info.rust;
    let rt = quote!(crate::derive);
    let body = match &info.shape {
        Shape::Structure { repr, .. } => {
            let steps = repr.iter().enumerate().map(|(i, (name, get))| {
                let n = lit(name);
                let sep = if i == 0 {
                    quote!()
                } else {
                    quote!(#fields = #rt::app(#rt::app(#fields, #rt::text(",")), <Format as FormatApi>::line());)
                };
                let value = match get {
                    None => quote!(#rt::text("_")),
                    Some(g) => {
                        let indent = (name.chars().count() + 4) as i64;
                        quote!(#rt::group(#rt::nest(#indent, #rt::repr_prec::<R, _>(&self.#g(), 0))))
                    }
                };
                quote! {
                    #sep
                    #fields = #rt::app(#rt::app(#rt::app(#fields, #rt::text(#n)), #rt::text(" := ")), #value);
                }
            });
            quote! {
                let mut #fields = <Format as FormatApi>::nil();
                #(#steps)*
                let _ = #prec;
                #rt::bracket("{ ", #fields, " }")
            }
        }
        Shape::Inductive { repr, .. } => {
            let view = view_of(rust);
            let arms = repr.iter().map(|(full, variant, args)| {
                let full = lit(full);
                let ids: Vec<&Ident> = args.iter().flatten().collect();
                let steps = args.iter().map(|a| {
                    let v = match a {
                        Some(id) => quote!(#rt::repr_prec::<R, _>(&#id, #rt::MAX_PREC)),
                        None => quote!(#rt::text("_")),
                    };
                    quote!(#rhs = #rt::app(#rt::app(#rhs, <Format as FormatApi>::line()), #v);)
                });
                quote! {
                    #view::#variant { #(#ids,)* .. } => {
                        let mut #rhs = #rt::text(#full);
                        #(#steps)*
                        let #nn = if #prec >= #rt::MAX_PREC { 1 } else { 2 };
                        #rt::add_app_paren(#rt::group(#rt::nest(#nn, #rhs)), #prec)
                    }
                }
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
            let arms = ctors.iter().map(|(v, short, full)| {
                let full = lit(full.as_deref().unwrap_or(short));
                quote!(#rust::#v => #full,)
            });
            quote! {
                let #rhs = #rt::text(match self { #(#arms)* });
                let #nn = if #prec >= #rt::MAX_PREC { 1 } else { 2 };
                #rt::add_app_paren(#rt::group(#rt::nest(#nn, #rhs)), #prec)
            }
        }
    };
    quote! {
        impl #rt::Repr for #rust {
            fn repr_prec<R: #rt::ReprRt>(&self, #prec: u64) -> crate::init::data::format::basic::Format {
                #[allow(unused_imports)]
                use crate::prelude::*;
                #[allow(unused_imports)]
                use crate::init::data::format::basic::{Format, FormatApi};
                #body
            }
        }
    }
}

/// The view enum of an inductive `rust` (`<T>View`, next to `T`).
fn view_of(rust: &Path) -> Path {
    let mut view = rust.clone();
    if let Some(s) = view.segments.last_mut() {
        s.ident = format_ident!("{}View", s.ident);
    }
    view
}

/// `deriving Hashable` (Lean/Elab/Deriving/Hashable.lean): `mixHash` from the constructor's
/// index over its fields' hashes, in order.
fn hashable(info: &Info) -> Tokens {
    let h = hyg("h");
    let rust = &info.rust;
    let rt = quote!(crate::derive);
    let body = match &info.shape {
        Shape::Structure { raw, .. } => {
            let steps = raw
                .iter()
                .map(|g| quote!(#h = #rt::mix_hash(#h, #rt::hash(&self.#g()));));
            quote! {
                let mut #h: u64 = 0;
                #(#steps)*
                #h
            }
        }
        Shape::Inductive { ctors, .. } => {
            let view = view_of(rust);
            let arms = ctors.iter().enumerate().map(|(i, c)| {
                let variant = &c.variant;
                let idx = i as u64;
                let ids: Vec<&Ident> = c.args.iter().map(|a| &a.ident).collect();
                quote! {
                    #view::#variant { #(#ids,)* .. } => {
                        let mut #h: u64 = #idx;
                        #(#h = #rt::mix_hash(#h, #rt::hash(&#ids));)*
                        #h
                    }
                }
            });
            quote! {
                match self.view() {
                    #(#arms)*
                    #[allow(unreachable_patterns)]
                    _ => unreachable!(),
                }
            }
        }
        Shape::Enumeration { .. } => quote!(*self as u64),
    };
    quote! {
        impl #rt::Hashable for #rust {
            fn hash(&self) -> u64 {
                #[allow(unused_imports)]
                use crate::prelude::*;
                #body
            }
        }
    }
}

/// `deriving BEq` (Lean/Elab/Deriving/BEq.lean): the same constructor and equal fields.
fn beq(info: &Info) -> Tokens {
    let other = hyg("other");
    let rust = &info.rust;
    let rt = quote!(crate::derive);
    let body = match &info.shape {
        Shape::Structure { raw, .. } => {
            let tests = raw
                .iter()
                .map(|g| quote!(#rt::beq(&self.#g(), &#other.#g())));
            quote!(true #(&& #tests)*)
        }
        Shape::Inductive { ctors, .. } => {
            let view = view_of(rust);
            let arms = ctors.iter().map(|c| {
                let variant = &c.variant;
                let ids: Vec<&Ident> = c.args.iter().map(|a| &a.ident).collect();
                let others: Vec<Ident> = ids.iter().map(|i| hyg(&format!("other_{}", i.to_string().trim_start_matches("r#")))).collect();
                quote! {
                    (#view::#variant { #(#ids,)* .. }, #view::#variant { #(#ids: #others,)* .. }) => {
                        true #(&& #rt::beq(&#ids, &#others))*
                    }
                }
            });
            quote! {
                match (self.view(), #other.view()) {
                    #(#arms)*
                    _ => false,
                }
            }
        }
        Shape::Enumeration { .. } => quote!(*self == *#other),
    };
    quote! {
        impl #rt::BEq for #rust {
            fn beq(&self, #other: &Self) -> bool {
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
/// `deriving Hashable` (Lean/Elab/Deriving/Hashable.lean).
#[proc_macro_derive(Hashable, attributes(lean))]
pub fn derive_hashable(input: TokenStream) -> TokenStream {
    run(input, hashable)
}
/// `deriving Repr` (Lean/Elab/Deriving/Repr.lean).
#[proc_macro_derive(Repr, attributes(lean))]
pub fn derive_repr(input: TokenStream) -> TokenStream {
    run(input, repr)
}
/// `deriving BEq` (Lean/Elab/Deriving/BEq.lean).
#[proc_macro_derive(BEq, attributes(lean))]
pub fn derive_beq(input: TokenStream) -> TokenStream {
    run(input, beq)
}

/// `deriving Inhabited` (Lean/Elab/Deriving/Inhabited.lean): the default value the generator
/// read from the `<inst>.default` definition (`#[lean(default = ..)]`).
fn inhabited(info: &Info) -> Tokens {
    let rust = &info.rust;
    let Some(e) = &info.default else {
        return syn::Error::new(
            proc_macro2::Span::call_site(),
            "missing #[lean(default = ..)]",
        )
        .to_compile_error();
    };
    quote! {
        impl crate::derive::Inhabited for #rust {
            fn default_value() -> Self {
                #[allow(unused_imports)]
                use crate::prelude::*;
                #e
            }
        }
    }
}

/// `deriving Inhabited` (Lean/Elab/Deriving/Inhabited.lean).
#[proc_macro_derive(Inhabited, attributes(lean))]
pub fn derive_inhabited(input: TokenStream) -> TokenStream {
    run(input, inhabited)
}
