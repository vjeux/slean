//! Derive macros for the instances Lean's deriving handlers generate (spec 002 FR17,
//! Lean/Elab/Deriving/*.lean). `cargo xtask abi-gen --safe` puts them on the generated
//! lean-types, with `#[lean(..)]` attributes describing the Lean type; they are never written by
//! hand (but `LakeConfig`, slean-lake's description of a Lake configuration's encoders and
//! decoder, `lake_config.rs`). The derived code follows the handler's: field order, JSON keys, `?` fields, error texts.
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
//! - `LeanConfig` (the descriptor of a configuration type, spec 002 FR20): on structures,
//!   `#[lean(proj = "S.x", of = "x")]` per flattened field (the projection of the structure
//!   declaring it), `#[lean(arg = getter, ty = T)]` per constructor field in order (subobjects
//!   whole) and `#[lean(struct_ctor = "S.mk")]`; `#[lean(config_unsupported)]` on a type Lean's
//!   `EvalTerm`/`EvalExpr` handler rejects; kind `trivial` (with its field's `arg`) for a
//!   structure represented by its only field, a configuration structure.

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
    /// `via = W`: the JSON goes through `W(field)`, a field whose Rust type is shared with
    /// instances of its own (a one-field structure over a scalar: `Lean.Lsp.RpcRef`).
    via: Option<Type>,
    /// `via_opt = W` instead: the field is an option of the boxed scalar, read through `W`.
    via_opt: bool,
    /// `cast = C` instead: the same object read as `C` (see [`Arg::cast`]).
    cast: Option<Type>,
}
/// One constructor argument.
struct Arg {
    ident: Ident,
    ty: Type,
    /// `a: T as C = …`: the JSON reads the value as `C`, the same object typed so its instances
    /// are the ones Lean picks (a `Lean.Lsp.RpcRef` argument of a generic type).
    cast: Option<Type>,
    /// The binder's user name, `None` when macro-scoped.
    user: Option<String>,
}
struct Ctor {
    name: String,
    variant: Ident,
    mk: Expr,
    args: Vec<Arg>,
    /// Its proof fields, after `args` (`proofs = 1`): `Hashable`'s only.
    proofs: usize,
}
/// How a structure field's `Repr` reads it (`reprfield`), when not through its own Rust type.
enum ReprVia {
    /// `cast = C`: its object read as `C`.
    Cast(Type),
    /// `inst = "D"`: through the instance object `D` (`lean_types::derive::repr_via`).
    Inst(String),
    /// `char`: a `Char` stored as its `u32`, shown as `Char.quote` does
    /// (`lean_types::derive::repr_char`).
    Char,
    /// `via = W`: the field (a one-field structure stored as its scalar, `Lake.Hash`) shown as
    /// `W(field)`, whose `Repr` is the structure's.
    Wrap(Type),
}
enum Shape {
    Structure {
        /// `Repr`: each direct field's name, and its getter unless it is a type or a proof.
        repr: Vec<(String, Option<(Ident, Option<ReprVia>)>)>,
        /// `Repr` of an `inductive` of one constructor, which has getters as a structure has: the
        /// constructor's full name and explicit arguments (as [`Shape::Inductive`]'s `repr`).
        repr_ctor: Option<(String, Vec<Option<(Ident, Option<ReprVia>)>>)>,
        fields: Vec<Field>,
        /// The constructor over the fields' variables (`FromJson`).
        mk: Option<Expr>,
        /// The constructor's own fields (subobjects whole), by getter, for `BEq` and `Hashable`.
        raw: Vec<Ident>,
        /// Its proof fields, after `raw` (`#[lean(proofs = 2)]`): `Hashable`'s only.
        proofs: usize,
    },
    Inductive {
        ctors: Vec<Ctor>,
        /// `Repr`: each constructor's full name, variant, and explicit arguments (`None` for a type
        /// or a proof).
        repr: Vec<(String, Ident, Vec<Option<(Ident, Option<ReprVia>)>>)>,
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
    /// `LeanConfig`'s items (spec 002 FR20): projections, direct fields, constructor name.
    config: ConfigItems,
    /// `reads(line)`: a value holds a line of the file being elaborated, or a byte of it.
    reads: Option<Ident>,
}

impl Info {
    /// What a method that takes a value apart says first: Lean's own, compiled, would load the field that has the place, and
    /// Lean code that asks for it is told of by its loads (spec 043 FR30). A type around this one calls it, so it tells, too.
    fn tells(&self) -> Tokens {
        match self.reads.as_ref().map(|r| r.to_string()).as_deref() {
            Some("line") => quote!(lean_obj::reads(lean_obj::Reads::Line);),
            Some(_) => quote!(lean_obj::reads(lean_obj::Reads::Place);),
            None => Tokens::new(),
        }
    }
}

/// The `#[lean(..)]` items only `LeanConfig` reads.
#[derive(Default)]
struct ConfigItems {
    /// `(field, projection function)` per flattened field.
    projs: Vec<(String, String)>,
    /// A structure's constructor fields in order (subobjects whole): getter and type.
    args: Vec<(Ident, Type)>,
    /// A structure's constructor name.
    struct_ctor: Option<String>,
    /// `config_unsupported`: Lean's deriving handler rejects the type (no derived
    /// `EvalTerm`/`EvalExpr`), so its descriptor type is `Unsupported`.
    unsupported: bool,
    /// A trivial structure: the same object as its only field (a configuration structure),
    /// whose descriptor it takes under its own name.
    trivial: bool,
    /// `dflt_arg = <expr>` per constructor field, in order: the field's default (`LeanDefault`).
    dflt_args: Vec<Expr>,
    /// `dflt_set = "f", value = <expr>`: an inherited field's default this structure overrides.
    dflt_sets: Vec<(String, Expr)>,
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
    Proofs(usize),
    Mk(Expr),
    Ctor(Ctor),
    EnumCtor(String, Option<String>),
    ReprField(String, Option<(Ident, Option<ReprVia>)>),
    ReprCtor(String, Option<Ident>, Vec<Option<(Ident, Option<ReprVia>)>>),
    Default(Expr),
    /// `proj = "S.x", of = "x"` (LeanConfig).
    Proj(String, String),
    /// `arg = getter, ty = T` (LeanConfig).
    Arg(Ident, Type),
    /// `struct_ctor = "S.mk"` (LeanConfig).
    StructCtor(String),
    /// `config_unsupported` (LeanConfig).
    ConfigUnsupported,
    /// `dflt_arg = <expr>` (LeanConfig).
    DfltArg(Expr),
    /// `dflt_set = "f", value = <expr>` (LeanConfig).
    DfltSet(String, Expr),
    /// `reads(line)`, `reads(place)`.
    Reads(Ident),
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
        let cast = if input.peek(Token![as]) {
            input.parse::<Token![as]>()?;
            Some(input.parse::<Type>()?)
        } else {
            None
        };
        input.parse::<Token![=]>()?;
        let user = if input.peek(Token![_]) {
            input.parse::<Token![_]>()?;
            None
        } else {
            Some(input.parse::<LitStr>()?.value())
        };
        Ok(Arg {
            ident,
            ty,
            cast,
            user,
        })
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
                let (via, via_opt, cast) = if input.peek(Token![,]) {
                    comma(input)?;
                    let k: Ident = input.parse()?;
                    input.parse::<Token![=]>()?;
                    let w = input.parse::<Type>()?;
                    if k == "cast" {
                        (None, false, Some(w))
                    } else {
                        (Some(w), k == "via_opt", None)
                    }
                } else {
                    (None, false, None)
                };
                Ok(Item::Field(Field {
                    name,
                    get: get.into_iter().collect(),
                    ty,
                    via,
                    via_opt,
                    cast,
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
            "proofs" => {
                key(input, "proofs")?;
                Ok(Item::Proofs(input.parse::<syn::LitInt>()?.base10_parse()?))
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
                let mut f: Ident = input.parse()?;
                let mut proofs = 0;
                if f == "proofs" {
                    input.parse::<Token![=]>()?;
                    proofs = input.parse::<syn::LitInt>()?.base10_parse()?;
                    comma(input)?;
                    f = input.parse()?;
                }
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
                    proofs,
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
                let get: Ident = input.parse()?;
                // `cast = C`: the field's object read as `C` for its `Repr` (a `NameMap` field
                // through `Std.TreeMap`'s); `inst = "D"`: through the instance object `D` (a
                // `def` type's, `Std.Time.Day.instReprOrdinal`).
                let cast = if input.is_empty() {
                    None
                } else {
                    comma(input)?;
                    if input.peek(Ident) && input.fork().parse::<Ident>()? == "char" {
                        key(input, "char")?;
                        Some(ReprVia::Char)
                    } else if input.peek(Ident) && input.fork().parse::<Ident>()? == "via" {
                        key(input, "via")?;
                        Some(ReprVia::Wrap(input.parse()?))
                    } else if input.peek(Ident) && input.fork().parse::<Ident>()? == "inst" {
                        key(input, "inst")?;
                        Some(ReprVia::Inst(input.parse::<LitStr>()?.value()))
                    } else {
                        key(input, "cast")?;
                        Some(ReprVia::Cast(input.parse()?))
                    }
                };
                Ok(Item::ReprField(name, Some((get, cast))))
            }
            "reprctor" => {
                key(input, "reprctor")?;
                let full = input.parse::<LitStr>()?.value();
                comma(input)?;
                // None for an inductive of one constructor, which has getters.
                let variant = if input.fork().parse::<Ident>()? == "variant" {
                    key(input, "variant")?;
                    let variant: Ident = input.parse()?;
                    comma(input)?;
                    Some(variant)
                } else {
                    None
                };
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
                        // `a = "D"`: the argument shown through the instance object `D`;
                        // `a = char`: a `Char` (its `u32`).
                        let id = content.parse::<Ident>()?;
                        let inst = if content.peek(Token![=]) {
                            content.parse::<Token![=]>()?;
                            if content.peek(LitStr) {
                                Some(ReprVia::Inst(content.parse::<LitStr>()?.value()))
                            } else {
                                let c: Ident = content.parse()?;
                                if c != "char" {
                                    return Err(syn::Error::new(
                                        c.span(),
                                        "expected an instance (\"D\") or `char`",
                                    ));
                                }
                                Some(ReprVia::Char)
                            }
                        } else {
                            None
                        };
                        args.push(Some((id, inst)));
                    }
                    if !content.is_empty() {
                        content.parse::<Token![,]>()?;
                    }
                }
                Ok(Item::ReprCtor(full, variant, args))
            }
            "proj" => {
                key(input, "proj")?;
                let proj = input.parse::<LitStr>()?.value();
                comma(input)?;
                key(input, "of")?;
                let of = input.parse::<LitStr>()?.value();
                Ok(Item::Proj(of, proj))
            }
            "arg" => {
                key(input, "arg")?;
                let get: Ident = input.parse()?;
                comma(input)?;
                key(input, "ty")?;
                Ok(Item::Arg(get, input.parse()?))
            }
            "struct_ctor" => {
                key(input, "struct_ctor")?;
                Ok(Item::StructCtor(input.parse::<LitStr>()?.value()))
            }
            "config_unsupported" => {
                let _: Ident = input.parse()?;
                Ok(Item::ConfigUnsupported)
            }
            "dflt_arg" => {
                key(input, "dflt_arg")?;
                Ok(Item::DfltArg(input.parse()?))
            }
            "dflt_set" => {
                key(input, "dflt_set")?;
                let f = input.parse::<LitStr>()?.value();
                comma(input)?;
                key(input, "value")?;
                Ok(Item::DfltSet(f, input.parse()?))
            }
            "reads" => {
                let _: Ident = input.parse()?;
                let content;
                parenthesized!(content in input);
                let what: Ident = content.parse()?;
                if what != "line" && what != "place" {
                    return Err(syn::Error::new(what.span(), "expected `line` or `place`"));
                }
                Ok(Item::Reads(what))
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
    let mut proofs = 0;
    let mut mk = None;
    let mut ctors = Vec::new();
    let mut repr_fields = Vec::new();
    let mut repr_ctors = Vec::new();
    let mut repr_ctor = None;
    let mut default = None;
    let mut config = ConfigItems::default();
    let mut reads = None;
    for a in input.attrs.iter().filter(|a| a.path().is_ident("lean")) {
        match a.parse_args::<Item>()? {
            Item::Type { name, rust, kind } => ty = Some((name, rust, kind)),
            Item::Field(f) => fields.push(f),
            Item::Raw(r) => raw.push(r),
            Item::Proofs(n) => proofs = n,
            Item::Mk(e) => mk = Some(e),
            Item::Ctor(c) => ctors.push(c),
            Item::ReprField(n, g) => repr_fields.push((n, g)),
            Item::ReprCtor(full, Some(v), args) => repr_ctors.push((full, v, args)),
            Item::ReprCtor(full, None, args) => repr_ctor = Some((full, args)),
            Item::Default(e) => default = Some(e),
            Item::Proj(of, proj) => config.projs.push((of, proj)),
            Item::Arg(g, t) => config.args.push((g, t)),
            Item::StructCtor(c) => config.struct_ctor = Some(c),
            Item::ConfigUnsupported => config.unsupported = true,
            Item::DfltArg(e) => config.dflt_args.push(e),
            Item::DfltSet(f, e) => config.dflt_sets.push((f, e)),
            Item::Reads(r) => reads = Some(r),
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
            repr_ctor,
            fields,
            raw,
            proofs,
            mk,
        },
        "inductive" => Shape::Inductive {
            ctors,
            repr: repr_ctors,
        },
        // A trivial structure (represented by its only field), for `LeanConfig` only.
        "trivial" => {
            config.trivial = true;
            Shape::Structure {
                repr: Vec::new(),
                repr_ctor: None,
                fields: Vec::new(),
                raw: Vec::new(),
                proofs: 0,
                mk: None,
            }
        }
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
        config,
        reads,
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
                if let (Some(w), true) = (&f.via, f.via_opt) {
                    return if opt {
                        quote!(#pairs.extend(#rt::opt_via::<R, _, #w>(#k, #get));)
                    } else {
                        quote!(#pairs.push((lean_obj::LString::new(#k), #rt::opt_json_via::<R, _, #w>(#get)));)
                    };
                }
                let get = match (&f.via, &f.cast) {
                    (Some(w), _) => quote!(#w(#get)),
                    (None, Some(c)) => quote!(<#c as lean_obj::Value>::cast_ref(lean_obj::Value::as_obj(#get))),
                    (None, None) => get,
                };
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
            let view = view_of(rust);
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
                        match &a.cast {
                            Some(c) => quote!(<#c as lean_obj::Value>::cast_ref(lean_obj::Value::as_obj(#id)).to_json::<R>()),
                            None => quote!((#id).to_json::<R>()),
                        }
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
    let tells = info.tells();
    let gens = generics(&info.rust, quote!(crate::derive::ToJson));
    quote! {
        impl #gens #rt::ToJson for #rust {
            fn to_json<R: #rt::JsonRt>(&self) -> #json {
                #[allow(unused_imports)]
                use crate::every_api::*;
                #[allow(unused_imports)]
                use #rt::ToJson as _;
                #tells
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
                if let Some(c) = &f.cast {
                    return quote! {
                        let #v: #ty = lean_obj::Value::from_obj(lean_obj::Value::into_obj(#rt::field_error(#rt::get_obj_val_as::<R, #c>(#j, #key), #tyname, #fname)?));
                    };
                }
                match &f.via {
                    Some(w) if f.via_opt => quote! {
                        let #v = #rt::field_error(#rt::get_opt_via::<R, _, #w>(#j, #key), #tyname, #fname)?;
                    },
                    Some(w) => quote! {
                        let #v = #rt::field_error(#rt::get_obj_val_as::<R, #w>(#j, #key), #tyname, #fname)?.0;
                    },
                    None => quote! {
                        let #v = #rt::field_error(#rt::get_obj_val_as::<R, #ty>(#j, #key), #tyname, #fname)?;
                    },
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
                    match &a.cast {
                        Some(c) => quote!(let #id = <#ty as lean_obj::Value>::from_obj(lean_obj::Value::into_obj(<#c as #rt::FromJson>::from_json::<R>(&#jsons[#i])?));),
                        None => quote!(let #id = <#ty as #rt::FromJson>::from_json::<R>(&#jsons[#i])?;),
                    }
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
    let gens = generics(&info.rust, quote!(crate::derive::FromJson));
    quote! {
        impl #gens #rt::FromJson for #rust {
            fn from_json<R: #rt::JsonRt>(#j: &#json) -> Result<Self, lean_obj::LString> {
                #[allow(unused_imports)]
                use crate::every_api::*;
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
    // The constructor `full` applied to its explicit arguments, which their names are bound to.
    let applied = |full: &str, args: &[Option<(Ident, Option<ReprVia>)>]| {
        let full = lit(full);
        let steps = args.iter().map(|a| {
            let v = match a {
                Some((id, None)) => quote!(#rt::repr_prec::<R, _>(&#id, #rt::MAX_PREC)),
                Some((id, Some(ReprVia::Char))) => quote!(#rt::repr_char(#id)),
                Some((id, Some(ReprVia::Inst(d)))) => {
                    let d = repr_inst(d);
                    quote!(#rt::repr_via::<R>(#d, lean_obj::Value::as_obj(#id), #rt::MAX_PREC))
                }
                Some((id, Some(ReprVia::Wrap(w)))) => {
                    quote!(#rt::repr_prec::<R, _>(&#w(#id.clone()), #rt::MAX_PREC))
                }
                Some((_, Some(ReprVia::Cast(_)))) => quote!(#rt::text("_")),
                None => quote!(#rt::text("_")),
            };
            quote!(#rhs = #rt::app(#rt::app(#rhs, <Format as FormatApi>::line()), #v);)
        });
        quote! {
            let mut #rhs = #rt::text(#full);
            #(#steps)*
            let #nn = if #prec >= #rt::MAX_PREC { 1 } else { 2 };
            #rt::add_app_paren(#rt::group(#rt::nest(#nn, #rhs)), #prec)
        }
    };
    let body = match &info.shape {
        Shape::Structure {
            repr_ctor: Some((full, args)),
            ..
        } => {
            let bind = args
                .iter()
                .flatten()
                .map(|(id, _)| quote!(let #id = self.#id();));
            let applied = applied(full, args);
            quote!(#(#bind)* #applied)
        }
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
                    Some((g, via)) => {
                        let indent = (name.chars().count() + 4) as i64;
                        let v = match via {
                            None => quote!(#rt::repr_prec::<R, _>(&self.#g(), 0)),
                            Some(ReprVia::Cast(c)) => quote!(#rt::repr_prec::<R, _>(<#c as lean_obj::Value>::cast_ref(lean_obj::Value::as_obj(self.#g())), 0)),
                            Some(ReprVia::Inst(d)) => {
                                let d = repr_inst(d);
                                quote!(#rt::repr_via::<R>(#d, lean_obj::Value::as_obj(self.#g()), 0))
                            }
                            Some(ReprVia::Char) => quote!(#rt::repr_char(self.#g())),
                            Some(ReprVia::Wrap(w)) => quote!(#rt::repr_prec::<R, _>(&#w(self.#g()), 0)),
                        };
                        quote!(#rt::group(#rt::nest(#indent, #v)))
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
                let ids: Vec<&Ident> = args.iter().flatten().map(|(id, _)| id).collect();
                let applied = applied(full, args);
                quote!(#view::#variant { #(#ids,)* .. } => { #applied })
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
    let tells = info.tells();
    let gens = generics(&info.rust, quote!(crate::derive::Repr));
    quote! {
        impl #gens #rt::Repr for #rust {
            fn repr_prec<R: #rt::ReprRt>(&self, #prec: u64) -> crate::init::data::format::basic::Format {
                #[allow(unused_imports)]
                use crate::every_api::*;
                #[allow(unused_imports)]
                use crate::init::data::format::basic::{Format, FormatApi};
                #tells
                #body
            }
        }
    }
}

/// The instance object `d` (`Std.Time.Day.instReprOrdinal`): its `lean_types::derive::ReprInst`.
fn repr_inst(d: &str) -> Tokens {
    let ident = d.replace(|c: char| !c.is_ascii_alphanumeric() && c != '_', "_");
    let ident = Ident::new(&ident, proc_macro2::Span::call_site());
    quote!(crate::derive::ReprInst::#ident)
}

/// The view enum of an inductive `rust` (`<T>View`, next to `T`).
fn view_of(rust: &Path) -> Path {
    let mut view = rust.clone();
    if let Some(s) = view.segments.last_mut() {
        s.ident = format_ident!("{}View", s.ident);
        // A generic type's view in a pattern: its arguments are inferred.
        s.arguments = syn::PathArguments::None;
    }
    view
}

/// A generic type's (`rust = crate::…::TaggedText<T0>`) impl parameters: each `T<n>` argument,
/// bounded by the derived class, as Lean's deriving handlers ask an instance of the class for
/// every type parameter.
fn generics(rust: &Path, bound: Tokens) -> Tokens {
    let Some(syn::PathArguments::AngleBracketed(a)) = rust.segments.last().map(|s| &s.arguments)
    else {
        return quote!();
    };
    let ps: Vec<&Ident> = a
        .args
        .iter()
        .filter_map(|g| match g {
            syn::GenericArgument::Type(Type::Path(p)) => p.path.get_ident(),
            _ => None,
        })
        .collect();
    if ps.is_empty() {
        return quote!();
    }
    quote!(<#(#ps: #bound + lean_obj::Value),*>)
}

/// `deriving Hashable` (Lean/Elab/Deriving/Hashable.lean): `mixHash` from the constructor's
/// index over its fields' hashes, in order. A proof is a field too, whose hash is 0 (`instance :
/// Hashable p`, Init/Data/Hashable.lean); types' proofs come after their other fields.
fn hashable(info: &Info) -> Tokens {
    let h = hyg("h");
    let rust = &info.rust;
    let rt = quote!(crate::derive);
    let body = match &info.shape {
        Shape::Structure { raw, proofs, .. } => {
            let steps = raw
                .iter()
                .map(|g| quote!(#h = #rt::mix_hash(#h, #rt::hash(&self.#g()));));
            let proofs = (0..*proofs).map(|_| quote!(#h = #rt::mix_hash(#h, 0);));
            quote! {
                let mut #h: u64 = 0;
                #(#steps)*
                #(#proofs)*
                #h
            }
        }
        Shape::Inductive { ctors, .. } => {
            let view = view_of(rust);
            let arms = ctors.iter().enumerate().map(|(i, c)| {
                let variant = &c.variant;
                let idx = i as u64;
                let ids: Vec<&Ident> = c.args.iter().map(|a| &a.ident).collect();
                let proofs = (0..c.proofs).map(|_| quote!(#h = #rt::mix_hash(#h, 0);));
                quote! {
                    #view::#variant { #(#ids,)* .. } => {
                        let mut #h: u64 = #idx;
                        #(#h = #rt::mix_hash(#h, #rt::hash(&#ids));)*
                        #(#proofs)*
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
    let tells = info.tells();
    let gens = generics(&info.rust, quote!(crate::derive::Hashable));
    quote! {
        impl #gens #rt::Hashable for #rust {
            fn hash(&self) -> u64 {
                #[allow(unused_imports)]
                use crate::every_api::*;
                #tells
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
    let tells = info.tells();
    let gens = generics(&info.rust, quote!(crate::derive::BEq));
    quote! {
        impl #gens #rt::BEq for #rust {
            fn beq(&self, #other: &Self) -> bool {
                #[allow(unused_imports)]
                use crate::every_api::*;
                #tells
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
pub fn derive_to_json(input: TokenStream) -> TokenStream {
    run(input, to_json)
}
/// `deriving FromJson` (Lean/Elab/Deriving/FromToJson.lean, `mkFromJsonBody`).
pub fn derive_from_json(input: TokenStream) -> TokenStream {
    run(input, from_json)
}
/// `deriving Hashable` (Lean/Elab/Deriving/Hashable.lean).
pub fn derive_hashable(input: TokenStream) -> TokenStream {
    run(input, hashable)
}
/// `deriving Repr` (Lean/Elab/Deriving/Repr.lean).
pub fn derive_repr(input: TokenStream) -> TokenStream {
    run(input, repr)
}
/// `deriving BEq` (Lean/Elab/Deriving/BEq.lean).
pub fn derive_beq(input: TokenStream) -> TokenStream {
    run(input, beq)
}

mod lake_config;

/// spec 016: a Lake configuration's `mkDeclFields`, `toToml` and `decodeToml`
/// (`lake_config.rs`).
pub fn derive_lake_config(input: TokenStream) -> TokenStream {
    let input = syn::parse_macro_input!(input as DeriveInput);
    lake_config::lake_config(&input)
        .unwrap_or_else(|e| e.to_compile_error())
        .into()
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
                use crate::every_api::*;
                #e
            }
        }
    }
}

/// `deriving Inhabited` (Lean/Elab/Deriving/Inhabited.lean).
pub fn derive_inhabited(input: TokenStream) -> TokenStream {
    run(input, inhabited)
}

// ----- LeanConfig (spec 002 FR20): configuration structure descriptors -----

/// The `with_` setter of a getter (`r#type` gives `with_type`).
fn with_setter(g: &Ident) -> Ident {
    let s = g.to_string();
    format_ident!("with_{}", s.strip_prefix("r#").unwrap_or(&s))
}

/// The path of a view's API trait: its type path with `Api` appended to the last segment.
fn api_path(rust: &Path) -> Path {
    let mut p = rust.clone();
    if let Some(last) = p.segments.last_mut() {
        last.ident = format_ident!("{}Api", last.ident);
    }
    p
}

/// `|o, v| { config with field := v }` through the field's getter path.
/// `|o| config.field` through the field's getter path, as an object.
fn config_getter(rust: &Path, f: &Field) -> Tokens {
    let rt = quote!(crate::derive_config);
    let o = hyg("o");
    let get = access(quote!(<#rust as lean_obj::Value>::cast_ref(#o)), f);
    quote! {
        |#o: &lean_obj::Obj| -> lean_obj::Obj {
            #[allow(unused_imports)]
            use crate::every_api::*;
            #rt::IntoConfigValue::into_config_value(#get)
        }
    }
}

fn config_setter(rust: &Path, f: &Field) -> Tokens {
    let rt = quote!(crate::derive_config);
    let ty = &f.ty;
    let n = f.get.len();
    let vars: Vec<Ident> = (0..n).map(|i| hyg(&format!("s{i}"))).collect();
    let (o, v) = (hyg("o"), hyg("v"));
    // s0 = the structure; s(i+1) = s(i).get[i]() for the parents on the way.
    let mut lets = Vec::new();
    for i in 0..n - 1 {
        let (a, b, g) = (&vars[i], &vars[i + 1], &f.get[i]);
        lets.push(quote!(let #b = #a.#g().clone();));
    }
    let last = &vars[n - 1];
    let lg = with_setter(&f.get[n - 1]);
    let mut back = quote!(#last.#lg(<#ty as #rt::FromConfigValue>::from_config_value(#v)));
    for i in (0..n - 1).rev() {
        let (a, g) = (&vars[i], with_setter(&f.get[i]));
        back = quote!(#a.#g(#back));
    }
    let s0 = &vars[0];
    quote! {
        |#o: lean_obj::Obj, #v: lean_obj::Obj| -> lean_obj::Obj {
            #[allow(unused_imports)]
            use crate::every_api::*;
            let #s0 = <#rust as lean_obj::Value>::from_obj(#o);
            #(#lets)*
            lean_obj::Value::into_obj(#back)
        }
    }
}

fn lean_config(info: &Info) -> Tokens {
    let rt = quote!(crate::derive_config);
    let rust = &info.rust;
    if info.config.trivial {
        return lean_config_trivial(info);
    }
    if info.config.unsupported {
        // No derived `EvalTerm`/`EvalExpr`: the type is `Unsupported`, and an enumeration still
        // converts as a field value.
        let conv = if matches!(info.shape, Shape::Enumeration { .. }) {
            quote! {
                impl #rt::FromConfigValue for #rust {
                    fn from_config_value(v: lean_obj::Obj) -> Self {
                        #rt::unbox_scalar(v)
                    }
                }
                impl #rt::IntoConfigValue for #rust {
                    fn into_config_value(self) -> lean_obj::Obj {
                        #rt::box_scalar(self)
                    }
                }
            }
        } else {
            quote!()
        };
        return quote! {
            #conv
            impl #rt::LeanConfigTy for #rust {
                const TY: #rt::ConfigTy = #rt::ConfigTy::Unsupported;
            }
        };
    }
    let name = lit(&info.name);
    let vs = hyg("vs");
    let it = hyg("it");
    let mut extra = quote!();
    let (ctors, structure, desc) = match &info.shape {
        Shape::Structure { fields, .. } => {
            let fs: Vec<Tokens> = fields
                .iter()
                .map(|f| {
                    let fname = lit(&f.name);
                    let proj = info
                        .config
                        .projs
                        .iter()
                        .find(|(of, _)| *of == f.name)
                        .map(|(_, p)| p.clone())
                        .unwrap_or_else(|| format!("{}.{}", info.name, f.name));
                    let proj = lit(&proj);
                    let ty = &f.ty;
                    let set = config_setter(rust, f);
                    let get = config_getter(rust, f);
                    quote! {
                        #rt::ConfigField {
                            name: #fname,
                            proj: ::slean_base::name!(#proj),
                            ty: <#ty as #rt::LeanConfigTy>::TY,
                            get: #get,
                            set: #set,
                        }
                    }
                })
                .collect();
            let api = api_path(rust);
            let arg_tys = info
                .config
                .args
                .iter()
                .map(|(_, t)| quote!(<#t as #rt::LeanConfigTy>::TY));
            let mk_args = info.config.args.iter().map(|(_, t)| {
                quote!(<#t as #rt::FromConfigValue>::from_config_value(#it.next().expect("a field")))
            });
            let ctor = lit(&info
                .config
                .struct_ctor
                .clone()
                .unwrap_or_else(|| format!("{}.mk", info.name)));
            let ctors = quote! {
                &[#rt::ConfigCtor {
                    name: ::slean_base::name!(#ctor),
                    fields: &[#(#arg_tys),*],
                    mk: |#vs: Vec<lean_obj::Obj>| -> lean_obj::Obj {
                        #[allow(unused_imports)]
                        use crate::every_api::*;
                        #[allow(unused_mut, unused_variables)]
                        let mut #it = #vs.into_iter();
                        lean_obj::Value::into_obj(<#rust as #api>::mk(#(#mk_args),*))
                    },
                }]
            };
            let desc = quote! {
                impl #rt::LeanConfig for #rust {
                    fn config_desc() -> &'static #rt::ConfigDesc {
                        static DESC: #rt::ConfigDesc = #rt::ConfigDesc {
                            name: ::slean_base::name!(#name),
                            fields: &[#(#fs),*],
                        };
                        &DESC
                    }
                }
            };
            (
                ctors,
                quote!(Some(<#rust as #rt::LeanConfig>::config_desc)),
                desc,
            )
        }
        Shape::Enumeration { ctors } => {
            extra = quote! {
                impl #rt::FromConfigValue for #rust {
                    fn from_config_value(v: lean_obj::Obj) -> Self {
                        #rt::unbox_scalar(v)
                    }
                }
                impl #rt::IntoConfigValue for #rust {
                    fn into_config_value(self) -> lean_obj::Obj {
                        #rt::box_scalar(self)
                    }
                }
            };
            let cs = ctors.iter().map(|(variant, short, _)| {
                let full = lit(&format!("{}.{}", info.name, short));
                quote! {
                    #rt::ConfigCtor {
                        name: ::slean_base::name!(#full),
                        fields: &[],
                        mk: |_: Vec<lean_obj::Obj>| -> lean_obj::Obj {
                            #rt::box_scalar(#rust::#variant)
                        },
                    }
                }
            });
            (quote!(&[#(#cs),*]), quote!(None), quote!())
        }
        Shape::Inductive { ctors, .. } => {
            let cs = ctors.iter().map(|c| {
                let full = lit(&format!("{}.{}", info.name, c.name));
                let tys = c.args.iter().map(|a| {
                    let t = &a.ty;
                    quote!(<#t as #rt::LeanConfigTy>::TY)
                });
                let binds = c.args.iter().map(|a| {
                    let (id, t) = (&a.ident, &a.ty);
                    quote! {
                        let #id = <#t as #rt::FromConfigValue>::from_config_value(
                            #it.next().expect("a field"),
                        );
                    }
                });
                let mk = &c.mk;
                quote! {
                    #rt::ConfigCtor {
                        name: ::slean_base::name!(#full),
                        fields: &[#(#tys),*],
                        mk: |#vs: Vec<lean_obj::Obj>| -> lean_obj::Obj {
                            #[allow(unused_imports)]
                            use crate::every_api::*;
                            #[allow(unused_mut, unused_variables)]
                            let mut #it = #vs.into_iter();
                            #(#binds)*
                            lean_obj::Value::into_obj(#mk)
                        },
                    }
                }
            });
            (quote!(&[#(#cs),*]), quote!(None), quote!())
        }
    };
    let dflt = lean_default(info);
    quote! {
        #desc
        #extra
        #dflt
        impl #rt::LeanConfigTy for #rust {
            const TY: #rt::ConfigTy = #rt::ConfigTy::Ind({
                fn ind() -> &'static #rt::ConfigInd {
                    static IND: #rt::ConfigInd = #rt::ConfigInd {
                        name: ::slean_base::name!(#name),
                        ctors: #ctors,
                        structure: #structure,
                    };
                    &IND
                }
                ind
            });
        }
    }
}

/// `LeanConfig` (spec 002 FR20): the descriptor the shared configuration elaborator reads for a
/// configuration structure or one of its field types (`crate::derive_config`).
pub fn derive_lean_config(input: TokenStream) -> TokenStream {
    run(input, lean_config)
}

/// `LeanConfig` for a trivial structure: the same object as its only field, a configuration
/// structure, so its descriptor is that structure's fields under the trivial structure's name,
/// and its constructor is the identity.
fn lean_config_trivial(info: &Info) -> Tokens {
    let rt = quote!(crate::derive_config);
    let rust = &info.rust;
    let name = lit(&info.name);
    let dflt = lean_default(info);
    let Some((_, pty)) = info.config.args.first() else {
        return syn::Error::new(
            proc_macro2::Span::call_site(),
            "a trivial structure needs its field's `arg`",
        )
        .to_compile_error();
    };
    let ctor = lit(&info
        .config
        .struct_ctor
        .clone()
        .unwrap_or_else(|| format!("{}.mk", info.name)));
    let vs = hyg("vs");
    quote! {
        #dflt
        impl #rt::LeanConfig for #rust {
            fn config_desc() -> &'static #rt::ConfigDesc {
                static DESC: #rt::OnceLock<#rt::ConfigDesc> = #rt::OnceLock::new();
                DESC.get_or_init(|| #rt::ConfigDesc {
                    name: ::slean_base::name!(#name),
                    fields: <#pty as #rt::LeanConfig>::config_desc().fields,
                })
            }
        }
        impl #rt::LeanConfigTy for #rust {
            const TY: #rt::ConfigTy = #rt::ConfigTy::Ind({
                fn ind() -> &'static #rt::ConfigInd {
                    static IND: #rt::ConfigInd = #rt::ConfigInd {
                        name: ::slean_base::name!(#name),
                        ctors: &[#rt::ConfigCtor {
                            name: ::slean_base::name!(#ctor),
                            fields: &[<#pty as #rt::LeanConfigTy>::TY],
                            mk: |#vs: Vec<lean_obj::Obj>| -> lean_obj::Obj {
                                #vs.into_iter().next().expect("one field")
                            },
                        }],
                        structure: Some(<#rust as #rt::LeanConfig>::config_desc),
                    };
                    &IND
                }
                ind
            });
        }
    }
}

/// `LeanDefault` from the `dflt_arg` and `dflt_set` items: the constructor over the fields'
/// defaults, then the overridden inherited fields set through the descriptor (nothing when the
/// structure has no such items).
fn lean_default(info: &Info) -> Tokens {
    if info.config.dflt_args.is_empty() {
        return quote!();
    }
    let rt = quote!(crate::derive_config);
    let rust = &info.rust;
    let api = api_path(rust);
    let args = &info.config.dflt_args;
    let sets = info.config.dflt_sets.iter().map(|(f, v)| {
        let f = lit(f);
        quote! {
            o = #rt::set_named(
                <#rust as #rt::LeanConfig>::config_desc(),
                o,
                #f,
                #rt::IntoConfigValue::into_config_value(#v),
            );
        }
    });
    quote! {
        impl #rt::LeanDefault for #rust {
            fn lean_default() -> Self {
                #[allow(unused_imports)]
                use crate::every_api::*;
                #[allow(unused_mut)]
                let mut o = lean_obj::Value::into_obj(<#rust as #api>::mk(#(#args),*));
                #(#sets)*
                <#rust as lean_obj::Value>::from_obj(o)
            }
        }
    }
}

/// `deriving DecidableEq` (Lean/Elab/Deriving/DecEq.lean): the same constructor, and each field
/// pair decided equal.
fn dec_eq(info: &Info) -> Tokens {
    let other = hyg("other");
    let rust = &info.rust;
    let rt = quote!(crate::derive);
    let body = match &info.shape {
        Shape::Structure { raw, .. } => {
            let tests = raw
                .iter()
                .map(|g| quote!(#rt::dec_eq(&self.#g(), &#other.#g())));
            quote!(true #(&& #tests)*)
        }
        Shape::Inductive { ctors, .. } => {
            let view = view_of(rust);
            let arms = ctors.iter().map(|c| {
                let variant = &c.variant;
                let ids: Vec<&Ident> = c.args.iter().map(|a| &a.ident).collect();
                let others: Vec<Ident> = ids
                    .iter()
                    .map(|i| hyg(&format!("other_{}", i.to_string().trim_start_matches("r#"))))
                    .collect();
                quote! {
                    (#view::#variant { #(#ids,)* .. }, #view::#variant { #(#ids: #others,)* .. }) => {
                        true #(&& #rt::dec_eq(&#ids, &#others))*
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
    let tells = info.tells();
    let gens = generics(&info.rust, quote!(crate::derive::DecEq));
    quote! {
        impl #gens #rt::DecEq for #rust {
            fn dec_eq(&self, #other: &Self) -> bool {
                #[allow(unused_imports)]
                use crate::every_api::*;
                #tells
                #body
            }
        }
    }
}

/// `deriving DecidableEq` (Lean/Elab/Deriving/DecEq.lean).
pub fn derive_dec_eq(input: TokenStream) -> TokenStream {
    run(input, dec_eq)
}

/// `deriving Ord` (Lean/Elab/Deriving/Ord.lean): constructors in declaration order, then the
/// fields of the same constructor lexicographically (`Ordering.then`).
fn ord(info: &Info) -> Tokens {
    let (other, o) = (hyg("other"), hyg("o"));
    let rust = &info.rust;
    let rt = quote!(crate::derive);
    let eq = quote!(::core::cmp::Ordering::Equal);
    let body = match &info.shape {
        Shape::Structure { raw, .. } => {
            let steps = raw.iter().map(|g| {
                quote! {
                    if #o == #eq {
                        #o = #rt::ord(&self.#g(), &#other.#g());
                    }
                }
            });
            quote! {
                let mut #o = #eq;
                #(#steps)*
                #o
            }
        }
        Shape::Inductive { ctors, .. } => {
            let view = view_of(rust);
            let arms = ctors.iter().map(|c| {
                let variant = &c.variant;
                let ids: Vec<&Ident> = c.args.iter().map(|a| &a.ident).collect();
                let others: Vec<Ident> = ids
                    .iter()
                    .map(|i| hyg(&format!("other_{}", i.to_string().trim_start_matches("r#"))))
                    .collect();
                quote! {
                    (#view::#variant { #(#ids,)* .. }, #view::#variant { #(#ids: #others,)* .. }) => {
                        let mut #o = #eq;
                        #(
                            if #o == #eq {
                                #o = #rt::ord(&#ids, &#others);
                            }
                        )*
                        #o
                    }
                }
            });
            let idx = hyg("idx");
            let idx_arms = ctors.iter().enumerate().map(|(i, c)| {
                let variant = &c.variant;
                quote!(#view::#variant { .. } => #i,)
            });
            quote! {
                let #idx = |v: &_| -> usize {
                    match v {
                        #(#idx_arms)*
                        #[allow(unreachable_patterns)]
                        _ => usize::MAX,
                    }
                };
                match (self.view(), #other.view()) {
                    #(#arms)*
                    (a, b) => #idx(&a).cmp(&#idx(&b)),
                }
            }
        }
        Shape::Enumeration { .. } => quote!((*self as u8).cmp(&(*#other as u8))),
    };
    let tells = info.tells();
    let gens = generics(&info.rust, quote!(crate::derive::LeanOrd));
    quote! {
        impl #gens #rt::LeanOrd for #rust {
            fn ord(&self, #other: &Self) -> ::core::cmp::Ordering {
                #[allow(unused_imports)]
                use crate::every_api::*;
                #tells
                #body
            }
        }
    }
}

/// `deriving Ord` (Lean/Elab/Deriving/Ord.lean).
pub fn derive_ord(input: TokenStream) -> TokenStream {
    run(input, ord)
}

mod rpc_encodable;
/// `deriving RpcEncodable` (Lean/Server/Rpc/Deriving.lean).
pub fn derive_rpc_encodable(input: TokenStream) -> TokenStream {
    run(input, rpc_encodable::rpc_encodable)
}

mod to_expr;
/// `deriving ToExpr` (Lean/Elab/Deriving/ToExpr.lean).
pub fn derive_to_expr(input: TokenStream) -> TokenStream {
    run(input, to_expr::to_expr)
}
