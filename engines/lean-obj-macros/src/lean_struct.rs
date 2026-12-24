//! spec 016 (DEC-7): `#[lean_struct("Lean.Name")]`, a Lean structure written as an ordinary
//! Rust `struct`. The macro computes Lean's layout of the constructor from the fields' types
//! (lean-layout: object fields first, then `USize` fields, then scalars by size) and emits what
//! the generated views had: the borrowed view `<N>View`, the `lean_obj::Kind` of `kinds::<N>`, the
//! handle `pub type N = lean_obj::Lean<kinds::N>`, and `<N>Api` with the constructor `mk`, a getter
//! per field, `with_<field>` per field and `update_<field>` per object field.
//!
//! ```ignore
//! #[lean_struct("Lean.BaseMessage")]
//! #[derive(LeanToJson, LeanFromJson)]
//! pub struct BaseMessage<T0> {
//!     pub file_name: LString,               // `fileName`, object field 0
//!     ...
//!     pub keep_full_range: bool,            // a `Bool`: one scalar byte
//!     #[lean(scalar = u8)]
//!     pub severity: MessageSeverity,        // an enumeration stored as its `u8` index
//!     #[lean("result?")]
//!     pub result_q: Option<Boxed<TraceResult>>,
//! }
//! ```
//!
//! A field's type gives its place: `bool` and `u8`/`i8` one scalar byte, `u16`/`i16` two,
//! `u32`/`i32`/`f32` four, `u64`/`i64`/`f64` eight, `usize`/`isize` a `USize` slot, and anything
//! else an object field. An enumeration (a `#[lean_enum]` of nullary constructors) is a scalar
//! too, which a type alone does not tell: its field says `#[lean(scalar = u8)]` (`u16`, `u32`).
//! A field's Lean name is its Rust name in lower camel case unless `#[lean("name")]` says
//! otherwise. Struct options: `ctor = "Lean.Name.mk"` (the default), `view = V`, `api = A`, and
//! `trivial` for a structure Lean represents by its only field (spec 016: the generated
//! views' "represented by its field"). The kind marker `kinds::<N>` stays the module's own.

use proc_macro2::{Span, TokenStream as Tokens};
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::{Attribute, Fields, Ident, ItemStruct, LitStr, Token, Type};

/// The scalar read and written as an `acc` of lean-obj's `Ctor`/`CtorMut`/`CtorInit`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Scalar {
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
}

impl Scalar {
    pub(crate) fn size(self) -> u8 {
        match self {
            Scalar::U8 => 1,
            Scalar::U16 => 2,
            Scalar::U32 | Scalar::F32 => 4,
            Scalar::U64 | Scalar::F64 => 8,
        }
    }
    pub(crate) fn acc(self) -> Ident {
        Ident::new(
            match self {
                Scalar::U8 => "u8",
                Scalar::U16 => "u16",
                Scalar::U32 => "u32",
                Scalar::U64 => "u64",
                Scalar::F32 => "f32",
                Scalar::F64 => "f64",
            },
            Span::call_site(),
        )
    }
    fn of_ident(s: &str) -> Option<Scalar> {
        Some(match s {
            "u8" => Scalar::U8,
            "u16" => Scalar::U16,
            "u32" => Scalar::U32,
            "u64" => Scalar::U64,
            "f32" => Scalar::F32,
            "f64" => Scalar::F64,
            _ => return None,
        })
    }
}

/// How a field's value is stored, from its type (and `#[lean(scalar = R)]`).
#[derive(Clone, Debug)]
pub(crate) enum Store {
    Object,
    /// A `Bool`, as one byte.
    Bool,
    /// A Rust scalar of the accessor's type; `cast` when the field's type differs from it in
    /// signedness (`i8` through `u8`).
    Prim {
        acc: Scalar,
        cast: bool,
    },
    /// An enumeration stored as its index of type `R` (`from_repr`, `as R`).
    Enum(Scalar),
    /// A `USize` slot; `cast` for an `isize`.
    USize {
        cast: bool,
    },
}

impl Store {
    pub(crate) fn kind(&self) -> lean_abi::layout::FieldKind {
        use lean_abi::layout::FieldKind;
        match self {
            Store::Object => FieldKind::Object,
            Store::Bool => FieldKind::Scalar(1),
            Store::Prim { acc, .. } | Store::Enum(acc) => FieldKind::Scalar(acc.size()),
            Store::USize { .. } => FieldKind::USize,
        }
    }
}

/// One stored field of a constructor.
#[derive(Clone)]
pub(crate) struct Field {
    pub(crate) ident: Ident,
    /// The Lean field (or binder) name.
    pub(crate) lean: String,
    /// Whether the Lean name was given (`#[lean("..")]`) rather than derived from the Rust name.
    pub(crate) lean_given: bool,
    /// `#[lean(char)]`: a `Char` (its `u32`).
    pub(crate) char: bool,
    pub(crate) ty: Type,
    pub(crate) store: Store,
    pub(crate) place: lean_abi::layout::Place,
    pub(crate) docs: Vec<Attribute>,
}

/// The items of a field's `#[lean(..)]`: a Lean name, `scalar = R` and/or `char` (a `Char`
/// stored as its `u32`, whose `Repr` is `Char.quote`'s).
#[derive(Default)]
pub(crate) struct FieldOpts {
    pub(crate) lean: Option<String>,
    pub(crate) scalar: Option<Scalar>,
    pub(crate) char: bool,
}

impl Parse for FieldOpts {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut o = FieldOpts::default();
        while !input.is_empty() {
            if input.peek(LitStr) {
                o.lean = Some(input.parse::<LitStr>()?.value());
            } else {
                let k: Ident = input.parse()?;
                if k == "char" {
                    o.char = true;
                    if !input.is_empty() {
                        input.parse::<Token![,]>()?;
                    }
                    continue;
                }
                if k != "scalar" {
                    return Err(syn::Error::new(
                        k.span(),
                        "expected a Lean name (\"name\"), `scalar = u8|u16|u32|u64` or `char`",
                    ));
                }
                input.parse::<Token![=]>()?;
                let r: Ident = input.parse()?;
                o.scalar = Some(
                    Scalar::of_ident(&r.to_string())
                        .filter(|s| {
                            matches!(s, Scalar::U8 | Scalar::U16 | Scalar::U32 | Scalar::U64)
                        })
                        .ok_or_else(|| {
                            syn::Error::new(
                                r.span(),
                                "an enumeration is stored as `u8`, `u16`, `u32` or `u64`",
                            )
                        })?,
                );
            }
            if !input.is_empty() {
                input.parse::<Token![,]>()?;
            }
        }
        Ok(o)
    }
}

/// The field's `#[lean(..)]` options (removed from `attrs`) and its doc comments.
pub(crate) fn take_field_opts(
    attrs: &mut Vec<Attribute>,
) -> syn::Result<(FieldOpts, Vec<Attribute>)> {
    let mut opts = FieldOpts::default();
    let mut docs = Vec::new();
    let mut rest = Vec::new();
    for a in attrs.drain(..) {
        if a.path().is_ident("lean") {
            let o: FieldOpts = a.parse_args()?;
            opts.lean = o.lean.or(opts.lean);
            opts.scalar = o.scalar.or(opts.scalar);
            opts.char |= o.char;
        } else if a.path().is_ident("doc") {
            docs.push(a);
        } else {
            rest.push(a);
        }
    }
    if let Some(a) = rest.first() {
        return Err(syn::Error::new_spanned(
            a,
            "a Lean field takes only `#[lean(..)]` and doc comments",
        ));
    }
    Ok((opts, docs))
}

/// The store of a field of type `ty` with options `opts`.
pub(crate) fn store_of(ty: &Type, opts: &FieldOpts) -> Store {
    if let Some(s) = opts.scalar {
        return Store::Enum(s);
    }
    let Type::Path(p) = ty else {
        return Store::Object;
    };
    let Some(id) = p.path.get_ident() else {
        return Store::Object;
    };
    match id.to_string().as_str() {
        "bool" => Store::Bool,
        "u8" => Store::Prim {
            acc: Scalar::U8,
            cast: false,
        },
        "i8" => Store::Prim {
            acc: Scalar::U8,
            cast: true,
        },
        "u16" => Store::Prim {
            acc: Scalar::U16,
            cast: false,
        },
        "i16" => Store::Prim {
            acc: Scalar::U16,
            cast: true,
        },
        "u32" => Store::Prim {
            acc: Scalar::U32,
            cast: false,
        },
        "i32" => Store::Prim {
            acc: Scalar::U32,
            cast: true,
        },
        "u64" => Store::Prim {
            acc: Scalar::U64,
            cast: false,
        },
        "i64" => Store::Prim {
            acc: Scalar::U64,
            cast: true,
        },
        "f32" => Store::Prim {
            acc: Scalar::F32,
            cast: false,
        },
        "f64" => Store::Prim {
            acc: Scalar::F64,
            cast: false,
        },
        "usize" => Store::USize { cast: false },
        "isize" => Store::USize { cast: true },
        _ => Store::Object,
    }
}

/// The full name of constructor `short` of type `lean`: `Lean.Name.mk`, the macro scopes of a
/// hygienic type name kept last (`T.mk._@.M._hyg.1` for `T._@.M._hyg.1`, as `Name.mkStr` puts them).
pub(crate) fn ctor_full(lean: &str, short: &str) -> String {
    match lean.split_once("._@.") {
        Some((base, scopes)) => format!("{base}.{short}._@.{scopes}"),
        None => format!("{lean}.{short}"),
    }
}

/// `file_name` → `fileName`: the Lean name of a Rust field written without `#[lean("..")]`.
pub(crate) fn lower_camel(rust: &str) -> String {
    let rust = rust.strip_prefix("r#").unwrap_or(rust);
    let mut out = String::new();
    let mut up = false;
    for (i, c) in rust.chars().enumerate() {
        if c == '_' && i > 0 {
            up = true;
        } else if up {
            out.extend(c.to_uppercase());
            up = false;
        } else {
            out.push(c);
        }
    }
    out
}

/// An identifier without its `r#`, for names built from it (`with_type` of `r#type`).
pub(crate) fn unraw(id: &Ident) -> String {
    let s = id.to_string();
    s.strip_prefix("r#").map(str::to_string).unwrap_or(s)
}

/// The fields of a constructor with their places (lean-layout), and its shape.
pub(crate) fn lay_out(
    raw: Vec<(Ident, Type, Vec<Attribute>)>,
    span: Span,
) -> syn::Result<(Vec<Field>, lean_abi::layout::Layout)> {
    let mut fields = Vec::new();
    for (ident, ty, mut attrs) in raw {
        let (opts, docs) = take_field_opts(&mut attrs)?;
        let store = store_of(&ty, &opts);
        let lean_given = opts.lean.is_some();
        let char = opts.char;
        let lean = opts.lean.unwrap_or_else(|| lower_camel(&ident.to_string()));
        fields.push(Field {
            ident,
            lean,
            lean_given,
            char,
            ty,
            store,
            place: lean_abi::layout::Place::Object(0),
            docs,
        });
    }
    let kinds: Vec<_> = fields.iter().map(|f| f.store.kind()).collect();
    let layout = lean_abi::layout::layout(&kinds).map_err(|e| syn::Error::new(span, e))?;
    for (f, p) in fields.iter_mut().zip(&layout.places) {
        f.place = *p;
    }
    Ok((fields, layout))
}

/// The type of a field in a view: objects borrowed for `'a`, scalars by value.
pub(crate) fn view_ty(f: &Field) -> Tokens {
    let t = &f.ty;
    match f.store {
        Store::Object => quote!(&'a #t),
        _ => quote!(#t),
    }
}

/// The type a getter returns: objects borrowed from the handle, scalars by value.
pub(crate) fn ret_ty(f: &Field) -> Tokens {
    let t = &f.ty;
    match f.store {
        Store::Object => quote!(&#t),
        _ => quote!(#t),
    }
}

/// Reading the field from the checked constructor `c` (`lean_obj::Ctor`).
pub(crate) fn read(f: &Field, c: &Ident) -> Tokens {
    use lean_abi::layout::Place;
    let t = &f.ty;
    match (&f.store, f.place) {
        (Store::Object, Place::Object(i)) => {
            quote!(<#t as ::lean_obj::Value>::cast_ref(#c.field(#i)))
        }
        (Store::Bool, Place::Scalar { offset, .. }) => quote!(#c.u8(#offset) != 0),
        (Store::Prim { acc, cast }, Place::Scalar { offset, .. }) => {
            let acc = acc.acc();
            if *cast {
                quote!(#c.#acc(#offset) as #t)
            } else {
                quote!(#c.#acc(#offset))
            }
        }
        (Store::Enum(acc), Place::Scalar { offset, .. }) => {
            let acc = acc.acc();
            quote!(<#t>::from_repr(#c.#acc(#offset)))
        }
        (Store::USize { cast }, Place::USize { index, .. }) => {
            if *cast {
                quote!(#c.usize(#index) as isize)
            } else {
                quote!(#c.usize(#index))
            }
        }
        _ => unreachable!("a field's place follows its store"),
    }
}

/// spec 003 FR27: the constructor `o` with the states in its fields filled
/// (`lean_obj::states::leave_fields`).
pub(crate) fn leave_fields(o: &Ident, fields: &[Field]) -> Tokens {
    use lean_abi::layout::Place;
    let fields = fields.iter().filter_map(|f| match (&f.store, f.place) {
        (Store::Object, Place::Object(i)) => {
            let t = &f.ty;
            Some(quote!((#i, ::lean_obj::states::leaves::<#t>())))
        }
        _ => None,
    });
    quote!(::lean_obj::states::leave_fields(#o, &[#(#fields),*]))
}

/// spec 003 FR27: `Kind::for_lean`, if a value of the type can hold a state: `body` fills those in the
/// object it is given the name of.
pub(crate) fn leave_fn(can: bool, body: impl FnOnce(&Ident) -> Tokens) -> Option<Tokens> {
    let o = format_ident!("o");
    can.then(|| {
        let body = body(&o);
        quote! {
            fn for_lean(#o: ::lean_obj::Obj) -> ::lean_obj::Obj {
                #body
            }
        }
    })
}

/// The in-place write of `v` into the exclusive constructor `m` (`lean_obj::CtorMut`).
fn set(f: &Field, m: &Ident, v: &Ident) -> Tokens {
    use lean_abi::layout::Place;
    match (&f.store, f.place) {
        (Store::Object, Place::Object(i)) => quote!(#m.set(#i, ::lean_obj::Value::into_obj(#v))),
        (Store::Bool, Place::Scalar { offset, .. }) => quote!(#m.set_u8(#offset, #v as u8)),
        (Store::Prim { acc, cast }, Place::Scalar { offset, .. }) => {
            let setter = format_ident!("set_{}", acc.acc());
            if *cast {
                let r = acc.acc();
                quote!(#m.#setter(#offset, #v as #r))
            } else {
                quote!(#m.#setter(#offset, #v))
            }
        }
        (Store::Enum(acc), Place::Scalar { offset, .. }) => {
            let setter = format_ident!("set_{}", acc.acc());
            let r = acc.acc();
            quote!(#m.#setter(#offset, #v as #r))
        }
        (Store::USize { .. }, Place::USize { byte, .. }) => quote!(#m.set_u64(#byte, #v as u64)),
        _ => unreachable!("a field's place follows its store"),
    }
}

/// A constructor's body: a new constructor object of tag `tag` with `fields` (in field order,
/// each a variable of the same name) in their places.
pub(crate) fn new_ctor(tag: u8, fields: &[Field], layout: &lean_abi::layout::Layout) -> Tokens {
    use lean_abi::layout::Place;
    let mut objs: Vec<(usize, &Ident)> = fields
        .iter()
        .filter_map(|f| match f.place {
            Place::Object(i) => Some((i, &f.ident)),
            _ => None,
        })
        .collect();
    objs.sort_by_key(|(i, _)| *i);
    let objs = objs
        .iter()
        .map(|(_, x)| quote!(::lean_obj::Value::into_obj(#x)));
    let mut sets = Tokens::new();
    for f in fields {
        let x = &f.ident;
        match (&f.store, f.place) {
            (Store::Object, _) => {}
            (Store::Bool, Place::Scalar { offset, .. }) => {
                sets.extend(quote!(.u8(#offset, #x as u8)))
            }
            (Store::Prim { acc, cast }, Place::Scalar { offset, .. }) => {
                let a = acc.acc();
                if *cast {
                    sets.extend(quote!(.#a(#offset, #x as #a)))
                } else {
                    sets.extend(quote!(.#a(#offset, #x)))
                }
            }
            (Store::Enum(acc), Place::Scalar { offset, .. }) => {
                let a = acc.acc();
                sets.extend(quote!(.#a(#offset, #x as #a)))
            }
            (Store::USize { cast }, Place::USize { index, .. }) => {
                if *cast {
                    sets.extend(quote!(.usize(#index, #x as usize)))
                } else {
                    sets.extend(quote!(.usize(#index, #x)))
                }
            }
            _ => unreachable!("a field's place follows its store"),
        }
    }
    let ss = layout.scalar_size;
    quote! {
        ::lean_obj::Lean::from_obj(
            ::lean_obj::Obj::new_ctor(#tag, [#(#objs),*], #ss)#sets.finish(),
        )
    }
}

/// The type parameters of an item (`T0, T1`): Lean's type arguments, every one a `Value`.
pub(crate) fn type_params(g: &syn::Generics) -> syn::Result<Vec<Ident>> {
    let mut out = Vec::new();
    for p in &g.params {
        match p {
            syn::GenericParam::Type(t) if t.bounds.is_empty() && t.default.is_none() => {
                out.push(t.ident.clone())
            }
            _ => {
                return Err(syn::Error::new_spanned(
                    p,
                    "a Lean type's parameters are plain type parameters (each bound by `lean_obj::Value` in the impls)",
                ));
            }
        }
    }
    if let Some(w) = &g.where_clause {
        return Err(syn::Error::new_spanned(
            w,
            "no `where` clause on a Lean type",
        ));
    }
    Ok(out)
}

/// The options of `#[lean_struct("Lean.Name", ..)]` and `#[lean_enum("Lean.Name", ..)]`.
#[derive(Default)]
pub(crate) struct ItemOpts {
    pub(crate) lean: String,
    pub(crate) ctor: Option<String>,
    pub(crate) view: Option<Ident>,
    pub(crate) api: Option<Ident>,
    pub(crate) trivial: bool,
    /// A `#[lean_struct]` whose Lean type is an `inductive` of one constructor (its derives
    /// describe it so), or a `#[lean_enum]` that is an inductive although its constructors are
    /// all nullary.
    pub(crate) inductive: bool,
    /// A `#[lean_enum]` of one nullary constructor whose Lean type is a `structure` (every field
    /// erased: `box(0)` at run time), described so to its derives.
    pub(crate) structure: bool,
    /// spec 003 FR27: `state = n`: a monad's state of kind `n`, which slean keeps in a form of its
    /// own (`lean_obj::Value::STATE`).
    pub(crate) state: u8,
    /// spec 003 FR27: `carries`: a value of the type can hold such a state
    /// (`lean_obj::Value::CARRIES`), as one of a type with a parameter that can does; or, on a
    /// monad's own state, the monad's functions are given such states.
    pub(crate) carries: bool,
}

impl Parse for ItemOpts {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut o = ItemOpts {
            lean: input.parse::<LitStr>()?.value(),
            ..ItemOpts::default()
        };
        while !input.is_empty() {
            input.parse::<Token![,]>()?;
            if input.is_empty() {
                break;
            }
            let k: Ident = input.parse()?;
            match k.to_string().as_str() {
                "trivial" => o.trivial = true,
                "inductive" => o.inductive = true,
                "carries" => o.carries = true,
                "structure" => o.structure = true,
                "state" => {
                    input.parse::<Token![=]>()?;
                    o.state = input.parse::<syn::LitInt>()?.base10_parse()?;
                }
                "ctor" => {
                    input.parse::<Token![=]>()?;
                    o.ctor = Some(input.parse::<LitStr>()?.value());
                }
                "view" => {
                    input.parse::<Token![=]>()?;
                    o.view = Some(input.parse()?);
                }
                "api" => {
                    input.parse::<Token![=]>()?;
                    o.api = Some(input.parse()?);
                }
                _ => {
                    return Err(syn::Error::new(
                        k.span(),
                        "expected `ctor = \"..\"`, `view = V`, `api = A`, `state = n`, `carries`, `trivial`, `inductive` or `structure`",
                    ));
                }
            }
        }
        Ok(o)
    }
}

/// `#[lean_struct("Lean.Name", ..)]` on `item`.
pub(crate) fn expand(opts: ItemOpts, mut item: ItemStruct) -> syn::Result<Tokens> {
    if opts.structure {
        return Err(syn::Error::new(
            item.ident.span(),
            "`structure` goes on a `#[lean_enum]` of one nullary constructor",
        ));
    }
    let derives = crate::lean_derive::take(&mut item.attrs)?;
    let name = item.ident.clone();
    let vis = item.vis.clone();
    let docs: Vec<Attribute> = item
        .attrs
        .iter()
        .filter(|a| a.path().is_ident("doc"))
        .cloned()
        .collect();
    if let Some(a) = item.attrs.iter().find(|a| !a.path().is_ident("doc")) {
        return Err(syn::Error::new_spanned(
            a,
            "a #[lean_struct] takes doc comments, `#[derive(Lean..)]` and lean-derive's `#[lean(..)]` items",
        ));
    }
    let gs = type_params(&item.generics)?;
    let Fields::Named(named) = &mut item.fields else {
        return Err(syn::Error::new(
            name.span(),
            "a #[lean_struct] has named fields (Lean's, the erased ones left out)",
        ));
    };
    let raw: Vec<(Ident, Type, Vec<Attribute>)> = named
        .named
        .iter_mut()
        .map(|f| {
            (
                f.ident.clone().expect("named"),
                f.ty.clone(),
                std::mem::take(&mut f.attrs),
            )
        })
        .collect();
    let (fields, layout) = lay_out(raw, name.span())?;
    let lean = &opts.lean;
    let ctor = opts.ctor.clone().unwrap_or_else(|| ctor_full(lean, "mk"));
    let view = opts
        .view
        .clone()
        .unwrap_or_else(|| format_ident!("{}View", name));
    let api = opts
        .api
        .clone()
        .unwrap_or_else(|| format_ident!("{}Api", name));
    let derive_carrier = if opts.inductive && !opts.trivial {
        // One constructor, described as an inductive's (`mk` and its fields).
        let short = match lean.split_once("._@.") {
            Some(_) => "mk".to_string(),
            None => lean_abi::last_part(&ctor).to_string(),
        };
        let variant = {
            let mut cs = short.chars();
            let first: String = cs
                .next()
                .map(|c| c.to_uppercase().collect())
                .unwrap_or_default();
            format_ident!("{}{}", first, cs.as_str())
        };
        let k = crate::lean_enum::Ctor {
            variant,
            lean: short,
            func: format_ident!("mk"),
            tag: 0,
            fields: Some((fields.clone(), layout.clone())),
            tuple: false,
            proofs: 0,
            docs: Vec::new(),
        };
        crate::lean_derive::inductive_carrier(&derives, &name, &api, &gs, lean, &[k])?
    } else {
        crate::lean_derive::structure_carrier(
            &derives,
            &name,
            &api,
            &gs,
            lean,
            &fields,
            opts.trivial,
            &format_ident!("mk"),
            opts.inductive.then_some(ctor.as_str()),
        )?
    };
    let body = if opts.trivial {
        trivial(&opts, &name, &api, &vis, &gs, &fields, &ctor, &docs)?
    } else {
        structure(
            &opts, &name, &view, &api, &vis, &gs, &fields, &layout, &ctor, &docs,
        )?
    };
    Ok(quote! { #body #derive_carrier })
}

/// A structure Lean represents by its only field: the handle is the field's object.
#[allow(clippy::too_many_arguments)]
fn trivial(
    opts: &ItemOpts,
    name: &Ident,
    api: &Ident,
    vis: &syn::Visibility,
    gs: &[Ident],
    fields: &[Field],
    ctor: &str,
    docs: &[Attribute],
) -> syn::Result<Tokens> {
    let [f] = fields else {
        return Err(syn::Error::new(
            name.span(),
            "a `trivial` structure has exactly one stored field",
        ));
    };
    if !matches!(f.store, Store::Object) {
        return Err(syn::Error::new(
            f.ident.span(),
            "a `trivial` structure's field is an object (one represented by a scalar is that scalar)",
        ));
    }
    let lean = &opts.lean;
    let (fid, ft) = (&f.ident, &f.ty);
    let into = format_ident!("into_{}", unraw(fid));
    let into_doc = format!(
        "`self.{}`, `self` given up: the field itself, exclusive when `self` was (an update of it \
         after is in place, as Lean's `{{ self with {0} := … }}`).",
        f.lean
    );
    let doc = format!("`{lean}`, represented by its field `{}`.", f.lean);
    let api_doc = format!("Constructor and field of [`{name}`].");
    let ctor_doc = format!("`{ctor}`");
    let alias_doc = if docs.is_empty() {
        let d = format!("`{lean}`");
        quote!(#[doc = #d])
    } else {
        quote!(#(#docs)*)
    };
    Ok(quote! {
        #[doc = #doc]
        impl<#(#gs: ::lean_obj::Value),*> ::lean_obj::Kind for kinds::#name<#(#gs),*> {
            type View<'a> = &'a #ft;
            fn view(o: &::lean_obj::Obj) -> &#ft {
                <#ft as ::lean_obj::Value>::cast_ref(o)
            }
            fn matches(_: &::lean_obj::Obj) -> bool {
                true
            }
        }

        #alias_doc
        #vis type #name<#(#gs),*> = ::lean_obj::Lean<kinds::#name<#(#gs),*>>;

        #[doc = #api_doc]
        #vis trait #api<#(#gs),*>: Sized {
            #[doc = #ctor_doc]
            fn mk(#fid: #ft) -> Self;
            fn #fid(&self) -> &#ft;
            #[doc = #into_doc]
            fn #into(self) -> #ft;
        }

        impl<#(#gs: ::lean_obj::Value),*> #api<#(#gs),*> for #name<#(#gs),*> {
            #[inline]
            fn mk(#fid: #ft) -> Self {
                ::lean_obj::Lean::from_obj(::lean_obj::Value::into_obj(#fid))
            }
            #[inline]
            fn #fid(&self) -> &#ft {
                self.view()
            }
            #[inline]
            fn #into(self) -> #ft {
                <#ft as ::lean_obj::Value>::from_obj(::lean_obj::Value::into_obj(self))
            }
        }
    })
}

/// A structure: one constructor of tag 0 with stored fields.
#[allow(clippy::too_many_arguments)]
fn structure(
    opts: &ItemOpts,
    name: &Ident,
    view: &Ident,
    api: &Ident,
    vis: &syn::Visibility,
    gs: &[Ident],
    fields: &[Field],
    layout: &lean_abi::layout::Layout,
    ctor: &str,
    docs: &[Attribute],
) -> syn::Result<Tokens> {
    if fields.is_empty() {
        return Err(syn::Error::new(
            name.span(),
            "a structure without stored fields is `box(0)` at run time, not a #[lean_struct]",
        ));
    }
    let lean = &opts.lean;
    let (state, carries) = (opts.state, opts.carries);
    let leave = leave_fn(carries || !gs.is_empty(), |o| leave_fields(o, fields));
    let (no, ss) = (layout.num_objs, layout.scalar_size);
    let no8 = u8::try_from(no)
        .map_err(|_| syn::Error::new(name.span(), "a structure has at most 255 object fields"))?;
    let c = format_ident!("c");
    let m = format_ident!("m");
    let v = format_ident!("v");
    let fids: Vec<&Ident> = fields.iter().map(|f| &f.ident).collect();
    let arg_tys: Vec<&Type> = fields.iter().map(|f| &f.ty).collect();
    let view_tys: Vec<Tokens> = fields.iter().map(view_ty).collect();
    let ret_tys: Vec<Tokens> = fields.iter().map(ret_ty).collect();
    let reads: Vec<Tokens> = fields.iter().map(|f| read(f, &c)).collect();
    let field_docs: Vec<String> = fields.iter().map(|f| format!("`{}`", f.lean)).collect();
    let getter_names: std::collections::HashSet<String> =
        fields.iter().map(|f| f.ident.to_string()).collect();
    let mut decls = Tokens::new();
    let mut impls = Tokens::new();
    for (i, f) in fields.iter().enumerate() {
        let (fid, ft, rt, rd, fdoc) = (&f.ident, &f.ty, &ret_tys[i], &reads[i], &field_docs[i]);
        let user_docs = &f.docs;
        let doc_attrs = if user_docs.is_empty() {
            quote!(#[doc = #fdoc])
        } else {
            quote!(#(#user_docs)*)
        };
        decls.extend(quote! {
            #doc_attrs
            fn #fid(&self) -> #rt;
        });
        // Inlined into callers (spec 016 FR17): a field read is a header check and a load, where a
        // call per read was a tenth of the parser's instructions; the panic stays out of line.
        impls.extend(quote! {
            #[inline]
            fn #fid(&self) -> #rt {
                let #c = match self.obj().ctor_of(0, #no8, #ss) {
                    Some(c) => c,
                    None => ::lean_obj::obj::not_a(stringify!(#name), self.obj()),
                };
                #rd
            }
        });
        // `with_<f>` unless another field is named so (its getter).
        let with = format_ident!("with_{}", unraw(fid));
        if !getter_names.contains(&with.to_string()) {
            let wdoc = format!("`{{ self with {} := v }}`", f.lean);
            let st = set(f, &m, &v);
            decls.extend(quote! {
                #[doc = #wdoc]
                fn #with(self, v: #ft) -> Self;
            });
            impls.extend(quote! {
                #[inline]
                fn #with(self, #v: #ft) -> Self {
                    let mut o = ::lean_obj::Value::into_obj(self);
                    {
                        let mut #m = o.make_mut().expect("a constructor");
                        #st;
                    }
                    ::lean_obj::Lean::from_obj(o)
                }
            });
        }
        // `update_<f>` of an object field, unless another field is named so.
        let upd = format_ident!("update_{}", unraw(fid));
        if let (Store::Object, lean_abi::layout::Place::Object(idx)) = (&f.store, f.place)
            && !getter_names.contains(&upd.to_string())
        {
            let udoc = format!(
                "`{{ self with {0} := f self.{0} }}`, in place: the field is taken out of the object",
                f.lean
            );
            decls.extend(quote! {
                #[doc = #udoc]
                /// (copied first only when shared), so `f` gets it exclusive when nothing else holds it.
                fn #upd(self, f: impl FnOnce(#ft) -> #ft) -> Self;
            });
            impls.extend(quote! {
                #[inline]
                fn #upd(self, f: impl FnOnce(#ft) -> #ft) -> Self {
                    let mut o = ::lean_obj::Value::into_obj(self);
                    let v = o.make_mut().expect("a constructor").take(#idx);
                    let v = ::lean_obj::Value::into_obj(f(::lean_obj::Value::from_obj(v)));
                    o.make_mut().expect("a constructor").set(#idx, v);
                    ::lean_obj::Lean::from_obj(o)
                }
            });
        }
    }
    let mk_body = new_ctor(0, fields, layout);
    let view_doc = format!("The fields of [`{name}`] (`{lean}`), borrowed.");
    let api_doc = format!("Constructor, fields and updates of [`{name}`].");
    let ctor_doc = format!("`{ctor}`");
    let alias_doc = if docs.is_empty() {
        let d = format!("`{lean}`");
        quote!(#[doc = #d])
    } else {
        quote!(#(#docs)*)
    };
    Ok(quote! {
        #[doc = #view_doc]
        #vis struct #view<'a, #(#gs),*> {
            #(
                #[doc = #field_docs]
                pub #fids: #view_tys,
            )*
            #[doc(hidden)]
            pub _p: ::core::marker::PhantomData<&'a (#(#gs,)*)>,
        }

        impl<#(#gs: ::lean_obj::Value),*> ::lean_obj::Kind for kinds::#name<#(#gs),*> {
            type View<'a> = #view<'a, #(#gs),*>;
            fn view(o: &::lean_obj::Obj) -> #view<'_, #(#gs),*> {
                let #c = o
                    .ctor_of(0, #no8, #ss)
                    .unwrap_or_else(|| {
                        panic!(
                            concat!(stringify!(#name), ": not a ", stringify!(#name), ": {:?}"),
                            o
                        )
                    });
                #view { #(#fids: #reads,)* _p: ::core::marker::PhantomData }
            }
            fn matches(o: &::lean_obj::Obj) -> bool {
                o.ctor_of(0, #no8, #ss).is_some()
            }
            const STRUCTURE: (u8, usize) = (#no8, #ss);
            const STATE: u8 = #state;
            const CARRIES: bool = #carries #(|| <#gs as ::lean_obj::Value>::CARRIES)*;
            #leave
        }

        #alias_doc
        #vis type #name<#(#gs),*> = ::lean_obj::Lean<kinds::#name<#(#gs),*>>;

        #[doc = #api_doc]
        #vis trait #api<#(#gs),*>: Sized {
            #[doc = #ctor_doc]
            fn mk(#(#fids: #arg_tys),*) -> Self;
            #decls
        }

        impl<#(#gs: ::lean_obj::Value),*> #api<#(#gs),*> for #name<#(#gs),*> {
            #[inline]
            fn mk(#(#fids: #arg_tys),*) -> Self {
                #mk_body
            }
            #impls
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR17: a structure's constructor and getters inline into their callers
    /// (`#[inline]`), the getters'
    /// wrong-shape panic out of line (`lean_obj::obj::not_a`, `#[cold]`), so that inlining them
    /// copies no formatting code.
    #[test]
    fn getters_inline_and_panic_out_of_line() {
        let opts: ItemOpts = syn::parse_quote!("Lean.Test.S");
        let item: ItemStruct = syn::parse_quote! {
            pub struct S {
                a: lean_obj::Nat,
                b: lean_obj::LString,
            }
        };
        let s = expand(opts, item).expect("expands").to_string();
        // Each getter's definition (its trait's declaration comes first).
        for g in ["fn a (& self)", "fn b (& self)"] {
            let at = s.rfind(g).unwrap_or_else(|| panic!("{g}: {s}"));
            assert!(
                s[..at].trim_end().ends_with("# [inline]"),
                "{g} inline: {s}"
            );
            let body = &s[at..];
            let body = &body[..body[1..].find(" fn ").map_or(body.len(), |e| e + 1)];
            assert!(
                body.contains(":: lean_obj :: obj :: not_a (stringify ! (S)"),
                "{body}"
            );
            assert!(!body.contains("panic !"), "{body}");
            // (one comparison: the kind and the number of fields)
            assert!(body.contains(". ctor_of (0 , 2u8 , 0usize)"), "{body}");
        }
        // The constructor too (its definition: the trait's declaration comes first).
        let at = s.rfind("fn mk (").unwrap_or_else(|| panic!("mk: {s}"));
        assert!(s[..at].trim_end().ends_with("# [inline]"), "mk inline: {s}");
    }
}
