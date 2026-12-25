//! spec 016 (DEC-7): `#[lean_enum("Lean.Name")]`, a Lean inductive type written as an
//! ordinary Rust `enum`.
//!
//! - Every variant nullary (and no `inductive` option): an enumeration, which Lean passes and
//!   stores unboxed as its constructor index (`u8` under 256 constructors, `u16` under 65536,
//!   else `u32`). The item stays a Rust enum, with `from_repr` and `BoxedScalar` (its boxed form).
//! - Otherwise an inductive type: each variant a constructor of index its position, a nullary one
//!   a boxed scalar, one with fields a constructor object laid out as a structure's (lean-layout).
//!   The macro emits the borrowed view enum `<N>View`, the `lean_obj::Kind` of `kinds::<N>`, the
//!   handle `pub type N = lean_obj::Lean<kinds::N>`, and `<N>Api` with a function per constructor.
//!   A tuple variant's fields are `a0`, `a1`, … in the view (Lean's macro-scoped binders).
//!
//! ```ignore
//! #[lean_enum("Lean.MessageData")]
//! #[derive(LeanInhabited)]
//! #[lean(default = <MessageData as MessageDataApi>::of_goal(Inhabited::default_value()))]
//! pub enum MessageData {
//!     OfFormatWithInfos(FormatWithInfos),            // `Lean.MessageData.ofFormatWithInfos`, tag 0
//!     ...
//!     Trace { data: TraceData, msg: MessageData, children: LArray<MessageData> },
//! }
//! ```
//!
//! A variant's Lean constructor name is its Rust name in lower camel case unless
//! `#[lean("name")]` says otherwise, and its constructor function the snake case of that unless
//! `#[lean(fn = name)]` does. Fields take `#[lean(..)]` as a `#[lean_struct]`'s do.

use crate::lean_struct::{Field, ItemOpts, lay_out, new_ctor, read, type_params, view_ty};
use proc_macro2::{Span, TokenStream as Tokens};
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::{Attribute, Fields, Ident, ItemEnum, LitStr, Token, Type};

/// A variant's own `#[lean(..)]`: its Lean constructor name, its constructor function, and how many
/// proof fields the constructor has after the stored ones (`proofs = 1`), which a derived
/// `Hashable` mixes in.
#[derive(Default)]
struct VariantOpts {
    lean: Option<String>,
    func: Option<Ident>,
    proofs: usize,
}

impl Parse for VariantOpts {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut o = VariantOpts::default();
        while !input.is_empty() {
            if input.peek(LitStr) {
                o.lean = Some(input.parse::<LitStr>()?.value());
            } else if input.peek(Ident) {
                let k: Ident = input.parse()?;
                if k != "proofs" {
                    return Err(syn::Error::new(k.span(), "expected `proofs` or `fn`"));
                }
                input.parse::<Token![=]>()?;
                o.proofs = input.parse::<syn::LitInt>()?.base10_parse()?;
            } else {
                input.parse::<Token![fn]>()?;
                input.parse::<Token![=]>()?;
                o.func = Some(input.parse()?);
            }
            if !input.is_empty() {
                input.parse::<Token![,]>()?;
            }
        }
        Ok(o)
    }
}

/// `ofFormatWithInfos` → `of_format_with_infos`, a keyword escaped (`r#yield`).
fn snake_fn(lean_ctor: &str) -> Ident {
    let mut s = String::new();
    for (i, c) in lean_ctor.chars().enumerate() {
        if c.is_uppercase() {
            if i > 0 {
                s.push('_');
            }
            s.extend(c.to_lowercase());
        } else {
            s.push(c);
        }
    }
    let s = s.replace(['?', '!', '\''], "");
    if syn::parse_str::<Ident>(&s).is_ok() {
        Ident::new(&s, Span::call_site())
    } else {
        Ident::new_raw(&s, Span::call_site())
    }
}

/// `OfFormatWithInfos` → `ofFormatWithInfos`.
fn lower_first(v: &str) -> String {
    let mut cs = v.chars();
    match cs.next() {
        Some(c) => c.to_lowercase().chain(cs).collect(),
        None => String::new(),
    }
}

/// One constructor of an inductive type.
pub(crate) struct Ctor {
    pub(crate) variant: Ident,
    /// The Lean constructor's last component (`ofGoal`).
    pub(crate) lean: String,
    pub(crate) func: Ident,
    pub(crate) tag: u8,
    /// Its stored fields, `None` for a nullary constructor (a boxed scalar).
    pub(crate) fields: Option<(Vec<Field>, lean_abi::layout::Layout)>,
    /// Whether its fields were a tuple's (`a0`, `a1`, …: macro-scoped binders).
    pub(crate) tuple: bool,
    /// Its proof fields, after the stored ones.
    pub(crate) proofs: usize,
    pub(crate) docs: Vec<Attribute>,
}

fn take_variant_opts(attrs: &mut Vec<Attribute>) -> syn::Result<(VariantOpts, Vec<Attribute>)> {
    let mut opts = VariantOpts::default();
    let mut docs = Vec::new();
    for a in attrs.drain(..) {
        if a.path().is_ident("lean") {
            let o: VariantOpts = a.parse_args()?;
            opts.lean = o.lean.or(opts.lean);
            opts.func = o.func.or(opts.func);
            opts.proofs += o.proofs;
        } else if a.path().is_ident("doc") {
            docs.push(a);
        } else {
            return Err(syn::Error::new_spanned(
                a,
                "a Lean constructor takes only `#[lean(..)]` and doc comments",
            ));
        }
    }
    Ok((opts, docs))
}

/// `#[lean_enum("Lean.Name", ..)]` on `item`.
pub(crate) fn expand(opts: ItemOpts, mut item: ItemEnum) -> syn::Result<Tokens> {
    if opts.trivial || opts.ctor.is_some() {
        return Err(syn::Error::new(
            item.ident.span(),
            "`trivial` and `ctor` go on a `#[lean_struct]`",
        ));
    }
    let derives = crate::lean_derive::take(&mut item.attrs)?;
    let all_unit = item
        .variants
        .iter()
        .all(|v| matches!(v.fields, Fields::Unit));
    if all_unit && !opts.inductive && !opts.structure {
        enumeration(opts, item, derives)
    } else {
        inductive(opts, item, derives)
    }
}

/// An enumeration: a Rust enum of the constructor indices.
fn enumeration(
    opts: ItemOpts,
    item: ItemEnum,
    derives: crate::lean_derive::Derives,
) -> syn::Result<Tokens> {
    let name = &item.ident;
    let vis = &item.vis;
    if !item.generics.params.is_empty() {
        return Err(syn::Error::new_spanned(
            &item.generics,
            "an enumeration has no parameters",
        ));
    }
    let n = item.variants.len();
    if n < 2 {
        return Err(syn::Error::new(
            name.span(),
            "an inductive of one nullary constructor is `box(0)` at run time (`#[lean_enum(.., inductive)]`)",
        ));
    }
    let mut repr: Option<Ident> = None;
    let mut docs = Vec::new();
    for a in &item.attrs {
        if a.path().is_ident("repr") {
            repr = Some(a.parse_args()?);
        } else if a.path().is_ident("doc") {
            docs.push(a.clone());
        } else {
            return Err(syn::Error::new_spanned(
                a,
                "an enumeration takes doc comments, `#[repr(..)]`, `#[derive(Lean..)]` and lean-derive's `#[lean(..)]` items",
            ));
        }
    }
    let want = if n < 1 << 8 {
        "u8"
    } else if n < 1 << 16 {
        "u16"
    } else {
        "u32"
    };
    let repr = match repr {
        Some(r) if r != want => {
            return Err(syn::Error::new(
                r.span(),
                format!("Lean stores an enumeration of {n} constructors as `{want}`"),
            ));
        }
        Some(r) => r,
        None => Ident::new(want, Span::call_site()),
    };
    let lean = &opts.lean;
    let mut variants = Tokens::new();
    let mut arms = Tokens::new();
    let mut lean_ctors = Vec::new();
    for (i, v) in item.variants.iter().enumerate() {
        let mut attrs = v.attrs.clone();
        let (vo, vdocs) = take_variant_opts(&mut attrs)?;
        if vo.func.is_some() {
            return Err(syn::Error::new_spanned(
                v,
                "an enumeration's constructors have no functions",
            ));
        }
        if let Some((_, d)) = &v.discriminant {
            let ok = matches!(d, syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(x), .. })
                if x.base10_parse::<usize>().ok() == Some(i));
            if !ok {
                return Err(syn::Error::new_spanned(
                    d,
                    format!("a constructor's index is its position, {i}"),
                ));
            }
        }
        let vi = &v.ident;
        let short = vo.lean.unwrap_or_else(|| lower_first(&vi.to_string()));
        let full = crate::lean_struct::ctor_full(lean, &short);
        let doc = if vdocs.is_empty() {
            let d = format!("`{full}`");
            quote!(#[doc = #d])
        } else {
            quote!(#(#vdocs)*)
        };
        let lean_attr = if derives.is_empty() {
            quote!()
        } else {
            quote!(#[lean(ctor = #short, full = #full)])
        };
        let idx = syn::LitInt::new(&format!("{i}"), Span::call_site());
        variants.extend(quote! {
            #doc
            #lean_attr
            #vi = #idx,
        });
        arms.extend(quote!(#idx => #name::#vi,));
        lean_ctors.push((vi.clone(), short, full));
    }
    let derive_attrs = crate::lean_derive::enumeration_attrs(&derives, name, lean)?;
    let doc = if docs.is_empty() {
        let d = format!("`{lean}` (an enumeration, passed unboxed as `{repr}`).");
        quote!(#[doc = #d])
    } else {
        quote!(#(#docs)*)
    };
    let invalid = format!("{name}: invalid constructor index {{}}");
    Ok(quote! {
        #doc
        #[repr(#repr)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        #derive_attrs
        #vis enum #name {
            #variants
        }

        impl #name {
            pub fn from_repr(v: #repr) -> #name {
                match v {
                    #arms
                    _ => panic!(#invalid, v),
                }
            }
        }

        impl ::lean_types::BoxedScalar for #name {
            const BIG: bool = false;
            fn to_bits(self) -> u64 {
                self as u64
            }
            fn from_bits(b: u64) -> Self {
                #name::from_repr(b as #repr)
            }
        }
    })
}

/// An inductive type of several constructors (or of one without stored fields).
fn inductive(
    opts: ItemOpts,
    mut item: ItemEnum,
    derives: crate::lean_derive::Derives,
) -> syn::Result<Tokens> {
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
            "an inductive takes doc comments, `#[derive(Lean..)]` and lean-derive's `#[lean(..)]` items",
        ));
    }
    let gs = type_params(&item.generics)?;
    let lean = opts.lean.clone();
    let view = opts
        .view
        .clone()
        .unwrap_or_else(|| format_ident!("{}View", name));
    let api = opts
        .api
        .clone()
        .unwrap_or_else(|| format_ident!("{}Api", name));
    if item.variants.len() > 256 {
        return Err(syn::Error::new(name.span(), "more than 256 constructors"));
    }
    let mut ctors = Vec::new();
    for (i, v) in item.variants.iter_mut().enumerate() {
        if v.discriminant.is_some() {
            return Err(syn::Error::new_spanned(
                v,
                "an inductive's constructor indices are their positions",
            ));
        }
        let (vo, vdocs) = take_variant_opts(&mut v.attrs)?;
        let lean_ctor = vo.lean.unwrap_or_else(|| lower_first(&v.ident.to_string()));
        let func = vo.func.unwrap_or_else(|| snake_fn(&lean_ctor));
        let (raw, tuple): (Vec<(Ident, Type, Vec<Attribute>)>, bool) = match &mut v.fields {
            Fields::Unit => (Vec::new(), false),
            Fields::Unnamed(u) => (
                u.unnamed
                    .iter_mut()
                    .enumerate()
                    .map(|(k, f)| {
                        (
                            format_ident!("a{}", k),
                            f.ty.clone(),
                            std::mem::take(&mut f.attrs),
                        )
                    })
                    .collect(),
                true,
            ),
            Fields::Named(n) => (
                n.named
                    .iter_mut()
                    .map(|f| {
                        (
                            f.ident.clone().expect("named"),
                            f.ty.clone(),
                            std::mem::take(&mut f.attrs),
                        )
                    })
                    .collect(),
                false,
            ),
        };
        let fields = if raw.is_empty() {
            None
        } else {
            Some(lay_out(raw, v.ident.span())?)
        };
        ctors.push(Ctor {
            variant: v.ident.clone(),
            lean: lean_ctor,
            func,
            tag: i as u8,
            fields,
            tuple,
            proofs: vo.proofs,
            docs: vdocs,
        });
    }
    let c = format_ident!("c");
    let mut view_variants = Tokens::new();
    let mut boxed_arms = Tokens::new();
    let mut boxed_tags = Vec::new();
    let mut ctor_arms = Tokens::new();
    let mut match_arms = Tokens::new();
    let mut decls = Tokens::new();
    let mut impls = Tokens::new();
    for k in &ctors {
        let (vi, fun, tag) = (&k.variant, &k.func, k.tag);
        let full = crate::lean_struct::ctor_full(&lean, &k.lean);
        let doc = format!("`{full}`");
        let user_docs = &k.docs;
        let doc_attrs = if user_docs.is_empty() {
            quote!(#[doc = #doc])
        } else {
            quote!(#(#user_docs)*)
        };
        match &k.fields {
            None => {
                view_variants.extend(quote! { #doc_attrs #vi, });
                let t = tag as usize;
                boxed_arms.extend(quote!(#t => #view::#vi,));
                boxed_tags.push(tag as usize);
                decls.extend(quote! { #doc_attrs fn #fun() -> Self; });
                impls.extend(quote! {
                    fn #fun() -> Self {
                        ::lean_obj::Lean::from_obj(::lean_obj::Obj::boxed(#t))
                    }
                });
            }
            Some((fields, layout)) => {
                let (no, ss) = (layout.num_objs, layout.scalar_size);
                let no8 = u8::try_from(no).expect("fits: a constructor's fields");
                let fids: Vec<&Ident> = fields.iter().map(|f| &f.ident).collect();
                let vtys: Vec<Tokens> = fields.iter().map(view_ty).collect();
                let tys: Vec<&Type> = fields.iter().map(|f| &f.ty).collect();
                let reads: Vec<Tokens> = fields.iter().map(|f| read(f, &c)).collect();
                view_variants.extend(quote! { #doc_attrs #vi { #(#fids: #vtys),* }, });
                ctor_arms.extend(quote! {
                    #tag if #c.has_shape(#no, #ss) => #view::#vi { #(#fids: #reads,)* },
                });
                match_arms.extend(quote!(#tag => o.is_exactly(#tag, #no8, #ss),));
                let body = new_ctor(tag, fields, layout);
                decls.extend(quote! { #doc_attrs fn #fun(#(#fids: #tys),*) -> Self; });
                impls.extend(quote! {
                    fn #fun(#(#fids: #tys),*) -> Self {
                        #body
                    }
                });
            }
        }
    }
    let derive_carrier = if opts.structure {
        // A structure whose fields are all erased: its one constructor builds it.
        let [k] = ctors.as_slice() else {
            return Err(syn::Error::new(
                name.span(),
                "a `structure` has one nullary constructor",
            ));
        };
        if k.fields.is_some() {
            return Err(syn::Error::new(
                k.variant.span(),
                "a `structure` #[lean_enum]'s constructor is nullary (a #[lean_struct] otherwise)",
            ));
        }
        crate::lean_derive::structure_carrier(
            &derives,
            &name,
            &api,
            &gs,
            &lean,
            &[],
            false,
            &k.func,
            None,
        )?
    } else {
        crate::lean_derive::inductive_carrier(&derives, &name, &api, &gs, &lean, &ctors)?
    };
    let view_doc = format!("The constructors of [`{name}`] (`{lean}`), fields borrowed.");
    let api_doc = format!("Constructors of [`{name}`].");
    let alias_doc = if docs.is_empty() {
        let d = format!("`{lean}`");
        quote!(#[doc = #d])
    } else {
        quote!(#(#docs)*)
    };
    let invalid_boxed = format!("{name}: invalid boxed constructor {{}}");
    let not_ctor = format!("{name}: not a constructor: {{:?}}");
    let bad_ctor = format!("{name}: constructor {{}} with {{}} fields");
    let carries = opts.carries;
    let leave = crate::lean_struct::leave_fn(carries || !gs.is_empty(), |o| {
        let arms = ctors.iter().filter_map(|k| {
            let (fields, _) = k.fields.as_ref()?;
            let (tag, filled) = (k.tag, crate::lean_struct::leave_fields(o, fields));
            Some(quote!(::core::option::Option::Some(#tag) => #filled,))
        });
        quote! {
            match #o.ctor().map(|c| c.tag()) {
                #(#arms)*
                _ => #o,
            }
        }
    });
    Ok(quote! {
        #[doc = #view_doc]
        #vis enum #view<'a, #(#gs),*> {
            #view_variants
            #[doc(hidden)]
            _Phantom(::core::convert::Infallible, ::core::marker::PhantomData<&'a (#(#gs,)*)>),
        }

        impl<#(#gs: ::lean_obj::Value),*> ::lean_obj::Kind for kinds::#name<#(#gs),*> {
            type View<'a> = #view<'a, #(#gs),*>;
            #[allow(unreachable_code)]
            fn view(o: &::lean_obj::Obj) -> #view<'_, #(#gs),*> {
                if let Some(i) = o.unbox() {
                    return match i {
                        #boxed_arms
                        _ => panic!(#invalid_boxed, i),
                    };
                }
                let #c = o.ctor().unwrap_or_else(|| panic!(#not_ctor, o));
                match #c.tag() {
                    #ctor_arms
                    t => panic!(#bad_ctor, t, #c.num_objs()),
                }
            }
            fn matches(o: &::lean_obj::Obj) -> bool {
                match o.unbox() {
                    Some(i) => [#(#boxed_tags),*].contains(&i),
                    None => o.ctor().is_some_and(|#c| match #c.tag() {
                        #match_arms
                        _ => false,
                    }),
                }
            }
            const CARRIES: bool = #carries #(|| <#gs as ::lean_obj::Value>::CARRIES)*;
            #leave
        }

        #alias_doc
        #vis type #name<#(#gs),*> = ::lean_obj::Lean<kinds::#name<#(#gs),*>>;

        #[doc = #api_doc]
        #vis trait #api<#(#gs),*>: Sized {
            #decls
        }

        impl<#(#gs: ::lean_obj::Value),*> #api<#(#gs),*> for #name<#(#gs),*> {
            #impls
        }

        #derive_carrier
    })
}
