//! spec 016: the derived instances `#[derive(Lean..)]` writes next to a `#[lean_struct]`/
//! `#[lean_enum]` type (lean-obj-macros), and that xtask reads to list a module's derived ports (a
//! swapping crate's `derived ::lean_types::<module path>` line, each function one port typed from
//! the IR there): one list, computed here from the item as written, so the macro and the port
//! lists cannot disagree. Each function is generic over the swapping crate's runtime `R` (its
//! `JsonRt`/`ReprRt`), so lean-types holds no machine code for Lean's instances: the crate that
//! swaps the module compiles them (`f::<crate::derive_rt::Rt>`), inside the Lean library that
//! defines the declarations they call.
//!
//! For each class the type derives (`LeanBEq`, `LeanHashable`, `LeanRepr`, `LeanToJson`,
//! `LeanFromJson`, `LeanInhabited`, `LeanOrd`, `LeanDecidableEq`), the method Lean's deriving
//! handler compiled (`<namespace>.inst<Class><Type>.<method>`) as a function over the type's
//! lean-derive impl, and the instance itself (`<namespace>.inst<Class><Type>`, a constant: the
//! closure over its one method, or an `Inhabited` default's value). As abi-gen's derived pass
//! wrote them (spec 002 FR17): an enumeration passed as its index, an object borrowed or owned as
//! Lean's borrow inference made the method take it (the common case by default, `#[lean(..)]` on
//! the item for the rest):
//!
//! - `#[lean(inst(BEq = "Lean.instBEqFoo_1"))]`: the instance's name (a `deriving instance` name
//!   or a numbered one); `#[lean(decl(Repr = "…"))]`: the method's;
//! - `#[lean(borrowed(ToJson, Repr))]` / `#[lean(owned(BEq))]`: how the method takes the value;
//! - `#[lean(no_inst(Hashable))]`: the instance is not a constant (it is not exported);
//! - `#[lean(extra(BEq = 1))]`: the method first takes the type's value parameters (LCNF's
//!   `pu : Purity`), unread;
//! - `#[lean(skip(FromJson))]`: the class's instance is ported elsewhere (not exported here).
//!
//! Parametric types (Lean's instance arguments at run time) and one-field structures keep abi-gen's
//! generated functions for now (FR69's later steps).

use crate::ExportArgs;
use proc_macro2::{Span, TokenStream};
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::{Attribute, Ident, LitStr, Token};

/// One derived declaration: a method, a default, or an instance.
pub struct DerivedExport {
    /// The Lean declaration (`Lean.instBEqMessageSeverity.beq`, or the instance).
    pub lean: String,
    pub kind: DerivedKind,
    /// The function's signature (generic over the runtime `R`, then `extra` parameters).
    pub sig: syn::Signature,
    /// Its C ABI as `#[lean_export]` would spell it (informational: the swapping crate's port block
    /// is typed from the IR).
    pub args: ExportArgs,
    /// The function's block (empty for a [`DerivedKind::Closure`]).
    pub body: TokenStream,
    /// Its doc comment.
    pub doc: String,
}

/// How a derived declaration is ported.
pub enum DerivedKind {
    /// A function the derive defines at the item's module path, generic over the runtime: the port
    /// is `::lean_types::<module>::<rust>::<R, _ × extra>`.
    Fn { rust: Ident, extra: usize },
    /// An instance that is the closure over its one method `method` (a [`DerivedKind::Fn`] of the
    /// same list): built by the swapping crate's derived code, over the method's C entry there.
    Closure { method: String },
}

/// The classes with exported instances: lean-derive's derive, Lean's class, its method.
const CLASSES: &[(&str, &str, &str)] = &[
    ("LeanBEq", "BEq", "beq"),
    ("LeanHashable", "Hashable", "hash"),
    ("LeanRepr", "Repr", "repr"),
    ("LeanToJson", "ToJson", "toJson"),
    ("LeanFromJson", "FromJson", "fromJson"),
    ("LeanInhabited", "Inhabited", "default"),
    ("LeanOrd", "Ord", "ord"),
    ("LeanDecidableEq", "DecidableEq", "decEq"),
];

/// The export options of an item's `#[lean(..)]` (the lean-derive items are not these).
#[derive(Default)]
pub struct Overrides {
    pub inst: Vec<(String, String)>,
    pub decl: Vec<(String, String)>,
    pub borrowed: Vec<String>,
    pub owned: Vec<String>,
    pub no_inst: Vec<String>,
    pub skip: Vec<String>,
    /// `no_red(C)`: the method has no reduced-arity form (`_redArg`) where Lean's compiler makes
    /// one for others of its shape.
    pub no_red: Vec<String>,
    pub extra: Vec<(String, usize)>,
    /// `extra(C = [u8, ..])`: the C types of those leading parameters (an object when not given),
    /// which the crate's instantiation of the functions takes them as.
    pub extra_tys: Vec<(String, Vec<syn::Type>)>,
    /// `extra(C = [T as u8])`: those of them that are enumerations passed as their index.
    pub extra_reprs: Vec<(String, Vec<Option<String>>)>,
}

/// The keys of the export options (lean-obj-macros keeps them from lean-derive).
pub const OVERRIDE_KEYS: &[&str] = &[
    "inst", "decl", "borrowed", "owned", "no_inst", "skip", "extra", "no_red",
];

/// Whether `a` is one of the export options (`#[lean(inst(..))]`, …).
pub fn is_override(a: &Attribute) -> bool {
    a.path().is_ident("lean")
        && a.parse_args_with(|input: ParseStream| {
            let id: Ident = input.parse()?;
            let _: TokenStream = input.parse()?;
            Ok(id)
        })
        .is_ok_and(|id| OVERRIDE_KEYS.iter().any(|k| id == k))
}

impl Overrides {
    fn read(attrs: &[Attribute]) -> syn::Result<Overrides> {
        let mut o = Overrides::default();
        for a in attrs.iter().filter(|a| is_override(a)) {
            a.parse_args_with(|input: ParseStream| {
                while !input.is_empty() {
                    let k: Ident = input.parse()?;
                    if !OVERRIDE_KEYS.iter().any(|x| k == x) {
                        return Err(syn::Error::new(
                            k.span(),
                            "an export option: inst, decl, borrowed, owned, no_inst, skip, extra or no_red",
                        ));
                    }
                    let c;
                    syn::parenthesized!(c in input);
                    while !c.is_empty() {
                        let class: Ident = c.parse()?;
                        let class = class.to_string();
                        match k.to_string().as_str() {
                            "extra" => {
                                c.parse::<Token![=]>()?;
                                if c.peek(syn::token::Bracket) {
                                    let l;
                                    syn::bracketed!(l in c);
                                    let mut tys: Vec<syn::Type> = Vec::new();
                                    let mut reprs: Vec<Option<String>> = Vec::new();
                                    while !l.is_empty() {
                                        tys.push(l.parse()?);
                                        reprs.push(if l.peek(Token![as]) {
                                            l.parse::<Token![as]>()?;
                                            Some(l.parse::<Ident>()?.to_string())
                                        } else {
                                            None
                                        });
                                        if !l.is_empty() {
                                            l.parse::<Token![,]>()?;
                                        }
                                    }
                                    o.extra.push((class.clone(), tys.len()));
                                    o.extra_reprs.push((class.clone(), reprs));
                                    o.extra_tys.push((class, tys));
                                } else {
                                    let n = c.parse::<syn::LitInt>()?.base10_parse()?;
                                    o.extra.push((class, n));
                                }
                            }
                            "inst" | "decl" => {
                                c.parse::<Token![=]>()?;
                                let v = c.parse::<LitStr>()?.value();
                                if k == "inst" {
                                    o.inst.push((class, v));
                                } else {
                                    o.decl.push((class, v));
                                }
                            }
                            "borrowed" => o.borrowed.push(class),
                            "owned" => o.owned.push(class),
                            "no_inst" => o.no_inst.push(class),
                            "no_red" => o.no_red.push(class),
                            _ => o.skip.push(class),
                        }
                        if !c.is_empty() {
                            c.parse::<Token![,]>()?;
                        }
                    }
                    if !input.is_empty() {
                        input.parse::<Token![,]>()?;
                    }
                }
                Ok(())
            })?;
        }
        Ok(o)
    }
    fn named(v: &[(String, String)], class: &str) -> Option<String> {
        v.iter().find(|(c, _)| c == class).map(|(_, n)| n.clone())
    }
}

/// spec 016: the runtime a crate instantiates derived functions over, from that crate (the
/// one that swaps the module): slean-init's and slean-lean's own, every other crate's slean-lean's.
pub fn runtime_of(krate: &str) -> &'static str {
    match krate {
        "slean-init" => "crate::derive_rt::Rt",
        "slean-lean" => "crate::data::derive_rt::Rt",
        _ => "::slean_lean::data::derive_rt::Rt",
    }
}

/// spec 016: the name of the macro that instantiates the derived functions of the
/// item of Lean type `lean` in a crate (`__lean_derived_l_Lean_BaseMessage`), exported at
/// lean-types' root: unique, as the declarations' C symbols are.
pub fn instantiation_name(lean: &str) -> String {
    format!("__lean_derived_{}", crate::mangle(lean))
}

/// The item's Lean type name, as its `#[lean_struct("..")]`/`#[lean_enum("..")]` gives it.
pub fn item_lean_name(item: &syn::Item) -> Option<String> {
    let attrs = match item {
        syn::Item::Struct(s) => &s.attrs,
        syn::Item::Enum(e) => &e.attrs,
        _ => return None,
    };
    let a = attrs.iter().find(|a| {
        a.path()
            .segments
            .last()
            .is_some_and(|s| s.ident == "lean_struct" || s.ident == "lean_enum")
    })?;
    a.parse_args::<ItemHead>().ok().map(|h| h.lean)
}

/// `tokens` with every `name` not under a path (`Foo`, not `x::Foo`) as `$crate $(:: $m)+ :: Foo`:
/// the item's own type, named in another crate.
fn qualified(tokens: TokenStream, name: &Ident) -> TokenStream {
    use proc_macro2::{Delimiter, Group, TokenTree};
    let mut out = TokenStream::new();
    let mut after_colon = false;
    for t in tokens {
        match t {
            TokenTree::Ident(i) if i == *name && !after_colon => {
                out.extend(quote!($crate $(:: $m)+ :: #i));
                after_colon = false;
            }
            TokenTree::Group(g) => {
                let inner = qualified(g.stream(), name);
                let mut ng = Group::new(g.delimiter(), inner);
                ng.set_span(g.span());
                out.extend([TokenTree::Group(ng)]);
                after_colon = g.delimiter() == Delimiter::None && after_colon;
            }
            TokenTree::Punct(p) => {
                after_colon = p.as_char() == ':';
                out.extend([TokenTree::Punct(p)]);
            }
            other => {
                after_colon = false;
                out.extend([other]);
            }
        }
    }
    out
}

/// spec 016: the macro instantiating the item's derived functions in the crate that
/// swaps its module, `macro_rules! __lean_derived_<..> { ($rt:path, $($m:ident)::+) => { .. } }`
/// (`#[macro_export]`): for each [`DerivedKind::Fn`], a `#[lean_export(..)]` function of the
/// same name over the runtime `$rt`, calling the item module's (`$crate::<m>::<f>::<$rt, ..>`),
/// its C ABI the export's [`DerivedExport::args`]. A generic parameter becomes the C type its
/// bound stands for: an enumeration's index, an object (borrowed when the parameter is), or
/// `extra(C = [..])`'s type of a leading parameter. `None` for an item with no derived function.
pub fn instantiation(item: &syn::Item) -> syn::Result<Option<TokenStream>> {
    let Some(lean) = item_lean_name(item) else {
        return Ok(None);
    };
    let (ident, attrs, repr) = match item {
        syn::Item::Struct(s) => (&s.ident, &s.attrs, None),
        syn::Item::Enum(e) => {
            let unit = e
                .variants
                .iter()
                .all(|v| matches!(v.fields, syn::Fields::Unit));
            let n = e.variants.len();
            let r = (unit && n > 0).then(|| if n <= 1 << 8 { quote!(u8) } else { quote!(u16) });
            (&e.ident, &e.attrs, r)
        }
        _ => return Ok(None),
    };
    let o = Overrides::read(attrs)?;
    let extra_tys: Vec<syn::Type> = o
        .extra_tys
        .iter()
        .map(|(_, t)| t.clone())
        .max_by_key(|t| t.len())
        .unwrap_or_default();
    let mut fns = TokenStream::new();
    let all = exports(item)?;
    for e in &all {
        // An instance that is the closure over its one method: the closure over the method's C
        // entry (its boxed form when it has one), which the method's `#[lean_export]` glue
        // defines in this crate.
        if let DerivedKind::Closure { method } = &e.kind {
            let Some(m) = all.iter().find(|m| m.lean == *method) else {
                continue;
            };
            let arity = m
                .sig
                .inputs
                .iter()
                .filter(|i| matches!(i, syn::FnArg::Typed(_)))
                .count();
            let sym = format!(
                "{}{}",
                crate::mangle(method),
                if m.args.boxed { "___boxed" } else { "" }
            );
            let n = proc_macro2::Literal::usize_unsuffixed(arity);
            let irust = &e.sig.ident;
            let closure = format_ident!("{}_closure", irust);
            let (doc, lean) = (&e.doc, &e.lean);
            fns.extend(quote! {
                ::lean_obj::import! {
                    pap fn #closure() -> ::lean_obj::closure::Closure = #sym / #n;
                }
                #[doc = #doc]
                #[::lean_obj::lean_export(#lean $(, module = $module)?)]
                pub fn #irust() -> ::lean_obj::Obj {
                    ::lean_obj::Value::into_obj(#closure())
                }
            });
            continue;
        }
        let DerivedKind::Fn { rust, extra } = &e.kind else {
            continue;
        };
        // Each generic parameter's bound.
        let bounds: std::collections::HashMap<String, String> = e
            .sig
            .generics
            .type_params()
            .map(|p| {
                let b = p
                    .bounds
                    .iter()
                    .map(|b| quote!(#b).to_string())
                    .collect::<String>();
                (p.ident.to_string(), b.replace(' ', ""))
            })
            .collect();
        let concrete = |t: &syn::Type, pos: usize| -> TokenStream {
            let (borrow, inner) = match t {
                syn::Type::Reference(r) => (true, &*r.elem),
                t => (false, t),
            };
            let generic = match inner {
                syn::Type::Path(p) if p.qself.is_none() => p
                    .path
                    .get_ident()
                    .map(|i| i.to_string())
                    .filter(|i| bounds.contains_key(i)),
                _ => None,
            };
            let base = match generic {
                Some(g) if g.starts_with('P') && pos < extra_tys.len() => {
                    let t = &extra_tys[pos];
                    quote!(#t)
                }
                Some(g) if bounds[&g].contains("BoxedScalar") => {
                    repr.clone().unwrap_or_else(|| quote!(u8))
                }
                Some(_) => quote!(::lean_obj::Obj),
                None => qualified(quote!(#inner), ident),
            };
            if borrow { quote!(&#base) } else { base }
        };
        let mut params = Vec::new();
        let mut args = Vec::new();
        for (pos, input) in e.sig.inputs.iter().enumerate() {
            let syn::FnArg::Typed(pt) = input else {
                continue;
            };
            let pat = &pt.pat;
            let ty = concrete(&pt.ty, pos);
            params.push(quote!(#pat: #ty));
            args.push(quote!(#pat));
        }
        let ret = match &e.sig.output {
            syn::ReturnType::Default => TokenStream::new(),
            syn::ReturnType::Type(_, t) => {
                let t = qualified(quote!(#t), ident);
                quote!(-> #t)
            }
        };
        let attr: TokenStream = e
            .args
            .render()
            .parse()
            .map_err(|_| syn::Error::new_spanned(ident, "the export's arguments"))?;
        let unders = (0..*extra).map(|_| quote!(_));
        let doc = &e.doc;
        // A constant's module (its initializer stores it), from the table's `in "M"`.
        let module = if params.is_empty() {
            quote!($(, module = $module)?)
        } else {
            TokenStream::new()
        };
        fns.extend(quote! {
            #[doc = #doc]
            #[::lean_obj::lean_export(#attr #module)]
            pub fn #rust(#(#params),*) #ret {
                $crate $(:: $m)+ :: #rust ::<$rt, #(#unders),*>(#(#args),*)
            }
        });
    }
    if fns.is_empty() {
        return Ok(None);
    }
    let name = format_ident!("{}", instantiation_name(&lean));
    Ok(Some(quote! {
        #[doc(hidden)]
        #[macro_export]
        macro_rules! #name {
            ($rt:path, $($m:ident)::+ $(, $module:literal)?) => { #fns };
        }
    }))
}

/// The parts of `#[lean_struct("Lean.Name", ..)]`/`#[lean_enum(..)]` this module reads.
struct ItemHead {
    lean: String,
    inductive: bool,
    structure: bool,
}

impl Parse for ItemHead {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let lean = input.parse::<LitStr>()?.value();
        let (mut inductive, mut structure) = (false, false);
        while !input.is_empty() {
            input.parse::<Token![,]>()?;
            if input.is_empty() {
                break;
            }
            let k: Ident = input.parse()?;
            match k.to_string().as_str() {
                // A one-field structure's instances are a structure's, as are those of a type whose
                // values can hold a state (spec 003 FR27).
                "trivial" | "carries" => {}
                "inductive" => inductive = true,
                "structure" => structure = true,
                _ => {
                    // `ctor = ".."`, `view = V`, `api = A`, `state = n`.
                    input.parse::<Token![=]>()?;
                    let _: syn::Expr = input.parse()?;
                }
            }
        }
        Ok(ItemHead {
            lean,
            inductive,
            structure,
        })
    }
}

/// `Lean.instBEqMessageSeverity.beq` → `lean_inst_beq_message_severity_beq`; a character
/// outside ASCII is its code point (`cooper₁` → `cooper_u2081`, apart from `cooper`).
pub fn snake(decl: &str) -> String {
    let mut s = String::new();
    let mut prev_lower = false;
    for c in decl.chars() {
        if !c.is_ascii() {
            s.push_str(&format!("_u{:x}_", c as u32));
            prev_lower = false;
        } else if c.is_ascii_alphanumeric() {
            if c.is_ascii_uppercase() {
                if prev_lower {
                    s.push('_');
                }
                s.push(c.to_ascii_lowercase());
                prev_lower = false;
            } else {
                s.push(c);
                prev_lower = true;
            }
        } else {
            if !s.ends_with('_') {
                s.push('_');
            }
            prev_lower = false;
        }
    }
    s.trim_matches('_').to_string()
}

/// The derived exports of one `#[lean_struct]`/`#[lean_enum]` item, as written (its
/// `#[derive(Lean..)]` and `#[lean(..)]` attributes still on it). Empty when it is no such item, or
/// derives nothing exported here.
pub fn exports(item: &syn::Item) -> syn::Result<Vec<DerivedExport>> {
    let (attrs, ident, generics, enumeration) = match item {
        syn::Item::Struct(s) => (&s.attrs, &s.ident, &s.generics, None),
        syn::Item::Enum(e) => (
            &e.attrs,
            &e.ident,
            &e.generics,
            Some(
                e.variants
                    .iter()
                    .all(|v| matches!(v.fields, syn::Fields::Unit))
                    .then_some(e.variants.len()),
            ),
        ),
        _ => return Ok(Vec::new()),
    };
    let Some(head) = attrs.iter().find_map(|a| {
        let last = a.path().segments.last()?.ident.to_string();
        (last == "lean_struct" || last == "lean_enum").then_some(a)
    }) else {
        return Ok(Vec::new());
    };
    let head: ItemHead = head.parse_args()?;
    // A parametric type's instances take its type parameters' instances first (stage 3c), and its
    // eliminators are the same as a monomorphic type's (its parameters are erased). A one-field
    // structure's are a structure's: its handle is its field's object.
    let type_params: Vec<&Ident> = generics.type_params().map(|p| &p.ident).collect();
    let instances = generics.params.len() == type_params.len();
    // An enumeration: an enum of nullary constructors not marked an inductive or a structure.
    let enum_repr = match enumeration {
        Some(Some(n)) if !head.inductive && !head.structure => Some(if n < 1 << 8 {
            "u8"
        } else if n < 1 << 16 {
            "u16"
        } else {
            "u32"
        }),
        _ => None,
    };
    let mut derives = Vec::new();
    let mut rpc = false;
    let mut to_expr = false;
    for a in attrs.iter().filter(|a| a.path().is_ident("derive")) {
        let paths = a.parse_args_with(
            syn::punctuated::Punctuated::<syn::Path, Token![,]>::parse_terminated,
        )?;
        for p in paths {
            if let Some(id) = p.get_ident()
                && let Some(c) = CLASSES.iter().find(|(d, _, _)| id == d)
            {
                derives.push(*c);
            }
            rpc |= p.is_ident("LeanRpcEncodable");
            to_expr |= p.is_ident("LeanToExpr");
        }
    }
    let o = Overrides::read(attrs)?;
    let (ns, last) = match head.lean.rsplit_once('.') {
        Some((ns, last)) => (format!("{ns}."), last.to_string()),
        None => (String::new(), head.lean.clone()),
    };
    let mut out = Vec::new();
    for (_, class, method) in derives {
        if !instances || o.skip.iter().any(|c| c == class) {
            continue;
        }
        let inst =
            Overrides::named(&o.inst, class).unwrap_or_else(|| format!("{ns}inst{class}{last}"));
        let decl = Overrides::named(&o.decl, class).unwrap_or_else(|| format!("{inst}.{method}"));
        // `deriving Inhabited` on a private type: its `<inst>.default` is public, but the instance
        // itself private, in the type's private scope (`_private.M.0.<inst>`).
        let inst = match head.lean.split_once(".0.") {
            Some((scope, _))
                if class == "Inhabited"
                    && head.lean.starts_with("_private.")
                    && !inst.starts_with("_private.") =>
            {
                format!("{scope}.0.{inst}")
            }
            _ => inst,
        };
        if !type_params.is_empty() {
            let vias = (0..type_params.len()).map(|n| {
                let n = proc_macro2::Literal::usize_unsuffixed(n);
                quote!(::lean_types::derive_via::Via<#n>)
            });
            parametric(
                &Par {
                    ty: quote!(#ident<#(#vias),*>),
                    params: type_params.len(),
                    class,
                    decl: &decl,
                    inst: &inst,
                    borrowed: o.borrowed.iter().any(|c| c == class),
                    inst_fn: !o.no_inst.iter().any(|c| c == class),
                    structure: (matches!(item, syn::Item::Struct(_)) || head.structure)
                        && !recursive(item)
                        && !o.no_red.iter().any(|c| c == class),
                    no_red: o.no_red.iter().any(|c| c == class),
                },
                &mut out,
            );
            continue;
        }
        let cx = Cx {
            ty: ident,
            enum_repr,
            class,
            decl: &decl,
            inst: &inst,
            borrowed: if o.borrowed.iter().any(|c| c == class) {
                true
            } else if o.owned.iter().any(|c| c == class) {
                false
            } else {
                // Lean's borrow inference on the deriving handlers' code: the comparisons and the
                // hash read their arguments, `repr`, `toJson` and `fromJson?` consume them.
                matches!(class, "BEq" | "DecidableEq" | "Hashable" | "Ord")
            },
            inst_const: !o.no_inst.iter().any(|c| c == class),
            extra: o
                .extra
                .iter()
                .find(|(c, _)| c == class)
                .map_or(0, |(_, n)| *n),
            raw: is_raw(&head.lean),
            structure: (matches!(item, syn::Item::Struct(_)) || head.structure)
                && !recursive(item)
                && !o.no_red.iter().any(|c| c == class),
            // An empty structure is an enumeration of one variant in Rust.
            fieldless: match item {
                syn::Item::Struct(st) => st.fields.is_empty(),
                syn::Item::Enum(e) => {
                    head.structure
                        && e.variants
                            .iter()
                            .all(|v| matches!(v.fields, syn::Fields::Unit))
                }
                _ => false,
            },
            no_red: o.no_red.iter().any(|c| c == class),
            single: matches!(item, syn::Item::Enum(e)
                if e.variants.len() == 1 && matches!(e.variants[0].fields, syn::Fields::Unit)),
            extra_abi: {
                let tys = o
                    .extra_tys
                    .iter()
                    .find(|(c, _)| c == class)
                    .map(|(_, t)| t.clone())
                    .unwrap_or_default();
                let reprs = o
                    .extra_reprs
                    .iter()
                    .find(|(c, _)| c == class)
                    .map(|(_, r)| r.clone())
                    .unwrap_or_default();
                tys.iter()
                    .enumerate()
                    .map(|(i, t)| {
                        let repr = reprs.get(i).cloned().flatten();
                        let text = quote!(#t).to_string().replace(' ', "");
                        let borrowed = text.starts_with('&');
                        let scalar = repr.is_some()
                            || ["bool", "u8", "u16", "u32", "u64", "usize", "f64"]
                                .contains(&text.as_str());
                        (repr.as_deref().and_then(static_repr), scalar, borrowed)
                    })
                    .collect()
            },
        };
        cx.emit(&mut out);
    }
    // `deriving RpcEncodable`'s `enc` and `dec`, named after the instance (its macro scopes).
    if rpc
        && instances
        && type_params.is_empty()
        && let Some(inst) = Overrides::named(&o.inst, "RpcEncodable")
    {
        rpc_encodable(
            ident,
            &inst,
            o.borrowed.iter().any(|c| c == "RpcEncodable"),
            &mut out,
        );
    }
    // `deriving ToExpr`'s `toExpr` (its instance object, over it and `toTypeExpr`, is a closed
    // constant, spec 016).
    if to_expr && instances && type_params.is_empty() {
        let inst =
            Overrides::named(&o.inst, "ToExpr").unwrap_or_else(|| format!("{ns}instToExpr{last}"));
        let decl = format!("{inst}.toExpr");
        let rust = format_ident!("{}", snake(&decl));
        out.push(DerivedExport {
            lean: decl.clone(),
            kind: DerivedKind::Fn {
                rust: rust.clone(),
                extra: 0,
            },
            sig: syn::parse_quote!(fn #rust<R>(x: #ident) -> ::lean_types::lean::expr::Expr),
            args: ExportArgs {
                lean: decl.clone(),
                ..ExportArgs::default()
            },
            body: quote!({ <#ident as ::lean_types::derive_expr::ToExpr>::to_expr(&x) }),
            doc: format!("`{decl}`: `deriving ToExpr`'s `toExpr` (spec 002 FR17)."),
        });
    }
    // The eliminators Lean generates for a type of several constructors (`T.c.elim`,
    // `T.ctorElim`: `Lean.Meta.Constructions.CtorElim`), unless `skip(Elim)`.
    if let syn::Item::Enum(e) = item
        && e.variants.len() > 1
        && !head.structure
        && !o.skip.iter().any(|c| c == "Elim")
    {
        // An inductive family's value parameters (LCNF's `Code (pu : Purity)`), before the motive:
        // `extra(Elim = [Purity as u8])`.
        let index: Vec<Option<String>> = o
            .extra_reprs
            .iter()
            .find(|(c, _)| c == "Elim")
            .map(|(_, r)| r.clone())
            .unwrap_or_default();
        // A value parameter the eliminators borrow (`extra(Elim = [&::lean_obj::Obj])`: the
        // Markdown types' `s : String.Slice`) gives them a boxed form.
        let index_borrowed = o
            .extra_tys
            .iter()
            .find(|(c, _)| c == "Elim")
            .is_some_and(|(_, tys)| tys.iter().any(|t| matches!(t, syn::Type::Reference(_))));
        elims(
            &head.lean,
            enum_repr,
            is_raw(&head.lean),
            o.borrowed.iter().any(|c| c == "Elim"),
            &index,
            index_borrowed,
            e,
            &mut out,
        )?;
    }
    Ok(out)
}

/// `name` with `suffix` appended, before a hygienic name's macro scopes (`._@.`), as Lean's
/// `Name.append` keeps them last.
fn scoped(name: &str, suffix: &str) -> String {
    match name.find("._@.") {
        Some(i) => format!("{}.{suffix}{}", &name[..i], &name[i..]),
        None => format!("{name}.{suffix}"),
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

/// One stored field as an eliminator passes it to its continuation: an object field, a scalar
/// boxed as a scalar (`acc`, offset), a scalar boxed in an object (`Boxed<T>`), a `USize` slot.
#[derive(Debug, PartialEq)]
pub enum ElimVal {
    Obj(usize),
    Small(&'static str, usize),
    Boxed(&'static str, usize),
    USize(usize),
}

/// The Lean constructor (last component) a variant is (`#[lean("..")]`, else its name with a lower
/// case first letter), as `#[lean_enum]` reads it.
fn variant_short(v: &syn::Variant) -> syn::Result<String> {
    let mut short = None;
    for a in v.attrs.iter().filter(|a| a.path().is_ident("lean")) {
        a.parse_args_with(|input: ParseStream| {
            while !input.is_empty() {
                if input.peek(LitStr) {
                    short = Some(input.parse::<LitStr>()?.value());
                } else if input.peek(Token![fn]) {
                    // `fn = name`.
                    input.parse::<Token![fn]>()?;
                    input.parse::<Token![=]>()?;
                    let _: Ident = input.parse()?;
                } else {
                    // `proofs = 1`, for `Hashable`.
                    let _: Ident = input.parse()?;
                    input.parse::<Token![=]>()?;
                    let _: syn::LitInt = input.parse()?;
                }
                if !input.is_empty() {
                    input.parse::<Token![,]>()?;
                }
            }
            Ok(())
        })?;
    }
    Ok(short.unwrap_or_else(|| lower_first(&v.ident.to_string())))
}

/// The values an eliminator passes for a variant's stored fields, in Lean's order: each field's
/// place by lean-layout, from its type as `#[lean_struct]` reads it (`#[lean(scalar = R)]` for an
/// enumeration).
pub fn elim_vals(fields: &syn::Fields) -> syn::Result<Vec<ElimVal>> {
    use crate::layout::{FieldKind, Place};
    let mut kinds = Vec::new();
    let mut boxing = Vec::new();
    for f in fields.iter() {
        let mut scalar = None;
        for a in f.attrs.iter().filter(|a| a.path().is_ident("lean")) {
            a.parse_args_with(|input: ParseStream| {
                while !input.is_empty() {
                    if input.peek(LitStr) {
                        input.parse::<LitStr>()?;
                    } else {
                        let k: Ident = input.parse()?;
                        // `char`: a `Char` (its `u32`, the type's own layout).
                        if k != "char" {
                            input.parse::<Token![=]>()?;
                            scalar = Some(input.parse::<Ident>()?.to_string());
                        }
                    }
                    if !input.is_empty() {
                        input.parse::<Token![,]>()?;
                    }
                }
                Ok(())
            })?;
        }
        let ty = match &f.ty {
            syn::Type::Path(p) if p.qself.is_none() => p
                .path
                .get_ident()
                .map(|i| i.to_string())
                .unwrap_or_default(),
            _ => String::new(),
        };
        let (kind, b): (FieldKind, Option<(bool, &'static str)>) =
            match scalar.as_deref().unwrap_or(ty.as_str()) {
                "bool" | "u8" | "i8" => (FieldKind::Scalar(1), Some((false, "u8"))),
                "u16" | "i16" => (FieldKind::Scalar(2), Some((false, "u16"))),
                "u32" | "i32" => (FieldKind::Scalar(4), Some((false, "u32"))),
                "f32" => (FieldKind::Scalar(4), Some((true, "f32"))),
                "u64" | "i64" => (FieldKind::Scalar(8), Some((true, "u64"))),
                "f64" => (FieldKind::Scalar(8), Some((true, "f64"))),
                "usize" | "isize" => (FieldKind::USize, None),
                _ => (FieldKind::Object, None),
            };
        kinds.push(kind);
        boxing.push(b);
    }
    let l = crate::layout::layout(&kinds).map_err(|e| syn::Error::new(Span::call_site(), e))?;
    Ok(l.places
        .iter()
        .zip(boxing)
        .map(|(p, b)| match (p, b) {
            (Place::Object(i), _) => ElimVal::Obj(*i),
            (Place::USize { index, .. }, _) => ElimVal::USize(*index),
            (Place::Scalar { offset, .. }, Some((true, t))) => ElimVal::Boxed(t, *offset),
            (Place::Scalar { offset, .. }, Some((false, acc))) => ElimVal::Small(acc, *offset),
            (Place::Scalar { offset, .. }, None) => ElimVal::Small("u8", *offset),
        })
        .collect())
}

/// `deriving RpcEncodable` (Lean/Server/Rpc/Deriving.lean): the instance's `enc` and `dec`, local
/// definitions the handler names after the instance, before its macro scopes
/// (`<ns>.instRpcEncodable<T>.enc._@…`), from `inst(RpcEncodable = "<ns>.instRpcEncodable<T>._@…")`.
/// Each runs lean-derive's impl at the runtime `R`. `enc` takes the value (borrowed under
/// `borrowed(RpcEncodable)`, where Lean's borrow inference only reads it) and the store, and
/// returns the pair of the JSON and the store; `dec` takes the JSON and the store (borrowed), and
/// returns `Except String α`. The instance object is a closed constant (spec 016).
fn rpc_encodable(ty: &Ident, inst: &str, borrowed: bool, out: &mut Vec<DerivedExport>) {
    let store = quote!(::lean_types::lean::server::rpc::basic::RpcObjectStore);
    let json = quote!(::lean_types::lean::data::json::basic::Json);
    let class = quote!(::lean_types::derive_rpc::RpcEncodable);
    let rt = quote!(R: ::lean_types::derive_rpc::RpcRt);
    let enc = scoped(inst, "enc");
    let rust = format_ident!("{}", snake(&enc));
    let (a_ty, a) = if borrowed {
        (quote!(&#ty), quote!(a))
    } else {
        (quote!(#ty), quote!(&a))
    };
    out.push(DerivedExport {
        lean: enc.clone(),
        kind: DerivedKind::Fn {
            rust: rust.clone(),
            extra: 0,
        },
        sig: syn::parse_quote!(fn #rust<#rt>(a: #a_ty, st: #store) -> ::lean_obj::Obj),
        args: ExportArgs {
            lean: enc.clone(),
            boxed: borrowed,
            ..ExportArgs::default()
        },
        body: quote!({
            let mut st = st;
            let j = <#ty as #class>::rpc_encode::<R>(#a, &mut st);
            ::lean_obj::Obj::new_ctor(
                0,
                [::lean_obj::Value::into_obj(j), ::lean_obj::Value::into_obj(st)],
                0,
            )
            .finish()
        }),
        doc: format!("`{enc}`: `deriving RpcEncodable`'s `enc` (spec 002 FR17)."),
    });
    let dec = scoped(inst, "dec");
    let rust = format_ident!("{}", snake(&dec));
    out.push(DerivedExport {
        lean: dec.clone(),
        kind: DerivedKind::Fn {
            rust: rust.clone(),
            extra: 0,
        },
        sig: syn::parse_quote!(fn #rust<#rt>(j: #json, st: &#store) -> ::lean_obj::Obj),
        args: ExportArgs {
            lean: dec.clone(),
            boxed: true,
            ..ExportArgs::default()
        },
        body: quote!({
            ::lean_obj::Value::into_obj(::lean_types::derive::except(
                <#ty as #class>::rpc_decode::<R>(&j, st),
            ))
        }),
        doc: format!("`{dec}`: `deriving RpcEncodable`'s `dec` (spec 002 FR17)."),
    });
}

/// The eliminators of `e` (Lean name `lean`): `T.c.elim` per constructor and `T.ctorElim`, as
/// Lean's IR has them. An enumeration's return their continuation (`k`, borrowed); an
/// inductive's case on the value (owned, or borrowed with `borrowed(Elim)`) and apply the
/// continuation (owned) to the constructor's fields, a nullary constructor's being `k` itself.
/// Each is generic over the runtime, then over its arguments' types, as abi-gen's were. An
/// inductive family's value parameters (`index`, each an enumeration's representation or an
/// object) come first, unread: `extra(Elim = [..])`'s types (`P0`, ..), one of them borrowed when
/// `index_borrowed` (a boxed form then).
#[allow(clippy::too_many_arguments)]
fn elims(
    lean: &str,
    enum_repr: Option<&'static str>,
    raw: bool,
    borrowed: bool,
    index: &[Option<String>],
    index_borrowed: bool,
    e: &syn::ItemEnum,
    out: &mut Vec<DerivedExport>,
) -> syn::Result<()> {
    let enumeration = enum_repr.is_some();
    // A parametric type's eliminators take its type parameters first, erased, then its value
    // parameters.
    let n = e.generics.type_params().count();
    let m = index.len();
    let idx_names: Vec<Ident> = (0..m).map(|i| format_ident!("_p{i}")).collect();
    let idx_tys: Vec<Ident> = (0..m).map(|i| format_ident!("P{i}")).collect();
    let value = quote!(::lean_obj::Value);
    let obj = quote!(::lean_obj::Obj);
    let mut arms = TokenStream::new();
    let mut shorts = Vec::new();
    for (tag, v) in e.variants.iter().enumerate() {
        shorts.push(variant_short(v)?);
        if enumeration {
            continue;
        }
        let vals = elim_vals(&v.fields)?;
        let lit = proc_macro2::Literal::usize_unsuffixed;
        let arm = if vals.is_empty() {
            quote!(k)
        } else {
            let args = vals.iter().map(|val| match val {
                ElimVal::Obj(i) => {
                    let i = lit(*i);
                    quote!(x.ctor().expect("a constructor").field(#i).clone())
                }
                ElimVal::Small(acc, off) => {
                    let (acc, off) = (Ident::new(acc, Span::call_site()), lit(*off));
                    quote!(#obj::boxed(x.ctor().expect("a constructor").#acc(#off) as usize))
                }
                ElimVal::Boxed(t, off) => {
                    let (t, off) = (Ident::new(t, Span::call_site()), lit(*off));
                    quote!(#value::into_obj(<::lean_types::Boxed<#t> as ::lean_types::BoxedApi<#t>>::new(
                        x.ctor().expect("a constructor").#t(#off),
                    )))
                }
                ElimVal::USize(i) => {
                    let i = lit(*i);
                    quote!(#value::into_obj(
                        <::lean_types::Boxed<usize> as ::lean_types::BoxedApi<usize>>::new(
                            x.ctor().expect("a constructor").usize(#i),
                        )
                    ))
                }
            });
            quote!(<::lean_obj::closure::Closure as #value>::cast_ref(&k).apply(vec![#(#args),*]))
        };
        let tag = proc_macro2::Literal::usize_unsuffixed(tag);
        arms.extend(quote!(#tag => #arm,));
    }
    let case = |x: &Ident, k: &Ident| {
        let hold = if borrowed {
            quote!(let x: &#obj = #value::as_obj(#x);)
        } else {
            quote!(let x: #obj = #value::into_obj(#x);)
        };
        quote!({
            #hold
            let k: #obj = #value::into_obj(#k);
            match x.unbox().unwrap_or_else(|| usize::from(x.tag().expect("an object"))) {
                #arms
                _ => unreachable!("a constructor of the type"),
            }
        })
    };
    // Their C ABI, as Lean's compiler makes it (`T.c.elim {motive} t h alt`, `T.ctorElim {motive}
    // ctorIdx t h k`): the motive and the proof erased; the value an enumeration's index (typed
    // as the enumeration, unless the ports type the type raw); a boxed form when an argument is
    // borrowed or a scalar; a reduced-arity form over the arguments the body reads (an
    // enumeration's value is not one of them).
    let abi = |decl: &str, erased: Vec<usize>, value: usize, k: usize, boxed_full: bool| {
        let erased: Vec<usize> = (0..n)
            .chain(erased.into_iter().map(|i| i + n + m))
            .collect();
        let (value, k) = (value + n + m, k + n + m);
        let k_borrowed = enumeration;
        let mut red = Vec::new();
        if !enumeration {
            red.push(crate::RedItem::Param {
                index: value,
                borrowed,
            });
        }
        red.push(crate::RedItem::Param {
            index: k,
            borrowed: k_borrowed,
        });
        // A value parameter that is an enumeration's representation is a scalar argument.
        let mut reprs: Vec<(usize, String)> = index
            .iter()
            .enumerate()
            .filter_map(|(i, r)| r.clone().map(|r| (n + i, r)))
            .collect();
        if let Some(r) = enum_repr
            && !raw
        {
            reprs.push((value, r.to_string()));
        }
        ExportArgs {
            lean: decl.to_string(),
            erased,
            boxed: boxed_full || enumeration || borrowed || index_borrowed || !reprs.is_empty(),
            red_arg: Some(red),
            red_arg_boxed: enumeration || borrowed,
            reprs,
            ..ExportArgs::default()
        }
    };
    let push = |out: &mut Vec<DerivedExport>,
                decl: String,
                sig: syn::Signature,
                extra: usize,
                body: TokenStream,
                args: ExportArgs| {
        let rust = sig.ident.clone();
        out.push(DerivedExport {
            lean: decl.clone(),
            kind: DerivedKind::Fn { rust, extra },
            sig,
            args,
            body,
            doc: format!("`{decl}`: an eliminator (spec 016)."),
        });
    };
    // An enumeration's value: the enumeration (its index in C), or for raw ports any index.
    let ty_name = &e.ident;
    let (ev, ev_gen) = if raw {
        (quote!(A2), quote!(A2: ::lean_types::BoxedScalar,))
    } else {
        (quote!(#ty_name), quote!())
    };
    let t2 = if borrowed { quote!(&A2) } else { quote!(A2) };
    let t3 = if borrowed { quote!(&A3) } else { quote!(A3) };
    for short in &shorts {
        let decl = scoped(lean, &format!("{short}.elim"));
        let f = format_ident!("{}", snake(&decl));
        let args = abi(&decl, vec![0, 2], 1, 3, false);
        if enumeration {
            push(
                out,
                decl,
                syn::parse_quote!(
                    fn #f<R, #(#idx_tys,)* #ev_gen A4: #value>(
                        #(#idx_names: #idx_tys,)* _x_2: #ev, x_4: &A4
                    ) -> #obj
                ),
                m + if raw { 2 } else { 1 },
                quote!({ #value::as_obj(x_4).clone() }),
                args,
            );
        } else {
            let (x, k) = (format_ident!("x_2"), format_ident!("x_4"));
            push(
                out,
                decl,
                syn::parse_quote!(
                    fn #f<R, #(#idx_tys,)* A2: #value, A4: #value>(
                        #(#idx_names: #idx_tys,)* x_2: #t2, x_4: A4
                    ) -> #obj
                ),
                m + 2,
                case(&x, &k),
                args,
            );
        }
    }
    let decl = scoped(lean, "ctorElim");
    // `T.ctor.elim` (a constructor named `ctor`) takes `T.ctorElim`'s Rust name.
    let f = if shorts.iter().any(|s| s == "ctor") {
        format_ident!("{}_idx", snake(&decl))
    } else {
        format_ident!("{}", snake(&decl))
    };
    // The constructor index (`&Nat`) is borrowed: always a boxed form.
    let args = abi(&decl, vec![0, 3], 2, 4, true);
    if enumeration {
        let ev3 = if raw { quote!(A3) } else { quote!(#ty_name) };
        let ev3_gen = if raw {
            quote!(A3: ::lean_types::BoxedScalar,)
        } else {
            quote!()
        };
        push(
            out,
            decl,
            syn::parse_quote!(
                fn #f<R, #(#idx_tys,)* A2: #value, #ev3_gen A5: #value>(
                    #(#idx_names: #idx_tys,)* _x_2: &A2, _x_3: #ev3, x_5: &A5
                ) -> #obj
            ),
            m + if raw { 3 } else { 2 },
            quote!({ #value::as_obj(x_5).clone() }),
            args,
        );
    } else {
        let (x, k) = (format_ident!("x_3"), format_ident!("x_5"));
        push(
            out,
            decl,
            syn::parse_quote!(
                fn #f<R, #(#idx_tys,)* A2: #value, A3: #value, A5: #value>(
                    #(#idx_names: #idx_tys,)* _x_2: &A2, x_3: #t3, x_5: A5
                ) -> #obj
            ),
            m + 3,
            case(&x, &k),
            args,
        );
    }
    Ok(())
}

/// One derived class of a parametric type (stage 3c).
struct Par<'a> {
    /// The type at its parameters' [`Via`]s (`LOption<Via<0>>`).
    ty: TokenStream,
    /// Its number of type parameters, each with an instance of the class.
    params: usize,
    class: &'a str,
    decl: &'a str,
    inst: &'a str,
    /// Whether the method borrows its values (else owned, as Lean's borrow inference leaves
    /// values a parametric instance hands its parameters' instances).
    borrowed: bool,
    /// Whether `Inhabited`'s instance is the derive's (a function of the parameters' instances).
    inst_fn: bool,
    /// A structure (its `Repr` ignores the precedence), unless `no_red`.
    structure: bool,
    /// `no_red(C)`: no reduced-arity form.
    no_red: bool,
}

/// A parametric type's derived functions: each takes its type parameters' instances, then its
/// values (all of generic types, as abi-gen's translations of their IR), and runs lean-derive's
/// generic impl at the parameters' `Via`s with those instances in scope
/// (`::lean_types::derive_via::with_insts`). The instance of a class with a method is the closure
/// over it with the instances fixed: abi-gen's still.
fn parametric(p: &Par, out: &mut Vec<DerivedExport>) {
    let value = quote!(::lean_obj::Value);
    let t = &p.ty;
    let insts: Vec<Ident> = (0..p.params).map(|i| format_ident!("i{i}")).collect();
    let inst_tys: Vec<Ident> = (0..p.params).map(|i| format_ident!("I{i}")).collect();
    // The values: (name, generic type, converted to `ty`); FromJson's Json and Repr's precedence
    // are other types.
    let mut gens: Vec<TokenStream> = inst_tys.iter().map(|g| quote!(#g: #value)).collect();
    let mut params: Vec<TokenStream> = insts
        .iter()
        .zip(&inst_tys)
        .map(|(i, g)| quote!(#i: #g))
        .collect();
    let mut convs = TokenStream::new();
    let mut val = |name: &str, ty: TokenStream, borrowed: bool| -> TokenStream {
        let n = format_ident!("{name}");
        let g = format_ident!("V{}", gens.len() - p.params);
        gens.push(quote!(#g: #value));
        if borrowed {
            params.push(quote!(#n: &#g));
            convs.extend(quote!(let #n: &#ty = <#ty as #value>::cast_ref(#value::as_obj(#n));));
            quote!(#n)
        } else {
            params.push(quote!(#n: #g));
            convs.extend(quote!(let #n: #ty = <#ty as #value>::from_obj(#value::into_obj(#n));));
            quote!(&#n)
        }
    };
    let (ret, call) = match p.class {
        "BEq" | "DecidableEq" | "Ord" => {
            let (a, b) = (
                val("a", t.clone(), p.borrowed),
                val("b", t.clone(), p.borrowed),
            );
            match p.class {
                "BEq" => (quote!(bool), quote!(::lean_types::derive::BEq::beq(#a, #b))),
                "DecidableEq" => (
                    quote!(bool),
                    quote!(::lean_types::derive::DecEq::dec_eq(#a, #b)),
                ),
                _ => (
                    quote!(::lean_types::init::data::ord::basic::Ordering),
                    quote!(::lean_types::derive::lean_ordering(::lean_types::derive::LeanOrd::ord(#a, #b))),
                ),
            }
        }
        "Hashable" => {
            let x = val("x", t.clone(), p.borrowed);
            (
                quote!(u64),
                quote!(::lean_types::derive::Hashable::hash(#x)),
            )
        }
        "Repr" => {
            let x = val("x", t.clone(), p.borrowed);
            let prec = val("prec", quote!(::lean_obj::Nat), true);
            (
                quote!(::lean_types::init::data::format::basic::Format),
                quote!(::lean_types::derive::Repr::repr_prec::<R>(#x, ::lean_types::derive::prec_of(#prec))),
            )
        }
        "ToJson" => {
            let x = val("x", t.clone(), p.borrowed);
            (
                quote!(::lean_types::lean::data::json::basic::Json),
                quote!(::lean_types::derive::ToJson::to_json::<R>(#x)),
            )
        }
        "FromJson" => {
            let j = val(
                "j",
                quote!(::lean_types::lean::data::json::basic::Json),
                p.borrowed,
            );
            (
                quote!(::lean_types::init::prelude::Except<::lean_obj::LString, #t>),
                quote!(::lean_types::derive::except(<#t as ::lean_types::derive::FromJson>::from_json::<R>(#j))),
            )
        }
        "Inhabited" => (
            quote!(#t),
            quote!(<#t as ::lean_types::derive::Inhabited>::default_value()),
        ),
        _ => return,
    };
    let bound = match p.class {
        "ToJson" | "FromJson" => quote!(R: ::lean_types::derive::JsonRt),
        "Repr" => quote!(R: ::lean_types::derive::ReprRt),
        _ => quote!(R),
    };
    let extra = gens.len();
    let body = quote!({
        ::lean_types::derive_via::with_insts(::std::vec![#(#value::into_obj(#insts)),*], || {
            #convs
            #call
        })
    });
    // A scalar result (a comparison's `Bool`/`Ordering`, a hash's `UInt64`) also needs boxed forms.
    let scalar_ret = matches!(p.class, "BEq" | "DecidableEq" | "Hashable" | "Ord");
    let mut emit = |lean: &str, ret: TokenStream, body: TokenStream, doc: String| {
        let rust = format_ident!("{}", snake(lean));
        // A structure's `reprPrec` ignores its precedence (the last argument).
        let kept = if p.class == "Repr" && p.structure {
            params.len().saturating_sub(1)
        } else {
            params.len()
        };
        let red: Vec<crate::RedItem> = params
            .iter()
            .take(kept)
            .enumerate()
            .map(|(i, t)| crate::RedItem::Param {
                index: p.params + i,
                borrowed: t.to_string().contains(": &"),
            })
            .collect();
        let any_borrowed = params.iter().any(|t| t.to_string().contains(": &"));
        let sig: syn::Signature =
            syn::parse_quote!(fn #rust<#bound, #(#gens),*>(#(#params),*) -> #ret);
        out.push(DerivedExport {
            lean: lean.to_string(),
            kind: DerivedKind::Fn { rust, extra },
            sig,
            // The type parameters are erased arguments (`_ O`) before the instances, which
            // gives the declaration a boxed form, and a reduced-arity form (`_redArg`) without
            // them (boxed when an argument is borrowed).
            args: ExportArgs {
                lean: lean.to_string(),
                erased: (0..p.params).collect(),
                boxed: scalar_ret || any_borrowed,
                red_arg: (p.params > 0 && !p.no_red).then(|| red.clone()),
                red_arg_boxed: p.params > 0
                    && !p.no_red
                    && (scalar_ret
                        || red
                            .iter()
                            .any(|r| matches!(r, crate::RedItem::Param { borrowed: true, .. }))),
                ret_repr: (p.class == "Ord").then(|| "u8".to_string()),
                ..ExportArgs::default()
            },
            body,
            doc,
        });
    };
    emit(
        p.decl,
        ret,
        body,
        format!(
            "`{}`: over its type parameters' instances (spec 016).",
            p.decl
        ),
    );
    // `Inhabited`'s instance is its default (a one-field class is its field).
    if p.class == "Inhabited" && p.inst_fn {
        emit(
            p.inst,
            quote!(::lean_types::init::prelude::Inhabited<#t>),
            quote!({
                ::lean_types::derive_via::with_insts(::std::vec![#(#value::into_obj(#insts)),*], || {
                    <::lean_types::init::prelude::Inhabited<#t> as ::lean_types::init::prelude::InhabitedApi<#t>>::mk(
                        <#t as ::lean_types::derive::Inhabited>::default_value(),
                    )
                })
            }),
            format!("`{}`: its default (spec 016).", p.inst),
        );
    }
}

/// Whether ports type the values of Lean type `lean` raw, an enumeration's as its index and an
/// object's as `Obj`: Lake's (abi-gen's port blocks give Lake's modules no views).
fn is_raw(lean: &str) -> bool {
    lean.starts_with("Lake.") || lean.starts_with("_private.Lake.")
}

struct Cx<'a> {
    ty: &'a Ident,
    /// An enumeration's representation (`u8`), or `None` for an object.
    enum_repr: Option<&'static str>,
    class: &'a str,
    decl: &'a str,
    inst: &'a str,
    /// Whether the method borrows the value (an object; FromJson: its `Json`).
    borrowed: bool,
    inst_const: bool,
    /// The type's value parameters the method takes first, unread.
    extra: usize,
    /// The ports type the values raw ([`is_raw`]): the method takes any value of the right
    /// representation (a generic parameter) and reads it as the type.
    raw: bool,
    /// A structure (its `Repr` ignores the precedence).
    structure: bool,
    /// A structure with no field (its JSON instances ignore their argument).
    fieldless: bool,
    /// `no_red(C)`: no reduced-arity form.
    no_red: bool,
    /// An enumeration of one constructor: its methods do not read its values.
    single: bool,
    /// Each leading `extra` parameter's representation when an enumeration passed as its index,
    /// whether it is a scalar, and whether it is borrowed (`extra(C = [..])`).
    extra_abi: Vec<(Option<&'static str>, bool, bool)>,
}

/// Whether a field of `item` holds `item`'s own type (a recursive type: Lean's deriving handler
/// writes its `Repr` as an auxiliary function that hands the precedence down).
fn recursive(item: &syn::Item) -> bool {
    let (ident, fields): (&Ident, Vec<&syn::Field>) = match item {
        syn::Item::Struct(s) => (&s.ident, s.fields.iter().collect()),
        syn::Item::Enum(e) => (
            &e.ident,
            e.variants.iter().flat_map(|v| v.fields.iter()).collect(),
        ),
        _ => return false,
    };
    // The type named unqualified (`Part<T0, T1, T2>`): another module's type of the same name is
    // a path (`crate::init::prelude::Syntax`).
    fn mentions(t: TokenStream, ident: &Ident) -> bool {
        let mut after_colon = false;
        for tt in t {
            match tt {
                proc_macro2::TokenTree::Ident(i) => {
                    if i == *ident && !after_colon {
                        return true;
                    }
                    after_colon = false;
                }
                proc_macro2::TokenTree::Group(g) => {
                    if mentions(g.stream(), ident) {
                        return true;
                    }
                    after_colon = false;
                }
                proc_macro2::TokenTree::Punct(p) => after_colon = p.as_char() == ':',
                proc_macro2::TokenTree::Literal(_) => after_colon = false,
            }
        }
        false
    }
    fields.iter().any(|f| {
        let ty = &f.ty;
        mentions(quote!(#ty), ident)
    })
}

/// A representation's name as a static string (`u8`), as [`Param`] keeps it.
fn static_repr(r: &str) -> Option<&'static str> {
    ["u8", "u16", "u32", "u64", "usize"]
        .into_iter()
        .find(|x| *x == r)
}

/// One parameter: its Rust type, whether it is passed borrowed, and its representation; a raw
/// value's generic parameter and bound, and the statement that reads it as its type.
struct Param {
    name: Ident,
    ty: TokenStream,
    borrowed: bool,
    scalar: Option<&'static str>,
    generic: Option<(Ident, TokenStream)>,
    read: TokenStream,
}

impl Cx<'_> {
    /// The value parameter `name` of the type.
    fn value(&self, name: &str) -> Param {
        let t = self.ty;
        let n = format_ident!("{name}");
        if self.raw {
            // Any value of the representation: an index, or an object.
            let g = format_ident!("V{}", name.to_uppercase());
            return match self.enum_repr {
                Some(r) => Param {
                    ty: quote!(#g),
                    borrowed: false,
                    scalar: Some(r),
                    generic: Some((g, quote!(::lean_types::BoxedScalar))),
                    read: quote!(let #n: #t = <#t as ::lean_types::BoxedScalar>::from_bits(
                        ::lean_types::BoxedScalar::to_bits(#n)
                    );),
                    name: n,
                },
                None if self.borrowed => Param {
                    ty: quote!(&#g),
                    borrowed: true,
                    scalar: None,
                    generic: Some((g, quote!(::lean_obj::Value))),
                    read: quote!(let #n: &#t = ::lean_obj::retype_ref(#n);),
                    name: n,
                },
                None => Param {
                    ty: quote!(#g),
                    borrowed: false,
                    scalar: None,
                    generic: Some((g, quote!(::lean_obj::Value))),
                    read: quote!(let #n: #t = ::lean_obj::retype(#n);),
                    name: n,
                },
            };
        }
        match self.enum_repr {
            Some(r) => Param {
                name: n,
                ty: quote!(#t),
                borrowed: false,
                scalar: Some(r),
                generic: None,
                read: TokenStream::new(),
            },
            None if self.borrowed => Param {
                name: n,
                ty: quote!(&#t),
                borrowed: true,
                scalar: None,
                generic: None,
                read: TokenStream::new(),
            },
            None => Param {
                name: n,
                ty: quote!(#t),
                borrowed: false,
                scalar: None,
                generic: None,
                read: TokenStream::new(),
            },
        }
    }

    /// A `&` of the value `p` (lean-derive's traits take `&self`).
    fn as_ref(p: &Param) -> TokenStream {
        let n = &p.name;
        if p.borrowed { quote!(#n) } else { quote!(&#n) }
    }

    /// The runtime parameter's bound for this class's functions.
    fn rt_bound(&self) -> TokenStream {
        match self.class {
            "ToJson" | "FromJson" => quote!(R: ::lean_types::derive::JsonRt),
            "Repr" => quote!(R: ::lean_types::derive::ReprRt),
            _ => quote!(R),
        }
    }

    /// The method: `params -> ret { body }`, `ret_scalar` for a scalar result (`Some(repr)` for
    /// an enumeration returned as its index), and the instance, the closure over it.
    #[allow(clippy::too_many_arguments)]
    fn method(
        &self,
        out: &mut Vec<DerivedExport>,
        params: Vec<Param>,
        ret: TokenStream,
        ret_scalar: Option<Option<&'static str>>,
        body: TokenStream,
        raw_ret: Option<TokenStream>,
        reduced: bool,
    ) {
        let rust = format_ident!("{}", snake(self.decl));
        let extras: Vec<Param> = (0..self.extra)
            .map(|i| {
                let g = format_ident!("P{i}");
                let (repr, _, borrowed) = self.extra_abi.get(i).copied().unwrap_or_default();
                Param {
                    name: format_ident!("_p{i}"),
                    ty: quote!(#g),
                    borrowed,
                    scalar: repr,
                    generic: None,
                    read: TokenStream::new(),
                }
            })
            .collect();
        let mut gens: Vec<TokenStream> = (0..self.extra)
            .map(|i| {
                let g = format_ident!("P{i}");
                quote!(#g)
            })
            .collect();
        let params: Vec<Param> = extras.into_iter().chain(params).collect();
        gens.extend(
            params
                .iter()
                .filter_map(|p| p.generic.as_ref().map(|(g, b)| quote!(#g: #b))),
        );
        // A raw value's method returning the type's objects (`fromJson?`'s `Except`): the ports'
        // raw type of its result.
        let (ret, body) = match raw_ret {
            Some(raw) => (raw.clone(), quote!(::lean_obj::retype::<#ret, #raw>(#body))),
            None => (ret, body),
        };
        let extra = gens.len();
        let reads: Vec<&TokenStream> = params.iter().map(|p| &p.read).collect();
        let body = quote!(#(#reads)* #body);
        let names: Vec<&Ident> = params.iter().map(|p| &p.name).collect();
        let tys: Vec<&TokenStream> = params.iter().map(|p| &p.ty).collect();
        let bound = self.rt_bound();
        let sig: syn::Signature =
            syn::parse_quote!(fn #rust<#bound, #(#gens),*>(#(#names: #tys),*) -> #ret);
        // ExplicitBoxing's `requiresBoxedVersion`: a scalar or borrowed argument, or a scalar
        // result, needs the boxed form closures call.
        let extra_boxed = self
            .extra_abi
            .iter()
            .any(|(_, scalar, borrowed)| *scalar || *borrowed);
        let boxed = !params.is_empty()
            && (ret_scalar.is_some()
                || extra_boxed
                || params.iter().any(|p| p.borrowed || p.scalar.is_some()));
        // The compiler's reduced-arity form (`_redArg`) of a method that ignores its trailing
        // arguments (a structure's `reprPrec`, its precedence): the value alone, with its boxed
        // form when the value is borrowed or a scalar.
        // The leading `extra` parameters are unread too, and a structure with no field's JSON
        // ignores its argument (`void` when nothing is left).
        let ignores_value = self.fieldless && matches!(self.class, "ToJson" | "FromJson");
        // An enumeration of one constructor: its values (its index) are not read.
        let single = self.single && self.class != "FromJson";
        let (red_arg, red_arg_boxed) = if self.no_red {
            (None, false)
        } else if single {
            let kept: Vec<(usize, &Param)> = params
                .iter()
                .enumerate()
                .skip(self.extra)
                .filter(|(_, p)| !["a", "b", "x"].contains(&p.name.to_string().as_str()))
                .collect();
            let items: Vec<crate::RedItem> = if kept.is_empty() {
                vec![crate::RedItem::Void]
            } else {
                kept.iter()
                    .map(|(i, p)| crate::RedItem::Param {
                        index: *i,
                        borrowed: p.borrowed,
                    })
                    .collect()
            };
            (Some(items), true)
        } else if reduced || self.extra > 0 || ignores_value {
            let end = if reduced {
                self.extra + 1
            } else {
                params.len()
            };
            let kept: Vec<(usize, &Param)> = if ignores_value {
                Vec::new()
            } else {
                params
                    .iter()
                    .enumerate()
                    .skip(self.extra)
                    .take(end - self.extra)
                    .collect()
            };
            let items: Vec<crate::RedItem> = if kept.is_empty() {
                vec![crate::RedItem::Void]
            } else {
                kept.iter()
                    .map(|(i, p)| crate::RedItem::Param {
                        index: *i,
                        borrowed: p.borrowed,
                    })
                    .collect()
            };
            let rboxed = kept.is_empty()
                || ret_scalar.is_some()
                || kept.iter().any(|(_, p)| p.borrowed || p.scalar.is_some());
            (Some(items), rboxed)
        } else {
            (None, false)
        };
        let args = ExportArgs {
            lean: self.decl.to_string(),
            boxed,
            red_arg,
            red_arg_boxed,
            // The ports type a raw type's enumerations as their index, no enumeration.
            reprs: if self.raw {
                Vec::new()
            } else {
                params
                    .iter()
                    .enumerate()
                    .filter_map(|(i, p)| p.scalar.map(|r| (i, r.to_string())))
                    .collect()
            },
            ret_repr: ret_scalar.flatten().map(str::to_string),
            ..ExportArgs::default()
        };
        out.push(DerivedExport {
            lean: self.decl.to_string(),
            kind: DerivedKind::Fn { rust, extra },
            sig,
            args,
            body: quote!({ #body }),
            doc: format!("`{}` (spec 016).", self.decl),
        });
        // The instance: a one-field class is its field, the closure over the method (its boxed
        // form when it has one) with no argument fixed.
        let class_ty = match self.class {
            "BEq" => quote!(::lean_types::init::prelude::BEq),
            "Hashable" => quote!(::lean_types::init::prelude::Hashable),
            "Repr" => quote!(::lean_types::init::data::repr::Repr),
            "Ord" => quote!(::lean_types::init::data::ord::basic::Ord),
            "ToJson" => quote!(::lean_types::lean::data::json::from_to_json::basic::ToJson),
            "FromJson" => quote!(::lean_types::lean::data::json::from_to_json::basic::FromJson),
            // `DecidableEq α` is a function type, no structure: abi-gen exported no instance.
            _ => return,
        };
        if !self.inst_const {
            return;
        }
        let t = self.ty;
        let ity = if self.enum_repr.is_some() {
            quote!(::lean_types::Boxed<#t>)
        } else {
            quote!(#t)
        };
        let irust = format_ident!("{}", snake(self.inst));
        out.push(DerivedExport {
            lean: self.inst.to_string(),
            kind: DerivedKind::Closure {
                method: self.decl.to_string(),
            },
            sig: syn::parse_quote!(fn #irust() -> #class_ty<#ity>),
            args: ExportArgs {
                lean: self.inst.to_string(),
                ..ExportArgs::default()
            },
            body: TokenStream::new(),
            doc: format!(
                "`{}`: the closure over its one method (spec 016).",
                self.inst
            ),
        });
    }

    fn emit(&self, out: &mut Vec<DerivedExport>) {
        let t = self.ty;
        let rt = quote!(R);
        match self.class {
            "BEq" | "DecidableEq" | "Ord" => {
                let (a, b) = (self.value("a"), self.value("b"));
                let (ra, rb) = (Self::as_ref(&a), Self::as_ref(&b));
                let (ret, scalar, body) = match self.class {
                    "BEq" => (
                        quote!(bool),
                        Some(None),
                        quote!(::lean_types::derive::BEq::beq(#ra, #rb)),
                    ),
                    // `Decidable` is a `Bool` at run time.
                    "DecidableEq" => (
                        quote!(bool),
                        Some(None),
                        quote!(::lean_types::derive::DecEq::dec_eq(#ra, #rb)),
                    ),
                    // The ports type a raw type's `Ordering` as its index.
                    _ if self.raw => (
                        quote!(u8),
                        Some(Some("u8")),
                        quote!(::lean_types::derive::lean_ordering(
                            ::lean_types::derive::LeanOrd::ord(#ra, #rb)
                        ) as u8),
                    ),
                    _ => (
                        quote!(::lean_types::init::data::ord::basic::Ordering),
                        Some(Some("u8")),
                        quote!(::lean_types::derive::lean_ordering(
                            ::lean_types::derive::LeanOrd::ord(#ra, #rb)
                        )),
                    ),
                };
                self.method(out, vec![a, b], ret, scalar, body, None, false);
            }
            "Hashable" => {
                let x = self.value("x");
                let rx = Self::as_ref(&x);
                self.method(
                    out,
                    vec![x],
                    quote!(u64),
                    Some(None),
                    quote!(::lean_types::derive::Hashable::hash(#rx)),
                    None,
                    false,
                );
            }
            "Repr" => {
                let x = self.value("x");
                let rx = Self::as_ref(&x);
                // `reprPrec x prec`: the precedence a borrowed `Nat`.
                let prec = Param {
                    name: format_ident!("prec"),
                    ty: quote!(&::lean_obj::Nat),
                    borrowed: true,
                    scalar: None,
                    generic: None,
                    read: TokenStream::new(),
                };
                self.method(
                    out,
                    vec![x, prec],
                    quote!(::lean_types::init::data::format::basic::Format),
                    None,
                    quote!(::lean_types::derive::Repr::repr_prec::<#rt>(
                        #rx,
                        ::lean_types::derive::prec_of(prec)
                    )),
                    None,
                    self.structure,
                );
            }
            "ToJson" => {
                let x = self.value("x");
                let rx = Self::as_ref(&x);
                self.method(
                    out,
                    vec![x],
                    quote!(::lean_types::lean::data::json::basic::Json),
                    None,
                    quote!(::lean_types::derive::ToJson::to_json::<#rt>(#rx)),
                    None,
                    false,
                );
            }
            "FromJson" => {
                let json = quote!(::lean_types::lean::data::json::basic::Json);
                let x = Param {
                    name: format_ident!("x"),
                    ty: if self.borrowed {
                        quote!(&#json)
                    } else {
                        json.clone()
                    },
                    borrowed: self.borrowed,
                    scalar: None,
                    generic: None,
                    read: TokenStream::new(),
                };
                let rx = Self::as_ref(&x);
                let out_ty = if self.enum_repr.is_some() {
                    quote!(::lean_types::Boxed<#t>)
                } else {
                    quote!(#t)
                };
                let except =
                    quote!(::lean_types::init::prelude::Except<::lean_obj::LString, #out_ty>);
                self.method(
                    out,
                    vec![x],
                    except.clone(),
                    None,
                    quote!(::lean_types::derive::except(
                        <#out_ty as ::lean_types::derive::FromJson>::from_json::<#rt>(#rx)
                    )),
                    self.raw.then(|| {
                        quote!(::lean_types::init::prelude::Except<::lean_obj::LString, ::lean_obj::Obj>)
                    }), false,
                );
            }
            "Inhabited" => self.inhabited(out),
            _ => {}
        }
    }

    /// `<inst>.default`, a constant (an enumeration's: its index), and the instance: a one-field
    /// class is its field, the same value (an enumeration's boxed in `Inhabited`'s object). Both
    /// functions, generic over the runtime as every derived function.
    fn inhabited(&self, out: &mut Vec<DerivedExport>) {
        let t = self.ty;
        let f = format_ident!("{}", snake(self.decl));
        let fi = format_ident!("{}", snake(self.inst));
        let doc_inst = format!(
            "`{}`: its default (a one-field class is its field; spec 016).",
            self.inst
        );
        // Over the type's value parameters, a function taking them unread.
        let gens: Vec<Ident> = (0..self.extra).map(|i| format_ident!("P{i}")).collect();
        let names: Vec<Ident> = (0..self.extra).map(|i| format_ident!("_p{i}")).collect();
        let fun = |out: &mut Vec<DerivedExport>,
                   lean: &str,
                   rust: &Ident,
                   ret: TokenStream,
                   body: TokenStream,
                   extra: usize,
                   doc: String| {
            let (g, n) = if extra > 0 {
                (&gens[..], &names[..])
            } else {
                (&[][..], &[][..])
            };
            // Over unread leading parameters: a boxed form when one is a scalar or borrowed, and a
            // reduced-arity form taking nothing.
            let args = if extra > 0 {
                ExportArgs {
                    lean: lean.to_string(),
                    boxed: self.extra_abi.iter().any(|(_, sc, b)| *sc || *b),
                    red_arg: Some(vec![crate::RedItem::Void]),
                    red_arg_boxed: true,
                    reprs: self
                        .extra_abi
                        .iter()
                        .enumerate()
                        .filter_map(|(i, (r, _, _))| r.map(|r| (i, r.to_string())))
                        .collect(),
                    ..ExportArgs::default()
                }
            } else {
                ExportArgs {
                    lean: lean.to_string(),
                    ..ExportArgs::default()
                }
            };
            out.push(DerivedExport {
                lean: lean.to_string(),
                kind: DerivedKind::Fn {
                    rust: rust.clone(),
                    extra,
                },
                sig: syn::parse_quote!(fn #rust<R, #(#g),*>(#(#n: #g),*) -> #ret),
                args,
                body: quote!({ #body }),
                doc,
            });
        };
        match self.enum_repr {
            Some(r) => {
                let r = Ident::new(r, Span::call_site());
                fun(
                    out,
                    self.decl,
                    &f,
                    quote!(#r),
                    quote!(<#t as ::lean_types::derive::Inhabited>::default_value() as #r),
                    0,
                    format!("`{}`: a scalar constant (spec 016).", self.decl),
                );
                if self.inst_const {
                    fun(
                        out,
                        self.inst,
                        &fi,
                        quote!(#r),
                        quote!(<#t as ::lean_types::derive::Inhabited>::default_value() as #r),
                        0,
                        doc_inst,
                    );
                }
            }
            None => {
                fun(
                    out,
                    self.decl,
                    &f,
                    quote!(#t),
                    quote!(<#t as ::lean_types::derive::Inhabited>::default_value()),
                    self.extra,
                    format!("`{}` (spec 016).", self.decl),
                );
                if self.inst_const {
                    fun(
                        out,
                        self.inst,
                        &fi,
                        quote!(::lean_types::init::prelude::Inhabited<#t>),
                        quote!(
                            <::lean_types::init::prelude::Inhabited<#t> as ::lean_types::init::prelude::InhabitedApi<#t>>::mk(
                                <#t as ::lean_types::derive::Inhabited>::default_value(),
                            )
                        ),
                        // Over the type's value parameters too (`Std.Time.Internal.UnitVal`'s).
                        self.extra,
                        doc_inst,
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016: an enumeration's derived exports, as abi-gen's derived pass wrote them: the
    /// method over the index (`repr`, a boxed form for closures), the instance the closure over
    /// its boxed form, an `Inhabited` default and instance as scalar constants.
    #[test]
    fn an_enumeration_s_instances_export_as_abi_gen_wrote_them() {
        let item: syn::Item = syn::parse_quote! {
            #[lean_obj::lean_enum("Lean.MessageSeverity")]
            #[derive(LeanToJson, LeanFromJson, LeanBEq, LeanInhabited)]
            #[lean(default = MessageSeverity::Information)]
            pub enum MessageSeverity { Information, Warning, Error }
        };
        let e = exports(&item).unwrap();
        let names: Vec<&str> = e.iter().map(|x| x.lean.as_str()).collect();
        assert_eq!(
            names,
            [
                "Lean.instToJsonMessageSeverity.toJson",
                "Lean.instToJsonMessageSeverity",
                "Lean.instFromJsonMessageSeverity.fromJson",
                "Lean.instFromJsonMessageSeverity",
                "Lean.instBEqMessageSeverity.beq",
                "Lean.instBEqMessageSeverity",
                "Lean.instInhabitedMessageSeverity.default",
                "Lean.instInhabitedMessageSeverity",
                "Lean.MessageSeverity.information.elim",
                "Lean.MessageSeverity.warning.elim",
                "Lean.MessageSeverity.error.elim",
                "Lean.MessageSeverity.ctorElim",
            ]
        );
        // An enumeration's eliminators return their continuation; the value is the enumeration
        // (its index in C), the motive and the proof erased, as Lean's compiler makes them.
        let sig = &e[11].sig;
        assert_eq!(
            quote::quote!(#sig).to_string().replace(' ', ""),
            "fnlean_message_severity_ctor_elim<R,A2:::lean_obj::Value,A5:::lean_obj::Value>(_x_2:&A2,_x_3:MessageSeverity,x_5:&A5)->::lean_obj::Obj"
        );
        assert!(matches!(e[11].kind, DerivedKind::Fn { extra: 2, .. }));
        assert_eq!(
            e[11].args.render().replace(' ', ""),
            "\"Lean.MessageSeverity.ctorElim\",erased=[0,3],boxed,red_arg(x4borrowed),red_arg_boxed,repr(x2=u8)"
        );
        let beq = &e[4];
        assert!(
            matches!(&beq.kind, DerivedKind::Fn { rust, extra: 0 } if rust == "lean_inst_beq_message_severity_beq")
        );
        assert_eq!(
            beq.args.render(),
            "\"Lean.instBEqMessageSeverity.beq\", boxed, repr(x0 = u8, x1 = u8)"
        );
        let sig = &beq.sig;
        assert_eq!(
            quote::quote!(#sig).to_string().replace(' ', ""),
            "fnlean_inst_beq_message_severity_beq<R,>(a:MessageSeverity,b:MessageSeverity)->bool"
        );
        assert!(
            matches!(&e[5].kind, DerivedKind::Closure { method } if method == "Lean.instBEqMessageSeverity.beq")
        );
        // fromJson? takes its Json owned and returns an object: no boxed form; it runs on the
        // swapping crate's JSON runtime.
        assert_eq!(
            e[2].args.render(),
            "\"Lean.instFromJsonMessageSeverity.fromJson\""
        );
        let sig = &e[2].sig;
        assert!(quote::quote!(#sig).to_string().contains("JsonRt"));
        assert!(matches!(e[7].kind, DerivedKind::Fn { .. }));
    }

    /// spec 016: an inductive's eliminators case on the value and apply the continuation to
    /// the constructor's stored fields in Lean's order, objects and scalars boxed as Lean's IR
    /// boxes them; a nullary constructor's arm is the continuation itself; `borrowed(Elim)`
    /// borrows the value, `skip(Elim)` leaves them out.
    #[test]
    fn an_inductive_s_eliminators_apply_the_continuation_to_its_fields() {
        let item: syn::Item = syn::parse_quote! {
            #[lean_obj::lean_enum("Lean.Foo")]
            pub enum Foo {
                Leaf,
                Node { size: u64, flag: bool, left: Foo, #[lean(scalar = u8)] sev: MessageSeverity, idx: usize },
                #[lean("ofNat")]
                Nat(lean_obj::Nat),
            }
        };
        let e = exports(&item).unwrap();
        let names: Vec<&str> = e.iter().map(|x| x.lean.as_str()).collect();
        assert_eq!(
            names,
            [
                "Lean.Foo.leaf.elim",
                "Lean.Foo.node.elim",
                "Lean.Foo.ofNat.elim",
                "Lean.Foo.ctorElim"
            ]
        );
        let body = e[1].body.to_string().replace(' ', "");
        assert!(body.contains("0=>k,"), "{body}");
        // `left` is object 0, `idx` USize slot 0, then the scalars past it: `size` 8 bytes at 8,
        // `flag` and `sev` bytes 16 and 17.
        assert!(
            body.contains(
                "1=><::lean_obj::closure::Closureas::lean_obj::Value>::cast_ref(&k).apply(vec![::lean_obj::Value::into_obj(<::lean_types::Boxed<u64>as::lean_types::BoxedApi<u64>>::new(x.ctor().expect(\"aconstructor\").u64(8),)),::lean_obj::Obj::boxed(x.ctor().expect(\"aconstructor\").u8(16)asusize),x.ctor().expect(\"aconstructor\").field(0).clone(),::lean_obj::Obj::boxed(x.ctor().expect(\"aconstructor\").u8(17)asusize),::lean_obj::Value::into_obj(<::lean_types::Boxed<usize>as::lean_types::BoxedApi<usize>>::new(x.ctor().expect(\"aconstructor\").usize(0),))])"
            ),
            "{body}"
        );
        assert!(
            body.contains("letx:::lean_obj::Obj=::lean_obj::Value::into_obj(x_2);"),
            "{body}"
        );
        let sig = &e[3].sig;
        assert_eq!(
            quote::quote!(#sig).to_string().replace(' ', ""),
            "fnlean_foo_ctor_elim<R,A2:::lean_obj::Value,A3:::lean_obj::Value,A5:::lean_obj::Value>(_x_2:&A2,x_3:A3,x_5:A5)->::lean_obj::Obj"
        );
        let borrowed: syn::Item = syn::parse_quote! {
            #[lean_obj::lean_enum("Lean.Foo")]
            #[lean(borrowed(Elim))]
            pub enum Foo { Leaf, Nat(lean_obj::Nat) }
        };
        let e = exports(&borrowed).unwrap();
        assert!(
            e[0].body
                .to_string()
                .replace(' ', "")
                .contains("letx:&::lean_obj::Obj=::lean_obj::Value::as_obj(x_2);")
        );
        let skipped: syn::Item = syn::parse_quote! {
            #[lean_obj::lean_enum("Lean.Foo")]
            #[lean(skip(Elim))]
            pub enum Foo { Leaf, Nat(lean_obj::Nat) }
        };
        assert!(exports(&skipped).unwrap().is_empty());
    }

    /// spec 016: an inductive family's eliminators over a borrowed value parameter
    /// (`extra(Elim = [&::lean_obj::Obj])`: the Markdown types' `s : String.Slice`) take it first,
    /// unread, and have a boxed form, as Lean's IR has them.
    #[test]
    fn eliminators_over_a_borrowed_value_parameter_have_a_boxed_form() {
        let item: syn::Item = syn::parse_quote! {
            #[lean_obj::lean_enum("Lean.Foo")]
            #[lean(extra(Elim = [&::lean_obj::Obj]))]
            pub enum Foo { Leaf, Node { n: lean_obj::Nat } }
        };
        let e = exports(&item).unwrap();
        assert_eq!(
            e[1].args.render().replace(' ', ""),
            "\"Lean.Foo.node.elim\",erased=[1,3],boxed,red_arg(x2,x4)"
        );
        assert_eq!(
            e[2].args.render().replace(' ', ""),
            "\"Lean.Foo.ctorElim\",erased=[1,4],boxed,red_arg(x3,x5)"
        );
    }

    /// spec 016: an object's comparison borrows its arguments; the overrides name the
    /// instance and change how a method takes its value; a parametric type's method takes its type
    /// parameters' instances first and runs at their `Via`s, its instance staying abi-gen's.
    /// spec 016: an item's derived functions instantiated in the crate that swaps its
    /// module: a `#[macro_export]` macro named after the type, one `#[lean_export]` function per
    /// function, typed as the C ABI takes it (the item's own type qualified, a raw parameter an
    /// index or an object, `extra(C = [..])`'s types), calling the item's over the runtime.
    #[test]
    fn an_item_s_instantiation_macro_wraps_its_functions() {
        let item: syn::Item = syn::parse_quote! {
            #[lean_obj::lean_enum("Lean.MessageSeverity")]
            #[derive(LeanBEq, LeanInhabited)]
            #[lean(default = MessageSeverity::Information)]
            pub enum MessageSeverity { Information, Warning, Error }
        };
        let m = instantiation(&item)
            .unwrap()
            .unwrap()
            .to_string()
            .replace(' ', "");
        assert!(
            m.contains(
                "macro_rules!__lean_derived_l_Lean_MessageSeverity{($rt:path,$($m:ident)::+$(,$module:literal)?)=>"
            ),
            "{m}"
        );
        assert!(
            m.contains("#[::lean_obj::lean_export(\"Lean.instBEqMessageSeverity.beq\",boxed,repr(x0=u8,x1=u8))]pubfnlean_inst_beq_message_severity_beq(a:$crate$(::$m)+::MessageSeverity,b:$crate$(::$m)+::MessageSeverity)->bool{$crate$(::$m)+::lean_inst_beq_message_severity_beq::<$rt,>(a,b)}"),
            "{m}"
        );
        assert!(
            m.contains("pubfnlean_inst_inhabited_message_severity_default()->u8{"),
            "{m}"
        );
        // The instance object: the closure over the method's boxed C entry.
        assert!(
            m.contains("::lean_obj::import!{papfnlean_inst_beq_message_severity_closure()->::lean_obj::closure::Closure=\"l_Lean_instBEqMessageSeverity_beq___boxed\"/2;}"),
            "{m}"
        );
        assert!(
            m.contains("#[::lean_obj::lean_export(\"Lean.instBEqMessageSeverity\"$(,module=$module)?)]pubfnlean_inst_beq_message_severity()->::lean_obj::Obj{::lean_obj::Value::into_obj(lean_inst_beq_message_severity_closure())}"),
            "{m}"
        );
        // A raw parameter (Lake's), and an extra one of a given type.
        let item: syn::Item = syn::parse_quote! {
            #[lean_obj::lean_enum("Lake.JobAction")]
            #[derive(LeanBEq)]
            #[lean(extra(BEq = [u8]))]
            pub enum JobAction { Unknown, Replay }
        };
        let m = instantiation(&item)
            .unwrap()
            .unwrap()
            .to_string()
            .replace(' ', "");
        assert!(
            m.contains("pubfnlake_inst_beq_job_action_beq(_p0:u8,a:u8,b:u8)->bool"),
            "{m}"
        );
        assert_eq!(
            instantiation_name("Lean.BaseMessage"),
            "__lean_derived_l_Lean_BaseMessage"
        );
    }

    /// spec 016: a private type's derived `Inhabited` instance is private, its default
    /// public (`deriving Inhabited`'s naming), whatever `inst(..)` names the default by.
    #[test]
    fn a_private_type_s_inhabited_instance_is_private() {
        let item: syn::Item = syn::parse_quote! {
            #[lean_obj::lean_struct("_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.ExceptionRecord")]
            #[derive(LeanInhabited)]
            #[lean(inst(Inhabited = "Lake.BuiltinLint.instInhabitedExceptionRecord"))]
            #[lean(default = ExceptionRecord::mk())]
            pub struct ExceptionRecord { name: crate::init::prelude::Name }
        };
        let e = exports(&item).unwrap();
        let names: Vec<&str> = e.iter().map(|x| x.lean.as_str()).collect();
        assert_eq!(
            names,
            [
                "Lake.BuiltinLint.instInhabitedExceptionRecord.default",
                "_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.instInhabitedExceptionRecord",
            ]
        );
    }

    /// spec 016: the ports type Lake's values raw (abi-gen's port blocks give Lake's modules
    /// no views): its derived functions take any value of the representation, read as the type,
    /// and `fromJson?` returns its result with a raw payload.
    #[test]
    fn lake_s_values_are_taken_raw() {
        use quote::ToTokens;
        let item: syn::Item = syn::parse_quote! {
            #[lean_obj::lean_enum("Lake.JobAction")]
            #[derive(LeanBEq, LeanFromJson)]
            pub enum JobAction { Unknown, Replay }
        };
        let e = exports(&item).unwrap();
        let sig = |lean: &str| {
            let x = e.iter().find(|x| x.lean == lean).unwrap();
            let extra = match &x.kind {
                DerivedKind::Fn { extra, .. } => *extra,
                DerivedKind::Closure { .. } => usize::MAX,
            };
            (
                x.sig.to_token_stream().to_string(),
                extra,
                x.body.to_string(),
            )
        };
        let (beq, extra, body) = sig("Lake.instBEqJobAction.beq");
        assert_eq!(
            beq,
            "fn lake_inst_beq_job_action_beq < R , VA : :: lean_types :: BoxedScalar , VB : :: \
             lean_types :: BoxedScalar > (a : VA , b : VB) -> bool"
        );
        assert_eq!(extra, 2, "the turbofish fills VA and VB");
        assert!(body.contains("from_bits"), "{body}");
        let (from, extra, _) = sig("Lake.instFromJsonJobAction.fromJson");
        assert!(
            from.ends_with(
                "-> :: lean_types :: init :: prelude :: Except < :: lean_obj :: LString , :: \
                 lean_obj :: Obj >"
            ),
            "{from}"
        );
        assert_eq!(extra, 0);
        // An object, borrowed by the comparisons: any `&Value`.
        let item: syn::Item = syn::parse_quote! {
            #[lean_obj::lean_struct("Lake.Glob")]
            #[derive(LeanBEq)]
            pub struct Glob { name: crate::init::prelude::Name }
        };
        let e = exports(&item).unwrap();
        let beq = e.iter().find(|x| x.lean == "Lake.instBEqGlob.beq").unwrap();
        assert_eq!(
            beq.sig.to_token_stream().to_string(),
            "fn lake_inst_beq_glob_beq < R , VA : :: lean_obj :: Value , VB : :: lean_obj :: \
             Value > (a : & VA , b : & VB) -> bool"
        );
    }

    #[test]
    fn overrides_and_parametric_types() {
        let item: syn::Item = syn::parse_quote! {
            #[lean_struct("Lean.Foo")]
            #[derive(LeanBEq, LeanToJson)]
            #[lean(inst(BEq = "Lean.instBEqFoo_1"), borrowed(ToJson))]
            pub struct Foo { a: lean_obj::Obj }
        };
        let e = exports(&item).unwrap();
        assert_eq!(e[0].lean, "Lean.instBEqFoo_1.beq");
        assert_eq!(e[0].args.render(), "\"Lean.instBEqFoo_1.beq\", boxed");
        let inputs = &e[0].sig.inputs;
        assert!(quote::quote!(#inputs).to_string().contains('&'));
        assert_eq!(e[2].args.render(), "\"Lean.instToJsonFoo.toJson\", boxed");
        let generic: syn::Item = syn::parse_quote! {
            #[lean_struct("Lean.BaseMessage")]
            #[derive(LeanToJson)]
            pub struct BaseMessage<T0> { data: T0 }
        };
        let e = exports(&generic).unwrap();
        assert_eq!(e.len(), 1);
        assert_eq!(e[0].lean, "Lean.instToJsonBaseMessage.toJson");
        let sig = &e[0].sig;
        assert_eq!(
            quote::quote!(#sig).to_string().replace(' ', ""),
            "fnlean_inst_to_json_base_message_to_json<R:::lean_types::derive::JsonRt,I0:::lean_obj::Value,V0:::lean_obj::Value>(i0:I0,x:V0)->::lean_types::lean::data::json::basic::Json"
        );
        let body = e[0].body.to_string().replace(' ', "");
        assert!(
            body.contains("with_insts(::std::vec![::lean_obj::Value::into_obj(i0)]"),
            "{body}"
        );
        assert!(
            body.contains("letx:BaseMessage<::lean_types::derive_via::Via<0>>="),
            "{body}"
        );
        assert!(matches!(e[0].kind, DerivedKind::Fn { extra: 2, .. }));
        let generic_enum: syn::Item = syn::parse_quote! {
            #[lean_enum("Lean.Except")]
            #[derive(LeanBEq)]
            pub enum Except<T0, T1> { Error(T0), Ok(T1) }
        };
        let names: Vec<String> = exports(&generic_enum)
            .unwrap()
            .into_iter()
            .map(|e| e.lean)
            .collect();
        assert_eq!(
            names,
            [
                "Lean.instBEqExcept.beq",
                "Lean.Except.error.elim",
                "Lean.Except.ok.elim",
                "Lean.Except.ctorElim"
            ]
        );
        assert_eq!(
            snake("Lean.instBEqMessageSeverity.beq"),
            "lean_inst_beq_message_severity_beq"
        );
    }
}
