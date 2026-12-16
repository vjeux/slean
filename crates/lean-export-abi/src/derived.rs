//! spec 016 FR69: the derived instances `#[derive(Lean..)]` writes next to a `#[lean_struct]`/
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
    pub extra: Vec<(String, usize)>,
}

/// The keys of the export options (lean-obj-macros keeps them from lean-derive).
pub const OVERRIDE_KEYS: &[&str] = &[
    "inst", "decl", "borrowed", "owned", "no_inst", "skip", "extra",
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
                            "an export option: inst, decl, borrowed, owned, no_inst, skip or extra",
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
                                let n = c.parse::<syn::LitInt>()?.base10_parse()?;
                                o.extra.push((class, n));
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

/// The parts of `#[lean_struct("Lean.Name", ..)]`/`#[lean_enum(..)]` this module reads.
struct ItemHead {
    lean: String,
    trivial: bool,
    inductive: bool,
    structure: bool,
}

impl Parse for ItemHead {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let lean = input.parse::<LitStr>()?.value();
        let (mut trivial, mut inductive, mut structure) = (false, false, false);
        while !input.is_empty() {
            input.parse::<Token![,]>()?;
            if input.is_empty() {
                break;
            }
            let k: Ident = input.parse()?;
            match k.to_string().as_str() {
                "trivial" => trivial = true,
                "inductive" => inductive = true,
                "structure" => structure = true,
                _ => {
                    // `ctor = ".."`, `view = V`, `api = A`.
                    input.parse::<Token![=]>()?;
                    let _: syn::Expr = input.parse()?;
                }
            }
        }
        Ok(ItemHead {
            lean,
            trivial,
            inductive,
            structure,
        })
    }
}

/// `Lean.instBEqMessageSeverity.beq` → `lean_inst_beq_message_severity_beq`.
pub fn snake(decl: &str) -> String {
    let mut s = String::new();
    let mut prev_lower = false;
    for c in decl.chars() {
        if c.is_ascii_alphanumeric() {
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
    // Parametric types and one-field structures keep abi-gen's functions (FR69's later steps).
    if !generics.params.is_empty() || head.trivial {
        return Ok(Vec::new());
    }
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
        }
    }
    let o = Overrides::read(attrs)?;
    let (ns, last) = match head.lean.rsplit_once('.') {
        Some((ns, last)) => (format!("{ns}."), last.to_string()),
        None => (String::new(), head.lean.clone()),
    };
    let mut out = Vec::new();
    for (_, class, method) in derives {
        if o.skip.iter().any(|c| c == class) {
            continue;
        }
        let inst =
            Overrides::named(&o.inst, class).unwrap_or_else(|| format!("{ns}inst{class}{last}"));
        let decl = Overrides::named(&o.decl, class).unwrap_or_else(|| format!("{inst}.{method}"));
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
        };
        cx.emit(&mut out);
    }
    Ok(out)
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
}

/// One parameter: its Rust type, whether it is passed borrowed, and its representation.
struct Param {
    name: Ident,
    ty: TokenStream,
    borrowed: bool,
    scalar: Option<&'static str>,
}

impl Cx<'_> {
    /// The value parameter `name` of the type.
    fn value(&self, name: &str) -> Param {
        let t = self.ty;
        match self.enum_repr {
            Some(r) => Param {
                name: format_ident!("{name}"),
                ty: quote!(#t),
                borrowed: false,
                scalar: Some(r),
            },
            None if self.borrowed => Param {
                name: format_ident!("{name}"),
                ty: quote!(&#t),
                borrowed: true,
                scalar: None,
            },
            None => Param {
                name: format_ident!("{name}"),
                ty: quote!(#t),
                borrowed: false,
                scalar: None,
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
    fn method(
        &self,
        out: &mut Vec<DerivedExport>,
        params: Vec<Param>,
        ret: TokenStream,
        ret_scalar: Option<Option<&'static str>>,
        body: TokenStream,
    ) {
        let rust = format_ident!("{}", snake(self.decl));
        let extras: Vec<Param> = (0..self.extra)
            .map(|i| {
                let g = format_ident!("P{i}");
                Param {
                    name: format_ident!("_p{i}"),
                    ty: quote!(#g),
                    borrowed: false,
                    scalar: None,
                }
            })
            .collect();
        let gens: Vec<Ident> = (0..self.extra).map(|i| format_ident!("P{i}")).collect();
        let params: Vec<Param> = extras.into_iter().chain(params).collect();
        let names: Vec<&Ident> = params.iter().map(|p| &p.name).collect();
        let tys: Vec<&TokenStream> = params.iter().map(|p| &p.ty).collect();
        let bound = self.rt_bound();
        let sig: syn::Signature =
            syn::parse_quote!(fn #rust<#bound, #(#gens),*>(#(#names: #tys),*) -> #ret);
        // ExplicitBoxing's `requiresBoxedVersion`: a scalar or borrowed argument, or a scalar
        // result, needs the boxed form closures call.
        let boxed = !params.is_empty()
            && (ret_scalar.is_some() || params.iter().any(|p| p.borrowed || p.scalar.is_some()));
        let args = ExportArgs {
            lean: self.decl.to_string(),
            boxed,
            reprs: params
                .iter()
                .enumerate()
                .filter_map(|(i, p)| p.scalar.map(|r| (i, r.to_string())))
                .collect(),
            ret_repr: ret_scalar.flatten().map(str::to_string),
            ..ExportArgs::default()
        };
        out.push(DerivedExport {
            lean: self.decl.to_string(),
            kind: DerivedKind::Fn {
                rust,
                extra: self.extra,
            },
            sig,
            args,
            body: quote!({ #body }),
            doc: format!("`{}` (spec 016 FR69).", self.decl),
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
                "`{}`: the closure over its one method (spec 016 FR69).",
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
                    _ => (
                        quote!(::lean_types::init::data::ord::basic::Ordering),
                        Some(Some("u8")),
                        quote!(::lean_types::derive::lean_ordering(
                            ::lean_types::derive::LeanOrd::ord(#ra, #rb)
                        )),
                    ),
                };
                self.method(out, vec![a, b], ret, scalar, body);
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
                };
                let rx = Self::as_ref(&x);
                let out_ty = if self.enum_repr.is_some() {
                    quote!(::lean_types::Boxed<#t>)
                } else {
                    quote!(#t)
                };
                self.method(
                    out,
                    vec![x],
                    quote!(::lean_types::init::prelude::Except<::lean_obj::LString, #out_ty>),
                    None,
                    quote!(::lean_types::derive::except(
                        <#out_ty as ::lean_types::derive::FromJson>::from_json::<#rt>(#rx)
                    )),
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
            "`{}`: its default (a one-field class is its field; spec 016 FR69).",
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
            out.push(DerivedExport {
                lean: lean.to_string(),
                kind: DerivedKind::Fn {
                    rust: rust.clone(),
                    extra,
                },
                sig: syn::parse_quote!(fn #rust<R, #(#g),*>(#(#n: #g),*) -> #ret),
                args: ExportArgs {
                    lean: lean.to_string(),
                    ..ExportArgs::default()
                },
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
                    format!("`{}`: a scalar constant (spec 016 FR69).", self.decl),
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
                    format!("`{}` (spec 016 FR69).", self.decl),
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
                        0,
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

    /// spec 016 FR69: an enumeration's derived exports, as abi-gen's derived pass wrote them: the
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
            ]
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

    /// spec 016 FR69: an object's comparison borrows its arguments; the overrides name the
    /// instance and change how a method takes its value; a parametric type exports nothing yet.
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
        assert!(exports(&generic).unwrap().is_empty());
        assert_eq!(
            snake("Lean.instBEqMessageSeverity.beq"),
            "lean_inst_beq_message_severity_beq"
        );
    }
}
