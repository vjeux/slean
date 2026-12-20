//! spec 016: what abi-gen reads of lean-types' modules, each Lean module's
//! `#[lean_struct]`/`#[lean_enum]` items in `ports/lean-types/src/<module path>.rs`
//! (`Lean.Message` → `src/lean/message.rs`, the rollout of Dec 16 having moved all of them out of
//! the generated views):
//! - [`verify`]: a module's items against abi-gen's view of the module from the IR (each field's
//!   object index, scalar offset and shape, as `#[lean_struct]`/`#[lean_enum]` compute them from
//!   the fields' types with lean-layout). Nothing regenerates the files, so this check is what
//!   keeps them right.
//! - [`derived_exports_of_migrated`]: the derived functions their `#[derive(Lean..)]` define
//!   (lean-export-abi's `derived`), which abi-gen's derived pass leaves to them.

use proc_macro2::TokenStream;
use quote::ToTokens;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use syn::parse::{ParseStream, Parser};
use syn::{Attribute, Ident, LitInt, LitStr, Token, Type, braced, bracketed, parenthesized};

/// The file of module `rel` (`lean::message`) under `root`.
fn module_file(root: &Path, rel: &str) -> PathBuf {
    let parts: Vec<&str> = rel
        .split("::")
        .map(|p| p.trim_start_matches("r#"))
        .collect();
    root.join(parts.join("/") + ".rs")
}

/// The hand-written file of a migrated Lean module, if it was migrated (spec 016):
/// `ports/lean-types/src/<path>.rs`, which `abi-gen --safe` leaves the module to.
pub fn migrated_file(module: &str) -> Option<PathBuf> {
    let rel = crate::abi::types::module_path(module);
    let p = module_file(Path::new("ports/lean-types/src"), &rel);
    p.exists().then_some(p)
}

/// A field's place in a generated view.
#[derive(Clone, Debug, PartialEq)]
enum Place {
    Obj(usize),
    Bool(usize),
    /// An enumeration stored as `repr` (`u8`).
    Enm(String, usize),
    /// A Rust scalar read with accessor `acc`.
    Scalar(String, usize),
    USize(usize, usize),
}

struct DslField {
    lean: String,
    ident: Ident,
    ty: Type,
    place: Place,
}

struct DslStruct {
    lean: String,
    name: Ident,
    generics: Vec<Ident>,
    ctor: String,
    shape: (usize, usize),
    fields: Vec<DslField>,
}

struct DslCtor {
    full: String,
    variant: Ident,
    func: Ident,
    tag: usize,
    /// `None` for a boxed (nullary) constructor.
    shape: Option<(usize, usize)>,
    fields: Vec<DslField>,
}

struct DslInductive {
    lean: String,
    name: Ident,
    generics: Vec<Ident>,
    ctors: Vec<DslCtor>,
}

struct DslEnum {
    lean: String,
    name: Ident,
    attrs: Vec<Attribute>,
    ctors: Vec<(String, Ident, usize)>,
}

fn kw(input: ParseStream, k: &str) -> syn::Result<()> {
    let id: Ident = input.call(syn::ext::IdentExt::parse_any)?;
    if id != k {
        return Err(syn::Error::new(id.span(), format!("expected `{k}`")));
    }
    Ok(())
}

fn lit_usize(input: ParseStream) -> syn::Result<usize> {
    input.parse::<LitInt>()?.base10_parse()
}

fn gens(input: ParseStream) -> syn::Result<Vec<Ident>> {
    let c;
    bracketed!(c in input);
    let p = syn::punctuated::Punctuated::<Ident, Token![,]>::parse_terminated(&c)?;
    Ok(p.into_iter().collect())
}

/// `obj(T, i)`, `bool(acc, off)`, `enm(F, R, acc, off)`, `scalar(F, acc, off)`, `usize(i, b)`.
fn field_kind(input: ParseStream) -> syn::Result<(Type, Place)> {
    let k: Ident = input.call(syn::ext::IdentExt::parse_any)?;
    let c;
    parenthesized!(c in input);
    let r = match k.to_string().as_str() {
        "obj" => {
            let t: Type = c.parse()?;
            c.parse::<Token![,]>()?;
            (t, Place::Obj(lit_usize(&c)?))
        }
        "bool" => {
            let _acc: Ident = c.parse()?;
            c.parse::<Token![,]>()?;
            (syn::parse_quote!(bool), Place::Bool(lit_usize(&c)?))
        }
        "enm" => {
            let t: Type = c.parse()?;
            c.parse::<Token![,]>()?;
            let r: Type = c.parse()?;
            c.parse::<Token![,]>()?;
            let _acc: Ident = c.parse()?;
            c.parse::<Token![,]>()?;
            let r = r.to_token_stream().to_string();
            (t, Place::Enm(r, lit_usize(&c)?))
        }
        "scalar" => {
            let t: Type = c.parse()?;
            c.parse::<Token![,]>()?;
            let acc: Ident = c.parse()?;
            c.parse::<Token![,]>()?;
            (t, Place::Scalar(acc.to_string(), lit_usize(&c)?))
        }
        "usize" => {
            let i = lit_usize(&c)?;
            c.parse::<Token![,]>()?;
            (syn::parse_quote!(usize), Place::USize(i, lit_usize(&c)?))
        }
        _ => {
            return Err(syn::Error::new(
                k.span(),
                "a field kind #[lean_struct] does not model",
            ));
        }
    };
    Ok(r)
}

fn parse_structure(input: ParseStream) -> syn::Result<DslStruct> {
    let lean = input.parse::<LitStr>()?.value();
    let name: Ident = input.parse()?;
    // The view, the API trait, the type parameters and the tag: the layout check reads the shape.
    let _view: Ident = input.parse()?;
    let _api: Ident = input.parse()?;
    let generics = gens(input)?;
    kw(input, "tag")?;
    lit_usize(input)?;
    kw(input, "shape")?;
    let c;
    parenthesized!(c in input);
    let no = lit_usize(&c)?;
    c.parse::<Token![,]>()?;
    let ss = lit_usize(&c)?;
    kw(input, "mk")?;
    let ctor = input.parse::<LitStr>()?.value();
    let mk;
    bracketed!(mk in input);
    let _: TokenStream = mk.parse()?;
    let body;
    braced!(body in input);
    let mut fields = Vec::new();
    while !body.is_empty() {
        let flean = body.parse::<LitStr>()?.value();
        let ident: Ident = body.call(syn::ext::IdentExt::parse_any)?;
        body.parse::<Token![:]>()?;
        let (ty, place) = field_kind(&body)?;
        // `with with_f`, `update update_f i`: the generated subset of what the macro emits.
        while !body.peek(Token![;]) {
            let _: proc_macro2::TokenTree = body.parse()?;
        }
        body.parse::<Token![;]>()?;
        fields.push(DslField {
            lean: flean,
            ident,
            ty,
            place,
        });
    }
    Ok(DslStruct {
        lean,
        name,
        generics,
        ctor,
        shape: (no, ss),
        fields,
    })
}

fn parse_inductive(input: ParseStream) -> syn::Result<DslInductive> {
    let lean = input.parse::<LitStr>()?.value();
    let name: Ident = input.parse()?;
    let _view: Ident = input.parse()?;
    let _api: Ident = input.parse()?;
    let generics = gens(input)?;
    let mut ctors = Vec::new();
    kw(input, "boxed")?;
    let b;
    braced!(b in input);
    while !b.is_empty() {
        let full = b.parse::<LitStr>()?.value();
        let variant: Ident = b.parse()?;
        let func: Ident = b.call(syn::ext::IdentExt::parse_any)?;
        let tag = lit_usize(&b)?;
        b.parse::<Token![;]>()?;
        ctors.push(DslCtor {
            full,
            variant,
            func,
            tag,
            shape: None,
            fields: Vec::new(),
        });
    }
    kw(input, "units")?;
    let u;
    braced!(u in input);
    if !u.is_empty() {
        return Err(u.error("scalar-only constructors (`units`) are not modelled"));
    }
    kw(input, "objs")?;
    let o;
    braced!(o in input);
    while !o.is_empty() {
        let full = o.parse::<LitStr>()?.value();
        let variant: Ident = o.parse()?;
        let func: Ident = o.call(syn::ext::IdentExt::parse_any)?;
        let tag = lit_usize(&o)?;
        kw(&o, "shape")?;
        let c;
        parenthesized!(c in o);
        let no = lit_usize(&c)?;
        c.parse::<Token![,]>()?;
        let ss = lit_usize(&c)?;
        let fs;
        braced!(fs in o);
        let mut fields = Vec::new();
        while !fs.is_empty() {
            let flean = fs.parse::<LitStr>()?.value();
            let ident: Ident = fs.call(syn::ext::IdentExt::parse_any)?;
            fs.parse::<Token![:]>()?;
            let (ty, place) = field_kind(&fs)?;
            fs.parse::<Token![;]>()?;
            fields.push(DslField {
                lean: flean,
                ident,
                ty,
                place,
            });
        }
        let mk;
        bracketed!(mk in o);
        let _: TokenStream = mk.parse()?;
        o.parse::<Token![;]>()?;
        ctors.push(DslCtor {
            full,
            variant,
            func,
            tag,
            shape: Some((no, ss)),
            fields,
        });
    }
    ctors.sort_by_key(|c| c.tag);
    Ok(DslInductive {
        lean,
        name,
        generics,
        ctors,
    })
}

fn parse_enum(input: ParseStream) -> syn::Result<DslEnum> {
    let lean = input.parse::<LitStr>()?.value();
    let name: Ident = input.parse()?;
    let _repr: Ident = input.parse()?;
    let attrs = input.call(Attribute::parse_outer)?;
    let b;
    braced!(b in input);
    let mut ctors = Vec::new();
    while !b.is_empty() {
        let full = b.parse::<LitStr>()?.value();
        let v: Ident = b.parse()?;
        b.parse::<Token![=]>()?;
        let i = lit_usize(&b)?;
        let _vattrs = b.call(Attribute::parse_outer)?;
        b.parse::<Token![;]>()?;
        ctors.push((full, v, i));
    }
    Ok(DslEnum {
        lean,
        name,
        attrs,
        ctors,
    })
}

/// The doc comment text of `attrs`, joined.
fn doc_text(attrs: &[Attribute]) -> String {
    attrs
        .iter()
        .filter_map(|a| match &a.meta {
            syn::Meta::NameValue(nv) if nv.path.is_ident("doc") => match &nv.value {
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(s),
                    ..
                }) => Some(s.value().trim().to_string()),
                _ => None,
            },
            _ => None,
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// `file_name` → `fileName` (lean-obj-macros' default Lean name of a field).
fn lower_camel(rust: &str) -> String {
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

/// The last component of constructor `full` of type `lean` (`ctor_full`'s inverse).
fn ctor_short(lean: &str, full: &str) -> Option<String> {
    match lean.split_once("._@.") {
        Some((base, scopes)) => full
            .strip_prefix(&format!("{base}."))?
            .strip_suffix(&format!("._@.{scopes}"))
            .map(str::to_string),
        None => full.strip_prefix(&format!("{lean}.")).map(str::to_string),
    }
    .filter(|s| !s.is_empty() && !s.contains('.'))
}

/// `OfGoal` → `ofGoal` (the default Lean constructor name of a variant).
fn lower_first(v: &str) -> String {
    let mut cs = v.chars();
    match cs.next() {
        Some(c) => c.to_lowercase().chain(cs).collect(),
        None => String::new(),
    }
}

/// The store lean-obj-macros gives a field of type `ty` (`None`: an object), mirroring
/// `lean_struct::store_of` without `#[lean(scalar = ..)]`.
fn prim_store(ty: &Type) -> Option<lean_abi::layout::FieldKind> {
    use lean_abi::layout::FieldKind;
    let Type::Path(p) = ty else { return None };
    let id = p.path.get_ident()?.to_string();
    Some(match id.as_str() {
        "bool" | "u8" | "i8" => FieldKind::Scalar(1),
        "u16" | "i16" => FieldKind::Scalar(2),
        "u32" | "i32" | "f32" => FieldKind::Scalar(4),
        "u64" | "i64" | "f64" => FieldKind::Scalar(8),
        "usize" | "isize" => FieldKind::USize,
        _ => return None,
    })
}

fn repr_size(r: &str) -> Option<u8> {
    Some(match r {
        "u8" => 1,
        "u16" => 2,
        "u32" => 4,
        "u64" => 8,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016: an item derives only the instances its kind marker's `#[derive(..)]` (abi-gen's
    /// model of lean-derive) has; another one is refused, naming the type and the derive.
    #[test]
    fn an_item_derives_only_what_the_model_takes() {
        let view = r#"
pub mod kinds {
    #[derive(lean_derive::BEq)]
    #[lean(name = "Lake.Artifact", rust = crate::lake::config::artifact::Artifact, structure)]
    pub struct Artifact;
}
"#;
        let ok = r#"
#[lean_obj::lean_struct("Lake.Artifact")]
#[derive(LeanBEq)]
pub struct Artifact { hash: u64 }
"#;
        assert!(super::verify_derives("Lake.Config.Artifact", view, ok, "artifact.rs").is_ok());
        let refused = ok.replace("#[derive(LeanBEq)]", "#[derive(LeanBEq, LeanRepr)]");
        let e = super::verify_derives("Lake.Config.Artifact", view, &refused, "artifact.rs")
            .unwrap_err();
        assert!(e.contains("Lake.Artifact: LeanRepr"), "{e}");
        // An enumeration's marker is in its `lean_enum!`.
        let view = r#"
lean_enum! {
    "Float.Model.UnpackedFloat.Sign" Sign u8
    #[derive(lean_derive::Repr)]
    #[lean(name = "Float.Model.UnpackedFloat.Sign", rust = crate::init::data::float::model::unpacked::sign::Sign, enumeration)]
    {
        "Float.Model.UnpackedFloat.Sign.negative" Negative = 0;
    }
}
"#;
        let item = r#"
#[lean_obj::lean_enum("Float.Model.UnpackedFloat.Sign")]
#[derive(LeanRepr)]
pub enum Sign { Negative }
"#;
        assert!(super::verify_derives("M", view, item, "sign.rs").is_ok());
        let refused = item.replace("LeanRepr", "LeanRepr, LeanBEq");
        let e = super::verify_derives("M", view, &refused, "sign.rs").unwrap_err();
        assert!(e.contains("Float.Model.UnpackedFloat.Sign: LeanBEq"), "{e}");
    }

    /// spec 016: a migrated module's items are checked against abi-gen's view of the module
    /// (from the IR): the same layout passes; a field moved, a scalar retyped, a missing or an
    /// extra type fail, naming the type.
    #[test]
    fn migrated_items_are_checked_against_the_view() {
        let view = r#"
lean_structure! {
    "Lean.TraceData" TraceData TraceDataView TraceDataApi []
    tag 0 shape(3, 17)
    mk "Lean.TraceData.mk" [0 [cls, result_q, tag] 17 [(start_time, f64, 0)(stop_time, f64, 8)(collapsed bool, u8, 16)]]
    {
        "cls" cls: obj(crate::init::prelude::Name, 0);
        "result?" result_q: obj(crate::Option<crate::Boxed<crate::lean::message::TraceResult>>, 1) with with_result_q;
        "startTime" start_time: scalar(f64, f64, 0);
        "stopTime" stop_time: scalar(f64, f64, 8);
        "collapsed" collapsed: bool(u8, 16) with with_collapsed;
        "tag" tag: obj(lean_obj::LString, 2);
    }
}
lean_enum! {
    "Lean.TraceResult" TraceResult u8
    {
        "Lean.TraceResult.success" Success = 0;
        "Lean.TraceResult.failure" Failure = 1;
        "Lean.TraceResult.error" Error = 2;
    }
}
"#;
        let file = r#"
#[lean_obj::lean_struct("Lean.TraceData")]
pub struct TraceData {
    cls: crate::init::prelude::Name,
    #[lean("result?")]
    result_q: crate::Option<crate::Boxed<TraceResult>>,
    start_time: f64,
    stop_time: f64,
    collapsed: bool,
    tag: lean_obj::LString,
}
#[lean_obj::lean_enum("Lean.TraceResult")]
pub enum TraceResult { Success, Failure, Error }
"#;
        verify_text("Lean.Message", view, file, "message.rs").unwrap();
        // The tag before the times: object 2 is still `tag`, but `collapsed` and the times move.
        let moved = file.replace("    stop_time: f64,\n", "    stop_time: u32,\n");
        let e = verify_text("Lean.Message", view, &moved, "message.rs").unwrap_err();
        assert!(e.contains("Lean.TraceData"), "{e}");
        let missing = file.replace(
            "#[lean_obj::lean_enum(\"Lean.TraceResult\")]\npub enum TraceResult { Success, Failure, Error }",
            "",
        );
        let e = verify_text("Lean.Message", view, &missing, "message.rs").unwrap_err();
        assert!(e.contains("Lean.TraceResult: in the IR"), "{e}");
        let renamed = file.replace("Failure, Error", "Failed, Error");
        assert!(verify_text("Lean.Message", view, &renamed, "message.rs").is_err());
        // A constructor's `fn = name` and rustfmt's trailing comma in generic arguments are no
        // difference.
        let laid_out = file
            .replace(
                "Success, Failure",
                "#[lean(\"success\", fn = succeeded)] Success, Failure",
            )
            .replace(
                "crate::Option<crate::Boxed<TraceResult>>",
                "crate::Option<crate::Boxed<TraceResult,>,>",
            );
        verify_text("Lean.Message", view, &laid_out, "message.rs").unwrap();
    }
}

/// One field as a migrated module's check compares it: its Rust and Lean names, its type
/// (module paths dropped, spacing normalized) and its place.
#[derive(Debug, PartialEq)]
struct FieldDesc {
    ident: String,
    lean: String,
    ty: String,
    place: Place,
}

/// One type as the check compares it.
#[derive(Debug, PartialEq)]
enum TypeDesc {
    Struct {
        rust: String,
        trivial: bool,
        fields: Vec<FieldDesc>,
        shape: (usize, usize),
    },
    Inductive {
        rust: String,
        /// Variant, Lean constructor (last component), and its fields and shape (`None`: boxed).
        ctors: Vec<(String, String, Option<(Vec<FieldDesc>, (usize, usize))>)>,
    },
    Enum {
        rust: String,
        ctors: Vec<(String, String)>,
    },
}

fn norm_ty(t: &Type, pre: &str) -> String {
    let p: String = pre.chars().filter(|c| !c.is_whitespace()).collect();
    t.to_token_stream()
        .to_string()
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect::<String>()
        .replace(&p, "")
        // rustfmt's trailing comma in generic arguments laid out over lines.
        .replace(",>", ">")
        .replace(",)", ")")
}

fn field_descs(fields: &[DslField], pre: &str) -> Vec<FieldDesc> {
    fields
        .iter()
        .map(|f| FieldDesc {
            ident: f.ident.to_string(),
            lean: f.lean.clone(),
            ty: norm_ty(&f.ty, pre),
            place: f.place.clone(),
        })
        .collect()
}

/// The types of a module's generated view (abi-gen's, from the IR), by Lean name.
fn generated_types(text: &str, pre: &str) -> Result<BTreeMap<String, TypeDesc>, String> {
    let file = syn::parse_file(text).map_err(|e| format!("generated view: {e}"))?;
    let mut out = BTreeMap::new();
    let items = &file.items;
    for (i, item) in items.iter().enumerate() {
        match item {
            syn::Item::Macro(m) => {
                let name = m
                    .mac
                    .path
                    .get_ident()
                    .map(|i| i.to_string())
                    .unwrap_or_default();
                let t = m.mac.tokens.clone();
                match name.as_str() {
                    "lean_structure" => {
                        let s = parse_structure.parse2(t).map_err(|e| e.to_string())?;
                        out.insert(
                            s.lean.clone(),
                            TypeDesc::Struct {
                                rust: s.name.to_string(),
                                trivial: false,
                                fields: field_descs(&s.fields, pre),
                                shape: s.shape,
                            },
                        );
                    }
                    "lean_inductive" => {
                        let d = parse_inductive.parse2(t).map_err(|e| e.to_string())?;
                        let ctors = d
                            .ctors
                            .iter()
                            .map(|c| {
                                (
                                    c.variant.to_string(),
                                    ctor_short(&d.lean, &c.full).unwrap_or_default(),
                                    c.shape.map(|sh| (field_descs(&c.fields, pre), sh)),
                                )
                            })
                            .collect();
                        out.insert(
                            d.lean.clone(),
                            TypeDesc::Inductive {
                                rust: d.name.to_string(),
                                ctors,
                            },
                        );
                    }
                    "lean_enum" => {
                        let e = parse_enum.parse2(t).map_err(|e| e.to_string())?;
                        let ctors = e
                            .ctors
                            .iter()
                            .map(|(full, v, _)| {
                                (v.to_string(), ctor_short(&e.lean, full).unwrap_or_default())
                            })
                            .collect();
                        out.insert(
                            e.lean.clone(),
                            TypeDesc::Enum {
                                rust: e.name.to_string(),
                                ctors,
                            },
                        );
                    }
                    _ => {}
                }
            }
            syn::Item::Impl(imp)
                if doc_text(&imp.attrs).contains(", represented by its field `") =>
            {
                let doc = doc_text(&imp.attrs);
                let lean = doc
                    .trim_start_matches('`')
                    .split('`')
                    .next()
                    .unwrap_or_default();
                let lean_field = doc
                    .rsplit("represented by its field `")
                    .next()
                    .and_then(|s| s.split('`').next())
                    .unwrap_or_default();
                let (Some(syn::Item::Type(alias)), Some(syn::Item::Trait(tr))) =
                    (items.get(i + 1), items.get(i + 2))
                else {
                    return Err(format!("{lean}: not a trivial structure's items"));
                };
                let Some((field, ty)) = tr.items.iter().find_map(|t| match t {
                    syn::TraitItem::Fn(f) if f.sig.ident == "mk" => match f.sig.inputs.first() {
                        Some(syn::FnArg::Typed(a)) => match &*a.pat {
                            syn::Pat::Ident(p) => Some((p.ident.to_string(), (*a.ty).clone())),
                            _ => None,
                        },
                        _ => None,
                    },
                    _ => None,
                }) else {
                    return Err(format!("{lean}: a trivial structure without mk"));
                };
                out.insert(
                    lean.to_string(),
                    TypeDesc::Struct {
                        rust: alias.ident.to_string(),
                        trivial: true,
                        fields: vec![FieldDesc {
                            ident: field,
                            lean: lean_field.to_string(),
                            ty: norm_ty(&ty, pre),
                            place: Place::Obj(0),
                        }],
                        shape: (1, 0),
                    },
                );
            }
            _ => {}
        }
    }
    Ok(out)
}

/// The Lean name of a field as `#[lean_struct]` reads it (`#[lean("..")]`, else lower camel
/// case), and its `#[lean(scalar = R)]`.
fn written_field(attrs: &[Attribute], ident: &str) -> Result<(String, Option<String>), String> {
    let mut lean = None;
    let mut scalar = None;
    for a in attrs.iter().filter(|a| a.path().is_ident("lean")) {
        a.parse_args_with(|input: ParseStream| {
            while !input.is_empty() {
                if input.peek(LitStr) {
                    lean = Some(input.parse::<LitStr>()?.value());
                } else {
                    // `scalar = u8`, or a constructor's `fn = name`; `char` (a `Char`, for
                    // `Repr`) has no layout of its own.
                    let k = <Ident as syn::ext::IdentExt>::parse_any(input)?;
                    if k == "char" {
                        if !input.is_empty() {
                            input.parse::<Token![,]>()?;
                        }
                        continue;
                    }
                    input.parse::<Token![=]>()?;
                    let v: Ident = input.parse()?;
                    if k == "scalar" {
                        scalar = Some(v.to_string());
                    }
                }
                if !input.is_empty() {
                    input.parse::<Token![,]>()?;
                }
            }
            Ok(())
        })
        .map_err(|e| e.to_string())?;
    }
    Ok((lean.unwrap_or_else(|| lower_camel(ident)), scalar))
}

/// The places `#[lean_struct]` gives `fields` (lean-layout over their types, as the macro does).
fn written_fields(
    fields: Vec<(String, Type, Vec<Attribute>)>,
    pre: &str,
    what: &str,
) -> Result<(Vec<FieldDesc>, (usize, usize)), String> {
    use lean_abi::layout::{FieldKind, Place as P};
    let mut descs = Vec::new();
    let mut kinds = Vec::new();
    let mut scalars = Vec::new();
    for (ident, ty, attrs) in fields {
        let (lean, scalar) = written_field(&attrs, &ident)?;
        let kind = match &scalar {
            Some(r) => {
                FieldKind::Scalar(repr_size(r).ok_or(format!("{what}.{lean}: scalar = {r}"))?)
            }
            None => prim_store(&ty).unwrap_or(FieldKind::Object),
        };
        kinds.push(kind);
        scalars.push((scalar, ty_ident(&ty)));
        descs.push(FieldDesc {
            ident,
            lean,
            ty: norm_ty(&ty, pre),
            place: Place::Obj(0),
        });
    }
    let l = lean_abi::layout::layout(&kinds).map_err(|e| format!("{what}: {e}"))?;
    for ((d, p), (scalar, ty)) in descs.iter_mut().zip(&l.places).zip(&scalars) {
        d.place = match (p, scalar) {
            (P::Object(i), _) => Place::Obj(*i),
            (P::Scalar { offset, .. }, Some(r)) => Place::Enm(r.clone(), *offset),
            (P::Scalar { offset, .. }, None) if ty == "bool" => Place::Bool(*offset),
            (P::Scalar { offset, .. }, None) => Place::Scalar(ty.clone(), *offset),
            (P::USize { index, byte }, _) => Place::USize(*index, *byte),
        };
    }
    Ok((descs, (l.num_objs, l.scalar_size)))
}

fn ty_ident(t: &Type) -> String {
    match t {
        Type::Path(p) => p
            .path
            .get_ident()
            .map(|i| i.to_string())
            .unwrap_or_default(),
        _ => String::new(),
    }
}

/// The types of a migrated module's file (its `#[lean_struct]`/`#[lean_enum]` items), by Lean
/// name, laid out as the macros lay them out.
fn written_types(text: &str, pre: &str) -> Result<BTreeMap<String, TypeDesc>, String> {
    let file = syn::parse_file(text).map_err(|e| e.to_string())?;
    let mut out = BTreeMap::new();
    for item in &file.items {
        let attrs = match item {
            syn::Item::Struct(s) => &s.attrs,
            syn::Item::Enum(e) => &e.attrs,
            _ => continue,
        };
        let Some(head) = attrs.iter().find(|a| {
            a.path()
                .segments
                .last()
                .is_some_and(|s| s.ident == "lean_struct" || s.ident == "lean_enum")
        }) else {
            continue;
        };
        let (lean, opts) = head
            .parse_args_with(|input: ParseStream| {
                let lean = input.parse::<LitStr>()?.value();
                let mut opts = Vec::new();
                while !input.is_empty() {
                    input.parse::<Token![,]>()?;
                    if input.is_empty() {
                        break;
                    }
                    let k: Ident = input.parse()?;
                    if input.peek(Token![=]) {
                        input.parse::<Token![=]>()?;
                        let _: syn::Expr = input.parse()?;
                    }
                    opts.push(k.to_string());
                }
                Ok((lean, opts))
            })
            .map_err(|e| e.to_string())?;
        match item {
            syn::Item::Struct(s) => {
                let fields: Vec<(String, Type, Vec<Attribute>)> = s
                    .fields
                    .iter()
                    .map(|f| {
                        (
                            f.ident.as_ref().map(|i| i.to_string()).unwrap_or_default(),
                            f.ty.clone(),
                            f.attrs.clone(),
                        )
                    })
                    .collect();
                let trivial = opts.iter().any(|o| o == "trivial");
                let (fields, shape) = written_fields(fields, pre, &lean)?;
                out.insert(
                    lean,
                    TypeDesc::Struct {
                        rust: s.ident.to_string(),
                        trivial,
                        fields,
                        shape: if trivial { (1, 0) } else { shape },
                    },
                );
            }
            syn::Item::Enum(e) => {
                let all_unit = e
                    .variants
                    .iter()
                    .all(|v| matches!(v.fields, syn::Fields::Unit));
                let variant_lean = |v: &syn::Variant| -> Result<String, String> {
                    Ok(written_field(&v.attrs, &lower_first(&v.ident.to_string()))?.0)
                };
                if all_unit && !opts.iter().any(|o| o == "inductive" || o == "structure") {
                    let ctors = e
                        .variants
                        .iter()
                        .map(|v| Ok((v.ident.to_string(), variant_lean(v)?)))
                        .collect::<Result<_, String>>()?;
                    out.insert(
                        lean,
                        TypeDesc::Enum {
                            rust: e.ident.to_string(),
                            ctors,
                        },
                    );
                } else {
                    let mut ctors = Vec::new();
                    for v in &e.variants {
                        let fields: Vec<(String, Type, Vec<Attribute>)> = match &v.fields {
                            syn::Fields::Unit => Vec::new(),
                            syn::Fields::Unnamed(u) => u
                                .unnamed
                                .iter()
                                .enumerate()
                                .map(|(k, f)| (format!("a{k}"), f.ty.clone(), f.attrs.clone()))
                                .collect(),
                            syn::Fields::Named(n) => n
                                .named
                                .iter()
                                .map(|f| {
                                    (
                                        f.ident.as_ref().map(|i| i.to_string()).unwrap_or_default(),
                                        f.ty.clone(),
                                        f.attrs.clone(),
                                    )
                                })
                                .collect(),
                        };
                        let tuple = matches!(v.fields, syn::Fields::Unnamed(_));
                        let laid = if fields.is_empty() {
                            None
                        } else {
                            let (mut fs, sh) = written_fields(fields, pre, &lean)?;
                            if tuple {
                                // A tuple's fields are macro-scoped binders in Lean.
                                for f in &mut fs {
                                    f.lean = String::new();
                                }
                            }
                            Some((fs, sh))
                        };
                        ctors.push((v.ident.to_string(), variant_lean(v)?, laid));
                    }
                    out.insert(
                        lean,
                        TypeDesc::Inductive {
                            rust: e.ident.to_string(),
                            ctors,
                        },
                    );
                }
            }
            _ => {}
        }
    }
    Ok(out)
}

/// spec 016 (FR70's layout check): a migrated module's `#[lean_struct]`/`#[lean_enum]` items
/// still lay out Lean's types as abi-gen's view of them does (`generated`, computed from the
/// oleans): the same types, fields, names, types, places and shapes. abi-gen --safe runs it on
/// every migrated module, since nothing regenerates their files.
pub fn verify(module: &str, generated: &str) -> Result<(), String> {
    let Some(file) = migrated_file(module) else {
        return Ok(());
    };
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    verify_text(module, generated, &text, &file.display().to_string())?;
    verify_derives(module, generated, &text, &file.display().to_string())
}

/// The classes with instances lean-derive writes, as `#[derive(Lean..)]` names them.
const INSTANCE_CLASSES: &[&str] = &[
    "BEq",
    "Hashable",
    "Repr",
    "ToJson",
    "FromJson",
    "Ord",
    "DecidableEq",
    "Inhabited",
];

/// spec 016: an item derives only the instances abi-gen's model of lean-derive takes
/// (derive_attrs.rs: each field's type has the instance, and lean-types' is Lean's). The model's
/// verdict is the `#[derive(..)]` of the type's kind marker in the view (`generated`). A derive
/// over a field the Rust type misdescribes (a one-field structure stored as its scalar, whose
/// own instance differs from its field's) compiles, but its instance is not Lean's.
fn verify_derives(module: &str, generated: &str, text: &str, file: &str) -> Result<(), String> {
    fn lean_name(attrs: &[Attribute], heads: &[&str]) -> Option<String> {
        attrs.iter().find_map(|a| {
            let last = a.path().segments.last()?.ident.to_string();
            if !heads.contains(&last.as_str()) {
                return None;
            }
            a.parse_args_with(|input: ParseStream| {
                if input.peek(LitStr) {
                    let s: LitStr = input.parse()?;
                    let _: proc_macro2::TokenStream = input.parse()?;
                    return Ok(Some(s.value()));
                }
                // `#[lean(name = "..", ..)]`
                let k = <Ident as syn::ext::IdentExt>::parse_any(input)?;
                let r = if k == "name" {
                    input.parse::<Token![=]>()?;
                    Some(input.parse::<LitStr>()?.value())
                } else {
                    None
                };
                let _: proc_macro2::TokenStream = input.parse()?;
                Ok(r)
            })
            .ok()
            .flatten()
        })
    }
    fn skipped_classes(attrs: &[Attribute]) -> Vec<String> {
        let mut out = Vec::new();
        for a in attrs.iter().filter(|a| a.path().is_ident("lean")) {
            let _ = a.parse_nested_meta(|m| {
                if m.path.is_ident("skip") {
                    m.parse_nested_meta(|c| {
                        if let Some(id) = c.path.get_ident() {
                            out.push(id.to_string());
                        }
                        Ok(())
                    })?;
                } else if m.input.peek(syn::token::Paren) {
                    let _ = m.parse_nested_meta(|_| Ok(()));
                } else if m.input.peek(Token![=]) {
                    let _: proc_macro2::TokenStream = m.value()?.parse()?;
                }
                Ok(())
            });
        }
        out
    }
    fn derives(attrs: &[Attribute]) -> Vec<String> {
        let mut out = Vec::new();
        for a in attrs.iter().filter(|a| a.path().is_ident("derive")) {
            let _ = a.parse_nested_meta(|m| {
                if let Some(id) = m.path.segments.last() {
                    let n = id.ident.to_string();
                    out.push(n.strip_prefix("Lean").map(str::to_string).unwrap_or(n));
                }
                Ok(())
            });
        }
        out
    }
    let Ok(view) = syn::parse_file(generated) else {
        return Ok(());
    };
    let mut model: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for item in &view.items {
        match item {
            // A structure's or an inductive type's marker.
            syn::Item::Mod(m) if m.ident == "kinds" => {
                for i in m.content.iter().flat_map(|(_, items)| items) {
                    if let syn::Item::Struct(s) = i
                        && let Some(n) = lean_name(&s.attrs, &["lean"])
                    {
                        model.insert(n, derives(&s.attrs));
                    }
                }
            }
            // An enumeration's: `lean_enum! { "Lean.T" T u8 #[derive(..)] #[lean(..)] { .. } }`.
            syn::Item::Macro(m) if m.mac.path.is_ident("lean_enum") => {
                let attrs = (|input: ParseStream| {
                    input.parse::<LitStr>()?;
                    input.parse::<Ident>()?;
                    input.parse::<Ident>()?;
                    let attrs = input.call(Attribute::parse_outer)?;
                    let _: proc_macro2::TokenStream = input.parse()?;
                    Ok(attrs)
                })
                .parse2(m.mac.tokens.clone());
                if let Ok(attrs) = attrs
                    && let Some(n) = lean_name(&attrs, &["lean"])
                {
                    model.insert(n, derives(&attrs));
                }
            }
            _ => {}
        }
    }
    let parsed = syn::parse_file(text).map_err(|e| format!("{file}: {e}"))?;
    let mut refused = Vec::new();
    for item in &parsed.items {
        let attrs = match item {
            syn::Item::Struct(s) => &s.attrs,
            syn::Item::Enum(e) => &e.attrs,
            _ => continue,
        };
        let Some(lean) = lean_name(attrs, &["lean_struct", "lean_enum"]) else {
            continue;
        };
        let allowed = model.get(&lean).cloned().unwrap_or_default();
        // A `skip(C)` derive exports nothing: its impl serves other types' derives, which the
        // model judges on their own.
        let skipped = skipped_classes(attrs);
        for c in derives(attrs) {
            if INSTANCE_CLASSES.contains(&c.as_str())
                && !allowed.contains(&c)
                && !skipped.contains(&c)
            {
                refused.push(format!("{lean}: Lean{c}"));
            }
        }
    }
    if refused.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "{module} (spec 016): {file} derives instances abi-gen's model of lean-derive \
             refuses (a field whose Rust type has another instance than its Lean type; see abi-gen \
             --safe's \"cannot generate yet\" list):\n  {}",
            refused.join("\n  ")
        ))
    }
}

/// [`verify`] on the migrated file's `text` (`file` for messages).
fn verify_text(module: &str, generated: &str, text: &str, file: &str) -> Result<(), String> {
    let rel = crate::abi::types::module_path(module);
    let pre = format!("crate::{rel}::");
    let mut expected = generated_types(generated, &pre)?;
    // A tuple constructor's fields are macro-scoped binders: their Lean names are not compared.
    for t in expected.values_mut() {
        if let TypeDesc::Inductive { ctors, .. } = t {
            for (_, _, laid) in ctors.iter_mut() {
                if let Some((fs, _)) = laid
                    && fs
                        .iter()
                        .enumerate()
                        .all(|(k, f)| f.ident == format!("a{k}") && f.lean.contains("._@."))
                {
                    for f in fs.iter_mut() {
                        f.lean = String::new();
                    }
                }
            }
        }
    }
    let written = written_types(text, &pre).map_err(|e| format!("{file}: {e}"))?;
    let mut diffs = Vec::new();
    for (lean, want) in &expected {
        match written.get(lean) {
            None => diffs.push(format!("{lean}: in the IR, not in {file}")),
            Some(have) if have != want => diffs.push(format!(
                "{lean}: the IR lays it out as\n    {want:?}\n  the file as\n    {have:?}"
            )),
            Some(_) => {}
        }
    }
    for lean in written.keys().filter(|l| !expected.contains_key(*l)) {
        diffs.push(format!("{lean}: in {file}, not in the IR"));
    }
    if diffs.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "{module} (spec 016): its migrated items do not match Lean's layout:\n  {}",
            diffs.join("\n  ")
        ))
    }
}

/// Rust keywords `#[lean_enum]` escapes with `r#` when naming constructor functions.
fn snake_variant_fn(v: &str) -> String {
    let mut out = String::new();
    let chars: Vec<char> = v.chars().collect();
    for (i, &c) in chars.iter().enumerate() {
        if c.is_uppercase() {
            let prev_lower = i > 0 && chars[i - 1].is_lowercase();
            let next_lower = i + 1 < chars.len() && chars[i + 1].is_lowercase();
            if i > 0 && (prev_lower || (chars[i - 1].is_uppercase() && next_lower)) {
                out.push('_');
            }
            out.extend(c.to_lowercase());
        } else {
            out.push(c);
        }
    }
    match out.as_str() {
        "as" | "async" | "await" | "break" | "const" | "continue" | "crate" | "dyn" | "else"
        | "enum" | "extern" | "false" | "fn" | "for" | "gen" | "if" | "impl" | "in" | "let"
        | "loop" | "match" | "mod" | "move" | "mut" | "pub" | "ref" | "return" | "self"
        | "Self" | "static" | "struct" | "super" | "trait" | "true" | "try" | "type" | "unsafe"
        | "use" | "where" | "while" => format!("r#{out}"),
        _ => out,
    }
}

#[derive(Default)]
struct MarkerMeta {
    derives: Vec<String>,
    passthrough: Vec<String>,
    char_fields: std::collections::BTreeSet<String>,
    struct_ctor: Option<String>,
}

fn collect_marker_meta(attrs: &[Attribute]) -> MarkerMeta {
    let mut m = MarkerMeta::default();
    for a in attrs {
        if a.path().is_ident("derive") {
            let _ = a.parse_nested_meta(|meta| {
                if let Some(id) = meta.path.segments.last() {
                    let s = id.ident.to_string();
                    let name = if s.starts_with("Lean") {
                        s
                    } else {
                        format!("Lean{s}")
                    };
                    m.derives.push(name);
                }
                Ok(())
            });
        } else if a.path().is_ident("lean") {
            let ts = a.to_token_stream().to_string();
            let key = a
                .parse_args_with(|input: ParseStream| {
                    let id = <Ident as syn::ext::IdentExt>::parse_any(input)?;
                    let _: TokenStream = input.parse()?;
                    Ok(id.to_string())
                })
                .unwrap_or_default();
            if key == "struct_ctor" {
                let _ = a.parse_args_with(|input: ParseStream| {
                    let _: Ident = input.parse()?;
                    input.parse::<Token![=]>()?;
                    m.struct_ctor = Some(input.parse::<LitStr>()?.value());
                    Ok(())
                });
            }
            if key == "reprfield" {
                let _ = a.parse_args_with(|input: ParseStream| {
                    let _: Ident = input.parse()?;
                    input.parse::<Token![=]>()?;
                    let fname = input.parse::<LitStr>()?.value();
                    let rest: TokenStream = input.parse()?;
                    if rest.to_string().split(',').any(|p| p.trim() == "char") {
                        m.char_fields.insert(fname);
                    }
                    Ok(())
                });
            }
            if matches!(
                key.as_str(),
                "default"
                    | "proj"
                    | "arg"
                    | "struct_ctor"
                    | "config_unsupported"
                    | "dflt_arg"
                    | "dflt_set"
                    | "skip"
            ) {
                m.passthrough.push(ts);
            }
        }
    }
    m
}

fn render_ty(ty: &Type, pre: &str) -> String {
    let s = ty.to_token_stream().to_string();
    // Clean up token-stream spaces while keeping `crate::...` readable.
    let s = s
        .replace(" :: ", "::")
        .replace(" < ", "<")
        .replace(" >", ">")
        .replace(" , ", ", ")
        .replace("r# ", "r#");
    s.replace(pre, "")
}

fn render_generics(gs: &[Ident]) -> String {
    if gs.is_empty() {
        String::new()
    } else {
        format!(
            "<{}>",
            gs.iter()
                .map(|g| g.to_string())
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

fn render_marker_line(rust: &str, gs: &[Ident]) -> String {
    if gs.is_empty() {
        format!("    pub struct {rust};")
    } else {
        let g = render_generics(gs);
        let tup = gs
            .iter()
            .map(|id| format!("{id},"))
            .collect::<Vec<_>>()
            .join(" ");
        format!("    pub struct {rust}{g}(core::marker::PhantomData<fn() -> ({tup})>);")
    }
}

fn render_field_attr(f: &DslField, is_char: bool) -> String {
    let mut parts = Vec::new();
    if f.lean != lower_camel(&f.ident.to_string()) {
        parts.push(format!("{:?}", f.lean));
    }
    if let Place::Enm(r, _) = &f.place {
        parts.push(format!("scalar = {r}"));
    }
    if is_char {
        parts.push("char".to_string());
    }
    if parts.is_empty() {
        String::new()
    } else {
        format!("#[lean({})]\n", parts.join(", "))
    }
}

fn render_meta_attrs(meta: &MarkerMeta, pre: &str, extra_skips: &[String]) -> String {
    let mut out = String::new();
    if !meta.derives.is_empty() {
        out.push_str(&format!("#[derive({})]\n", meta.derives.join(", ")));
    }
    for sk in extra_skips {
        out.push_str(&format!("{sk}\n"));
    }
    for a in &meta.passthrough {
        let cleaned = a
            .replace("# [", "#[")
            .replace("lean (", "lean(")
            .replace(" :: ", "::")
            .replace(" < ", "<")
            .replace(" >", ">")
            .replace(" , ", ", ")
            .replace("r# ", "r#")
            .replace(pre, "");
        out.push_str(&format!("{cleaned}\n"));
    }
    out
}

struct RenderedItem {
    lean: String,
    rust: String,
    generics: Vec<Ident>,
    is_enum_only: bool,
    code: String,
}

fn render_generated_items(
    generated: &str,
    pre: &str,
    preserved_skips: &BTreeMap<String, Vec<String>>,
) -> Result<Vec<RenderedItem>, String> {
    let file = syn::parse_file(generated).map_err(|e| format!("generated view: {e}"))?;
    let mut marker_meta: BTreeMap<String, MarkerMeta> = BTreeMap::new();
    for item in &file.items {
        if let syn::Item::Mod(m) = item
            && m.ident == "kinds"
        {
            for i in m.content.iter().flat_map(|(_, items)| items) {
                if let syn::Item::Struct(s) = i {
                    let lean = s.attrs.iter().find_map(|a| {
                        if !a.path().is_ident("lean") {
                            return None;
                        }
                        a.parse_args_with(|input: ParseStream| {
                            let k = <Ident as syn::ext::IdentExt>::parse_any(input)?;
                            if k == "name" {
                                input.parse::<Token![=]>()?;
                                let v = input.parse::<LitStr>()?.value();
                                let _: TokenStream = input.parse()?;
                                Ok(Some(v))
                            } else {
                                let _: TokenStream = input.parse()?;
                                Ok(None)
                            }
                        })
                        .ok()
                        .flatten()
                    });
                    if let Some(lean) = lean {
                        marker_meta.insert(lean, collect_marker_meta(&s.attrs));
                    }
                }
            }
        }
    }

    let mut out = Vec::new();
    let items = &file.items;
    for (i, item) in items.iter().enumerate() {
        match item {
            syn::Item::Macro(m) => {
                let mac_name = m
                    .mac
                    .path
                    .get_ident()
                    .map(|i| i.to_string())
                    .unwrap_or_default();
                let t = m.mac.tokens.clone();
                match mac_name.as_str() {
                    "lean_structure" => {
                        let s = parse_structure.parse2(t).map_err(|e| e.to_string())?;
                        let meta = marker_meta.get(&s.lean);
                        let skips = preserved_skips
                            .get(&s.lean)
                            .map(Vec::as_slice)
                            .unwrap_or(&[]);
                        let mut code = String::new();
                        let def_ctor = format!("{}.mk", s.lean);
                        if s.ctor != def_ctor {
                            code.push_str(&format!(
                                "#[lean_obj::lean_struct({:?}, ctor = {:?})]\n",
                                s.lean, s.ctor
                            ));
                        } else {
                            code.push_str(&format!("#[lean_obj::lean_struct({:?})]\n", s.lean));
                        }
                        if let Some(meta) = meta {
                            code.push_str(&render_meta_attrs(meta, pre, skips));
                        }
                        code.push_str(&format!(
                            "pub struct {}{} {{\n",
                            s.name,
                            render_generics(&s.generics)
                        ));
                        for f in &s.fields {
                            let is_char = meta.is_some_and(|m| m.char_fields.contains(&f.lean));
                            let fa = render_field_attr(f, is_char);
                            if !fa.is_empty() {
                                code.push_str("    ");
                                code.push_str(&fa);
                            }
                            code.push_str(&format!(
                                "    {}: {},\n",
                                f.ident,
                                render_ty(&f.ty, pre)
                            ));
                        }
                        code.push('}');
                        out.push(RenderedItem {
                            lean: s.lean,
                            rust: s.name.to_string(),
                            generics: s.generics,
                            is_enum_only: false,
                            code,
                        });
                    }
                    "lean_inductive" => {
                        let d = parse_inductive.parse2(t).map_err(|e| e.to_string())?;
                        let meta = marker_meta.get(&d.lean);
                        let skips = preserved_skips
                            .get(&d.lean)
                            .map(Vec::as_slice)
                            .unwrap_or(&[]);
                        let all_unit = d.ctors.iter().all(|c| c.shape.is_none());
                        let mut code = String::new();
                        if all_unit {
                            code.push_str(&format!(
                                "#[lean_obj::lean_enum({:?}, inductive)]\n",
                                d.lean
                            ));
                        } else {
                            code.push_str(&format!("#[lean_obj::lean_enum({:?})]\n", d.lean));
                        }
                        if let Some(meta) = meta {
                            code.push_str(&render_meta_attrs(meta, pre, skips));
                        }
                        code.push_str(&format!(
                            "pub enum {}{} {{\n",
                            d.name,
                            render_generics(&d.generics)
                        ));
                        for c in &d.ctors {
                            let short = ctor_short(&d.lean, &c.full).unwrap_or_default();
                            let mut vparts = Vec::new();
                            if short != lower_first(&c.variant.to_string()) {
                                vparts.push(format!("{short:?}"));
                            }
                            let func_s = c.func.to_string();
                            if func_s != snake_variant_fn(&c.variant.to_string()) {
                                vparts.push(format!("fn = {func_s}"));
                            }
                            if !vparts.is_empty() {
                                code.push_str(&format!("    #[lean({})]\n", vparts.join(", ")));
                            }
                            if c.fields.is_empty() {
                                code.push_str(&format!("    {},\n", c.variant));
                            } else {
                                let tuple = c.fields.iter().enumerate().all(|(k, f)| {
                                    f.ident == format!("a{k}") && f.lean.contains("._@.")
                                });
                                if tuple {
                                    code.push_str(&format!("    {}(\n", c.variant));
                                    for f in &c.fields {
                                        let is_char =
                                            meta.is_some_and(|m| m.char_fields.contains(&f.lean));
                                        let mut fp = Vec::new();
                                        if let Place::Enm(r, _) = &f.place {
                                            fp.push(format!("scalar = {r}"));
                                        }
                                        if is_char {
                                            fp.push("char".to_string());
                                        }
                                        if !fp.is_empty() {
                                            code.push_str(&format!(
                                                "        #[lean({})]\n",
                                                fp.join(", ")
                                            ));
                                        }
                                        code.push_str(&format!(
                                            "        {},\n",
                                            render_ty(&f.ty, pre)
                                        ));
                                    }
                                    code.push_str("    ),\n");
                                } else {
                                    code.push_str(&format!("    {} {{\n", c.variant));
                                    for f in &c.fields {
                                        let is_char =
                                            meta.is_some_and(|m| m.char_fields.contains(&f.lean));
                                        let fa = render_field_attr(f, is_char);
                                        if !fa.is_empty() {
                                            code.push_str("        ");
                                            code.push_str(&fa);
                                        }
                                        code.push_str(&format!(
                                            "        {}: {},\n",
                                            f.ident,
                                            render_ty(&f.ty, pre)
                                        ));
                                    }
                                    code.push_str("    },\n");
                                }
                            }
                        }
                        code.push('}');
                        out.push(RenderedItem {
                            lean: d.lean,
                            rust: d.name.to_string(),
                            generics: d.generics,
                            is_enum_only: false,
                            code,
                        });
                    }
                    "lean_enum" => {
                        let e = parse_enum.parse2(t).map_err(|e| e.to_string())?;
                        let meta = collect_marker_meta(&e.attrs);
                        let skips = preserved_skips
                            .get(&e.lean)
                            .map(Vec::as_slice)
                            .unwrap_or(&[]);
                        let mut code = format!("#[lean_obj::lean_enum({:?})]\n", e.lean);
                        code.push_str(&render_meta_attrs(&meta, pre, skips));
                        code.push_str(&format!("pub enum {} {{\n", e.name));
                        for (full, v, _) in &e.ctors {
                            let short = ctor_short(&e.lean, full).unwrap_or_default();
                            if short != lower_first(&v.to_string()) {
                                code.push_str(&format!("    #[lean({short:?})]\n"));
                            }
                            code.push_str(&format!("    {v},\n"));
                        }
                        code.push('}');
                        out.push(RenderedItem {
                            lean: e.lean,
                            rust: e.name.to_string(),
                            generics: Vec::new(),
                            is_enum_only: true,
                            code,
                        });
                    }
                    _ => {}
                }
            }
            syn::Item::Impl(imp)
                if doc_text(&imp.attrs).contains(", represented by its field `") =>
            {
                let doc = doc_text(&imp.attrs);
                let lean = doc
                    .trim_start_matches('`')
                    .split('`')
                    .next()
                    .unwrap_or_default()
                    .to_string();
                let lean_field = doc
                    .rsplit("represented by its field `")
                    .next()
                    .and_then(|s| s.split('`').next())
                    .unwrap_or_default()
                    .to_string();
                let (Some(syn::Item::Type(alias)), Some(syn::Item::Trait(tr))) =
                    (items.get(i + 1), items.get(i + 2))
                else {
                    return Err(format!("{lean}: not a trivial structure's items"));
                };
                let generics: Vec<Ident> = alias
                    .generics
                    .type_params()
                    .map(|p| p.ident.clone())
                    .collect();
                let Some((field, ty)) = tr.items.iter().find_map(|t| match t {
                    syn::TraitItem::Fn(f) if f.sig.ident == "mk" => match f.sig.inputs.first() {
                        Some(syn::FnArg::Typed(a)) => match &*a.pat {
                            syn::Pat::Ident(p) => Some((p.ident.clone(), (*a.ty).clone())),
                            _ => None,
                        },
                        _ => None,
                    },
                    _ => None,
                }) else {
                    return Err(format!("{lean}: a trivial structure without mk"));
                };
                let meta = marker_meta.get(&lean);
                let skips = preserved_skips.get(&lean).map(Vec::as_slice).unwrap_or(&[]);
                let mut head_opts = vec![format!("{lean:?}")];
                if let Some(ctor) = meta.and_then(|m| m.struct_ctor.as_ref())
                    && *ctor != format!("{lean}.mk")
                {
                    head_opts.push(format!("ctor = {ctor:?}"));
                }
                head_opts.push("trivial".to_string());
                let mut code = format!("#[lean_obj::lean_struct({})]\n", head_opts.join(", "));
                if let Some(meta) = meta {
                    code.push_str(&render_meta_attrs(meta, pre, skips));
                }
                code.push_str(&format!(
                    "pub struct {}{} {{\n",
                    alias.ident,
                    render_generics(&generics)
                ));
                if lean_field != lower_camel(&field.to_string()) {
                    code.push_str(&format!("    #[lean({lean_field:?})]\n"));
                }
                code.push_str(&format!("    {field}: {},\n}}", render_ty(&ty, pre)));
                out.push(RenderedItem {
                    lean,
                    rust: alias.ident.to_string(),
                    generics,
                    is_enum_only: false,
                    code,
                });
            }
            _ => {}
        }
    }
    Ok(out)
}

fn ensure_parent_mod_decls(rel: &str) -> Result<(), String> {
    let root = Path::new("ports/lean-types/src");
    let parts: Vec<&str> = rel.split("::").collect();
    for depth in 1..parts.len() {
        let parent_rel = parts[..depth].join("::");
        let child = parts[depth];
        let parent_file = module_file(root, &parent_rel);
        let decl = format!("pub mod {child};");
        if !parent_file.exists() {
            if let Some(dir) = parent_file.parent() {
                std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            }
            let content = format!(
                "//! Generated module container (spec 016).\n\n/// The kind markers of this module's types (`lean_obj::Kind`).\npub mod kinds {{}}\n\n{decl}\n"
            );
            std::fs::write(&parent_file, content)
                .map_err(|e| format!("{}: {e}", parent_file.display()))?;
        } else {
            let mut text = std::fs::read_to_string(&parent_file)
                .map_err(|e| format!("{}: {e}", parent_file.display()))?;
            if !text.lines().any(|l| l.trim() == decl) {
                if !text.ends_with('\n') {
                    text.push('\n');
                }
                text.push_str(&decl);
                text.push('\n');
                std::fs::write(&parent_file, text)
                    .map_err(|e| format!("{}: {e}", parent_file.display()))?;
            }
        }
    }
    Ok(())
}

/// Syncs `ports/lean-types/src/<rel>.rs` to match `generated` (spec 016): creates new files
/// (and parent `pub mod` declarations), or surgically replaces/adds/removes mismatched
/// `#[lean_struct]`/`#[lean_enum]` items and updates `pub mod kinds` in existing files.
pub fn sync_module(module: &str, generated: &str) -> Result<bool, String> {
    let rel = crate::abi::types::module_path(module);
    let pre = format!("crate::{rel}::");
    let root = Path::new("ports/lean-types/src");
    let file_path = module_file(root, &rel);

    if !file_path.exists() {
        let items = render_generated_items(generated, &pre, &BTreeMap::new())?;
        if items.is_empty() {
            return Ok(false);
        }
        if let Some(dir) = file_path.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        let mut out = format!(
            "//! Lean module `{module}`: its structures and inductive types as Rust items (spec 016):\n//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and\n//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).\n\n"
        );
        for it in &items {
            out.push_str(&it.code);
            out.push_str("\n\n");
        }
        out.push_str(
            "/// The kind markers of this module's types (`lean_obj::Kind`).\npub mod kinds {\n",
        );
        for it in items.iter().filter(|i| !i.is_enum_only) {
            out.push_str(&render_marker_line(&it.rust, &it.generics));
            out.push('\n');
        }
        out.push_str("}\n");
        std::fs::write(&file_path, out).map_err(|e| format!("{}: {e}", file_path.display()))?;
        ensure_parent_mod_decls(&rel)?;
        return Ok(true);
    }

    // Existing file: skip if already valid.
    if verify(module, generated).is_ok() {
        return Ok(false);
    }

    let text =
        std::fs::read_to_string(&file_path).map_err(|e| format!("{}: {e}", file_path.display()))?;
    let expected = generated_types(generated, &pre)?;
    let written =
        written_types(&text, &pre).map_err(|e| format!("{}: {e}", file_path.display()))?;

    // Collect any `#[lean(skip(...))]` attributes from existing items so we preserve them.
    let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file_path.display()))?;
    let mut preserved_skips: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut existing_spans: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    let mut kinds_span: Option<(usize, usize)> = None;
    for item in &parsed.items {
        use syn::spanned::Spanned;
        match item {
            syn::Item::Mod(m) if m.ident == "kinds" => {
                let s = m.span().start().line;
                let e = m.span().end().line;
                kinds_span = Some((s, e));
            }
            syn::Item::Struct(s) => {
                if let Some(lean) = item_lean_name(&s.attrs) {
                    let start = s
                        .attrs
                        .first()
                        .map(|a| a.span().start().line)
                        .unwrap_or_else(|| s.span().start().line);
                    let end = s.span().end().line;
                    existing_spans.insert(lean.clone(), (start, end));
                    let skips = extract_skip_attrs(&s.attrs);
                    if !skips.is_empty() {
                        preserved_skips.insert(lean, skips);
                    }
                }
            }
            syn::Item::Enum(e) => {
                if let Some(lean) = item_lean_name(&e.attrs) {
                    let start = e
                        .attrs
                        .first()
                        .map(|a| a.span().start().line)
                        .unwrap_or_else(|| e.span().start().line);
                    let end = e.span().end().line;
                    existing_spans.insert(lean.clone(), (start, end));
                    let skips = extract_skip_attrs(&e.attrs);
                    if !skips.is_empty() {
                        preserved_skips.insert(lean, skips);
                    }
                }
            }
            _ => {}
        }
    }

    let rendered = render_generated_items(generated, &pre, &preserved_skips)?;
    let rendered_map: BTreeMap<String, &RenderedItem> =
        rendered.iter().map(|r| (r.lean.clone(), r)).collect();

    // Build line-range edits (1-based inclusive line numbers).
    let lines: Vec<&str> = text.lines().collect();
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    for (lean, (start, end)) in &existing_spans {
        match expected.get(lean) {
            None => {
                // Removed from IR.
                edits.push((*start, *end, String::new()));
            }
            Some(want) if written.get(lean) != Some(want) => {
                if let Some(r) = rendered_map.get(lean) {
                    edits.push((*start, *end, r.code.clone()));
                }
            }
            _ => {}
        }
    }

    // Newly added items in IR not yet in the file.
    let added: Vec<&RenderedItem> = rendered
        .iter()
        .filter(|r| !existing_spans.contains_key(&r.lean))
        .collect();

    // Update `pub mod kinds` to include any added non-enum types and drop removed ones.
    if let Some((ks, ke)) = kinds_span {
        let mut kind_lines = Vec::new();
        let mut have_kinds: std::collections::BTreeSet<String> = Default::default();
        for l in &lines[(ks - 1)..ke] {
            let t = l.trim();
            if t.starts_with("pub struct ") {
                let name = t
                    .trim_start_matches("pub struct ")
                    .split(|c: char| !c.is_alphanumeric() && c != '_')
                    .next()
                    .unwrap_or_default();
                // Keep marker if it's still in rendered OR not managed by lean_struct/lean_enum (e.g. hand-written Expr).
                let removed = existing_spans.keys().any(|ln| {
                    !expected.contains_key(ln)
                        && written.get(ln).is_some_and(|td| match td {
                            TypeDesc::Struct { rust, .. }
                            | TypeDesc::Inductive { rust, .. }
                            | TypeDesc::Enum { rust, .. } => rust == name,
                        })
                });
                if !removed {
                    kind_lines.push((*l).to_string());
                    have_kinds.insert(name.to_string());
                }
            } else if t == "pub mod kinds {}" {
                kind_lines.push("pub mod kinds {".to_string());
                for r in rendered.iter().filter(|r| !r.is_enum_only) {
                    if !have_kinds.contains(&r.rust) {
                        kind_lines.push(render_marker_line(&r.rust, &r.generics));
                        have_kinds.insert(r.rust.clone());
                    }
                }
                kind_lines.push("}".to_string());
            } else if t == "}" {
                for r in rendered.iter().filter(|r| !r.is_enum_only) {
                    if !have_kinds.contains(&r.rust) {
                        kind_lines.push(render_marker_line(&r.rust, &r.generics));
                        have_kinds.insert(r.rust.clone());
                    }
                }
                kind_lines.push((*l).to_string());
            } else {
                kind_lines.push((*l).to_string());
            }
        }
        let mut rep = String::new();
        for a in &added {
            rep.push_str(&a.code);
            rep.push_str("\n\n");
        }
        rep.push_str(&kind_lines.join("\n"));
        edits.push((ks, ke, rep));
    } else if !added.is_empty() {
        let last = lines.len();
        let mut rep = lines[last - 1].to_string();
        for a in &added {
            rep.push_str("\n\n");
            rep.push_str(&a.code);
        }
        edits.push((last, last, rep));
    }

    edits.sort_by_key(|(s, _, _)| *s);
    let mut new_lines: Vec<String> = Vec::new();
    let mut cur = 1usize;
    for (start, end, replacement) in edits {
        while cur < start {
            new_lines.push(lines[cur - 1].to_string());
            cur += 1;
        }
        if !replacement.is_empty() {
            new_lines.push(replacement);
        }
        cur = end + 1;
    }
    while cur <= lines.len() {
        new_lines.push(lines[cur - 1].to_string());
        cur += 1;
    }
    let mut final_text = new_lines.join("\n");
    final_text.push('\n');
    std::fs::write(&file_path, final_text).map_err(|e| format!("{}: {e}", file_path.display()))?;
    Ok(true)
}

fn item_lean_name(attrs: &[Attribute]) -> Option<String> {
    attrs.iter().find_map(|a| {
        let last = a.path().segments.last()?.ident.to_string();
        if last != "lean_struct" && last != "lean_enum" {
            return None;
        }
        a.parse_args_with(|input: ParseStream| {
            let s = input.parse::<LitStr>()?.value();
            let _: TokenStream = input.parse()?;
            Ok(s)
        })
        .ok()
    })
}

fn extract_skip_attrs(attrs: &[Attribute]) -> Vec<String> {
    attrs
        .iter()
        .filter(|a| {
            a.path().is_ident("lean")
                && a.parse_args_with(|input: ParseStream| {
                    let id = <Ident as syn::ext::IdentExt>::parse_any(input)?;
                    let _: TokenStream = input.parse()?;
                    Ok(id == "skip")
                })
                .unwrap_or(false)
        })
        .map(|a| a.to_token_stream().to_string())
        .collect()
}
