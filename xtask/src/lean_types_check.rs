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

/// Every file under `root` holding `#[lean_struct]`/`#[lean_enum]` items, with the Lean name of
/// its first item, in path order.
pub fn item_files(root: &Path) -> Vec<(PathBuf, String)> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().is_some_and(|x| x == "rs") {
                out.push(p);
            }
        }
    }
    let mut files = Vec::new();
    walk(root, &mut files);
    files.sort();
    files
        .into_iter()
        .filter_map(|f| {
            let text = std::fs::read_to_string(&f).ok()?;
            let at = ["#[lean_obj::lean_struct(\"", "#[lean_obj::lean_enum(\""]
                .iter()
                .filter_map(|m| text.find(m).map(|i| i + m.len()))
                .min()?;
            let name = text[at..].split('"').next()?.to_string();
            Some((f, name))
        })
        .collect()
}

/// spec 016 FR15: the files under `root` of `#[lean_struct]`/`#[lean_enum]` items (each with its
/// first item's Lean name) that are none of `visited`, the files the IR's modules lead to, and
/// whose package (the first item's first component) `ships` says the toolchain has.
pub fn unvisited_item_files(
    root: &Path,
    visited: &std::collections::HashSet<PathBuf>,
    ships: impl Fn(&str) -> bool,
) -> Vec<(PathBuf, String)> {
    item_files(root)
        .into_iter()
        .filter(|(f, first)| {
            !visited.contains(f) && ships(first.split('.').next().unwrap_or_default())
        })
        .collect()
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
    shape: (usize, usize),
    fields: Vec<DslField>,
}

struct DslCtor {
    full: String,
    variant: Ident,
    tag: usize,
    /// `None` for a boxed (nullary) constructor.
    shape: Option<(usize, usize)>,
    fields: Vec<DslField>,
}

struct DslInductive {
    lean: String,
    name: Ident,
    ctors: Vec<DslCtor>,
}

struct DslEnum {
    lean: String,
    name: Ident,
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
    gens(input)?;
    kw(input, "tag")?;
    lit_usize(input)?;
    kw(input, "shape")?;
    let c;
    parenthesized!(c in input);
    let no = lit_usize(&c)?;
    c.parse::<Token![,]>()?;
    let ss = lit_usize(&c)?;
    kw(input, "mk")?;
    input.parse::<LitStr>()?;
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
        shape: (no, ss),
        fields,
    })
}

fn parse_inductive(input: ParseStream) -> syn::Result<DslInductive> {
    let lean = input.parse::<LitStr>()?.value();
    let name: Ident = input.parse()?;
    let _view: Ident = input.parse()?;
    let _api: Ident = input.parse()?;
    gens(input)?;
    let mut ctors = Vec::new();
    kw(input, "boxed")?;
    let b;
    braced!(b in input);
    while !b.is_empty() {
        let full = b.parse::<LitStr>()?.value();
        let variant: Ident = b.parse()?;
        let _func: Ident = b.call(syn::ext::IdentExt::parse_any)?;
        let tag = lit_usize(&b)?;
        b.parse::<Token![;]>()?;
        ctors.push(DslCtor {
            full,
            variant,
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
        let _func: Ident = o.call(syn::ext::IdentExt::parse_any)?;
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
            tag,
            shape: Some((no, ss)),
            fields,
        });
    }
    ctors.sort_by_key(|c| c.tag);
    Ok(DslInductive { lean, name, ctors })
}

fn parse_enum(input: ParseStream) -> syn::Result<DslEnum> {
    let lean = input.parse::<LitStr>()?.value();
    let name: Ident = input.parse()?;
    let _repr: Ident = input.parse()?;
    input.call(Attribute::parse_outer)?;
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
    Ok(DslEnum { lean, name, ctors })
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

    /// spec 016 FR15: the lean-types files of items no module of the IR leads to are found (each
    /// with its first item), but not a visited file, a file of no items, or a file of a package the
    /// toolchain does not ship. Before, such a file was never compared with anything.
    #[test]
    fn item_files_no_module_leads_to_are_found() {
        let root =
            std::env::temp_dir().join(format!("slean-lean-types-files-{}", std::process::id()));
        let write = |rel: &str, text: &str| {
            let p = root.join(rel);
            std::fs::create_dir_all(p.parent().expect("a directory")).expect("the directory");
            std::fs::write(&p, text).expect("the file");
            p
        };
        let visited = write(
            "lean/kept.rs",
            "#[lean_obj::lean_struct(\"Lean.Kept\")]\npub struct Kept {}\n",
        );
        let gone = write(
            "lean/gone.rs",
            "pub use x::Y;\n#[lean_obj::lean_enum(\"Lean.Gone.Mode\")]\npub enum Mode { A }\n#[lean_obj::lean_struct(\"Lean.Gone.S\")]\npub struct S {}\n",
        );
        write("lean/plain.rs", "pub fn f() {}\n");
        write(
            "lean_export/parse.rs",
            "#[lean_obj::lean_struct(\"LeanExport.Parse.S\")]\npub struct S {}\n",
        );
        let found = unvisited_item_files(
            &root,
            &std::collections::HashSet::from([visited]),
            |package| package != "LeanExport",
        );
        let _ = std::fs::remove_dir_all(&root);
        assert_eq!(found, [(gone, "Lean.Gone.Mode".to_string())]);
    }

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
