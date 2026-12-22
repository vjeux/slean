//! spec 002 FR17, spec 016: whether the instances lean-types' items derive are the ones Lean's handlers
//! make. An item's `#[derive(Lean..)]` makes each from the item's fields and its `#[lean(..)]` items
//! (lean-obj-macros' `lean_derive.rs`). abi-gen's model of lean-derive (crate::abi::derive_attrs) says
//! the same of each type from Lean's .olean files, in its kind marker of the module's view. [`verify`]
//! compares the two: which classes an item derives, and what those instances are made from.

use crate::lean_types_check::{lower_first, norm_ty, written_field};
use proc_macro2::TokenStream;
use quote::ToTokens;
use std::collections::BTreeMap;
use syn::ext::IdentExt;
use syn::parse::{ParseStream, Parser};
use syn::punctuated::Punctuated;
use syn::{Attribute, Ident, LitInt, LitStr, Token, Type, parenthesized};

/// The classes with instances lean-derive writes, as `#[derive(Lean..)]` names them.
const CLASSES: &[&str] = &[
    "BEq",
    "Hashable",
    "Repr",
    "ToJson",
    "FromJson",
    "RpcEncodable",
    "Ord",
    "DecidableEq",
    "Inhabited",
];

/// What a type's derived instances are made from, as lean-derive is told it: by group, the group's
/// entries in order, written to be compared.
type Described = BTreeMap<&'static str, Vec<String>>;

/// The groups of a [`Described`], and the classes whose instances read each.
const GROUPS: &[(&str, &[&str])] = &[
    // What the type is: a structure, an inductive or an enumeration.
    ("kind", &["Repr", "ToJson", "FromJson", "RpcEncodable"]),
    // A structure's fields, its parents' in their places, and what each is read as; the constructor
    // over them.
    ("field", &["ToJson", "FromJson", "RpcEncodable"]),
    ("mk", &["FromJson", "RpcEncodable"]),
    // A structure's own fields, its parents whole.
    ("raw", &["BEq", "Hashable", "DecidableEq", "Ord"]),
    // How many proofs come after its fields, or after a constructor's.
    ("proofs", &["Hashable"]),
    ("reprfield", &["Repr"]),
    // An inductive's constructors and their arguments, and what each is read as.
    (
        "ctor",
        &[
            "BEq",
            "Hashable",
            "DecidableEq",
            "Ord",
            "ToJson",
            "FromJson",
            "RpcEncodable",
        ],
    ),
    ("ctormk", &["FromJson", "RpcEncodable"]),
    ("reprctor", &["Repr"]),
];

/// The [`Described`] that `attrs` give, with paths into the type's own module (`pre`) as its file
/// writes them.
fn described(attrs: &[Attribute], pre: &str) -> syn::Result<Described> {
    let mut out = Described::new();
    for a in attrs.iter().filter(|a| a.path().is_ident("lean")) {
        a.parse_args_with(|input: ParseStream| {
            let head = input.fork().parse::<Ident>().map(|h| h.to_string());
            let group = match head.as_deref() {
                Ok("name") => "kind",
                Ok(h) => match GROUPS.iter().find(|(g, _)| *g == h) {
                    Some((g, _)) => g,
                    None => return input.parse::<TokenStream>().map(|_| ()),
                },
                Err(_) => return input.parse::<TokenStream>().map(|_| ()),
            };
            input.parse::<Ident>()?;
            input.parse::<Token![=]>()?;
            let entry = match group {
                "raw" => Ident::parse_any(input)?.to_string(),
                "proofs" => input.parse::<LitInt>()?.to_string(),
                "mk" => norm(&input.parse::<syn::Expr>()?, pre),
                _ => entry(input, pre, &mut out)?,
            };
            out.entry(group).or_default().push(entry);
            Ok(())
        })?;
    }
    Ok(out)
}

/// One `name`, `field`, `reprfield`, `ctor` or `reprctor` item after its `=`, as [`Described`] has it; a
/// constructor's `mk` and `proofs` go to their own groups.
fn entry(input: ParseStream, pre: &str, out: &mut Described) -> syn::Result<String> {
    let name = input.parse::<LitStr>()?.value();
    let mut text = name.clone();
    while !input.is_empty() {
        input.parse::<Token![,]>()?;
        let k = Ident::parse_any(input)?;
        let key = k.to_string();
        if !matches!(
            key.as_str(),
            "structure" | "inductive" | "enumeration" | "trivial" | "char" | "fields" | "args"
        ) {
            input.parse::<Token![=]>()?;
        }
        match key.as_str() {
            "structure" | "inductive" | "enumeration" | "trivial" => text = key,
            "char" => text += " char",
            "variant" => text += &format!(" {}", input.parse::<Ident>()?),
            "get" => {
                let get = Punctuated::<Ident, Token![.]>::parse_separated_nonempty(input)?;
                let get: Vec<String> = get.iter().map(Ident::to_string).collect();
                text += &format!(": {}", get.join("."));
            }
            "proofs" => {
                let n = input.parse::<LitInt>()?;
                out.entry("proofs")
                    .or_default()
                    .push(format!("{name}: {n}"));
            }
            "rust" | "ty" => {
                input.parse::<Type>()?;
            }
            "via" | "via_opt" | "cast" => {
                text += &format!(" {key} {}", norm_ty(&input.parse()?, pre))
            }
            "inst" => text += &format!(" inst {}", input.parse::<LitStr>()?.value()),
            "mk" => {
                let mk = norm(&input.parse::<syn::Expr>()?, pre);
                out.entry("ctormk")
                    .or_default()
                    .push(format!("{name}: {mk}"));
            }
            "fields" | "args" => {
                let list;
                parenthesized!(list in input);
                text += &format!(" ({})", args(&list, pre)?.join(", "));
            }
            _ => return Err(syn::Error::new(k.span(), format!("unknown `{key}`"))),
        }
    }
    Ok(text)
}

/// A `ctor`'s `fields(a: T as C = "a", b: T = _)` or a `reprctor`'s `args(a, b = "D", c = char, _)`.
fn args(list: ParseStream, pre: &str) -> syn::Result<Vec<String>> {
    let mut out = Vec::new();
    while !list.is_empty() {
        let mut arg = "_".to_string();
        if list.parse::<Option<Token![_]>>()?.is_none() {
            arg = Ident::parse_any(list)?.to_string();
            let mut read = String::new();
            if list.parse::<Option<Token![:]>>()?.is_some() {
                list.parse::<Type>()?;
                if list.parse::<Option<Token![as]>>()?.is_some() {
                    read = format!(" as {}", norm_ty(&list.parse()?, pre));
                }
            }
            if list.parse::<Option<Token![=]>>()?.is_some() {
                arg += &match list.parse::<Option<LitStr>>()? {
                    Some(s) => format!(" {}", s.value()),
                    None if list.parse::<Option<Token![_]>>()?.is_some() => " _".to_string(),
                    None => format!(" {}", list.parse::<Ident>()?),
                };
            }
            arg += &read;
        }
        out.push(arg);
        list.parse::<Option<Token![,]>>()?;
    }
    Ok(out)
}

fn norm(e: &impl ToTokens, pre: &str) -> String {
    let text = |s: String| s.chars().filter(|c| !c.is_whitespace()).collect::<String>();
    text(e.to_token_stream().to_string()).replace(&text(pre.to_string()), "")
}

/// A field or argument of an item: its name, its Lean name, whether that is written, and whether it is a
/// `Char` (`#[lean(char)]`).
struct Written {
    ident: String,
    lean: String,
    named: bool,
    char: bool,
}

fn written(fields: &syn::Fields) -> Result<Vec<Written>, String> {
    let is = |f: &syn::Field, k: &str| {
        let has = |a: &Attribute| {
            a.path().is_ident("lean") && a.parse_args::<Ident>().is_ok_and(|i| i == k)
        };
        f.attrs.iter().any(has)
    };
    let one = |(i, f): (usize, &syn::Field)| {
        let ident = f.ident.as_ref().map_or(format!("a{i}"), Ident::to_string);
        let (lean, _) = written_field(&f.attrs, &ident)?;
        let named = f.ident.is_some() || lean != ident;
        Ok(Written {
            char: is(f, "char"),
            ident,
            lean,
            named,
        })
    };
    fields.iter().enumerate().map(one).collect()
}

/// The [`Described`] that an item's macro writes from the item itself, of the groups its attributes do
/// not give (lean-obj-macros' `structure_carrier` and `inductive_carrier`).
fn by_macro(item: &syn::Item, lean: &str) -> Result<Described, String> {
    let option = |attrs: &[Attribute], k: &str| {
        let options = |input: ParseStream| -> syn::Result<_> {
            input.parse::<LitStr>()?;
            input.parse::<Option<Token![,]>>()?;
            Punctuated::<syn::Meta, Token![,]>::parse_terminated(input)
        };
        let named = |a: &Attribute| -> Option<syn::Meta> {
            let all = a.parse_args_with(options).ok()?;
            all.into_iter().find(|m| m.path().is_ident(k))
        };
        attrs.iter().find_map(named)
    };
    let shown = |f: &Written| format!("{}{}", f.ident, if f.char { " char" } else { "" });
    let mut out = Described::new();
    let mut put = |group: &'static str, entries: Vec<String>| out.insert(group, entries);
    match item {
        syn::Item::Struct(s) => {
            let fields = written(&s.fields)?;
            let each = |f: &dyn Fn(&Written) -> String| fields.iter().map(f).collect::<Vec<_>>();
            put("field", each(&|f| format!("{}: {}", f.lean, f.ident)));
            put("raw", each(&|f| f.ident.clone()));
            let inductive = option(&s.attrs, "inductive").is_some();
            let kind = if inductive { "inductive" } else { "structure" };
            put("kind", vec![kind.to_string()]);
            if inductive {
                let ctor = match option(&s.attrs, "ctor") {
                    Some(syn::Meta::NameValue(v)) => norm(&v.value, "").replace('"', ""),
                    _ => format!("{lean}.mk"),
                };
                put(
                    "reprctor",
                    vec![format!("{ctor} ({})", each(&shown).join(", "))],
                );
            } else {
                put("reprfield", each(&|f| format!("{}: {}", f.lean, shown(f))));
            }
        }
        syn::Item::Enum(e) if option(&e.attrs, "structure").is_some() => {
            put("kind", vec!["structure".to_string()]);
        }
        syn::Item::Enum(e)
            if option(&e.attrs, "inductive").is_none()
                && e.variants.iter().all(|v| v.fields.is_empty()) =>
        {
            put("kind", vec!["enumeration".to_string()]);
        }
        syn::Item::Enum(e) => {
            put("kind", vec!["inductive".to_string()]);
            let (mut ctors, mut reprs, mut proofs) = (Vec::new(), Vec::new(), Vec::new());
            for v in &e.variants {
                let variant = v.ident.to_string();
                let (name, _) = written_field(&v.attrs, "")?;
                let name = if name.is_empty() {
                    lower_first(&variant)
                } else {
                    name
                };
                let fields = written(&v.fields)?;
                let user = |f: &Written| {
                    if f.named {
                        f.lean.clone()
                    } else {
                        "_".to_string()
                    }
                };
                let args: Vec<String> = fields
                    .iter()
                    .map(|f| format!("{} {}", f.ident, user(f)))
                    .collect();
                let n = v.attrs.iter().find_map(proofs_of);
                proofs.extend(n.map(|n| format!("{name}: {n}")));
                ctors.push(format!("{name} {variant} ({})", args.join(", ")));
                let full = match lean.split_once("._@.") {
                    Some((base, scopes)) => format!("{base}.{name}._@.{scopes}"),
                    None => format!("{lean}.{name}"),
                };
                let args: Vec<String> = fields.iter().map(shown).collect();
                reprs.push(format!("{full} {variant} ({})", args.join(", ")));
            }
            put("ctor", ctors);
            put("reprctor", reprs);
            put("proofs", proofs);
        }
        _ => {}
    }
    Ok(out)
}

/// `#[lean(proofs = 1)]`.
fn proofs_of(a: &Attribute) -> Option<String> {
    a.parse_args_with(|input: ParseStream| {
        let k = input.parse::<Ident>()?;
        input.parse::<Token![=]>()?;
        let n = input.parse::<LitInt>()?;
        Ok((k == "proofs").then(|| n.to_string()))
    })
    .ok()
    .flatten()
}

fn lean_name(attrs: &[Attribute], heads: &[&str]) -> Option<String> {
    attrs.iter().find_map(|a| {
        let last = a.path().segments.last()?.ident.to_string();
        if !heads.contains(&last.as_str()) {
            return None;
        }
        a.parse_args_with(|input: ParseStream| {
            if input.peek(LitStr) {
                let s: LitStr = input.parse()?;
                let _: TokenStream = input.parse()?;
                return Ok(Some(s.value()));
            }
            // `#[lean(name = "..", ..)]`
            let k = Ident::parse_any(input)?;
            let r = if k == "name" {
                input.parse::<Token![=]>()?;
                Some(input.parse::<LitStr>()?.value())
            } else {
                None
            };
            let _: TokenStream = input.parse()?;
            Ok(r)
        })
        .ok()
        .flatten()
    })
}

/// The classes a type's `#[lean(skip(C))]` names.
fn skipped(attrs: &[Attribute]) -> Vec<String> {
    let mut out = Vec::new();
    for a in attrs.iter().filter(|a| a.path().is_ident("lean")) {
        let _ = a.parse_nested_meta(|m| {
            if m.path.is_ident("skip") {
                m.parse_nested_meta(|c| {
                    out.extend(c.path.get_ident().map(Ident::to_string));
                    Ok(())
                })?;
            } else if m.input.peek(syn::token::Paren) {
                let _ = m.parse_nested_meta(|_| Ok(()));
            } else if m.input.peek(Token![=]) {
                let _: TokenStream = m.value()?.parse()?;
            }
            Ok(())
        });
    }
    out
}

/// The classes of `attrs`' `#[derive(LeanBEq, ..)]` or a view's `#[derive(lean_derive::BEq, ..)]`.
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

/// By Lean name, the classes the model derives for each type of a view and what from.
fn models(view: &syn::File, pre: &str) -> syn::Result<BTreeMap<String, (Vec<String>, Described)>> {
    let mut out = BTreeMap::new();
    let mut put = |attrs: &[Attribute]| -> syn::Result<()> {
        if let Some(n) = lean_name(attrs, &["lean"]) {
            out.insert(n, (derives(attrs), described(attrs, pre)?));
        }
        Ok(())
    };
    for item in &view.items {
        match item {
            // A structure's or an inductive type's marker.
            syn::Item::Mod(m) if m.ident == "kinds" => {
                for i in m.content.iter().flat_map(|(_, items)| items) {
                    if let syn::Item::Struct(s) = i {
                        put(&s.attrs)?;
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
                    let _: TokenStream = input.parse()?;
                    Ok(attrs)
                })
                .parse2(m.mac.tokens.clone());
                if let Ok(attrs) = attrs {
                    put(&attrs)?;
                }
            }
            _ => {}
        }
    }
    Ok(out)
}

/// An item derives only the instances the model takes (each field's type has the instance, and
/// lean-types' is Lean's), and from what the model says: the same fields, proofs and constructors, each
/// read as the same type. A derive over a field the Rust type misdescribes (a one-field structure stored
/// as its scalar, a definition, whose own instance differs from its field's or its value's), or over an
/// inductive of one constructor as if it were a structure, compiles, but its instance is not Lean's.
pub(crate) fn verify(module: &str, generated: &str, text: &str, file: &str) -> Result<(), String> {
    let pre = format!("crate::{}::", crate::abi::types::module_path(module));
    let Ok(view) = syn::parse_file(generated) else {
        return Ok(());
    };
    let models = models(&view, &pre).map_err(|e| format!("{module}'s view: {e}"))?;
    let parsed = syn::parse_file(text).map_err(|e| format!("{file}: {e}"))?;
    let (mut refused, mut differ) = (Vec::new(), Vec::new());
    for item in &parsed.items {
        let attrs = match item {
            syn::Item::Struct(s) => &s.attrs,
            syn::Item::Enum(e) => &e.attrs,
            _ => continue,
        };
        let Some(lean) = lean_name(attrs, &["lean_struct", "lean_enum"]) else {
            continue;
        };
        let (allowed, want) = models.get(&lean).cloned().unwrap_or_default();
        // A `skip(C)` derive exports nothing: its impl serves other types' derives, which the
        // model judges on their own.
        let skipped = skipped(attrs);
        let classes = derives(attrs);
        for c in &classes {
            if CLASSES.contains(&c.as_str()) && !allowed.contains(c) && !skipped.contains(c) {
                refused.push(format!("{lean}: Lean{c}"));
            }
        }
        let mut have = described(attrs, &pre).map_err(|e| format!("{file}: {lean}: {e}"))?;
        for (group, entries) in by_macro(item, &lean).map_err(|e| format!("{file}: {e}"))? {
            have.entry(group).or_insert(entries);
        }
        for (group, readers) in GROUPS {
            let mut read = classes.iter().filter(|c| allowed.contains(c));
            if !read.any(|c| readers.contains(&c.as_str())) {
                continue;
            }
            // A constructor's function the item does not write is the macro's own.
            if matches!(*group, "mk" | "ctormk") && !have.contains_key(group) {
                continue;
            }
            let none = Vec::new();
            let (h, w) = (
                have.get(group).unwrap_or(&none),
                want.get(group).unwrap_or(&none),
            );
            if h != w {
                let i = (0..).find(|i| h.get(*i) != w.get(*i)).unwrap_or(0);
                let show = |v: &Vec<String>| v.get(i).cloned().unwrap_or("nothing".to_string());
                differ.push(format!(
                    "{lean}, {group} {i}: `{}`, for `{}`",
                    show(h),
                    show(w)
                ));
            }
        }
    }
    if !differ.is_empty() {
        return Err(format!(
            "{module} (spec 002 FR17): {file}'s derived instances are made from other than Lean's are \
             (the entry of the item, for the one abi-gen's model of lean-derive has from Lean's .olean \
             files):\n  {}",
            differ.join("\n  ")
        ));
    }
    if !refused.is_empty() {
        return Err(format!(
            "{module} (spec 016): {file} derives instances abi-gen's model of lean-derive \
             refuses (a field whose Rust type has another instance than its Lean type; see abi-gen \
             --safe's \"cannot generate yet\" list):\n  {}",
            refused.join("\n  ")
        ));
    }
    Ok(())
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
    #[lean(raw = hash)]
    pub struct Artifact;
}
"#;
        let ok = r#"
#[lean_obj::lean_struct("Lake.Artifact")]
#[derive(LeanBEq)]
pub struct Artifact { hash: u64 }
"#;
        assert!(verify("Lake.Config.Artifact", view, ok, "artifact.rs").is_ok());
        let refused = ok.replace("#[derive(LeanBEq)]", "#[derive(LeanBEq, LeanRepr)]");
        let e = verify("Lake.Config.Artifact", view, &refused, "artifact.rs").unwrap_err();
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
        assert!(verify("M", view, item, "sign.rs").is_ok());
        let refused = item.replace("LeanRepr", "LeanRepr, LeanBEq");
        let e = verify("M", view, &refused, "sign.rs").unwrap_err();
        assert!(e.contains("Float.Model.UnpackedFloat.Sign: LeanBEq"), "{e}");
    }

    /// spec 002 FR17: what an item's instances are made from is what the model says. Refused: a position
    /// (`SubExpr.Pos`, a `Nat` with JSON of its own) read as a `Nat` or as another type; an inductive of
    /// one constructor shown as a structure; a `Char` as its number; a proof that is not shown, or not
    /// hashed; an implicit argument shown; a parent's fields not in its place. A class the item does not
    /// derive is not asked for.
    #[test]
    fn an_item_s_instances_are_made_from_what_the_model_says() {
        let view = r#"
pub mod kinds {
    #[derive(lean_derive::ToJson, lean_derive::FromJson, lean_derive::Repr)]
    #[lean(name = "Lean.SubExpr.GoalLocation", rust = crate::lean::sub_expr::GoalLocation, inductive)]
    #[lean(ctor = "at", variant = At, mk = <crate::lean::sub_expr::GoalLocation as crate::lean::sub_expr::GoalLocationApi>::at(a0, a1), fields(a0: crate::Prod<u8, u8> = _, a1: lean_obj::Nat as crate::lean::sub_expr::Pos = _))]
    #[lean(reprctor = "Lean.SubExpr.GoalLocation.at", variant = At, args(a1 = "Lean.SubExpr.Pos.instRepr"))]
    pub struct GoalLocation;
    #[derive(lean_derive::Repr)]
    #[lean(name = "Lean.SubExpr.Op", rust = crate::lean::sub_expr::Op, inductive)]
    #[lean(reprctor = "Lean.SubExpr.Op.mul", args(w))]
    pub struct Op;
    #[derive(lean_derive::Repr, lean_derive::Hashable, lean_derive::ToJson)]
    #[lean(name = "Lean.SubExpr.Sep", rust = crate::lean::sub_expr::Sep, structure)]
    #[lean(field = "sep", get = to_base.sep, ty = u32)]
    #[lean(raw = to_base)]
    #[lean(proofs = 1)]
    #[lean(reprfield = "toBase", get = to_base, char)]
    #[lean(reprfield = "valid")]
    pub struct Sep;
}
"#;
        let item = r#"
#[lean_obj::lean_enum("Lean.SubExpr.GoalLocation")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(ctor = "at", variant = At, mk = <GoalLocation as GoalLocationApi>::at(a0, a1), fields(a0: crate::Prod<u8, u8> = _, a1: lean_obj::Nat as Pos = _))]
pub enum GoalLocation { At(crate::Prod<u8, u8>, lean_obj::Nat) }
#[lean_obj::lean_struct("Lean.SubExpr.Op", ctor = "Lean.SubExpr.Op.mul", trivial, inductive)]
#[derive(LeanRepr)]
pub struct Op { w: crate::lean::expr::Expr }
#[lean_obj::lean_struct("Lean.SubExpr.Sep")]
#[derive(LeanRepr, LeanHashable, LeanToJson)]
#[lean(field = "sep", get = to_base.sep, ty = u32)]
#[lean(proofs = 1)]
#[lean(reprfield = "toBase", get = to_base, char)]
#[lean(reprfield = "valid")]
pub struct Sep { to_base: Base }
"#;
        let check = |text: &str| verify("Lean.SubExpr", view, text, "sub_expr.rs");
        check(item).expect("each instance is the model's");
        let at = "GoalLocation, ctor 0: `at At (a0 _, a1 _)`, for `at At (a0 _, a1 _ as Pos)`";
        for (from, to, said) in [
            (" as Pos", "", at),
            (" as Pos", " as Name", "`at At (a0 _, a1 _ as Name)`"),
            ("::at(a0, a1)", "::hyp(a0, a1)", "GoalLocation, ctormk 0: "),
            (
                "LeanFromJson)",
                "LeanFromJson, LeanRepr)",
                "at At (a0, a1)`, for `Lean.SubExpr.GoalLocation.at At (a1 Lean.SubExpr.Pos.instRepr)",
            ),
            (
                ", inductive)]",
                ")]",
                "Op, kind 0: `structure`, for `inductive`",
            ),
            (
                "#[lean(proofs = 1)]",
                "",
                "Sep, proofs 0: `nothing`, for `1`",
            ),
            (
                ", char)]",
                ")]",
                "Sep, reprfield 0: `toBase: to_base`, for `toBase: to_base char`",
            ),
            (
                "#[lean(reprfield = \"valid\")]",
                "",
                "Sep, reprfield 1: `nothing`, for `valid`",
            ),
            (
                "#[lean(field = \"sep\", get = to_base.sep, ty = u32)]",
                "",
                "Sep, field 0: `toBase: to_base`, for `sep: to_base.sep`",
            ),
        ] {
            assert_eq!(item.matches(from).count(), 1, "{from}");
            let e = check(&item.replace(from, to)).expect_err(from);
            assert!(e.contains(said), "{from} as {to}: {e}");
        }
    }
}
