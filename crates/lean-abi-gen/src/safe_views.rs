//! Safe views (SAFETY.md, tier 3): the code of the `lean-types` crate, generated over lean-obj's
//! checked core, with no `unsafe` anywhere (`#![forbid(unsafe_code)]`).
//!
//! Per Lean type `T` of a module (same selection, names and layouts as [`crate::views`]):
//! - a marker `kinds::T` implementing `lean_obj::Kind`: `view()` checks the object's shape
//!   (boxed scalar or constructor, tag, field count, scalar size) and hands out the fields
//!   borrowed; `matches()` checks a shape without destructuring;
//! - the handle `pub type T = lean_obj::Lean<kinds::T>`;
//! - a trait `TApi` with the constructors (owned arguments only), the field getters (borrowed
//!   objects, scalars by value) and the functional updates `with_<field>` (in place when the
//!   object is exclusive, through `make_mut`). `lean_types::prelude::*` brings every trait into
//!   scope.
//! - Enumerations are Rust enums; single-field structures the compiler represents by their field
//!   are a kind over that field's type.
//!
//! Not yet generated: constructors of computed-field types (`Expr`, `Level`, `Name`, ...), which
//! call Lean's `<ctor>._override` (a call into compiled code: tier-2 glue), and `Hash`/`Eq` from
//! Lean's own instances (also through the glue).

use crate::types::{Field, Inductive, RustTy, Scalar, TypeDb};
use crate::views::{
    BUILTIN_REPR, CtorView, Skipped, Views, field_ident, generic_decl, generic_or_obj, upper_camel,
};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// spec 016 FR45: the inductives whose generated `Kind::view` and `Kind::matches` are
/// `#[inline]`: the ones every traversal views at each node (profiles: `Expr::view` was 14% self
/// time on grind's cluster).
const HOT_VIEWS: &[&str] = &["Lean.Expr", "Lean.Level", "Lean.Name"];

/// Structures whose runtime objects hold object fields after the ones they declare: their views
/// accept any number of object fields from the declared ones on. v4.37's `IO.Process.Child` holds
/// its process object after its three handles (uv/process.cpp), which a view checking for exactly
/// three refused ("Child: not a Child", every server test spawning a worker; spec 036 FR3).
const RUNTIME_EXTENDED: &[&str] = &["IO.Process.Child"];

/// A type in an object position (a container element, a generic argument): scalars boxed.
pub(crate) fn sty(ty: &RustTy, g: &[u32]) -> String {
    match ty {
        RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. } => {
            format!("crate::Boxed<{}>", fty(ty, g))
        }
        RustTy::Erased | RustTy::Unit | RustTy::Obj | RustTy::Closure { .. } => {
            "lean_obj::Obj".into()
        }
        RustTy::Int => "lean_obj::Int".into(),
        RustTy::Nat => "lean_obj::Nat".into(),
        RustTy::Str => "lean_obj::LString".into(),
        RustTy::Array(t) => format!("lean_obj::LArray<{}>", sty(t, g)),
        RustTy::List(t) => format!("crate::List<{}>", sty(t, g)),
        RustTy::Option(t) => format!("crate::Option<{}>", sty(t, g)),
        RustTy::Prod(a, b) => format!("crate::Prod<{}, {}>", sty(a, g), sty(b, g)),
        RustTy::View { path, args, .. } => {
            if args.is_empty() {
                format!("crate::{path}")
            } else {
                format!(
                    "crate::{path}<{}>",
                    args.iter()
                        .map(|a| sty(a, g))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        RustTy::Param(i) => format!("T{i}"),
    }
}

/// A field's type in constructors and getters: scalars unboxed, the rest handles.
pub(crate) fn fty(ty: &RustTy, g: &[u32]) -> String {
    match ty {
        RustTy::Bool => "bool".into(),
        RustTy::Scalar(s) => s.rust().into(),
        RustTy::Char => "u32".into(),
        RustTy::Enum { path, .. } => format!("crate::{path}"),
        t => sty(t, g),
    }
}

fn is_scalar(ty: &RustTy) -> bool {
    matches!(
        ty,
        RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. }
    )
}

/// The lean-obj accessor suffix of a stored scalar.
fn scalar_access(size: u32, ty: &RustTy) -> &'static str {
    match (size, ty) {
        (8, RustTy::Scalar(Scalar::F64)) => "f64",
        (4, RustTy::Scalar(Scalar::F32)) => "f32",
        (1, _) => "u8",
        (2, _) => "u16",
        (4, _) => "u32",
        _ => "u64",
    }
}

/// The stored bits of a scalar value `x` (for the constructor and the updates).
fn to_stored(ty: &RustTy, x: &str) -> String {
    match ty {
        RustTy::Bool => format!("{x} as u8"),
        RustTy::Enum { repr, .. } => format!("{x} as {}", repr.rust()),
        _ => x.into(),
    }
}

/// A stored scalar read `raw` as the field's type.
fn from_stored(ty: &RustTy, raw: &str) -> String {
    match ty {
        RustTy::Bool => format!("{raw} != 0"),
        RustTy::Enum { .. } => format!("{}::from_repr({raw})", fty(ty, &[])),
        _ => raw.into(),
    }
}

/// Reading field `f` from a checked constructor `c` (an expression borrowing `c`'s object).
fn read(ty: &RustTy, place: &Field, num_objs: u32, g: &[u32]) -> Option<String> {
    Some(match place {
        Field::Object { idx, .. } => {
            if is_scalar(ty) {
                format!(
                    "<{} as lean_obj::Value>::cast_ref(c.field({idx})).view()",
                    sty(ty, g)
                )
            } else {
                format!(
                    "<{} as lean_obj::Value>::cast_ref(c.field({idx}))",
                    sty(ty, g)
                )
            }
        }
        Field::Scalar { size, offset, .. } => {
            from_stored(ty, &format!("c.{}({offset})", scalar_access(*size, ty)))
        }
        Field::USize { idx } => format!("c.usize({})", idx.saturating_sub(num_objs)),
        _ => return None,
    })
}

/// A field's type in a view (objects borrowed, scalars by value).
fn view_ty(ty: &RustTy, g: &[u32]) -> String {
    if is_scalar(ty) {
        fty(ty, g)
    } else {
        format!("&'a {}", sty(ty, g))
    }
}

fn gen_list(g: &[u32]) -> String {
    g.iter()
        .map(|i| format!("T{i}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The generic parameters as a tuple type (`()`, `(T0,)`, `(T0, T1)`).
fn gen_tuple(g: &[u32]) -> String {
    match g.len() {
        0 => "()".into(),
        1 => format!("(T{},)", g[0]),
        _ => format!("({})", gen_list(g)),
    }
}

fn gen_bounds(g: &[u32]) -> String {
    if g.is_empty() {
        String::new()
    } else {
        format!(
            "<{}>",
            g.iter()
                .map(|i| format!("T{i}: lean_obj::Value"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

/// `<'a, T0, ...>` for a view type.
fn lt_gen(g: &[u32]) -> String {
    if g.is_empty() {
        "<'a>".into()
    } else {
        format!("<'a, {}>", gen_list(g))
    }
}

/// The marker struct of a kind (generic markers hold a phantom of their parameters).
fn marker(rust_name: &str, g: &[u32]) -> String {
    if g.is_empty() {
        format!("    pub struct {rust_name};\n")
    } else {
        format!(
            "    pub struct {rust_name}<{}>(core::marker::PhantomData<fn() -> {}>);\n",
            gen_list(g),
            gen_tuple(g)
        )
    }
}

impl TypeDb {
    /// spec 016 FR60: the types of `chosen` to emit given the ones the workspace names (`keep`):
    /// those, the ones lean-derive derives or `updates.txt` updates or that are hot, and every type
    /// their constructors' fields reach (a getter hands out its field's view, which the caller
    /// uses without naming it).
    pub fn types_reached(
        &self,
        chosen: &[Inductive],
        keep: &FxHashSet<String>,
    ) -> FxHashSet<String> {
        let by_name: FxHashMap<&str, &Inductive> =
            chosen.iter().map(|i| (i.name.as_str(), i)).collect();
        let by_path: FxHashMap<String, &str> = chosen
            .iter()
            .filter_map(|i| Some((self.view_path(&i.name)?, i.name.as_str())))
            .collect();
        let updated: FxHashSet<&str> = self
            .updates
            .iter()
            .filter_map(|u| u.rsplit_once('.').map(|(s, _)| s))
            .collect();
        let mut kept: FxHashSet<String> = FxHashSet::default();
        let mut work: Vec<&str> = chosen
            .iter()
            .map(|i| i.name.as_str())
            .filter(|n| {
                keep.contains(*n)
                    || self.derived.contains_key(*n)
                    || updated.contains(n)
                    || HOT_VIEWS.contains(n)
            })
            .collect();
        fn visit<'a>(t: &RustTy, by_path: &FxHashMap<String, &'a str>, out: &mut Vec<&'a str>) {
            match t {
                RustTy::View { path, args, .. } => {
                    if let Some(n) = by_path.get(path) {
                        out.push(n);
                    }
                    for a in args {
                        visit(a, by_path, out);
                    }
                }
                RustTy::Enum { path, .. } => {
                    if let Some(n) = by_path.get(path) {
                        out.push(n);
                    }
                }
                RustTy::Array(a) | RustTy::List(a) | RustTy::Option(a) => visit(a, by_path, out),
                RustTy::Prod(a, b) => {
                    visit(a, by_path, out);
                    visit(b, by_path, out);
                }
                RustTy::Closure { args, ret } => {
                    for a in args {
                        visit(a, by_path, out);
                    }
                    visit(ret, by_path, out);
                }
                _ => {}
            }
        }
        while let Some(n) = work.pop() {
            if !kept.insert(n.to_string()) {
                continue;
            }
            let Some(ind) = by_name.get(n) else { continue };
            let mut next = Vec::new();
            for c in &ind.ctors {
                for (d, fty) in self.ctor_field_types(c, ind.num_params) {
                    visit(&self.rust_type(fty, d, ind.num_params), &by_path, &mut next);
                }
            }
            work.extend(next.into_iter().filter(|m| !kept.contains(*m)));
        }
        kept
    }

    /// spec 016 FR60: the (Lean name, view path) of every type that gets a safe view, before any
    /// pruning: what `abi-gen --safe --prune-types` looks for in the workspace.
    pub fn safe_view_names(&mut self) -> Vec<(String, String)> {
        let keep = self.keep_types.take();
        let (views, _) = self.emit_safe_views(&|_: &str| true);
        drop(views);
        let names: Vec<(String, String)> = self
            .emitted
            .iter()
            .flatten()
            .filter_map(|n| Some((n.clone(), self.view_path(n)?)))
            .collect();
        self.keep_types = keep;
        self.emitted = None;
        self.derive_emitted.clear();
        names
    }

    /// The safe views of the types of modules `select` accepts, one string per module: the
    /// module's code, and its markers (to go in the module's `kinds` submodule).
    pub fn emit_safe_views(
        &mut self,
        select: &dyn Fn(&str) -> bool,
    ) -> (Views, BTreeMap<String, String>) {
        let mut skipped = Skipped::default();
        let mut chosen: Vec<Inductive> = Vec::new();
        let mut names: Vec<String> = self.impure.keys().cloned().collect();
        names.sort();
        for name in names {
            let Some(ind) = self.inductive(&name) else {
                continue;
            };
            if !select(&ind.module)
                || ind.ctors.is_empty()
                || name.ends_with("._impl")
                || BUILTIN_REPR.contains(&name.as_str())
            {
                continue;
            }
            // Lean's own containers are hand-written in lean-types.
            if ["List", "Option", "Prod"].contains(&name.as_str()) {
                continue;
            }
            // Lake's computed-field types: their constructors are compiled `_override`s, which only
            // the binaries that link Lake have (lean-glue imports nothing of Lake), so they stay untyped.
            if ind.module.starts_with("Lake") && self.inductive(&format!("{name}._impl")).is_some()
            {
                continue;
            }
            if self.impure.get(&name).copied() == Some(crate::types::Impure::Erased) {
                continue;
            }
            let layout = |c: &str| {
                self.layouts
                    .get(c)
                    .or_else(|| self.layouts.get(&format!("{c}._impl")))
            };
            if ind.ctors.iter().any(|c| layout(c).is_none()) {
                skipped.no_layout.push(name.clone());
                continue;
            }
            if ind.ctors.iter().any(|c| {
                layout(c)
                    .unwrap()
                    .fields
                    .iter()
                    .any(|f| matches!(f, Field::Spilled { .. }))
            }) {
                skipped.spilled.push(name.clone());
                continue;
            }
            chosen.push(ind);
        }
        let named: Vec<(String, String)> = chosen
            .iter()
            .map(|i| (i.name.clone(), i.module.clone()))
            .collect();
        self.assign_rust_names(&named);
        // spec 016 FR60: only the types the workspace names, and the ones they reach (the names
        // above are those of every type, so that pruning renames none).
        if let Some(keep) = self.keep_types.clone() {
            let kept = self.types_reached(&chosen, &keep);
            chosen.retain(|i| kept.contains(&i.name));
        }
        self.emitted = Some(chosen.iter().map(|i| i.name.clone()).collect());
        let mut code: BTreeMap<String, String> = BTreeMap::new();
        let mut markers: BTreeMap<String, String> = BTreeMap::new();
        let mut used: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
        // The classes lean-derive derives for each type (spec 002 FR17).
        let derivable: Vec<(&'static str, FxHashSet<String>)> = crate::derive_attrs::CLASSES
            .iter()
            .map(|(c, _)| (*c, self.derivable(&chosen, c)))
            .collect();
        let mut derive_emitted: Vec<(String, String, &'static str, Vec<bool>)> = Vec::new();
        // `deriving RpcEncodable` (crate::derive_rpc).
        let rpc_ok = self.rpc_derivable(&chosen);
        // The configuration types `#[derive(LeanConfig)]` describes (spec 002 FR20): a pseudo-class
        // with no instance export.
        let config = self.config_types();
        self.withs_needed = config.clone();
        for ind in &chosen {
            let path = self.view_path(&ind.name).unwrap_or_default();
            let rust_name = path.rsplit("::").next().unwrap_or_default().to_string();
            if !used
                .entry(ind.module.clone())
                .or_default()
                .insert(rust_name.clone())
            {
                continue;
            }
            let mut classes: Vec<&'static str> = derivable
                .iter()
                .filter(|(_, ok)| ok.contains(&path))
                .map(|(c, _)| *c)
                .collect();
            if rpc_ok.contains(&path) {
                classes.push("RpcEncodable");
            }
            if config.contains(&ind.name) && self.derive_attrs(ind, &["LeanConfig"]).is_some() {
                classes.push("LeanConfig");
                // A one-field configuration structure's attributes are its own (`trivial_config_attrs`).
                if self.trivial.contains_key(&ind.name) {
                    classes.retain(|c| *c == "LeanConfig");
                }
            }
            if !classes.is_empty() && self.derive_attrs(ind, &classes).is_some() {
                // A generic type's instances take their parameters' instances at runtime: their
                // exports wait for those dictionaries (the impls serve its applications).
                let generic = !self.type_params(ind).is_empty();
                for c in classes.iter().filter(|c| **c != "LeanConfig" && !generic) {
                    let borrow = self
                        .derived
                        .get(&ind.name)
                        .and_then(|cs| cs.iter().find(|(k, _)| k == c))
                        .map_or(Vec::new(), |(_, b)| b.clone());
                    derive_emitted.push((ind.name.clone(), path.clone(), *c, borrow));
                }
            }
            // A derived instance whose type's lean-types impl is the hand-written one its fields get
            // (LevelMVarId's `Repr`): exported through its derive_hand.rs function.
            for (c, b) in self.derived.get(&ind.name).into_iter().flatten() {
                if crate::derive_attrs::hand_derived_fn(c, &path).is_some() {
                    derive_emitted.push((
                        ind.name.clone(),
                        format!("{}{path}", crate::derive_attrs::HAND_DERIVED_PATH),
                        *c,
                        b.clone(),
                    ));
                }
            }
            let (c, m) = self.emit_safe_type(ind, &rust_name, &classes);
            code.entry(ind.module.clone()).or_default().push_str(&c);
            markers.entry(ind.module.clone()).or_default().push_str(&m);
        }
        // One-field structures: `BEq` and `Hashable` through the field's type (spec 002 FR17).
        let mut trivial: Vec<&String> = self.trivial.keys().collect();
        trivial.sort();
        for name in trivial.iter().copied() {
            // Over a scalar with derived JSON: a wrapper other types' fields reach it through.
            let (Some((path, scalar, field)), Some(ind)) =
                (self.trivial_json(name), self.inductive(name))
            else {
                continue;
            };
            let r = path.rsplit("::").next().unwrap_or_default();
            code.entry(ind.module.clone()).or_default().push_str(&format!(
                "/// `{name}`'s derived JSON, the object with its one field. `{name}` is its `{scalar}` in Rust,\n/// so other types' fields reach it through this wrapper (lean-derive's `via`, spec 002 FR17).\npub struct {r}Json(pub {scalar});\nimpl From<{scalar}> for {r}Json {{\n    fn from(v: {scalar}) -> Self {{\n        Self(v)\n    }}\n}}\nimpl From<{r}Json> for {scalar} {{\n    fn from(w: {r}Json) -> Self {{\n        w.0\n    }}\n}}\nimpl crate::derive::ToJson for {r}Json {{\n    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {{\n        R::mk_obj(vec![(\n            lean_obj::LString::new({field:?}),\n            crate::derive::ToJson::to_json::<R>(&self.0),\n        )])\n    }}\n}}\nimpl crate::derive::FromJson for {r}Json {{\n    fn from_json<R: crate::derive::JsonRt>(\n        j: &crate::lean::data::json::basic::Json,\n    ) -> Result<Self, lean_obj::LString> {{\n        crate::derive::field_error(\n            crate::derive::get_obj_val_as::<R, {scalar}>(j, {field:?}),\n            {name:?},\n            {field:?},\n        )\n        .map(Self)\n    }}\n}}\n"
            ));
        }
        // A one-field configuration structure over a `Bool` (`ConstructorConfig`): a `bool` in Rust,
        // so its configuration descriptor (spec 002 FR20) hangs on a wrapper over its boxed value.
        for name in trivial.iter().copied() {
            if !config.contains(name.as_str()) || self.trivial_field_rust(name) != Some("bool") {
                continue;
            }
            let (Some(ind), Some(path), Some(t)) = (
                self.inductive(name),
                self.view_path(name),
                self.trivial.get(name),
            ) else {
                continue;
            };
            let Some(field) = self
                .ctor_fields(&ind, &t.ctor)
                .get(t.field_idx as usize)
                .map(|(n, _)| n.clone())
            else {
                continue;
            };
            let r = path.rsplit("::").next().unwrap_or_default();
            let ctor = &t.ctor;
            code.entry(ind.module.clone()).or_default().push_str(&format!(
                "/// `{name}` as a configuration (spec 002 FR20): its object is its boxed `{field}`, which\n/// [`{r}`] (a `bool`) cannot carry a descriptor for.\npub type {r}Cfg = lean_obj::Lean<kinds::{r}Cfg>;\n\nimpl lean_obj::Kind for kinds::{r}Cfg {{\n    type View<'a> = bool;\n    fn view(o: &lean_obj::Obj) -> bool {{\n        o.unbox() == Some(1)\n    }}\n    fn matches(o: &lean_obj::Obj) -> bool {{\n        o.unbox().is_some()\n    }}\n}}\n\nimpl crate::derive_config::LeanConfig for {r}Cfg {{\n    fn config_desc() -> &'static crate::derive_config::ConfigDesc {{\n        static DESC: crate::derive_config::ConfigDesc = crate::derive_config::ConfigDesc {{\n            name: {name:?},\n            fields: &[crate::derive_config::ConfigField {{\n                name: {field:?},\n                proj: \"{name}.{field}\",\n                ty: crate::derive_config::ConfigTy::Bool,\n                get: |o: &lean_obj::Obj| o.clone(),\n                set: |_: lean_obj::Obj, v: lean_obj::Obj| v,\n            }}],\n        }};\n        &DESC\n    }}\n}}\n\nimpl crate::derive_config::LeanConfigTy for {r}Cfg {{\n    const TY: crate::derive_config::ConfigTy = crate::derive_config::ConfigTy::Ind({{\n        fn ind() -> &'static crate::derive_config::ConfigInd {{\n            static IND: crate::derive_config::ConfigInd = crate::derive_config::ConfigInd {{\n                name: {name:?},\n                ctors: &[crate::derive_config::ConfigCtor {{\n                    name: {ctor:?},\n                    fields: &[crate::derive_config::ConfigTy::Bool],\n                    mk: |vs: Vec<lean_obj::Obj>| -> lean_obj::Obj {{\n                        vs.into_iter().next().expect(\"one field\")\n                    }},\n                }}],\n                structure: Some(<{r}Cfg as crate::derive_config::LeanConfig>::config_desc),\n            }};\n            &IND\n        }}\n        ind\n    }});\n}}\n\n"
            ));
            markers
                .entry(ind.module.clone())
                .or_default()
                .push_str(&format!(
                    "    /// `{name}` as a configuration.\n    pub struct {r}Cfg;\n"
                ));
        }
        for name in trivial {
            // A structure extending such a structure with no field of its own
            // (`DocumentColorOptions`): its JSON is the parent's field's (`trivial_json`).
            let parent_json = self
                .trivial_field_rust(name)
                .is_none()
                .then(|| self.trivial_json(name))
                .flatten();
            let signed = self.trivial_signed_rust(name);
            let Some(rust) = self
                .trivial_field_rust(name)
                .or(parent_json.as_ref().map(|(_, r, _)| *r))
                .or(signed)
            else {
                continue;
            };
            let Some(classes) = self.derived.get(name) else {
                continue;
            };
            for (c, borrow) in classes {
                // Derived on the view already (`trivial_shape`).
                if derive_emitted
                    .iter()
                    .any(|(n, _, k, _)| n == name && k == c)
                {
                    continue;
                }
                // A structure over a scalar's derived default: a scalar constant, its field's.
                if *c == "Inhabited" && !rust.contains("::") {
                    let want = match rust {
                        "bool" => Some(RustTy::Bool),
                        r => [
                            crate::types::Scalar::U8,
                            crate::types::Scalar::U16,
                            crate::types::Scalar::U32,
                            crate::types::Scalar::U64,
                            crate::types::Scalar::USize,
                            crate::types::Scalar::F64,
                        ]
                        .into_iter()
                        .find(|s| s.rust() == r)
                        .map(RustTy::Scalar),
                    };
                    if let Some(v) = want.and_then(|w| self.trivial_scalar_default(name, &w).ok()) {
                        derive_emitted.push((
                            name.clone(),
                            format!("{}{rust}|{v}", crate::derive_attrs::SCALAR_DEFAULT_PATH),
                            *c,
                            borrow.clone(),
                        ));
                    }
                    continue;
                }
                // A structure over a `Float` or a signed integer: only its default (above).
                if rust == "f64" || signed.is_some() {
                    continue;
                }
                // A structure over a scalar with JSON base impls: its one field's property.
                let json = (*c == "ToJson" || *c == "FromJson")
                    && matches!(rust, "bool" | "u64" | "usize");
                if parent_json.is_some() && !json {
                    continue;
                }
                if *c == "BEq" || *c == "Hashable" || json {
                    let field = match &parent_json {
                        Some((_, _, f)) => f.clone(),
                        None => self
                            .inductive(name)
                            .and_then(|ind| {
                                let t = &self.trivial[name];
                                self.ctor_fields(&ind, &t.ctor)
                                    .get(t.field_idx as usize)
                                    .map(|(n, _)| n.clone())
                            })
                            .unwrap_or_default(),
                    };
                    derive_emitted.push((
                        name.clone(),
                        // `trivial:<field type>|<view type>|<field>`: a type with a view wraps the
                        // field.
                        format!(
                            "{}{rust}|{}|{field}",
                            crate::derive_attrs::TRIVIAL_PATH,
                            // A scalar field has no view: the structure is the scalar itself.
                            if rust.contains("::") {
                                self.view_path(name).unwrap_or_default()
                            } else {
                                String::new()
                            }
                        ),
                        *c,
                        borrow.clone(),
                    ));
                }
            }
        }
        self.derive_emitted = derive_emitted;
        let types = chosen.len();
        (
            Views {
                files: code,
                types,
                skipped,
            },
            markers,
        )
    }

    /// One type's code and marker.
    fn emit_safe_type(
        &self,
        ind: &Inductive,
        rust_name: &str,
        classes: &[&str],
    ) -> (String, String) {
        let derive = self.derive_attrs(ind, classes);
        if let Some(repr) = self.impure.get(&ind.name).copied().and_then(|i| i.scalar()) {
            return (
                self.safe_enum(ind, rust_name, repr, derive.as_ref()),
                String::new(),
            );
        }
        let g = self.type_params(ind);
        if self.trivial.contains_key(&ind.name) {
            let (code, m) = self.safe_trivial(ind, rust_name, &g);
            // A trivial configuration structure (spec 002 FR20) keeps its `LeanConfig` derive.
            let mut attrs = String::new();
            if let Some((a, _)) = &derive {
                if !m.is_empty() {
                    for l in a.lines() {
                        attrs.push_str(&format!("    {l}\n"));
                    }
                }
            }
            return (code, format!("{attrs}{m}"));
        }
        let runtime_ctors = self
            .inductive(&format!("{}._impl", ind.name))
            .map_or_else(|| ind.ctors.clone(), |i| i.ctors);
        let mut ctors: Vec<CtorView> = runtime_ctors
            .iter()
            .map(|c| self.ctor_view(ind, c, &g))
            .collect();
        let (mut variants, mut fns) = (FxHashSet::default(), FxHashSet::default());
        for (i, c) in ctors.iter_mut().enumerate() {
            if !variants.insert(c.variant.clone()) {
                c.variant = format!("{}{i}", c.variant);
                variants.insert(c.variant.clone());
            }
            if !fns.insert(c.ident.clone()) {
                c.ident = format!("{}_{i}", c.ident.trim_start_matches("r#"));
                fns.insert(c.ident.clone());
            }
        }
        let structure = ctors.len() == 1 && (!ctors[0].fields.is_empty() || ctors[0].num_objs > 0);
        let code = if structure {
            self.safe_structure(ind, rust_name, &g, &ctors[0])
        } else {
            self.safe_inductive(ind, rust_name, &g, &ctors)
        };
        let mut m = String::new();
        if let Some((attrs, _)) = &derive {
            for l in attrs.lines() {
                m.push_str(&format!("    {l}\n"));
            }
        }
        m.push_str(&marker(rust_name, &g));
        (code, m)
    }

    fn safe_enum(
        &self,
        ind: &Inductive,
        rust_name: &str,
        repr: Scalar,
        derive: Option<&(String, Vec<String>)>,
    ) -> String {
        let r = repr.rust();
        let attrs = derive.map_or(String::new(), |(a, _)| a.clone());
        // spec 016 FR61: one `lean_enum!` invocation (lean-types' `view_macros`), which expands to
        // the enumeration, its `from_repr` and its `BoxedScalar` impl.
        let mut s = format!("lean_enum! {{\n    \"{}\" {rust_name} {r}\n", ind.name);
        for l in attrs.lines() {
            let _ = writeln!(s, "    {l}");
        }
        s.push_str("    {\n");
        let mut seen = FxHashSet::default();
        for (i, c) in ind.ctors.iter().enumerate() {
            let mut v = upper_camel(c.rsplit('.').next().unwrap_or(c));
            if !seen.insert(v.clone()) {
                v = format!("{v}{i}");
            }
            let vattr = derive
                .and_then(|(_, vs)| vs.get(i))
                .map_or(String::new(), |a| format!(" {a}"));
            let _ = writeln!(s, "        \"{c}\" {v} = {i}{vattr};");
        }
        s.push_str("    }\n}\n\n");
        s
    }

    fn safe_trivial(&self, ind: &Inductive, rust_name: &str, g: &[u32]) -> (String, String) {
        let tr = &self.trivial[&ind.name];
        let fields = self.ctor_fields(ind, &tr.ctor);
        let (fname, ty) = fields
            .get(tr.field_idx as usize)
            .cloned()
            .unwrap_or(("val".into(), RustTy::Obj));
        let mut ty = generic_or_obj(ty, g);
        if matches!(&ty, RustTy::View { path, .. } if Some(path.as_str()) == self.view_path(&ind.name).as_deref())
        {
            ty = RustTy::Obj;
        }
        let mut s = format!("/// `{}`, represented by its field `{fname}`.\n", ind.name);
        if is_scalar(&ty) || matches!(ty, RustTy::Erased) {
            let _ = writeln!(
                s,
                "pub type {rust_name} = {};\n",
                if is_scalar(&ty) {
                    fty(&ty, g)
                } else {
                    "lean_obj::Obj".into()
                }
            );
            return (s, String::new());
        }
        let inner = sty(&ty, g);
        let gd = generic_decl(g);
        let gb = gen_bounds(g);
        let fident = field_ident(&fname, 0);
        let _ = writeln!(
            s,
            "impl{gb} lean_obj::Kind for kinds::{rust_name}{gd} {{\n    type View<'a> = &'a {inner};\n    fn view(o: &lean_obj::Obj) -> &{inner} {{\n        <{inner} as lean_obj::Value>::cast_ref(o)\n    }}\n    fn matches(_: &lean_obj::Obj) -> bool {{\n        true\n    }}\n}}\n"
        );
        let _ = writeln!(
            s,
            "pub type {rust_name}{gd} = lean_obj::Lean<kinds::{rust_name}{gd}>;\n"
        );
        let _ = writeln!(
            s,
            "/// Constructor and field of [`{rust_name}`].\npub trait {rust_name}Api{gd}: Sized {{\n    /// `{}`\n    fn mk({fident}: {inner}) -> Self;\n    fn {fident}(&self) -> &{inner};\n}}\n",
            tr.ctor
        );
        let _ = writeln!(
            s,
            "impl{gb} {rust_name}Api{gd} for {rust_name}{gd} {{\n    fn mk({fident}: {inner}) -> Self {{\n        lean_obj::Lean::from_obj(lean_obj::Value::into_obj({fident}))\n    }}\n    fn {fident}(&self) -> &{inner} {{\n        self.view()\n    }}\n}}\n"
        );
        (s, marker(rust_name, g))
    }

    /// The checked destructuring of one constructor `c` of type `rust_name` (for a match arm).
    fn ctor_arm(rust_name: &str, view: &str, c: &CtorView, g: &[u32]) -> String {
        let fs: Vec<String> = c
            .fields
            .iter()
            .filter_map(|f| {
                read(&f.ty, &f.place, c.num_objs, g).map(|r| format!("{}: {r}", f.ident))
            })
            .collect();
        let _ = rust_name;
        if fs.is_empty() {
            format!("{view}::{}", c.variant)
        } else {
            format!("{view}::{} {{ {} }}", c.variant, fs.join(", "))
        }
    }

    /// spec 016 FR61: structure `c` as one `lean_structure!` invocation (lean-types'
    /// `view_macros`), which expands to what the rest of `safe_structure` writes; None for the
    /// shapes the macro leaves to it (computed fields, `_override` constructors, runtime-extended
    /// structures, a constructor without stored fields).
    fn macro_structure(
        &self,
        ind: &Inductive,
        rust_name: &str,
        g: &[u32],
        c: &CtorView,
    ) -> Option<String> {
        if !c.computed.is_empty()
            || c.override_sym.is_some()
            || RUNTIME_EXTENDED.contains(&ind.name.as_str())
            // spec 036 FR4: <= v4.34 inserts `to_cold` into `ContextApi`'s expanded text.
            || ind.name == "Lean.Core.Context"
            || (c.num_objs == 0 && c.scalar_sz == 0)
        {
            return None;
        }
        let mut s = format!(
            "lean_structure! {{\n    \"{}\" {rust_name} {rust_name}View {rust_name}Api [{}]\n    tag {} shape({}, {})\n    mk \"{}\" [{}]\n    {{\n",
            ind.name,
            gen_list(g),
            c.cidx,
            c.num_objs,
            c.scalar_sz,
            c.lean_name,
            macro_new(c, g)
        );
        for f in &c.fields {
            let Some(place) = macro_place(f, c.num_objs, g) else {
                continue;
            };
            let _ = write!(s, "        \"{}\" {}: {place}", f.lean_name, f.ident);
            // spec 016 FR60: a functional update the workspace never calls is left out (but for
            // the types lean-derive derives, whose expansions are not in the sources).
            let bare = f.ident.trim_start_matches("r#");
            if self.derived.contains_key(&ind.name)
                || self.withs_needed.contains(&ind.name)
                || self
                    .keep_withs
                    .as_ref()
                    .is_none_or(|w| w.contains(&format!("with_{bare}")))
            {
                let _ = write!(s, " with with_{bare}");
            }
            let key = format!("{}.{}", ind.name, f.lean_name);
            if self.updates.contains(&key)
                && let Field::Object { idx, .. } = f.place
                && !is_scalar(&f.ty)
            {
                let _ = write!(s, " update update_{bare} {idx}");
                self.updates_emitted.lock().unwrap().insert(key);
            }
            s.push_str(";\n");
        }
        s.push_str("    }\n}\n\n");
        Some(s)
    }

    /// spec 016 FR61: inductive type `ind` as one `lean_inductive!` invocation, which expands to
    /// what the rest of `safe_inductive` writes; None for the shapes left to it (computed fields,
    /// `_override` constructors, the hot views' inlining).
    fn macro_inductive(
        &self,
        ind: &Inductive,
        rust_name: &str,
        g: &[u32],
        ctors: &[CtorView],
    ) -> Option<String> {
        if HOT_VIEWS.contains(&ind.name.as_str())
            || ctors
                .iter()
                .any(|c| !c.computed.is_empty() || c.override_sym.is_some())
        {
            return None;
        }
        let (mut boxed, mut units, mut objs) = (String::new(), String::new(), String::new());
        for c in ctors {
            let fields: Vec<String> = c
                .fields
                .iter()
                .filter_map(|f| {
                    macro_place(f, c.num_objs, g)
                        .map(|p| format!("\"{}\" {}: {p};", f.lean_name, f.ident))
                })
                .collect();
            if c.num_objs == 0 && c.scalar_sz == 0 {
                let _ = writeln!(
                    boxed,
                    "        \"{}\" {} {} {};",
                    c.lean_name, c.variant, c.ident, c.cidx
                );
            } else if fields.is_empty() {
                let _ = writeln!(
                    units,
                    "        \"{}\" {} {} {} shape({}, {}) [{}];",
                    c.lean_name,
                    c.variant,
                    c.ident,
                    c.cidx,
                    c.num_objs,
                    c.scalar_sz,
                    macro_new(c, g)
                );
            } else {
                let _ = writeln!(
                    objs,
                    "        \"{}\" {} {} {} shape({}, {}) {{ {} }} [{}];",
                    c.lean_name,
                    c.variant,
                    c.ident,
                    c.cidx,
                    c.num_objs,
                    c.scalar_sz,
                    fields.join(" "),
                    macro_new(c, g)
                );
            }
        }
        Some(format!(
            "lean_inductive! {{\n    \"{}\" {rust_name} {rust_name}View {rust_name}Api [{}]\n    boxed {{\n{boxed}    }}\n    units {{\n{units}    }}\n    objs {{\n{objs}    }}\n}}\n\n",
            ind.name,
            gen_list(g)
        ))
    }

    fn safe_structure(&self, ind: &Inductive, rust_name: &str, g: &[u32], c: &CtorView) -> String {
        if let Some(s) = self.macro_structure(ind, rust_name, g, c) {
            return s;
        }
        let mut s = String::new();
        // the shape check of the views and accessors
        let shape = if RUNTIME_EXTENDED.contains(&ind.name.as_str()) {
            format!("c.num_objs() >= {}", c.num_objs)
        } else {
            format!("c.has_shape({}, {})", c.num_objs, c.scalar_sz)
        };
        let gd = generic_decl(g);
        let gb = gen_bounds(g);
        let lt = lt_gen(g);
        let vgen = if g.is_empty() {
            "<'_>".to_string()
        } else {
            format!("<'_, {}>", gen_list(g))
        };
        // The view: a struct of the fields.
        let _ = writeln!(
            s,
            "/// The fields of [`{rust_name}`] (`{}`), borrowed.\npub struct {rust_name}View{lt} {{",
            ind.name
        );
        for (ident, place) in &c.computed {
            if let Some(t) = computed_fty(place) {
                let _ = writeln!(
                    s,
                    "    pub {ident}: {},",
                    t.replace("&lean_obj", "&'a lean_obj")
                );
            }
        }
        for f in c
            .fields
            .iter()
            .filter(|f| !matches!(f.place, Field::Erased | Field::Void))
        {
            let _ = writeln!(
                s,
                "    /// `{}`\n    pub {}: {},",
                f.lean_name,
                f.ident,
                view_ty(&f.ty, g)
            );
        }
        let _ = writeln!(
            s,
            "    #[doc(hidden)]\n    pub _p: core::marker::PhantomData<&'a {}>,\n}}\n",
            gen_tuple(g)
        );
        let mut fs: Vec<String> = Vec::new();
        for (ident, place) in &c.computed {
            if let Some(r) = read(&computed_ty(place), place, c.num_objs, g) {
                fs.push(format!("{ident}: {r}"));
            }
        }
        for f in &c.fields {
            if let Some(r) = read(&f.ty, &f.place, c.num_objs, g) {
                fs.push(format!("{}: {r}", f.ident));
            }
        }
        if fs.is_empty() {
            fs.push("_p: { let _ = c; core::marker::PhantomData }".into());
        } else {
            fs.push("_p: core::marker::PhantomData".into());
        }
        // A constructor without fields is the boxed scalar of its index at runtime.
        let boxed = c.num_objs == 0 && c.scalar_sz == 0;
        let check = if boxed {
            format!(
                "let c = (); assert!(o.unbox() == Some({}), \"{rust_name}: not a {rust_name}: {{o:?}}\");",
                c.cidx
            )
        } else {
            format!(
                "let c = o.ctor().filter(|c| c.tag() == {} && {shape}).unwrap_or_else(|| panic!(\"{rust_name}: not a {rust_name}: {{o:?}}\"));",
                c.cidx
            )
        };
        let matches = if boxed {
            format!("o.unbox() == Some({})", c.cidx)
        } else {
            format!("o.ctor().is_some_and(|c| c.tag() == {} && {shape})", c.cidx)
        };
        let _ = writeln!(
            s,
            "impl{gb} lean_obj::Kind for kinds::{rust_name}{gd} {{\n    type View<'a> = {rust_name}View{lt};\n    fn view(o: &lean_obj::Obj) -> {rust_name}View{vgen} {{\n        {check}\n        {rust_name}View {{ {} }}\n    }}\n    fn matches(o: &lean_obj::Obj) -> bool {{\n        {matches}\n    }}\n}}\n",
            fs.join(", "),
        );
        let _ = writeln!(
            s,
            "/// `{}`\npub type {rust_name}{gd} = lean_obj::Lean<kinds::{rust_name}{gd}>;\n",
            ind.name
        );
        // The API: constructor, getters, updates.
        let mut decls = String::new();
        let mut impls = String::new();
        let (d, i) = ctor_fn("mk", c, g);
        decls.push_str(&d);
        impls.push_str(&i);
        for f in &c.fields {
            let Some(r) = read(&f.ty, &f.place, c.num_objs, g) else {
                continue;
            };
            let ret = if is_scalar(&f.ty)
                || matches!(f.place, Field::Scalar { .. } | Field::USize { .. })
            {
                fty(&f.ty, g)
            } else {
                format!("&{}", sty(&f.ty, g))
            };
            let _ = writeln!(
                decls,
                "    /// `{}`\n    fn {}(&self) -> {ret};",
                f.lean_name, f.ident
            );
            let _ = writeln!(
                impls,
                "    fn {}(&self) -> {ret} {{\n        let c = self.obj().ctor().filter(|c| c.tag() == {} && {shape}).unwrap_or_else(|| panic!(\"{rust_name}: not a {rust_name}: {{:?}}\", self.obj()));\n        {r}\n    }}",
                f.ident, c.cidx
            );
            // spec 016 FR60: a functional update the workspace never calls is left out (but for the
            // types lean-derive derives, whose expansions are not in the sources).
            let wanted = self.derived.contains_key(&ind.name)
                || self.withs_needed.contains(&ind.name)
                || self.keep_withs.as_ref().is_none_or(|w| {
                    w.contains(&format!("with_{}", f.ident.trim_start_matches("r#")))
                });
            if c.override_sym.is_none() {
                if wanted && let Some((d, i)) = updater(f, c, g) {
                    decls.push_str(&d);
                    impls.push_str(&i);
                }
                let key = format!("{}.{}", ind.name, f.lean_name);
                if self.updates.contains(&key) {
                    if let Some((d, i)) = modifier(f, g) {
                        decls.push_str(&d);
                        impls.push_str(&i);
                        self.updates_emitted.lock().unwrap().insert(key);
                    }
                }
            }
        }
        let _ = writeln!(
            s,
            "/// Constructor, fields and updates of [`{rust_name}`].\npub trait {rust_name}Api{gd}: Sized {{\n{decls}}}\n"
        );
        let _ = writeln!(
            s,
            "impl{gb} {rust_name}Api{gd} for {rust_name}{gd} {{\n{impls}}}\n"
        );
        s
    }

    fn safe_inductive(
        &self,
        ind: &Inductive,
        rust_name: &str,
        g: &[u32],
        ctors: &[CtorView],
    ) -> String {
        if let Some(s) = self.macro_inductive(ind, rust_name, g, ctors) {
            return s;
        }
        let mut s = String::new();
        let gd = generic_decl(g);
        let gb = gen_bounds(g);
        let lt = lt_gen(g);
        let vgen = if g.is_empty() {
            "<'_>".to_string()
        } else {
            format!("<'_, {}>", gen_list(g))
        };
        let view = format!("{rust_name}View");
        let _ = writeln!(
            s,
            "/// The constructors of [`{rust_name}`] (`{}`), fields borrowed.\npub enum {view}{lt} {{",
            ind.name
        );
        for c in ctors {
            let fs: Vec<String> = c
                .fields
                .iter()
                .filter(|f| !matches!(f.place, Field::Erased | Field::Void))
                .map(|f| format!("{}: {}", f.ident, view_ty(&f.ty, g)))
                .collect();
            if fs.is_empty() {
                let _ = writeln!(s, "    /// `{}`\n    {},", c.lean_name, c.variant);
            } else {
                let _ = writeln!(
                    s,
                    "    /// `{}`\n    {} {{ {} }},",
                    c.lean_name,
                    c.variant,
                    fs.join(", ")
                );
            }
        }
        let _ = writeln!(
            s,
            "    #[doc(hidden)]\n    _Phantom(core::convert::Infallible, core::marker::PhantomData<&'a {}>),\n}}\n",
            gen_tuple(g)
        );
        // Boxed constructors (no stored field) and constructor objects.
        let boxed: Vec<&CtorView> = ctors
            .iter()
            .filter(|c| c.num_objs == 0 && c.scalar_sz == 0)
            .collect();
        let objs: Vec<&CtorView> = ctors
            .iter()
            .filter(|c| !(c.num_objs == 0 && c.scalar_sz == 0))
            .collect();
        // spec 016 FR45: a hot view's shape panics go through lean-obj's out-of-line
        // `Obj::bad_shape`, which keeps its body small enough to inline into every caller.
        let hot = HOT_VIEWS.contains(&ind.name.as_str());
        let bad = |formatted: String| -> String {
            if hot {
                format!("lean_obj::Obj::bad_shape(\"{rust_name}\", o)")
            } else {
                formatted
            }
        };
        let mut body = String::new();
        let _ = writeln!(
            body,
            "        if let Some(i) = o.unbox() {{\n            return match i {{"
        );
        for c in &boxed {
            let _ = writeln!(body, "                {} => {view}::{},", c.cidx, c.variant);
        }
        let _ = writeln!(
            body,
            "                _ => {},\n            }};\n        }}",
            bad(format!(
                "panic!(\"{rust_name}: invalid boxed constructor {{i}}\")"
            ))
        );
        let _ = writeln!(
            body,
            "        let c = o.ctor().unwrap_or_else(|| {});\n        match c.tag() {{",
            bad(format!(
                "panic!(\"{rust_name}: not a constructor: {{o:?}}\")"
            ))
        );
        for c in &objs {
            let _ = writeln!(
                body,
                "            {} if c.has_shape({}, {}) => {},",
                c.cidx,
                c.num_objs,
                c.scalar_sz,
                Self::ctor_arm(rust_name, &view, c, g)
            );
        }
        let _ = writeln!(
            body,
            "            {} => {},\n        }}",
            if hot { "_" } else { "t" },
            bad(format!(
                "panic!(\"{rust_name}: constructor {{t}} with {{}} fields\", c.num_objs())"
            ))
        );
        let boxed_idx: Vec<String> = boxed.iter().map(|c| c.cidx.to_string()).collect();
        let obj_checks: Vec<String> = objs
            .iter()
            .map(|c| format!("{} => c.has_shape({}, {})", c.cidx, c.num_objs, c.scalar_sz))
            .collect();
        let matches = format!(
            "match o.unbox() {{\n            Some(i) => [{}].contains(&i),\n            None => o.ctor().is_some_and(|c| match c.tag() {{ {}{}_ => false }}),\n        }}",
            boxed_idx
                .iter()
                .map(|i| format!("{i}usize"))
                .collect::<Vec<_>>()
                .join(", "),
            obj_checks.join(", "),
            if obj_checks.is_empty() { "" } else { ", " }
        );
        // spec 016 FR45: the hot views inline into their callers, so a caller's `match x.view()`
        // fuses with the view's own match instead of building the view enum through a call:
        // `#[inline(always)]`, since `#[inline]` left the decision to LLVM, which kept `Expr`'s
        // view a call (3.3% of grind's instructions went to building and re-matching its enum).
        let inline = if hot { "    #[inline(always)]\n" } else { "" };
        let inline_matches = if hot { "    #[inline]\n" } else { "" };
        let _ = writeln!(
            s,
            "impl{gb} lean_obj::Kind for kinds::{rust_name}{gd} {{\n    type View<'a> = {view}{lt};\n{inline}    #[allow(unreachable_code)]\n    fn view(o: &lean_obj::Obj) -> {view}{vgen} {{\n{body}    }}\n{inline_matches}    fn matches(o: &lean_obj::Obj) -> bool {{\n        {matches}\n    }}\n}}\n"
        );
        let _ = writeln!(
            s,
            "/// `{}`\npub type {rust_name}{gd} = lean_obj::Lean<kinds::{rust_name}{gd}>;\n",
            ind.name
        );
        let mut decls = String::new();
        let mut impls = String::new();
        for c in ctors {
            let (d, i) = ctor_fn(&c.ident, c, g);
            decls.push_str(&d);
            impls.push_str(&i);
        }
        if let Some(c) = ctors.iter().find(|c| !c.computed.is_empty()) {
            for (i, (ident, place)) in c.computed.iter().enumerate() {
                if let (Some(t), Some(r)) = (
                    computed_fty(place),
                    read(&computed_ty(place), place, c.num_objs, g),
                ) {
                    let _ = writeln!(decls, "    fn {ident}(&self) -> {t};");
                    if is_scalar(&computed_ty(place)) && ctors.iter().any(|k| k.fields.is_empty()) {
                        // A nullary constructor is a boxed scalar: Lean's accessor answers for it.
                        let sym = &c.computed_syms[i];
                        let accessor = match native_computed(sym) {
                            Some(f) => format!("crate::computed::{f}"),
                            None => format!("lean_glue::overrides::{sym}"),
                        };
                        let _ = writeln!(
                            impls,
                            "    #[inline]\n    fn {ident}(&self) -> {t} {{\n        match self.obj().ctor() {{\n            Some(c) => {r},\n            None => {accessor}(self.obj()),\n        }}\n    }}"
                        );
                    } else {
                        let _ = writeln!(
                            impls,
                            "    #[inline]\n    fn {ident}(&self) -> {t} {{\n        let c = self.obj().ctor().expect(\"{rust_name}: a constructor\");\n        {r}\n    }}"
                        );
                    }
                }
            }
        }
        let _ = writeln!(
            s,
            "/// Constructors of [`{rust_name}`].\npub trait {rust_name}Api{gd}: Sized {{\n{decls}}}\n"
        );
        let _ = writeln!(
            s,
            "impl{gb} {rust_name}Api{gd} for {rust_name}{gd} {{\n{impls}}}\n"
        );
        s
    }
}

/// spec 016 FR61: where field `f` lives, as lean-types' `view_macros` read it (`obj(T, i)`,
/// `boxed(F, T, i)`, `scalar(F, acc, off)`, `bool(acc, off)`, `enm(F, R, acc, off)`,
/// `usize(i, byte)`), or None for a field with no storage.
fn macro_place(f: &crate::views::FieldView, num_objs: u32, g: &[u32]) -> Option<String> {
    Some(match f.place {
        Field::Object { idx, .. } => {
            if is_scalar(&f.ty) {
                format!("boxed({}, {}, {idx})", fty(&f.ty, g), sty(&f.ty, g))
            } else {
                format!("obj({}, {idx})", sty(&f.ty, g))
            }
        }
        Field::Scalar { size, offset, .. } => {
            let acc = scalar_access(size, &f.ty);
            match &f.ty {
                RustTy::Bool => format!("bool({acc}, {offset})"),
                RustTy::Enum { repr, .. } => {
                    format!("enm({}, {}, {acc}, {offset})", fty(&f.ty, g), repr.rust())
                }
                _ => format!("scalar({}, {acc}, {offset})", fty(&f.ty, g)),
            }
        }
        Field::USize { idx } => {
            let r = idx.saturating_sub(num_objs);
            format!("usize({r}, {})", r * 8)
        }
        _ => return None,
    })
}

/// spec 016 FR61: constructor `c`'s body as `lean_new!` reads it: `boxed <tag>`, or `<tag>
/// [<object fields, in slot order>] <scalar size> [<(scalar field, accessor, offset)>...]`.
fn macro_new(c: &CtorView, g: &[u32]) -> String {
    if c.num_objs == 0 && c.scalar_sz == 0 {
        return format!("boxed {}", c.cidx);
    }
    let mut objs: Vec<(u32, String)> = c
        .fields
        .iter()
        .filter_map(|f| match f.place {
            Field::Object { idx, .. } => Some((
                idx,
                if is_scalar(&f.ty) {
                    format!("{} boxed {}", f.ident, sty(&f.ty, g))
                } else {
                    f.ident.clone()
                },
            )),
            _ => None,
        })
        .collect();
    objs.sort_by_key(|o| o.0);
    let mut sets = String::new();
    for f in &c.fields {
        match f.place {
            Field::Scalar { offset, size, .. } => {
                let acc = scalar_access(size, &f.ty);
                let x = match &f.ty {
                    RustTy::Bool => format!("{} bool", f.ident),
                    RustTy::Enum { repr, .. } => format!("{} as {}", f.ident, repr.rust()),
                    _ => f.ident.clone(),
                };
                let _ = write!(sets, "({x}, {acc}, {offset})");
            }
            Field::USize { idx } => {
                let _ = write!(
                    sets,
                    "({} usize, {})",
                    f.ident,
                    idx.saturating_sub(c.num_objs)
                );
            }
            _ => {}
        }
    }
    format!(
        "{} [{}] {} [{sets}]",
        c.cidx,
        objs.iter()
            .map(|o| o.1.clone())
            .collect::<Vec<_>>()
            .join(", "),
        c.scalar_sz
    )
}

/// A constructor function `name` of `c` (declaration and implementation): owned arguments only.
fn ctor_fn(name: &str, c: &CtorView, g: &[u32]) -> (String, String) {
    let params: Vec<String> = c
        .fields
        .iter()
        .filter(|f| !matches!(f.place, Field::Erased | Field::Void))
        .map(|f| format!("{}: {}", f.ident, fty(&f.ty, g)))
        .collect();
    let decl = format!(
        "    /// `{}`\n    fn {name}({}) -> Self;\n",
        c.lean_name,
        params.join(", ")
    );
    let body = if let Some(f) = c.override_sym.as_deref().and_then(native_computed) {
        // A computed-field type of a ported module: lean-types builds it with its data itself.
        let args: Vec<&str> = c
            .fields
            .iter()
            .filter(|f| !matches!(f.place, Field::Erased | Field::Void))
            .map(|f| f.ident.as_str())
            .collect();
        format!("crate::computed::{f}({})", args.join(", "))
    } else if let Some(sym) = &c.override_sym {
        // A computed-field type: Lean's `<ctor>._override` computes the cached data (glue).
        let args: Vec<String> = c
            .fields
            .iter()
            .filter(|f| !matches!(f.place, Field::Erased | Field::Void))
            .map(|f| match &f.ty {
                RustTy::Enum { repr, .. } => format!("{} as {}", f.ident, repr.rust()),
                t if is_scalar(t) => f.ident.clone(),
                _ => format!("lean_obj::Value::into_obj({})", f.ident),
            })
            .collect();
        if args.is_empty() {
            // A nullary constructor's `_override` is a data global (see `override_glue`).
            format!("lean_obj::Lean::from_obj(lean_glue::overrides::{sym}.get().clone())")
        } else {
            format!(
                "lean_obj::Lean::from_obj(lean_glue::overrides::{sym}({}))",
                args.join(", ")
            )
        }
    } else if c.num_objs == 0 && c.scalar_sz == 0 {
        format!("lean_obj::Lean::from_obj(lean_obj::Obj::boxed({}))", c.cidx)
    } else {
        let mut objs: Vec<(u32, String)> = c
            .fields
            .iter()
            .filter_map(|f| match f.place {
                Field::Object { idx, .. } => Some((
                    idx,
                    if is_scalar(&f.ty) {
                        format!(
                            "lean_obj::Value::into_obj(<{} as crate::BoxedApi<_>>::new({}))",
                            sty(&f.ty, g),
                            f.ident
                        )
                    } else {
                        format!("lean_obj::Value::into_obj({})", f.ident)
                    },
                )),
                _ => None,
            })
            .collect();
        objs.sort_by_key(|o| o.0);
        let mut b = format!(
            "lean_obj::Obj::new_ctor({}, [{}], {})",
            c.cidx,
            objs.iter()
                .map(|o| o.1.clone())
                .collect::<Vec<_>>()
                .join(", "),
            c.scalar_sz
        );
        for f in &c.fields {
            match f.place {
                Field::Scalar { offset, size, .. } => {
                    let _ = write!(
                        b,
                        ".{}({offset}, {})",
                        scalar_access(size, &f.ty),
                        to_stored(&f.ty, &f.ident)
                    );
                }
                Field::USize { idx } => {
                    let _ = write!(b, ".usize({}, {})", idx.saturating_sub(c.num_objs), f.ident);
                }
                _ => {}
            }
        }
        format!("lean_obj::Lean::from_obj({b}.finish())")
    };
    let imp = format!(
        "    fn {name}({}) -> Self {{\n        {body}\n    }}\n",
        params.join(", ")
    );
    (decl, imp)
}

/// The functional update `with_<field>` (declaration and implementation).
fn updater(f: &crate::views::FieldView, c: &CtorView, g: &[u32]) -> Option<(String, String)> {
    let name = format!("with_{}", f.ident.trim_start_matches("r#"));
    let ty = fty(&f.ty, g);
    let set = match f.place {
        Field::Object { idx, .. } => {
            if is_scalar(&f.ty) {
                format!(
                    "m.set({idx}, lean_obj::Value::into_obj(<{} as crate::BoxedApi<_>>::new(v)))",
                    sty(&f.ty, g)
                )
            } else {
                format!("m.set({idx}, lean_obj::Value::into_obj(v))")
            }
        }
        Field::Scalar { offset, size, .. } => format!(
            "m.set_{}({offset}, {})",
            scalar_access(size, &f.ty),
            to_stored(&f.ty, "v")
        ),
        Field::USize { idx } => format!(
            "m.set_u64({}, v as u64)",
            idx.saturating_sub(c.num_objs) * 8
        ),
        _ => return None,
    };
    let decl = format!(
        "    /// `{{ self with {} := v }}`\n    fn {name}(self, v: {ty}) -> Self;\n",
        f.lean_name
    );
    let imp = format!(
        "    fn {name}(self, v: {ty}) -> Self {{\n        let mut o = self.into_obj();\n        {{\n            let mut m = o.make_mut().expect(\"a constructor\");\n            {set};\n        }}\n        lean_obj::Lean::from_obj(o)\n    }}\n"
    );
    Some((decl, imp))
}

/// spec 016 FR49: the in-place update `update_<field>` of an object field (declaration and
/// implementation): the field is taken out of the object (exclusive, copied first only when
/// shared), `f` applied to it, and set back, so `f` gets the field exclusive when nothing else
/// holds it (a `with_<field>(f(get))` would hand `f` a shared field, and copy it).
fn modifier(f: &crate::views::FieldView, g: &[u32]) -> Option<(String, String)> {
    let Field::Object { idx, .. } = f.place else {
        return None;
    };
    if is_scalar(&f.ty) {
        return None;
    }
    let name = format!("update_{}", f.ident.trim_start_matches("r#"));
    let ty = fty(&f.ty, g);
    let decl = format!(
        "    /// `{{ self with {0} := f self.{0} }}`, in place: the field is taken out of the object\n    /// (copied first only when shared), so `f` gets it exclusive when nothing else holds it.\n    fn {name}(self, f: impl FnOnce({ty}) -> {ty}) -> Self;\n",
        f.lean_name
    );
    let imp = format!(
        "    fn {name}(self, f: impl FnOnce({ty}) -> {ty}) -> Self {{\n        let mut o = self.into_obj();\n        let v = o.make_mut().expect(\"a constructor\").take({idx});\n        let v = lean_obj::Value::into_obj(f(lean_obj::Value::from_obj(v)));\n        o.make_mut().expect(\"a constructor\").set({idx}, v);\n        lean_obj::Lean::from_obj(o)\n    }}\n"
    );
    Some((decl, imp))
}

/// The type of a computed field, from where it is stored.
fn computed_ty(place: &Field) -> RustTy {
    match place {
        Field::Scalar { ty, .. } => RustTy::Scalar(ty.scalar().unwrap_or(Scalar::U64)),
        Field::USize { .. } => RustTy::Scalar(Scalar::USize),
        _ => RustTy::Obj,
    }
}

fn computed_fty(place: &Field) -> Option<String> {
    match place {
        Field::Scalar { .. } | Field::USize { .. } => Some(fty(&computed_ty(place), &[])),
        Field::Object { .. } => Some("&lean_obj::Obj".into()),
        _ => None,
    }
}

/// spec 026 FR7: the computed-field constructors and boxed-constructor accessors that lean-types
/// builds itself (`lean_types::computed`), with the functions: `Lean.Name` (Init.Prelude, whose
/// hash formula Init fixes) and the ported modules' `Lean.Expr` and `Lean.Level`; no lean-glue import,
/// no call into compiled code. Std's `BVExpr` stays Lean's `_override`s.
const NATIVE_COMPUTED: &[(&str, &str)] = &[
    ("l_Lean_Name_anonymous___override", "name_anonymous"),
    ("l_Lean_Name_str___override", "name_str"),
    ("l_Lean_Name_num___override", "name_num"),
    ("l_Lean_Name_hash___override", "name_hash_of_scalar"),
    ("l_Lean_Expr_bvar___override", "expr_bvar"),
    ("l_Lean_Expr_fvar___override", "expr_fvar"),
    ("l_Lean_Expr_mvar___override", "expr_mvar"),
    ("l_Lean_Expr_sort___override", "expr_sort"),
    ("l_Lean_Expr_const___override", "expr_const"),
    ("l_Lean_Expr_app___override", "expr_app"),
    ("l_Lean_Expr_lam___override", "expr_lam"),
    ("l_Lean_Expr_forallE___override", "expr_forall_e"),
    ("l_Lean_Expr_letE___override", "expr_let_e"),
    ("l_Lean_Expr_lit___override", "expr_lit"),
    ("l_Lean_Expr_mdata___override", "expr_mdata"),
    ("l_Lean_Expr_proj___override", "expr_proj"),
    ("l_Lean_Level_zero___override", "level_zero"),
    ("l_Lean_Level_succ___override", "level_succ"),
    ("l_Lean_Level_max___override", "level_max"),
    ("l_Lean_Level_imax___override", "level_imax"),
    ("l_Lean_Level_param___override", "level_param"),
    ("l_Lean_Level_mvar___override", "level_mvar"),
    ("l_Lean_Level_data___override", "level_data_of_scalar"),
];

/// The `lean_types::computed` function that stands for the `_override` symbol `sym`, if any.
pub fn native_computed(sym: &str) -> Option<&'static str> {
    NATIVE_COMPUTED
        .iter()
        .find(|(s, _)| *s == sym)
        .map(|(_, f)| *f)
}

/// The glue line of a computed-field constructor's `_override` (Obj-typed, for lean-glue).
/// A nullary constructor's `_override` is a data global of the compiled code (set by its
/// module's initializer), not a function: `(true, a global! item)` then.
pub(crate) fn override_glue(c: &CtorView) -> Option<(bool, String)> {
    let sym = c.override_sym.as_ref()?;
    if native_computed(sym).is_some() {
        return None;
    }
    let params: Vec<String> = c
        .fields
        .iter()
        .filter(|f| !matches!(f.place, Field::Erased | Field::Void))
        .map(|f| {
            let t = match &f.ty {
                RustTy::Bool => "bool".to_string(),
                RustTy::Scalar(s) => s.rust().to_string(),
                RustTy::Char => "u32".to_string(),
                RustTy::Enum { repr, .. } => repr.rust().to_string(),
                _ => "lean_obj::Obj".to_string(),
            };
            format!("{}: {t}", f.ident)
        })
        .collect();
    if params.is_empty() {
        return Some((
            true,
            format!(
                "    /// `{}._override`\n    pub static {sym}: lean_obj::Obj = \"{sym}\";\n",
                c.lean_name
            ),
        ));
    }
    // spec 016 FR70: an erased field (a proof) is still a C argument of `_override`, passed as
    // `box(0)`: the call list names it `_` (a void one is none).
    let call = if c.fields.iter().any(|f| matches!(f.place, Field::Erased)) {
        let args: Vec<String> = c
            .fields
            .iter()
            .filter(|f| !matches!(f.place, Field::Void))
            .map(|f| match f.place {
                Field::Erased => "_".to_string(),
                _ => f.ident.to_string(),
            })
            .collect();
        format!("({})", args.join(", "))
    } else {
        String::new()
    };
    Some((
        false,
        format!(
            "    /// `{}._override`\n    pub fn {sym}({}) -> lean_obj::Obj = \"{sym}\"{call};\n",
            c.lean_name,
            params.join(", ")
        ),
    ))
}

impl TypeDb {
    /// The glue lines of every computed-field constructor among the types `select` accepts.
    pub fn override_glue_lines(&self, select: &dyn Fn(&str) -> bool) -> Vec<(bool, String)> {
        let mut out = Vec::new();
        let mut names: Vec<String> = self.impure.keys().cloned().collect();
        names.sort();
        for name in names {
            let Some(ind) = self.inductive(&format!("{name}._impl")) else {
                continue;
            };
            let Some(logical) = self.inductive(&name) else {
                continue;
            };
            if !select(&logical.module) {
                continue;
            }
            let g = self.type_params(&logical);
            let mut accessors_done = false;
            for c in &ind.ctors {
                let view = self.ctor_view(&logical, c, &g);
                if let Some(l) = override_glue(&view) {
                    out.push(l);
                }
                // The computed fields' accessors (`<T>.<field>._override`, borrowed), once per type.
                let nullary = ind
                    .ctors
                    .iter()
                    .any(|k| self.ctor_view(&logical, k, &g).fields.is_empty());
                if nullary && !accessors_done && !view.computed.is_empty() {
                    accessors_done = true;
                    for (i, (_, place)) in view.computed.iter().enumerate() {
                        if let (true, Some(t)) =
                            (is_scalar(&computed_ty(place)), computed_fty(place))
                        {
                            let sym = &view.computed_syms[i];
                            if native_computed(sym).is_some() {
                                continue;
                            }
                            out.push((
                                false,
                                format!("    /// `{sym}`: a computed field's accessor\n    pub fn {sym}(x: &lean_obj::Obj) -> {t} = \"{sym}\";\n"),
                            ));
                        }
                    }
                }
            }
        }
        out
    }
}
