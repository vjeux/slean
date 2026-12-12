//! The views generated from [`crate::types::TypeDb`] (frontend track): for each Lean type with
//! a stored layout, a Rust type in the file of its defining module.
//!
//! - **Structures** (one constructor): a handle with `mk`, a getter per field (`&T` borrowing the
//!   field's slot, scalars by value) and a functional update `with_<field>` per field (in place
//!   when the object is exclusive).
//! - **Inductives**: a handle with one constructor function per constructor and `view()`, an enum
//!   of the constructors with their fields borrowed.
//! - **Enumerations** (no constructor has fields): a `#[repr(u8/u16/u32)]` Rust enum.
//! - **Single-field structures** the compiler represents by their field (`MVarId` is its `Name`):
//!   a transparent wrapper of the field's type.
//! - **Computed fields** (`Expr`, `Level`, `Name`): the runtime layout is the `<ctor>._impl` one
//!   (computed data first), and constructors call Lean's `<ctor>._override`, which computes it.
//!
//! Type parameters that are types become phantom generic parameters (`T<i>`, `i` the parameter's
//! position); other parameters are not stored and do not appear.

use crate::types::{Field, Inductive, RustTy, Scalar, TypeDb, module_path, rust_ident, snake};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_term::{ExprId, ExprView, Terms};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// One field of a constructor, as the view sees it.
pub(crate) struct FieldView {
    /// Rust identifier of the getter.
    pub(crate) ident: String,
    pub(crate) lean_name: String,
    pub(crate) ty: RustTy,
    pub(crate) place: Field,
}

/// One constructor.
pub(crate) struct CtorView {
    pub(crate) lean_name: String,
    /// Rust identifier of the constructor function and enum variant base.
    pub(crate) ident: String,
    pub(crate) variant: String,
    pub(crate) cidx: u32,
    pub(crate) num_objs: u32,
    pub(crate) scalar_sz: u32,
    pub(crate) fields: Vec<FieldView>,
    /// Computed fields (first in the runtime layout), as (getter, place).
    pub(crate) computed: Vec<(String, Field)>,
    /// `<ctor>._override`'s C symbol for computed-field types.
    pub(crate) override_sym: Option<String>,
    /// The C symbols of the computed fields' accessors (`<T>.<field>._override`), which also
    /// answer for the boxed nullary constructors.
    pub(crate) computed_syms: Vec<String>,
}

/// Why a type got no view.
#[derive(Debug, Default)]
pub struct Skipped {
    pub spilled: Vec<String>,
    pub no_layout: Vec<String>,
}

/// The generated code, one string per Lean module (dotted name), and the types emitted.
pub struct Views {
    pub files: BTreeMap<String, String>,
    pub types: usize,
    pub skipped: Skipped,
}

const RESERVED_METHODS: [&str; 12] = [
    "obj",
    "into_obj",
    "from_obj",
    "ptr_eq",
    "view",
    "mk",
    "clone",
    "into_raw",
    "as_raw",
    "from_raw",
    "fmt",
    "from_repr",
];

pub(crate) fn upper_camel(s: &str) -> String {
    let mut out = String::new();
    let mut up = true;
    for c in s.chars() {
        if c == '_' || !(c.is_alphanumeric()) {
            up = true;
            continue;
        }
        if up {
            out.extend(c.to_uppercase());
            up = false;
        } else {
            out.push(c);
        }
    }
    let out = rust_ident(&out);
    if out == "Self" { "Self_".into() } else { out }
}

/// A field name as a Rust identifier: `defEqCtx?` -> `def_eq_ctx_q`, hygienic names by position.
pub(crate) fn field_ident(name: &str, pos: usize) -> String {
    if name.contains("_@") || name.contains("_hyg") || name.is_empty() {
        return format!("a{pos}");
    }
    let base = name
        .replace('?', "_q")
        .replace('!', "_bang")
        .replace('\'', "_prime");
    let s = snake(&base);
    if RESERVED_METHODS.contains(&s.as_str()) {
        format!("{s}_")
    } else {
        s
    }
}

impl TypeDb {
    /// The positions of `ind`'s parameters that are types (become generic parameters).
    pub fn type_params(&self, ind: &Inductive) -> Vec<u32> {
        let Some(rec) = self.record(&ind.name) else {
            return Vec::new();
        };
        let t = self.db.terms();
        let mut e = ExprId(self.db.consts()[rec as usize].ty);
        let mut out = Vec::new();
        for i in 0..ind.num_params {
            let ExprView::Pi(_, dom, body, _) = t.expr_view(e) else {
                break;
            };
            if self.is_sort_valued(dom) {
                out.push(i);
            }
            e = body;
        }
        out
    }

    /// Whether `ty` is a sort or a function type ending in one.
    fn is_sort_valued(&self, ty: ExprId) -> bool {
        let t = self.db.terms();
        let mut e = ty;
        loop {
            match t.expr_view(e) {
                ExprView::Pi(_, _, b, _) => e = b,
                ExprView::Sort(_) => return true,
                ExprView::MData(_, b) => e = b,
                _ => return false,
            }
        }
    }

    /// The fields of constructor `ctor` of `ind`: (name, Rust type) in declaration order.
    pub(crate) fn ctor_fields(&self, ind: &Inductive, ctor: &str) -> Vec<(String, RustTy)> {
        let Some(rec) = self.record(ctor) else {
            return Vec::new();
        };
        let t = self.db.terms();
        let mut e = ExprId(self.db.consts()[rec as usize].ty);
        let mut k = 0u32;
        let mut out = Vec::new();
        while let ExprView::Pi(b, dom, body, _) = t.expr_view(e) {
            if k >= ind.num_params {
                out.push((self.name(b), self.rust_type(dom, k, ind.num_params)));
            }
            k += 1;
            e = body;
        }
        out
    }

    /// Each constructor field's name and the head constant of its type, if one.
    pub(crate) fn ctor_field_heads(
        &self,
        ind: &Inductive,
        ctor: &str,
    ) -> Vec<(String, Option<String>)> {
        let Some(rec) = self.record(ctor) else {
            return Vec::new();
        };
        let t = self.db.terms();
        let mut e = ExprId(self.db.consts()[rec as usize].ty);
        let mut k = 0u32;
        let mut out = Vec::new();
        while let ExprView::Pi(b, dom, body, _) = t.expr_view(e) {
            if k >= ind.num_params {
                let mut h = dom;
                while let ExprView::App(f, _) = t.expr_view(h) {
                    h = f;
                }
                let head = match t.expr_view(h) {
                    ExprView::Const(c, _) => Some(self.name(c)),
                    _ => None,
                };
                out.push((self.name(b), head));
            }
            k += 1;
            e = body;
        }
        out
    }

    /// Generates the views of every inductive type defined in a module `select` accepts.
    pub fn emit_views(&mut self, select: &dyn Fn(&str) -> bool) -> Views {
        // The types that get views: a layout for every constructor, not erased, no spilled field.
        let mut skipped = Skipped::default();
        let mut chosen: Vec<Inductive> = Vec::new();
        let mut names: Vec<String> = self.impure.keys().cloned().collect();
        names.sort();
        for name in names {
            let Some(ind) = self.inductive(&name) else {
                continue;
            };
            // `T._impl`, the computed-field implementation of `T`, is emitted as `T`.
            if !select(&ind.module)
                || ind.ctors.is_empty()
                || name.ends_with("._impl")
                || BUILTIN_REPR.contains(&name.as_str())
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
        self.emitted = Some(chosen.iter().map(|i| i.name.clone()).collect());
        let mut per_module: BTreeMap<String, String> = BTreeMap::new();
        let mut used_idents: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
        for ind in &chosen {
            let code = self.emit_type(ind, &mut used_idents);
            per_module
                .entry(ind.module.clone())
                .or_default()
                .push_str(&code);
        }
        let types = chosen.len();
        Views {
            files: per_module,
            types,
            skipped,
        }
    }

    fn emit_type(
        &self,
        ind: &Inductive,
        used: &mut FxHashMap<String, FxHashSet<String>>,
    ) -> String {
        let path = self.view_path(&ind.name).unwrap_or_default();
        let rust_name = path.rsplit("::").next().unwrap_or_default().to_string();
        // Names are distinct per module (`assign_rust_names`); this only guards the invariant.
        let idents = used.entry(ind.module.clone()).or_default();
        if !idents.insert(rust_name.clone()) {
            return format!(
                "// `{}`: its name collides with another type of this module; no view yet.\n\n",
                ind.name
            );
        }
        let ir = self.impure.get(&ind.name).copied();
        if let Some(repr) = ir.and_then(|i| i.scalar()) {
            return self.emit_enum(ind, &rust_name, repr);
        }
        let generics = self.type_params(ind);
        if self.trivial.contains_key(&ind.name) {
            return self.emit_trivial(ind, &rust_name, &generics);
        }
        // A computed-field type's runtime constructors are those of `T._impl`.
        let runtime_ctors = self
            .inductive(&format!("{}._impl", ind.name))
            .map_or_else(|| ind.ctors.clone(), |i| i.ctors);
        let mut ctors: Vec<CtorView> = runtime_ctors
            .iter()
            .map(|c| self.ctor_view(ind, c, &generics))
            .collect();
        // Constructors whose names differ only by case (`D`, `d`) or hygiene: number the later ones.
        let mut variants = FxHashSet::default();
        let mut fns = FxHashSet::default();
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
        if ctors.len() == 1 && !ctors[0].fields.is_empty()
            || ctors.len() == 1 && ctors[0].num_objs > 0
        {
            self.emit_structure(ind, &rust_name, &generics, &ctors[0])
        } else {
            self.emit_inductive(ind, &rust_name, &generics, &ctors)
        }
    }

    pub(crate) fn ctor_view(&self, ind: &Inductive, ctor: &str, generics: &[u32]) -> CtorView {
        // A computed-field type's constructors are `<ctor>._impl` (computed fields first); the
        // logical constructor `<ctor>` is then a definition, `<ctor>._override` its code.
        let logical_name = ctor.strip_suffix("._impl").unwrap_or(ctor);
        let is_impl = logical_name != ctor;
        let layout = self
            .layouts
            .get(ctor)
            .or_else(|| self.layouts.get(&format!("{ctor}._impl")))
            .unwrap();
        let all = self.ctor_fields(ind, ctor);
        let nlogical = if is_impl {
            self.logical_arity(logical_name, ind.num_params)
                .unwrap_or(all.len())
        } else {
            all.len()
        };
        let ncomputed = all.len().saturating_sub(nlogical);
        let type_name = logical_name
            .rsplit_once('.')
            .map_or(logical_name, |(t, _)| t);
        let computed_syms: Vec<String> = all[..ncomputed]
            .iter()
            .map(|(n, _)| {
                slean_ir::name::Name::from_dotted(&format!("{type_name}.{n}._override"))
                    .mangle("l_")
            })
            .collect();
        let computed: Vec<(String, Field)> = all[..ncomputed]
            .iter()
            .enumerate()
            .map(|(i, (n, _))| (field_ident(n, i), layout.fields[i].clone()))
            .collect();
        let mut seen = FxHashSet::default();
        for (n, _) in &computed {
            seen.insert(n.clone());
        }
        let fields = all[ncomputed..]
            .iter()
            .cloned()
            .enumerate()
            .map(|(j, (n, ty))| {
                let mut ident = field_ident(&n, j);
                if !seen.insert(ident.clone()) {
                    ident = format!("{ident}_{j}");
                }
                let place = layout.fields[ncomputed + j].clone();
                // A field stored as a scalar is that scalar, whatever its Lean type's name.
                let ty = match (&place, generic_or_obj(ty, generics)) {
                    (
                        Field::Scalar { ty: ir, .. },
                        t @ (RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. }),
                    ) => {
                        let _ = ir;
                        t
                    }
                    (Field::Scalar { ty: ir, .. }, _) => {
                        RustTy::Scalar(ir.scalar().unwrap_or(Scalar::U64))
                    }
                    (Field::USize { .. }, _) => RustTy::Scalar(Scalar::USize),
                    (_, t) => t,
                };
                FieldView {
                    ident,
                    lean_name: n,
                    ty,
                    place,
                }
            })
            .collect();
        // Hygienic names (`goal._@.M.123._hygCtx._hyg.1`) are named by the part before the scopes.
        let base = logical_name.split("._@").next().unwrap_or(logical_name);
        let last = base.rsplit('.').next().unwrap_or(base);
        let mut ident = field_ident(last, 0);
        if ident == "a0" {
            ident = "mk".into();
        }
        CtorView {
            lean_name: logical_name.to_string(),
            ident,
            variant: upper_camel(last),
            cidx: layout.cidx,
            num_objs: layout.num_objs,
            scalar_sz: layout.num_usize * 8 + layout.scalar_size,
            fields,
            computed,
            override_sym: is_impl.then(|| {
                slean_ir::name::Name::from_dotted(&format!("{logical_name}._override")).mangle("l_")
            }),
            computed_syms,
        }
    }

    /// The number of fields of a logical constructor that is now a definition (its binders after
    /// the parameters).
    fn logical_arity(&self, name: &str, num_params: u32) -> Option<usize> {
        let rec = self.record(name)?;
        let t = self.db.terms();
        let mut e = ExprId(self.db.consts()[rec as usize].ty);
        let mut k = 0usize;
        while let ExprView::Pi(_, _, body, _) = t.expr_view(e) {
            k += 1;
            e = body;
        }
        Some(k.saturating_sub(num_params as usize))
    }

    fn emit_enum(&self, ind: &Inductive, rust_name: &str, repr: Scalar) -> String {
        let mut s = String::new();
        let r = repr.rust();
        let _ = writeln!(
            s,
            "/// `{}` (an enumeration, passed unboxed as `{r}`).",
            ind.name
        );
        let _ = writeln!(
            s,
            "#[repr({r})]\n#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]\npub enum {rust_name} {{"
        );
        let mut variants = Vec::new();
        let mut seen = FxHashSet::default();
        for (i, c) in ind.ctors.iter().enumerate() {
            let mut v = upper_camel(c.rsplit('.').next().unwrap_or(c));
            if !seen.insert(v.clone()) {
                v = format!("{v}{i}");
            }
            let _ = writeln!(s, "    /// `{c}`\n    {v} = {i},");
            variants.push(v);
        }
        let _ = writeln!(s, "}}\n\nimpl {rust_name} {{");
        let _ = writeln!(
            s,
            "    pub fn from_repr(v: {r}) -> {rust_name} {{\n        match v {{"
        );
        for (i, v) in variants.iter().enumerate() {
            let _ = writeln!(s, "            {i} => {rust_name}::{v},");
        }
        let _ = writeln!(
            s,
            "            _ => panic!(\"{rust_name}: invalid constructor index {{v}}\"),\n        }}\n    }}\n}}\n"
        );
        let _ = writeln!(
            s,
            "impl crate::BoxScalar for {rust_name} {{\n    fn box_obj(self) -> *mut crate::lean_object {{\n        slean_rt::lean::lean_box(self as usize)\n    }}\n    unsafe fn unbox_obj(p: *mut crate::lean_object) -> {rust_name} {{\n        {rust_name}::from_repr(slean_rt::lean::lean_unbox(p) as {r})\n    }}\n}}\n"
        );
        s
    }

    fn emit_trivial(&self, ind: &Inductive, rust_name: &str, generics: &[u32]) -> String {
        let tr = &self.trivial[&ind.name];
        let fields = self.ctor_fields(ind, &tr.ctor);
        let (fname, fty) = fields
            .get(tr.field_idx as usize)
            .cloned()
            .unwrap_or(("val".into(), RustTy::Obj));
        let mut fty = generic_or_obj(fty, generics);
        // A field of the type itself (a wrapper of its own handle) would be infinite: untyped.
        if matches!(&fty, RustTy::View { path, .. } if Some(path.as_str()) == self.view_path(&ind.name).as_deref())
        {
            fty = RustTy::Obj;
        }
        let mut s = String::new();
        let gparams = generic_decl(generics);
        let _ = writeln!(s, "/// `{}`, represented by its field `{fname}`.", ind.name);
        if fty.abi() != crate::types::Abi::Object && fty.abi() != crate::types::Abi::TObject {
            // Represented by an unboxed scalar (or nothing): no handle.
            let _ = writeln!(
                s,
                "pub type {rust_name} = {};\n",
                render_field(&fty, generics)
            );
            return s;
        }
        let inner = render(&fty, generics);
        let phantom = if generics.is_empty() {
            String::new()
        } else {
            format!(
                ", core::marker::PhantomData<({},)>",
                generics
                    .iter()
                    .map(|g| format!("T{g}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        let ctor_phantom = if generics.is_empty() {
            String::new()
        } else {
            ", core::marker::PhantomData".into()
        };
        let _ = writeln!(
            s,
            "#[repr(transparent)]\npub struct {rust_name}{gparams}(pub {inner}{phantom});\n"
        );
        let bounds = generic_bounds(generics);
        let _ = writeln!(
            s,
            "impl{bounds} Clone for {rust_name}{gparams} {{\n    fn clone(&self) -> Self {{\n        {rust_name}(self.0.clone(){ctor_phantom})\n    }}\n}}\n"
        );
        let _ = writeln!(
            s,
            "unsafe impl{bounds} crate::Handle for {rust_name}{gparams} {{\n    unsafe fn from_raw(p: *mut crate::lean_object) -> Self {{\n        {rust_name}(unsafe {{ <{inner} as crate::Handle>::from_raw(p) }}{ctor_phantom})\n    }}\n    fn into_raw(self) -> *mut crate::lean_object {{\n        crate::Handle::into_raw(self.0)\n    }}\n    fn as_raw(&self) -> *mut crate::lean_object {{\n        crate::Handle::as_raw(&self.0)\n    }}\n}}\n"
        );
        let fident = field_ident(&fname, 0);
        let _ = writeln!(
            s,
            "impl{bounds} {rust_name}{gparams} {{\n    /// `{}`\n    pub fn mk({fident}: {inner}) -> Self {{\n        {rust_name}({fident}{ctor_phantom})\n    }}\n    pub fn {fident}(&self) -> &{inner} {{\n        &self.0\n    }}\n}}\n",
            tr.ctor
        );
        s
    }

    fn emit_structure(
        &self,
        ind: &Inductive,
        rust_name: &str,
        generics: &[u32],
        c: &CtorView,
    ) -> String {
        let mut s = String::new();
        let gparams = generic_decl(generics);
        let bounds = generic_bounds(generics);
        let _ = writeln!(
            s,
            "crate::handle! {{\n    /// `{}`\n    pub struct {rust_name}{gparams};\n}}\n",
            ind.name
        );
        let _ = writeln!(s, "impl{bounds} {rust_name}{gparams} {{");
        s.push_str(&self.emit_ctor_fn(rust_name, generics, c, true));
        for (ident, place) in &c.computed {
            s.push_str(
                &getter(ident, &computed_ty(place), place, c.num_objs, true)
                    .replace("RUSTTY", "crate::Obj"),
            );
        }
        for f in &c.fields {
            s.push_str(
                &getter(&f.ident, &f.ty, &f.place, c.num_objs, true)
                    .replace("RUSTTY", &render_field(&f.ty, generics)),
            );
            if c.override_sym.is_none() {
                s.push_str(&updater(rust_name, generics, f, c));
            }
        }
        let _ = writeln!(s, "}}\n");
        s
    }

    fn emit_inductive(
        &self,
        ind: &Inductive,
        rust_name: &str,
        generics: &[u32],
        ctors: &[CtorView],
    ) -> String {
        let mut s = String::new();
        let gparams = generic_decl(generics);
        let bounds = generic_bounds(generics);
        let _ = writeln!(
            s,
            "crate::handle! {{\n    /// `{}`\n    pub struct {rust_name}{gparams};\n}}\n",
            ind.name
        );
        // The view enum: generics plus the borrow's lifetime.
        let lt_generics = if generics.is_empty() {
            "<'a>".to_string()
        } else {
            format!(
                "<'a, {}>",
                generics
                    .iter()
                    .map(|g| format!("T{g}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        let _ = writeln!(
            s,
            "/// The constructors of [`{rust_name}`], fields borrowed.\npub enum {rust_name}View{lt_generics} {{"
        );
        for c in ctors {
            if c.fields.is_empty() {
                let _ = writeln!(s, "    /// `{}`\n    {},", c.lean_name, c.variant);
            } else {
                let fs: Vec<String> = c
                    .fields
                    .iter()
                    .filter(|f| !matches!(f.place, Field::Erased | Field::Void))
                    .map(|f| format!("{}: {}", f.ident, view_field_ty(&f.ty, generics)))
                    .collect();
                let _ = writeln!(
                    s,
                    "    /// `{}`\n    {} {{ {} }},",
                    c.lean_name,
                    c.variant,
                    fs.join(", ")
                );
            }
        }
        let borrows = ctors.iter().any(|c| {
            c.fields
                .iter()
                .any(|f| !matches!(f.place, Field::Erased | Field::Void) && !is_scalar_like(&f.ty))
        });
        if !generics.is_empty() || !borrows {
            let ts = generics
                .iter()
                .map(|g| format!("T{g}, "))
                .collect::<String>();
            let _ = writeln!(
                s,
                "    #[doc(hidden)]\n    _Phantom(core::marker::PhantomData<&'a ({ts})>),"
            );
        }
        let _ = writeln!(s, "}}\n");
        let _ = writeln!(s, "impl{bounds} {rust_name}{gparams} {{");
        for c in ctors {
            s.push_str(&self.emit_ctor_fn(rust_name, generics, c, false));
        }
        let vgen = if generics.is_empty() {
            "<'_>".to_string()
        } else {
            format!(
                "<'_, {}>",
                generics
                    .iter()
                    .map(|g| format!("T{g}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        let _ = writeln!(
            s,
            "    pub fn view(&self) -> {rust_name}View{vgen} {{\n        match self.0.tag() {{"
        );
        for c in ctors {
            let fs: Vec<String> = c
                .fields
                .iter()
                .filter(|f| !matches!(f.place, Field::Erased | Field::Void))
                .map(|f| {
                    format!(
                        "{}: {}",
                        f.ident,
                        read_field(&f.ty, &f.place, c.num_objs, generics)
                    )
                })
                .collect();
            if c.fields.is_empty() {
                let _ = writeln!(
                    s,
                    "            {} => {rust_name}View::{},",
                    c.cidx, c.variant
                );
            } else {
                let _ = writeln!(
                    s,
                    "            {} => {rust_name}View::{} {{ {} }},",
                    c.cidx,
                    c.variant,
                    fs.join(", ")
                );
            }
        }
        let _ = writeln!(
            s,
            "            t => panic!(\"{rust_name}: invalid constructor tag {{t}}\"),\n        }}\n    }}"
        );
        if let Some(c) = ctors.iter().find(|c| !c.computed.is_empty()) {
            for (ident, place) in &c.computed {
                s.push_str(
                    &getter(ident, &computed_ty(place), place, c.num_objs, false)
                        .replace("RUSTTY", "crate::Obj"),
                );
            }
        }
        let _ = writeln!(s, "}}\n");
        s
    }

    /// The constructor function of `c`.
    fn emit_ctor_fn(
        &self,
        rust_name: &str,
        generics: &[u32],
        c: &CtorView,
        structure: bool,
    ) -> String {
        let mut s = String::new();
        let params: Vec<String> = c
            .fields
            .iter()
            .filter(|f| !matches!(f.place, Field::Erased | Field::Void))
            .map(|f| format!("{}: {}", f.ident, render_field(&f.ty, generics)))
            .collect();
        let fname = if structure {
            "mk".to_string()
        } else {
            c.ident.clone()
        };
        let phantom = if generics.is_empty() {
            String::new()
        } else {
            ", core::marker::PhantomData".into()
        };
        let _ = writeln!(
            s,
            "    /// `{}`\n    pub fn {fname}({}) -> Self {{",
            c.lean_name,
            params.join(", ")
        );
        if c.num_objs == 0 && c.scalar_sz == 0 {
            let _ = writeln!(
                s,
                "        {rust_name}(crate::Obj::boxed({}){phantom})\n    }}",
                c.cidx
            );
            return s;
        }
        if let Some(sym) = &c.override_sym {
            // Computed fields: Lean's `_override` computes them.
            let abi_params: Vec<String> = c
                .fields
                .iter()
                .filter(|f| !matches!(f.place, Field::Erased | Field::Void))
                .map(|f| format!("{}: {}", f.ident, f.ty.abi_param()))
                .collect();
            let args: Vec<String> = c
                .fields
                .iter()
                .filter(|f| !matches!(f.place, Field::Erased | Field::Void))
                .map(|f| f.ty.to_abi(&f.ident))
                .collect();
            let _ = writeln!(
                s,
                "        unsafe extern \"C\" {{\n            fn {sym}({}) -> *mut crate::lean_object;\n        }}\n        {rust_name}(unsafe {{ crate::Obj::from_raw({sym}({})) }}{phantom})\n    }}",
                abi_params.join(", "),
                args.join(", ")
            );
            return s;
        }
        let objs: Vec<(u32, String)> = c
            .fields
            .iter()
            .filter_map(|f| match f.place {
                Field::Object { idx, .. } => Some((
                    idx,
                    format!("crate::obj::into_obj({})", boxed_value(&f.ty, &f.ident)),
                )),
                _ => None,
            })
            .collect();
        let mut objs = objs;
        objs.sort_by_key(|o| o.0);
        let _ = writeln!(
            s,
            "        #[allow(unused_mut)]\n        let mut o = crate::Obj::ctor({}, [{}], {});",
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
                    let off = c.num_objs as usize * 8 + offset as usize;
                    let _ = writeln!(
                        s,
                        "        unsafe {{ o.set_scalar::<{}>({off}, {}) }};",
                        scalar_of_size(size, &f.ty),
                        scalar_value(&f.ty, &f.ident)
                    );
                }
                Field::USize { idx } => {
                    let _ = writeln!(
                        s,
                        "        unsafe {{ o.set_scalar::<usize>({}, {} as usize) }};",
                        idx as usize * 8,
                        f.ident
                    );
                }
                _ => {}
            }
        }
        let _ = writeln!(s, "        {rust_name}(o{phantom})\n    }}");
        s
    }
}

/// `T<i>` for generic parameters, `Obj` for parameters that are not.
pub(crate) fn generic_or_obj(ty: RustTy, generics: &[u32]) -> RustTy {
    match ty {
        RustTy::Param(i) if !generics.contains(&i) => RustTy::Obj,
        RustTy::Array(t) => RustTy::Array(Box::new(generic_or_obj(*t, generics))),
        RustTy::List(t) => RustTy::List(Box::new(generic_or_obj(*t, generics))),
        RustTy::Option(t) => RustTy::Option(Box::new(generic_or_obj(*t, generics))),
        RustTy::Prod(a, b) => RustTy::Prod(
            Box::new(generic_or_obj(*a, generics)),
            Box::new(generic_or_obj(*b, generics)),
        ),
        RustTy::View {
            path,
            args,
            trivial,
        } => RustTy::View {
            path,
            args: args
                .into_iter()
                .map(|a| generic_or_obj(a, generics))
                .collect(),
            trivial,
        },
        t => t,
    }
}

pub(crate) fn generic_decl(generics: &[u32]) -> String {
    if generics.is_empty() {
        String::new()
    } else {
        format!(
            "<{}>",
            generics
                .iter()
                .map(|g| format!("T{g}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

fn generic_bounds(generics: &[u32]) -> String {
    if generics.is_empty() {
        String::new()
    } else {
        format!(
            "<{}>",
            generics
                .iter()
                .map(|g| format!("T{g}: crate::Handle"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

/// A type as a container element or a generic argument (scalars boxed).
pub(crate) fn render(ty: &RustTy, generics: &[u32]) -> String {
    match ty {
        RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. } => {
            format!("crate::Boxed<{}>", ty.rust())
        }
        RustTy::Erased => "crate::Unit".into(),
        RustTy::Array(t) => format!("crate::Array<{}>", render(t, generics)),
        RustTy::List(t) => format!("crate::List<{}>", render(t, generics)),
        RustTy::Option(t) => format!("crate::Option<{}>", render(t, generics)),
        RustTy::Prod(a, b) => format!(
            "crate::Prod<{}, {}>",
            render(a, generics),
            render(b, generics)
        ),
        RustTy::View { path, args, .. } if !args.is_empty() => {
            format!(
                "crate::{path}<{}>",
                args.iter()
                    .map(|a| render(a, generics))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        t => t.rust(),
    }
}

/// A field's type in a constructor's parameters and getters: scalars unboxed, the rest handles.
pub(crate) fn render_field(ty: &RustTy, generics: &[u32]) -> String {
    match ty {
        RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. } => ty.rust(),
        t => render(t, generics),
    }
}

/// A field's type inside a view enum: handles borrowed, scalars by value.
fn view_field_ty(ty: &RustTy, generics: &[u32]) -> String {
    match ty {
        RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. } => ty.rust(),
        t => format!("&'a {}", render(t, generics)),
    }
}

fn scalar_of_size(size: u32, ty: &RustTy) -> &'static str {
    match (size, ty) {
        (8, RustTy::Scalar(Scalar::F64)) => "f64",
        (4, RustTy::Scalar(Scalar::F32)) => "f32",
        (1, _) => "u8",
        (2, _) => "u16",
        (4, _) => "u32",
        _ => "u64",
    }
}

/// The stored scalar of field value `x`.
fn scalar_value(ty: &RustTy, x: &str) -> String {
    match ty {
        RustTy::Bool => format!("{x} as u8"),
        RustTy::Char => format!("{x} as u32"),
        RustTy::Enum { repr, .. } => format!("{x} as {}", repr.rust()),
        _ => x.into(),
    }
}

/// A value stored in an object slot: scalars boxed.
fn boxed_value(ty: &RustTy, x: &str) -> String {
    match ty {
        RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. } => {
            format!("crate::Boxed::new({x})")
        }
        _ => x.into(),
    }
}

/// Reads a field (borrowed for objects, by value for scalars) from `self.0`.
fn read_field(ty: &RustTy, place: &Field, num_objs: u32, generics: &[u32]) -> String {
    match place {
        Field::Object { idx, .. } => match ty {
            RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. } => {
                format!(
                    "unsafe {{ self.0.field::<crate::Boxed<{}>>({idx}) }}.get()",
                    ty.rust()
                )
            }
            t => format!(
                "unsafe {{ self.0.field::<{}>({idx}) }}",
                render(t, generics)
            ),
        },
        Field::Scalar { size, offset, .. } => {
            let off = num_objs as usize * 8 + *offset as usize;
            let raw = format!(
                "unsafe {{ self.0.scalar::<{}>({off}) }}",
                scalar_of_size(*size, ty)
            );
            match ty {
                RustTy::Bool => format!("({raw} != 0)"),
                RustTy::Char => format!("char::from_u32({raw}).unwrap_or('\\0')"),
                RustTy::Enum { .. } => format!("{}::from_repr({raw})", ty.rust()),
                _ => raw,
            }
        }
        Field::USize { idx } => {
            format!("unsafe {{ self.0.scalar::<usize>({}) }}", *idx as usize * 8)
        }
        _ => "()".into(),
    }
}

fn getter(ident: &str, ty: &RustTy, place: &Field, num_objs: u32, _structure: bool) -> String {
    let ret = match (place, ty) {
        (
            Field::Object { .. },
            RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. },
        ) => ty.rust(),
        (Field::Object { .. }, _) => "&RUSTTY".into(),
        (Field::Erased | Field::Void, _) => return String::new(),
        _ => match ty {
            RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. } => ty.rust(),
            _ => "u64".into(),
        },
    };
    let body = read_field(ty, place, num_objs, &[]).replace("crate::Obj>", "crate::Obj>");
    format!("    pub fn {ident}(&self) -> {ret} {{\n        {body}\n    }}\n")
}

fn updater(rust_name: &str, generics: &[u32], f: &FieldView, c: &CtorView) -> String {
    let phantom = if generics.is_empty() {
        String::new()
    } else {
        ", core::marker::PhantomData".into()
    };
    let ty = render_field(&f.ty, generics);
    let body = match f.place {
        Field::Object { idx, .. } => format!(
            "unsafe {{ self.0.with_field({idx}, crate::obj::into_obj({}), {}, {}) }}",
            boxed_value(&f.ty, "v"),
            c.num_objs,
            c.scalar_sz
        ),
        Field::Scalar { size, offset, .. } => format!(
            "unsafe {{ self.0.with_scalar::<{}>({}, {}, {}, {}) }}",
            scalar_of_size(size, &f.ty),
            c.num_objs as usize * 8 + offset as usize,
            scalar_value(&f.ty, "v"),
            c.num_objs,
            c.scalar_sz
        ),
        Field::USize { idx } => {
            format!(
                "unsafe {{ self.0.with_scalar::<usize>({}, v as usize, {}, {}) }}",
                idx as usize * 8,
                c.num_objs,
                c.scalar_sz
            )
        }
        _ => return String::new(),
    };
    format!(
        "    /// `{{ self with {} := v }}`\n    pub fn with_{}(self, v: {ty}) -> Self {{\n        {rust_name}({body}{phantom})\n    }}\n",
        f.lean_name,
        f.ident.trim_start_matches("r#")
    )
}

/// The module files: per Lean module (and every enclosing path without a module), its views and
/// the `pub mod` lines of its children, keyed by the file path relative to `src/gen/`.
pub fn module_files(
    views: &BTreeMap<String, String>,
    modules: &[String],
) -> BTreeMap<String, String> {
    let mut children: BTreeMap<String, std::collections::BTreeSet<String>> = BTreeMap::new();
    let mut nodes: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for m in modules {
        let parts: Vec<String> = module_path(m).split("::").map(|s| s.to_string()).collect();
        for i in 0..parts.len() {
            let node = parts[..=i].join("::");
            let parent = parts[..i].join("::");
            children.entry(parent).or_default().insert(parts[i].clone());
            nodes.insert(node);
        }
    }
    let module_of_path: FxHashMap<String, &String> =
        modules.iter().map(|m| (module_path(m), m)).collect();
    let mut files = BTreeMap::new();
    let header = "// Generated by `cargo xtask abi-gen` (crates/lean-abi-gen); do not edit.\n";
    let mut root = String::from(header);
    for c in children.get("").into_iter().flatten() {
        let _ = writeln!(root, "pub mod {c};");
    }
    files.insert("mod.rs".to_string(), root);
    for node in &nodes {
        let mut s = String::from(header);
        if let Some(m) = module_of_path.get(node) {
            let _ = writeln!(s, "//! Lean module `{m}`.\n");
            if let Some(code) = views.get(*m) {
                s.push('\n');
                s.push_str(code);
            }
        }
        for c in children.get(node).into_iter().flatten() {
            let _ = writeln!(s, "pub mod {c};");
        }
        let file = node
            .split("::")
            .map(|p| p.trim_start_matches("r#"))
            .collect::<Vec<_>>()
            .join("/")
            + ".rs";
        files.insert(file, s);
    }
    files
}

/// The type of a computed field, from where it is stored.
fn computed_ty(place: &Field) -> RustTy {
    match place {
        Field::Scalar { ty, .. } => RustTy::Scalar(ty.scalar().unwrap_or(Scalar::U64)),
        Field::USize { .. } => RustTy::Scalar(Scalar::USize),
        _ => RustTy::Obj,
    }
}

fn is_scalar_like(ty: &RustTy) -> bool {
    matches!(
        ty,
        RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. }
    )
}

/// Types the runtime represents its own way (scalar arrays, strings, big numbers, thunks, tasks):
/// their logical layouts are not their objects', and the runtime's containers stand for them.
pub(crate) const BUILTIN_REPR: [&str; 9] = [
    "Nat",
    "Int",
    "String",
    "Array",
    "ByteArray",
    "FloatArray",
    "Float32Array",
    "Thunk",
    "Task",
];
