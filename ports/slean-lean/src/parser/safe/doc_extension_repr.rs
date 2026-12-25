//! Port of the hand-written `Repr` instances of Lean v4.36.0's
//! `src/Lean/DocString/Extension.lean` (Copyright Lean FRO, LLC, Apache 2.0): `ElabInline`'s,
//! `ElabBlock`'s and `VersoModuleDocs`'s (spec 002 FR16). The derived ones stay Lean's (spec 002
//! FR17).

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Int, LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi};
use lean_types::lean::doc_string::extension::{
    ElabBlock, ElabBlockView, ElabInline, ElabInlineView, VersoModuleDocs, VersoModuleDocsApi,
};

fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}

fn app(a: Format, b: Format) -> Format {
    Format::append(a, b)
}

/// `.group f` (`allOrNone`).
fn group(f: Format) -> Format {
    Format::group(f, FlattenBehavior::AllOrNone)
}

/// `.group <| "<kind>.custom" ++ .line ++ "(.mk " ++ repr val.typeName ++ " _)"`.
fn repr_custom(kind: &str, val: &Obj) -> Format {
    let type_name = slean_init::system::init::dynamic::dynamic_type_name_impl(val);
    let head = app(
        app(text(&format!("{kind}.custom")), Format::line()),
        text("(.mk "),
    );
    let name = slean_init::core_data::init::meta::defs::name_repr_prec(type_name, &Nat::small(0));
    group(app(app(head, name), text(" _)")))
}

/// `.group <| "<kind>.deferred" ++ .line ++ repr index`.
fn repr_deferred(kind: &str, index: &Nat) -> Format {
    group(app(
        app(text(&format!("{kind}.deferred")), Format::line()),
        Format::text(LString::new(&index.to_string())),
    ))
}

lean_obj::import! {
    /// `instReprElabInline._lam_0` (`reprPrec`), as the instance holds it.
    pap fn repr_elab_inline_pap() -> Closure = "l_Lean_instReprElabInline___lam__0___boxed" / 2;
    /// `instReprElabBlock._lam_0` (`reprPrec`).
    pap fn repr_elab_block_pap() -> Closure = "l_Lean_instReprElabBlock___lam__0___boxed" / 2;
    /// `instReprVersoModuleDocs._lam_0 instReprSnippet` (`reprPrec`).
    pap fn repr_verso_module_docs_pap(snippet: Obj) -> Closure = "l_Lean_instReprVersoModuleDocs___lam__0___boxed" / 3;
}

/// `instance : Repr ElabInline`: the exported `reprPrec` (a closure over native code, so the
/// value can be persisted).
#[lean_obj::lean_export("Lean.instReprElabInline", module = "Lean.DocString.Extension")]
pub fn inst_repr_elab_inline() -> Obj {
    repr_elab_inline_pap().into_obj()
}

/// `instReprElabInline._lam_0 v prec`.
#[lean_obj::lean_export("Lean.instReprElabInline._lam_0", boxed)]
pub fn repr_elab_inline(v: Obj, _prec: &Obj) -> Format {
    let v = ElabInline::from_obj(v);
    match v.view() {
        ElabInlineView::Custom { val } => repr_custom("ElabInline", val),
        ElabInlineView::Deferred { index } => repr_deferred("ElabInline", index),
        ElabInlineView::_Phantom(n, _) => match n {},
    }
}

/// `instance : Repr ElabBlock`.
#[lean_obj::lean_export("Lean.instReprElabBlock", module = "Lean.DocString.Extension")]
pub fn inst_repr_elab_block() -> Obj {
    repr_elab_block_pap().into_obj()
}

/// `instReprElabBlock._lam_0 v prec`.
#[lean_obj::lean_export("Lean.instReprElabBlock._lam_0", boxed)]
pub fn repr_elab_block(v: Obj, _prec: &Obj) -> Format {
    let v = ElabBlock::from_obj(v);
    match v.view() {
        ElabBlockView::Custom { val } => repr_custom("ElabBlock", val),
        ElabBlockView::Deferred { index } => repr_deferred("ElabBlock", index),
        ElabBlockView::_Phantom(n, _) => match n {},
    }
}

/// `instance : Repr VersoModuleDocs`: the snippets, twice under the same field name as Lean
/// writes them.
#[lean_obj::lean_export("Lean.instReprVersoModuleDocs", module = "Lean.DocString.Extension")]
pub fn inst_repr_verso_module_docs() -> Obj {
    let snippet = crate::lean_globals::lean::doc_string::extension::INST_REPR_SNIPPET
        .get()
        .clone()
        .into_obj();
    repr_verso_module_docs_pap(snippet).into_obj()
}

/// `instReprVersoModuleDocs._lam_0 instReprSnippet v prec`.
#[lean_obj::lean_export("Lean.instReprVersoModuleDocs._lam_0", boxed, reads = line)]
pub fn repr_verso_module_docs(snippet: Obj, v: &Obj, _prec: &Obj) -> Format {
    let v = VersoModuleDocs::cast_ref(v);
    {
        let snippets = crate::data::data::persistent_array::to_array(v.snippets());
        let arr = slean_init::core_data::init::data::array::basic::array_repr(
            lean_types::init::data::repr::Repr::from_obj(snippet),
            ::lean_obj::retype(snippets),
        );
        let two = || Int::from_i64(2);
        let field = group(Format::nest(
            two(),
            app(app(text("snippets := "), Format::line()), arr),
        ));
        let body = app(
            app(app(app(text("{ "), field.clone()), Format::line()), field),
            text(" }"),
        );
        group(Format::nest(two(), body))
    }
}
