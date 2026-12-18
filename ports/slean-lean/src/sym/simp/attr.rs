//! Port of Lean v4.33.1's `src/Lean/Meta/Sym/Simp/Attr.lean` (Copyright (c) 2026 Amazon.com,
//! Inc. or its affiliates, Apache 2.0): adding declarations to a `Sym.simp` theorem set, and
//! reading the default set.
//!
//! Safe code over
//! lean-types handles; its C entries are generated
//! (by its `#[lean_export]` attributes).

use crate::sym::simp::theorems::mk_theorem_from_decl;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::sym::simp::theorems::{Theorem, Theorems};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `ext.add thm attrKind` in `MetaM` (slean-meta's `ScopedEnvExtension.add`).
fn add_theorem(m: &mut MetaM<'_>, ext: &Obj, thm: Theorem, attr_kind: u8) -> Res<()> {
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(
        ext.clone(),
    );
    crate::meta::instances::scoped_ext_add(m, ext, thm.into_obj(), attr_kind);
    Ok(())
}

/// `addSymSimpTheorem ext declName attrKind`: the declaration's rewrite theorem added to `ext`.
pub fn add_sym_simp_theorem(
    m: &mut MetaM<'_>,
    ext: &Obj,
    decl_name: &Name,
    attr_kind: u8,
) -> Res<()> {
    let thm = mk_theorem_from_decl(m, decl_name)?;
    add_theorem(m, ext, thm, attr_kind)
}

/// "Cannot add `attrName` attribute to `declName`: {why}".
fn cannot_add(m: &mut MetaM<'_>, attr_name: &Name, decl_name: &Name, why: &str) -> Res<()> {
    let msg = crate::m!(
        "Cannot add `",
        crate::data::vocab::message::message_of_name(attr_name.clone()),
        "` attribute to `",
        crate::core::rt::message::MessageData::from_obj(
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false)
                .into_obj()
        ),
        "`: ",
        why
    );
    crate::meta::imports::throw_error_meta(m, msg)
}

/// `mkSymSimpAttr`'s `add`'s `go`: a proposition added to `ext` as a rewrite theorem, a
/// definition's equation theorems otherwise; `attrName` names the attribute in the errors.
fn add_decl(
    m: &mut MetaM<'_>,
    ext: &Obj,
    attr_name: &Name,
    decl_name: &Name,
    attr_kind: u8,
) -> Res<()> {
    use lean_types::lean::environment::{AsyncConstantInfoApi, ConstantKind};
    let info = crate::core::rt::monad_env::get_async_const_info(m, decl_name.clone(), false)?;
    let ty = info.sig().get().r#type().clone();
    let names = if crate::meta::infer_type::exports::is_prop(m, ty)? {
        vec![decl_name.clone()]
    } else if info.kind() == ConstantKind::Defn {
        if crate::simp::simp_theorems::exports::ignore_equations(m.inner_mut(), decl_name.clone())?
        {
            return cannot_add(
                m,
                attr_name,
                decl_name,
                "It is a reducible definition or projection. `Sym.simp` does not support unfolding.",
            );
        }
        match crate::meta::eqns::get_eqns_for_q(m, decl_name)? {
            Some(eqns) => eqns,
            None => {
                return cannot_add(m, attr_name, decl_name, "No equation theorems found.");
            }
        }
    } else {
        return cannot_add(
            m,
            attr_name,
            decl_name,
            "It is not a proposition nor a definition with equation theorems.",
        );
    };
    for name in &names {
        add_sym_simp_theorem(m, ext, name, attr_kind)?;
    }
    Ok(())
}

/// `getSymSimpTheorems`: the default set's theorems (`symSimpExtension.getTheorems`).
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.getSymSimpTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_sym_simp_theorems(m: &mut crate::core::rt::core_m::CoreM<'_>) -> Res<Theorems> {
    let ext = crate::lean_globals::lean::meta::sym::simp::attr::SYM_SIMP_EXTENSION
        .get()
        .clone();
    crate::sym::simp::theorems::sym_simp_extension_get_theorems(m, &ext)
}

/// `addSymSimpTheorem ext declName attrKind`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.addSymSimpTheorem", boxed, repr(x2 = u8))]
pub fn entry_add_sym_simp_theorem(
    m: &mut MetaM<'_>,
    ext: Obj,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    add_sym_simp_theorem(m, &ext, &decl_name, attr_kind as u8)
}

// ----- `mkSymSimpAttr`: the attribute of a theorem set (its implementation built from closures
// of exported functions).

lean_obj::import! {
    /// `mkSymSimpAttr._lam_0`: the attribute's `erase`.
    pap fn erase_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_mkSymSimpAttr___lam__0___boxed" / 4;
    /// `mkSymSimpAttr._lam_1`: the attribute's `add` (an empty `Std.DTreeMap`, `ext` and
    /// `attrName` captured).
    pap fn add_pap(leaf: Obj, ext: Obj, attr_name: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Simp_mkSymSimpAttr___lam__1___boxed" / 9;
}

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(
    core: &mut crate::core::rt::core_m::CoreM<'_>,
    f: impl FnOnce(&mut MetaM<'_>) -> Res<T>,
) -> Res<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| f(&mut m2.reborrow()));
    r
}

/// `mkSymSimpAttr._lam_0 declName`: erasing is not supported.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Simp.mkSymSimpAttr._lam_0",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn entry_mk_sym_simp_attr_lam_0(
    core: &mut crate::core::rt::core_m::CoreM<'_>,
    _decl_name: &Obj,
) -> Res<Obj> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = core.ref_();
    let msg = core.add_message_context(crate::m!(
        "Erasing `Sym.simp` attributes is not supported yet."
    ))?;
    Err(Exception::error(r, msg))
}

/// `mkSymSimpAttr._lam_1 declName _ attrKind`: `discard <| go.run {} {}`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Simp.mkSymSimpAttr._lam_1",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn entry_mk_sym_simp_attr_lam_1(
    core: &mut crate::core::rt::core_m::CoreM<'_>,
    _leaf: Obj,
    ext: Obj,
    attr_name: Obj,
    decl_name: Obj,
    _stx: &Obj,
    attr_kind: u8,
) -> Res<Obj> {
    let decl_name: Name = Value::from_obj(decl_name);
    let attr_name: Name = Value::from_obj(attr_name);
    run_meta(core, |m| {
        add_decl(m, &ext, &attr_name, &decl_name, attr_kind)
    })?;
    Ok(Obj::boxed(0))
}

/// `mkSymSimpAttr attrName attrDescr ext ref`: the builtin attribute `attrName` adding the
/// declarations it tags to `ext` after compilation; erasing is an error.
pub fn mk_sym_simp_attr(
    attr_name: Name,
    attr_descr: lean_obj::LString,
    ext: Obj,
    r: Name,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    // `AttributeImplCore`: `applicationTime := .afterCompilation`.
    let core = Obj::new_ctor(
        0,
        [
            r.into_obj(),
            attr_name.clone().into_obj(),
            attr_descr.into_obj(),
        ],
        1,
    )
    .u8(0, 1)
    .finish();
    // `Std.DTreeMap.Internal.Impl.leaf`.
    let add = add_pap(Obj::boxed(1), ext, attr_name.into_obj()).into_obj();
    let attr = Obj::new_ctor(0, [core, add, erase_pap().into_obj()], 0).finish();
    crate::env::attributes::register_builtin_attribute(Value::from_obj(attr))
}

/// `mkSymSimpAttr attrName attrDescr ext ref`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.mkSymSimpAttr", io, boxed, types(ret = "()"))]
pub fn entry_mk_sym_simp_attr(
    attr_name: Name,
    attr_descr: lean_obj::LString,
    ext: Obj,
    r: Name,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    mk_sym_simp_attr(attr_name, attr_descr, ext, r)
}

// ----- `registerSymSimpAttr`: a theorem set's extension and attribute.

/// `registerSymSimpAttr attrName attrDescr ref`: the set's extension (`mkSymSimpExt`), its
/// attribute (`mkSymSimpAttr`), and the extension recorded under the attribute's name.
pub fn register_sym_simp_attr(
    attr_name: Name,
    attr_descr: lean_obj::LString,
    r: Name,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use slean_rt::containers::HashMapExt as _;
    let ext = crate::sym::simp::theorems::mk_sym_simp_ext(r.clone())?;
    mk_sym_simp_attr(attr_name.clone(), attr_descr, ext.clone(), r)?;
    let cell = lean_types::init::system::st::Ref::<
        Obj,
        lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj>,
    >::cast_ref(
        crate::lean_globals::lean::meta::sym::simp::theorems::SYM_SIMP_EXTENSION_MAP_REF.get(),
    );
    let map = lean_types::externs::init::system::st::r_ref_take(cell);
    let _ =
        lean_types::externs::init::system::st::r_ref_put_(cell, map.insert(attr_name, ext.clone()));
    Ok(ext)
}

/// `registerSymSimpAttr attrName attrDescr ref`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.registerSymSimpAttr", io, boxed)]
pub fn entry_register_sym_simp_attr(
    attr_name: Name,
    attr_descr: lean_obj::LString,
    r: Name,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    register_sym_simp_attr(attr_name, attr_descr, r)
}
