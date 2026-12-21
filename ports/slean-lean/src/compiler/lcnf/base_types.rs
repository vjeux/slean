//! Ports of `Lean.Compiler.LCNF.BaseTypes` and `Lean.Compiler.LCNF.OtherDecl`
//! (`src/Lean/Compiler/LCNF/{BaseTypes,OtherDecl}.lean`, Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: the LCNF types of declarations without code (constructors, inductive
//! types, foreign functions), cached in `baseTypeExt`.

use lean_obj::Obj;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::monad::{CompilerM, CoreM};
use lean_types::prelude::*;

lean_obj::global! {
    /// `baseTypeExt : CacheExtension Name Expr`.
    pub static BASE_TYPE_EXT: Obj = "l_Lean_Compiler_LCNF_baseTypeExt";
}

lean_obj::import! {
    fn instantiate_level_params_no_cache(e: Expr, ps: lean_types::List<Name>, us: lean_types::List<Level>) -> Expr =
        "l_Lean_Expr_instantiateLevelParamsNoCache";
}

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(
    core: &mut CoreM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `getOtherDeclBaseType declName us`.
pub fn get_other_decl_base_type(
    m: &mut CoreM<'_>,
    decl_name: &Name,
    us: lean_types::List<Level>,
) -> Result<Expr, Exception> {
    let info = get_const_info(m, decl_name.clone())?;
    let ext = BASE_TYPE_EXT.get().clone();
    let ty = match cache_find_q(m, &ext, decl_name)?.get().cloned() {
        Some(t) => t,
        None => {
            let info_ty = crate::data::vocab::declaration::ci_type(&info);
            let t = run_meta(m, |mm| {
                crate::compiler::lcnf::types::to_lcnf_type(mm, info_ty)
            })?;
            cache_insert(m, ext, decl_name.clone(), t.clone())?;
            t
        }
    };
    Ok(instantiate_level_params_no_cache(
        ty,
        crate::data::vocab::declaration::level_params(&info),
        us,
    ))
}

/// `getOtherDeclType declName us`.
pub fn get_other_decl_type(
    m: &mut CompilerM<'_>,
    decl_name: &Name,
    us: lean_types::List<Level>,
) -> Result<Expr, Exception> {
    match crate::compiler::lcnf::compiler_m_ports::entries::get_phase(m)? {
        lean_types::lean::compiler::lcnf::compiler_m::Phase::Base => {
            get_other_decl_base_type(m.inner_mut(), decl_name, us)
        }
        lean_types::lean::compiler::lcnf::compiler_m::Phase::Mono => {
            crate::compiler::lcnf::mono_types::get_other_decl_mono_type(
                m.inner_mut(),
                decl_name.clone(),
            )
        }
        _ => {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new("getOtherDeclType unsupported for impure"),
            );
            crate::compiler::lcnf::compiler_m::throw_error(m, msg)
        }
    }
}

/// Port entries of `Lean.Compiler.LCNF.BaseTypes` and `Lean.Compiler.LCNF.OtherDecl`.
pub mod entries {
    use super::*;

    /// `getOtherDeclBaseType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getOtherDeclBaseType", boxed)]
    pub fn get_other_decl_base_type(
        m: &mut CoreM<'_>,
        decl_name: Name,
        us: lean_types::List<Level>,
    ) -> Result<Expr, Exception> {
        super::get_other_decl_base_type(m, &decl_name, us)
    }
    /// `getOtherDeclType`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getOtherDeclType", boxed)]
    pub fn get_other_decl_type(
        m: &mut CompilerM<'_>,
        decl_name: Name,
        us: lean_types::List<Level>,
    ) -> Result<Expr, Exception> {
        super::get_other_decl_type(m, &decl_name, us)
    }
}

/// `baseTypeExt.find? declName` (`CacheExtension.find?` at `Name`/`Expr`).
/// spec 031 FR99: a lookup of `key` in the `CacheExtension` `ext` (an `EnvExtension`, its wrapper
/// structure erased), recorded as a read of that key when it can be fingerprinted (slean-record's
/// `keyed::read_obj`); `false`, with nothing recorded, when it cannot, for the caller to read the
/// whole state.
pub(crate) fn read_cache_key(ext: &Obj, key: &Obj) -> bool {
    if !slean_record::wants_reads() {
        return true;
    }
    use lean_obj::Value as _;
    let name = lean_types::lean::environment::EnvExtensionApi::name(
        lean_types::lean::environment::EnvExtension::<Obj>::cast_ref(ext),
    )
    .clone();
    slean_record::keyed::read_obj(slean_record::keyed::ext_fp(&name), key)
}

fn cache_find_q(
    m: &mut CoreM<'_>,
    ext: &Obj,
    k: &Name,
) -> Result<lean_types::Option<Expr>, Exception> {
    use lean_obj::Value as _;
    // spec 031 FR99: a read of the key looked up only, when it can be fingerprinted.
    if read_cache_key(ext, k.as_obj()) {
        return slean_record::unrecorded(|| cache_find_q_unkeyed(m, ext, k));
    }
    cache_find_q_unkeyed(m, ext, k)
}

fn cache_find_q_unkeyed(
    m: &mut CoreM<'_>,
    ext: &Obj,
    k: &Name,
) -> Result<lean_types::Option<Expr>, Exception> {
    use lean_obj::Value as _;
    let r = crate::compiler::lcnf::compiler_m_ports::m_entries::cache_extension_find_q(
        m,
        lean_types::init::prelude::BEq::from_obj(
            slean_init::lean_globals::init::prelude::INST_B_EQ
                .get()
                .as_obj()
                .clone(),
        ),
        lean_types::init::prelude::Hashable::from_obj(
            slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME
                .get()
                .as_obj()
                .clone(),
        ),
        &lean_types::init::prelude::Inhabited::from_obj(
            crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .as_obj()
                .clone(),
        ),
        lean_types::lean::compiler::lcnf::compiler_m::CacheExtension::cast_ref(ext),
        k.clone().into_obj(),
    )?;
    Ok(lean_types::Option::<Expr>::from_obj(r.into_obj()))
}

/// `baseTypeExt.insert declName type` (`CacheExtension.insert` at `Name`/`Expr`).
fn cache_insert(m: &mut CoreM<'_>, ext: Obj, k: Name, v: Expr) -> Result<(), Exception> {
    use lean_obj::Value as _;
    crate::compiler::lcnf::compiler_m_ports::m_entries::cache_extension_insert(
        m,
        lean_types::init::prelude::BEq::from_obj(
            slean_init::lean_globals::init::prelude::INST_B_EQ
                .get()
                .as_obj()
                .clone(),
        ),
        lean_types::init::prelude::Hashable::from_obj(
            slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME
                .get()
                .as_obj()
                .clone(),
        ),
        &lean_types::init::prelude::Inhabited::from_obj(
            crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .as_obj()
                .clone(),
        ),
        lean_types::lean::compiler::lcnf::compiler_m::CacheExtension::from_obj(ext),
        k.into_obj(),
        v.into_obj(),
    )
}

/// `builtin_initialize baseTypeExt : CacheExtension Name Expr ← CacheExtension.register`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.BaseTypes.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.BaseTypes.124699504._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<
    lean_types::lean::compiler::lcnf::compiler_m::CacheExtension<Obj, Obj>,
    lean_types::init::system::io_error::Error,
> {
    use lean_obj::Value as _;
    crate::compiler::lcnf::compiler_m_ports::m_entries::cache_extension_register(
        lean_types::init::prelude::BEq::from_obj(
            slean_init::lean_globals::init::prelude::INST_B_EQ
                .get()
                .as_obj()
                .clone(),
        ),
        lean_types::init::prelude::Hashable::from_obj(
            slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME
                .get()
                .as_obj()
                .clone(),
        ),
        lean_types::init::prelude::Inhabited::from_obj(
            crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .as_obj()
                .clone(),
        ),
    )
}

/// `getConstInfo declName` (runtime's shared `Lean.MonadEnv` port).
fn get_const_info(
    m: &mut CoreM<'_>,
    c: Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    crate::core::rt::monad_env::get_const_info(m, c)
}
