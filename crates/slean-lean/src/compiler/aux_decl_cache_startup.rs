//! Startup code of `Lean.Compiler.LCNF.AuxDeclCache` (`src/Lean/Compiler/LCNF/AuxDeclCache.lean`):
//! `auxDeclCacheExt`, through the generic `CacheExtension.register` port with
//! `AuxDeclCacheKey`'s derived `BEq`/`Hashable` and `Name`'s `Inhabited` (the compiled `initFn`
//! calls its call-site specialization; `BaseTypes`' `baseTypeExt` does the same at `Name`). Ported
//! by kernel perf (the Sym/LCNF startup slice, for compiler-ir's startup work).

use lean_obj::{Obj, Value as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compiler::lcnf::compiler_m::CacheExtension;

/// `builtin_initialize auxDeclCacheExt : CacheExtension AuxDeclCacheKey Name ←
/// CacheExtension.register`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.AuxDeclCache.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.AuxDeclCache.612039165._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_aux_decl_cache_ext() -> Result<CacheExtension<Obj, Obj>, IoError> {
    crate::compiler::lcnf::compiler_m_ports::m_entries::cache_extension_register(
        lean_types::init::prelude::BEq::from_obj(
            crate::lean_globals::lean::compiler::lcnf::aux_decl_cache::INST_B_EQ_AUX_DECL_CACHE_KEY.get().as_obj().clone(),
        ),
        lean_types::init::prelude::Hashable::from_obj(
            crate::lean_globals::lean::compiler::lcnf::aux_decl_cache::INST_HASHABLE_AUX_DECL_CACHE_KEY.get().as_obj().clone(),
        ),
        lean_types::init::prelude::Inhabited::from_obj(
            slean_init::lean_globals::init::prelude::INST_INHABITED_NAME
                .get()
                .as_obj()
                .clone(),
        ),
    )
}
