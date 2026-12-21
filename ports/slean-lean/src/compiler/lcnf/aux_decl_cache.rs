//! Port of `Lean.Compiler.LCNF.AuxDeclCache` (`src/Lean/Compiler/LCNF/AuxDeclCache.lean`,
//! Copyright Lean FRO, Apache 2.0) on lean-obj's safe API: the cache of auxiliary declarations
//! (lifted lambdas, specializations) keyed by their normalized body.

use lean_obj::Obj;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{Decl, DeclApi as _, Purity, SignatureApi as _};
use lean_types::lean::exception::Exception;
use lean_types::monad::{CompilerM, CoreM};
use lean_types::prelude::*;

lean_obj::global! {
    /// `auxDeclCacheExt : CacheExtension AuxDeclCacheKey Name`.
    pub static AUX_DECL_CACHE_EXT: Obj = "l_Lean_Compiler_LCNF_auxDeclCacheExt";
}

lean_obj::import! {
    fn purity_hash(pu: u8) -> u64 = "l_Lean_Compiler_LCNF_instHashablePurity_hash";
    fn decl_beq(pu: u8, a: &Decl, b: &Decl) -> bool = "l_Lean_Compiler_LCNF_instBEqDecl_beq";
    fn normalize_fvar_ids(m: &mut CoreM<'_>, pu: u8, decl: Decl) -> Result<Decl, Exception> =
        "l_Lean_Compiler_LCNF_normalizeFVarIds"(pu, decl, m..2);
}

/// `auxDeclCacheExt.find? key` (`CacheExtension.find?` with the key's instances), rather than
/// the compiled specialization `cacheAuxDecl` gets.
fn cache_find_q(
    m: &mut CoreM<'_>,
    ext: &Obj,
    key: &Obj,
) -> Result<lean_types::Option<Name>, Exception> {
    use lean_types::lean::compiler::lcnf::compiler_m::CacheExtension;
    let find = |m: &mut CoreM<'_>| {
        ::lean_obj::retype_result(crate::compiler::lcnf::compiler_m_ports::m_entries::cache_extension_find_q(
            m,
            ::lean_obj::retype(crate::lean_globals::lean::compiler::lcnf::aux_decl_cache::INST_B_EQ_AUX_DECL_CACHE_KEY.get().clone()),
            ::lean_obj::retype(crate::lean_globals::lean::compiler::lcnf::aux_decl_cache::INST_HASHABLE_AUX_DECL_CACHE_KEY.get().clone()),
            ::lean_obj::retype_ref(slean_init::lean_globals::init::prelude::INST_INHABITED_NAME.get()),
            <CacheExtension<_, _> as lean_obj::Value>::cast_ref(ext),
            lean_obj::Value::from_obj(key.clone()),
        ))
    };
    // spec 031 FR99: a read of the key looked up only, when it can be fingerprinted.
    if crate::compiler::lcnf::base_types::read_cache_key(ext, key) {
        slean_record::unrecorded(|| find(m))
    } else {
        find(m)
    }
}

/// `auxDeclCacheExt.insert key v` (`CacheExtension.insert`), as [`cache_find_q`].
fn cache_insert(m: &mut CoreM<'_>, ext: Obj, key: Obj, v: Name) -> Result<Obj, Exception> {
    crate::compiler::lcnf::compiler_m_ports::m_entries::cache_extension_insert(
        m,
        lean_obj::retype(crate::lean_globals::lean::compiler::lcnf::aux_decl_cache::INST_B_EQ_AUX_DECL_CACHE_KEY
            .get()
            .clone()),
        lean_obj::retype(crate::lean_globals::lean::compiler::lcnf::aux_decl_cache::INST_HASHABLE_AUX_DECL_CACHE_KEY
            .get()
            .clone()),
        lean_obj::retype_ref(slean_init::lean_globals::init::prelude::INST_INHABITED_NAME.get()),
        lean_obj::Value::from_obj(ext),
        key,
        lean_obj::Value::into_obj(v),
    )
    .map(|()| Obj::boxed(0))
}

/// `AuxDeclCacheKey.mk pu decl`: a constructor with the `decl` field and the `pu` scalar.
fn mk_key(pu: Purity, decl: Decl) -> Obj {
    Obj::new_ctor(0, [decl.into_obj()], 1)
        .u8(0, pu as u8)
        .finish()
}

/// The result of `cacheAuxDecl`.
pub enum CacheAuxDeclResult {
    New,
    AlreadyCached(Name),
}

/// `cacheAuxDecl decl`.
pub fn cache_aux_decl(
    m: &mut CompilerM<'_>,
    pu: Purity,
    decl: &Decl,
) -> Result<CacheAuxDeclResult, Exception> {
    let sig = decl.to_signature().clone().with_name(Name::anonymous());
    let key = decl.clone().with_to_signature(sig);
    let key = normalize_fvar_ids(m.inner_mut(), pu as u8, key)?;
    let key = mk_key(pu, key);
    let ext = AUX_DECL_CACHE_EXT.get().clone();
    match cache_find_q(m.inner_mut(), &ext, &key)?.get().cloned() {
        Some(n) => Ok(CacheAuxDeclResult::AlreadyCached(n)),
        None => {
            cache_insert(m.inner_mut(), ext, key, decl.to_signature().name().clone())?;
            Ok(CacheAuxDeclResult::New)
        }
    }
}
