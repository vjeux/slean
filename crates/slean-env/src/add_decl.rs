//! Lean/AddDecl.lean: the kernel entry points (`Kernel.Environment.addDecl`,
//! `Environment.addDeclAux`), `recordOriginalConstKind`, and the namespace registration of new
//! names (`isNamespaceName`, `registerNamePrefixes`).

use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::cancel_token::CancelToken;
use lean_types::lean::data::options::Options;
use lean_types::lean::declaration::Declaration;
use lean_types::lean::environment::{Exception, KernelEnvironment, LeanEnvironment};

type LOption<T> = lean_types::Option<T>;
type Except<E, A> = lean_types::init::prelude::Except<E, A>;

/// `Nat.toUSize n`: the low bits.
fn to_usize(n: &Nat) -> usize {
    match n.to_u64() {
        Some(v) => v as usize,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0) as usize,
    }
}
fn opt_name(s: &str) -> Name {
    slean_data::data::options::name(s)
}
/// `debug.skipKernelTC.get opts`.
fn skip_kernel_tc(opts: &Options) -> bool {
    slean_data::data::options::get_bool(opts, &opt_name("debug.skipKernelTC"), false)
}
/// `(Core.getMaxHeartbeats opts).toUSize`: `maxHeartbeats` thousands.
fn max_heartbeats(opts: &Options) -> usize {
    let n = slean_data::data::options::get_nat(opts, &opt_name("maxHeartbeats"), 200000);
    to_usize(&n.mul(&Nat::small(1000)))
}
/// `(maxRecDepth.get opts).toUSize`.
fn max_rec_depth(opts: &Options) -> usize {
    to_usize(&slean_data::data::options::get_nat(
        opts,
        &opt_name("maxRecDepth"),
        512,
    ))
}

/// `Kernel.Environment.addDecl env opts decl cancelTk?`: the kernel's check, or no check under
/// `debug.skipKernelTC`.
pub fn kernel_environment_add_decl(
    env: KernelEnvironment,
    opts: &Options,
    decl: &Declaration,
    cancel_tk_q: &LOption<CancelToken>,
) -> Except<Exception, KernelEnvironment> {
    use lean_calls::lean::environment as k;
    if skip_kernel_tc(opts) {
        k::environment_add_decl_without_checking_(env, decl)
    } else {
        k::environment_add_decl_core_(
            env,
            max_heartbeats(opts),
            max_rec_depth(opts),
            decl,
            cancel_tk_q,
        )
    }
}
/// `Environment.addDeclAux env opts decl cancelTk?`.
pub fn add_decl_aux(
    env: LeanEnvironment,
    opts: &Options,
    decl: &Declaration,
    cancel_tk_q: &LOption<CancelToken>,
) -> Except<Exception, LeanEnvironment> {
    lean_calls::lean::environment::environment_add_decl_core(
        env,
        max_heartbeats(opts),
        max_rec_depth(opts),
        decl,
        cancel_tk_q,
        !skip_kernel_tc(opts),
    )
}
/// `recordOriginalConstKind env declName kind`: `privateConstKindsExt.insert env declName kind`.
pub fn record_original_const_kind(
    env: LeanEnvironment,
    decl_name: Name,
    kind: lean_types::lean::environment::ConstantKind,
) -> LeanEnvironment {
    let ext = lean_calls::lean::original_const_kind::PRIVATE_CONST_KINDS_EXT.get();
    crate::env_extension::map_insert(
        lean_types::lean::env_extension::MapDeclarationExtension::<Obj>::cast_ref(ext.as_obj())
            .clone(),
        env,
        decl_name,
        Obj::boxed(kind as usize),
        false,
    )
}

/// `addAndCompile decl logCompileErrors markMeta`: `addDecl decl`, its declarations marked `meta`
/// when asked (each through `modifyEnv`, which empties the cache), then `compileDecl`.
pub fn add_and_compile(
    m: &mut lean_types::monad::CoreM<'_>,
    decl: Declaration,
    log_compile_errors: bool,
    mark_meta: bool,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_containers::PersistentHashMapExt;
    use lean_types::ListApi;
    use lean_types::lean::core_m::{Cache, CacheApi, StateApi};
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    lean_calls::lean::add_decl::lean_add_decl(m, decl.clone(), false)?;
    if mark_meta {
        for n in lean_calls::lean::declaration::get_names(decl.clone()).iter() {
            let n = n.clone();
            m.state().update(|s| {
                let env = lean_calls::lean::compiler::meta_attr::mark_meta(s.env().clone(), n);
                s.with_env(env).with_cache(Cache::mk(
                    PersistentHashMap::empty(),
                    PersistentHashMap::empty(),
                ))
            });
        }
    }
    crate::core_m_ops::compile_decl(m, decl, log_compile_errors)
}

lean_obj::import! {
    /// `ST.Prim.Ref.get`.
    fn st_ref_get_ad(r: &Obj) -> Obj = "lean_st_ref_get";
}

/// `snapshotEnvLinterOptions declName` (Lean/AddDecl.lean): with no environment linter options
/// registered (core registers none) there is nothing to snapshot; otherwise the snapshot is
/// recorded by the original.
pub fn snapshot_env_linter_options(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    let opts = st_ref_get_ad(lean_calls::lean::linter::init::ENV_LINTER_OPTIONS_REF.get());
    if lean_obj::LArray::<Obj>::cast_ref(&opts).is_empty() {
        return Ok(Obj::boxed(0));
    }
    crate::exports::lean_adddecl::originals::snapshot_env_linter_options(m, decl_name)
}

static N_WARN_SORRY: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::NameApi;
    Name::str(
        Name::str(Name::anonymous(), lean_obj::LString::new("warn")),
        lean_obj::LString::new("sorry"),
    )
});

/// `warnIfUsesSorry decl` (Lean/AddDecl.lean): nothing to warn about with `warn.sorry` off, with
/// errors already logged, or without a `sorry` in the declaration; the warning itself (which finds
/// the `sorry` to report in `MetaM`) is logged by the original.
pub fn warn_if_uses_sorry(
    m: &mut lean_types::monad::CoreM<'_>,
    decl: Declaration,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::core_m::{ColdApi, ContextApi, StateApi};
    let on = {
        let opts = m.ctx().to_cold().options();
        slean_data::data::options::get_bool(opts, N_WARN_SORRY.get(), true)
    };
    if !on {
        return Ok(Obj::boxed(0));
    }
    let has_errors = m.with_state(|s| lean_calls::lean::message::has_errors(s.messages()));
    if has_errors || !lean_calls::lean::util::sorry::declaration_has_sorry(&decl) {
        return Ok(Obj::boxed(0));
    }
    crate::exports::lean_adddecl::originals::warn_if_uses_sorry(m, decl)
}
