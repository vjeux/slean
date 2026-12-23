//! The shared configuration elaborator (spec 002 FR20, DEC-12) for the crates below slean-elab:
//! slean-elab registers its engine (`config_eval::engine::elab_config`) at start-up, from
//! `Lean.Elab.ConfigEval.Types`' initializer, and a `declare_config_elab` port in a lower crate
//! (slean-sym's `elabBVDecideConfig`) calls through [`elab_config`].

use lean_obj::Obj;
use lean_types::derive_config::ConfigTy;
use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use slean_base::sync::OnceLock;

/// `elab cfg init log`: the configuration syntax `cfg` elaborated over `init`, a value of the
/// structure the descriptor names, its exceptions logged when `log`.
pub type ElabConfigFn =
    fn(&mut CoreM<'_>, &'static ConfigTy, Syntax, Obj, bool) -> Result<Obj, Exception>;

static ENGINE: OnceLock<ElabConfigFn> = OnceLock::new();

/// Registers the engine (slean-elab's start-up). A second registration must name the same
/// function: it is a no-op, and a different one is a start-up bug (debug builds assert it).
pub fn register(f: ElabConfigFn) {
    let registered = *ENGINE.get_or_init(|| f);
    debug_assert!(
        std::ptr::fn_addr_eq(registered, f),
        "crate::core::config_elab: a second, different configuration engine was registered"
    );
}

/// The registered engine on `cfg` over `init`. A missing registration is a bug in the binary's
/// start-up, never a reason to fall back to compiled code.
pub fn elab_config(
    c: &mut CoreM<'_>,
    ty: &'static ConfigTy,
    cfg: Syntax,
    init: Obj,
    log: bool,
) -> Result<Obj, Exception> {
    let f = ENGINE.get().expect(
        "crate::core::config_elab: the configuration engine was never registered \
         (Lean.Elab.ConfigEval.Types' initializer in slean-elab registers it)",
    );
    f(c, ty, cfg, init, log)
}
