//! Thin compile-time version adapters for core Lean/Lake representation changes across
//! `v4.33`–`v4.37` (spec 036 FR4).
//!
//! Each helper encapsulates a layout break in one place so porting crates stay free of scattered
//! `#[cfg]` blocks and pay zero runtime overhead on hot paths.

use crate::init::prelude::{Name, NameApi as _};
use crate::lean::core_m::{Cold as CoreCold, Context as CoreContext, ContextApi as _};
use crate::lean::data::options::{MonadOptions, MonadOptionsApi as _};
use crate::lean::environment::{EnvironmentHeader, EnvironmentHeaderApi as _};
use lean_obj::{LArray, Obj};

/// `OptionFlags.diag` bit (`Lean/CoreM.lean`, >= v4.36).
pub const OPTION_FLAG_DIAG: u16 = 1;

/// `header.moduleNames[idx]!` (`EnvironmentHeader.moduleNames` was a computed `def` over
/// `header.modules` in <= v4.35 and became a struct field in v4.36; spec 036 FR4).
#[inline]
pub fn env_header_module_name(header: &EnvironmentHeader, idx: usize) -> Name {
    slean_version::if_else_ge_4_36!({
        {
            header
                .module_names()
                .get(idx)
                .cloned()
                .unwrap_or_else(Name::anonymous)
        }
    } else {
        {
            use crate::lean::environment::EffectiveImportApi as _;
            use crate::lean::setup::ImportApi as _;
            header
                .modules()
                .get(idx)
                .map(|m| m.to_import().module().clone())
                .unwrap_or_else(Name::anonymous)
        }
    })
}

/// `header.moduleNames` as an `Array Name` (spec 036 FR4).
#[inline]
pub fn env_header_module_names(header: &EnvironmentHeader) -> LArray<Name> {
    slean_version::if_else_ge_4_36!({
        header.module_names().clone()
    } else {
        {
            use crate::lean::environment::EffectiveImportApi as _;
            use crate::lean::setup::ImportApi as _;
            let mut out = LArray::with_capacity(header.modules().len());
            for m in header.modules().iter() {
                out = out.push(m.to_import().module().clone());
            }
            out
        }
    })
}

/// `ctx.diag` (<= v4.35) or `(ctx.optionFlags &&& OptionFlags.diag) != 0` (>= v4.36)
/// (spec 036 FR4).
#[inline]
pub fn core_ctx_is_diag(ctx: &CoreContext) -> bool {
    slean_version::if_else_ge_4_36!({
        ctx.option_flags() & OPTION_FLAG_DIAG != 0
    } else {
        ctx.diag()
    })
}

/// Update `Core.Context`'s cold subobject and diagnostics flag/option-flags in one call
/// (spec 036 FR4).
#[inline]
pub fn core_ctx_with_cold_and_diag(
    ctx: CoreContext,
    cold: CoreCold,
    diag: bool,
    option_flags: u16,
) -> CoreContext {
    let _ = (diag, option_flags);
    slean_version::if_else_ge_4_36!({
        ctx.with_to_cold(cold).with_option_flags(option_flags)
    } else {
        ctx.with_to_cold(cold).with_diag(diag)
    })
}

/// Construct `Lean.MonadOptions` (unboxed 1-field `getOptions` in <= v4.35, boxed 2-field
/// `(getOptions, getOptionsUnrestricted)` in >= v4.36; spec 036 FR4).
#[inline]
pub fn monad_options_mk(get_options: Obj, get_options_unrestricted: Obj) -> MonadOptions<Obj> {
    let _ = &get_options_unrestricted;
    slean_version::if_else_ge_4_36!({
        MonadOptions::mk(get_options, get_options_unrestricted)
    } else {
        MonadOptions::mk(get_options)
    })
}

/// `inst.getOptionsUnrestricted` (>= v4.36) or `inst.getOptions` (<= v4.35) (spec 036 FR4).
#[inline]
pub fn monad_options_get_unrestricted(inst: &MonadOptions<Obj>) -> &Obj {
    slean_version::if_else_ge_4_36!({
        inst.get_options_unrestricted()
    } else {
        inst.get_options()
    })
}
