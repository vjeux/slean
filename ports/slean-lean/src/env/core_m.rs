//! Lean/CoreM.lean, its pure part: the declaration name generator's steps, the option flags and
//! derived option reads, and the runtime-exception tests. The `CoreM` actions themselves run on
//! slean-core's monad runtime (`rt::core_m`).

use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::core_m::{DeclNameGenerator, DeclNameGeneratorApi};
use lean_types::lean::data::options::Options;
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};

/// `DeclNameGenerator.ofPrefix namePrefix`.
pub fn decl_name_gen_of_prefix(n: Name) -> DeclNameGenerator {
    DeclNameGenerator::mk(n, Nat::small(1), List::nil())
}
/// `DeclNameGenerator.next g`.
pub fn decl_name_gen_next(g: DeclNameGenerator) -> DeclNameGenerator {
    let idx = g.idx().add(&Nat::small(1));
    g.with_idx(idx)
}
/// `DeclNameGenerator.mkChild g`: the child counts from 1 under `g`'s index; `g` moves on.
#[lean_obj::lean_export("Lean.DeclNameGenerator.mkChild")]
pub fn decl_name_gen_mk_child(g: DeclNameGenerator) -> Prod<DeclNameGenerator, DeclNameGenerator> {
    let child = g
        .clone()
        .with_parent_idxs(List::cons(g.idx().clone(), g.parent_idxs().clone()))
        .with_idx(Nat::small(1));
    let next = decl_name_gen_next(g);
    Prod::new(child, next)
}

names! {
    RUNTIME_MAX_HEARTBEATS = "runtime.maxHeartbeats";
}
/// `Core.getMaxHeartbeats opts`: `maxHeartbeats` thousands of heartbeats.
#[lean_obj::lean_export("Lean.Core.getMaxHeartbeats", boxed)]
pub fn get_max_heartbeats(opts: &Options) -> Nat {
    let n = crate::data::data::options::get(
        opts,
        crate::lean_globals::lean::core_m::MAX_HEARTBEATS.get(),
    );
    n.mul(&Nat::small(1000))
}
/// `getDiag opts`: the `diagnostics` option.
pub fn get_diag(opts: &Options) -> bool {
    crate::data::data::options::get(opts, crate::lean_globals::lean::core_m::DIAGNOSTICS.get())
}
/// `OptionFlags.ofOptions opts`: the definitional-equality flags and `diagnostics`, as bits.
#[lean_obj::lean_export("Lean.OptionFlags.ofOptions", boxed)]
pub fn option_flags_of_options(opts: &Options) -> u16 {
    use crate::data::data::options::get;
    use crate::lean_globals::lean::meta::{expr_def_eq as d, whnf as w};
    let flag = |b: bool, mask: u16| if b { mask } else { 0 };
    flag(
        get(opts, d::BACKWARD_IS_DEF_EQ_RESPECT_TRANSPARENCY.get()),
        0x001,
    ) | flag(
        get(opts, d::BACKWARD_IS_DEF_EQ_RESPECT_TRANSPARENCY_TYPES.get()),
        0x002,
    ) | flag(
        get(
            opts,
            d::BACKWARD_IS_DEF_EQ_RESPECT_TRANSPARENCY_INSTANCE_SEARCH_TYPES.get(),
        ),
        0x004,
    ) | flag(get(opts, d::BACKWARD_IS_DEF_EQ_IMPLICIT_BUMP.get()), 0x008)
        | flag(get(opts, w::REDUCIBLE_CLASS_FIELD.get()), 0x010)
        | flag(
            get(opts, d::BACKWARD_IS_DEF_EQ_LAZY_PROJ_DELTA.get()),
            0x020,
        )
        | flag(get(opts, d::BACKWARD_IS_DEF_EQ_LAZY_WHNF_CORE.get()), 0x040)
        | flag(get(opts, w::SMART_UNFOLDING.get()), 0x080)
        | flag(
            get(opts, d::BACKWARD_IS_DEF_EQ_THROW_ON_STUCK_AFTER_APP.get()),
            0x100,
        )
        | flag(get_diag(opts), 0x200)
}
fn is_max_heartbeat_u(ex: &Exception) -> bool {
    match ex.view() {
        ExceptionView::Error { msg, .. } => {
            crate::data::vocab::message::kind(&crate::data::vocab::message::strip_nested_tags(
                msg.clone(),
            )) == *RUNTIME_MAX_HEARTBEATS.get()
        }
        _ => false,
    }
}
/// `Exception.isMaxHeartbeat ex`: an error tagged `runtime.maxHeartbeats`.
#[lean_obj::lean_export("Lean.Exception.isMaxHeartbeat", boxed)]
pub fn is_max_heartbeat(ex: Exception) -> bool {
    is_max_heartbeat_u(&ex)
}
/// `Exception.isRuntime ex`: a heartbeat or recursion-depth limit.
#[lean_obj::lean_export("Lean.Exception.isRuntime", boxed)]
pub fn is_runtime(ex: Exception) -> bool {
    is_max_heartbeat_u(&ex) || crate::env::exception::is_max_rec_depth(ex)
}

// ----- `OptionFlags`' accessors (Lean source: src/Lean/CoreM.lean): one bit each of `bits` -----
