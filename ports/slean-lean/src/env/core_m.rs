//! Lean/CoreM.lean, its pure part: the declaration name generator's steps, the option flags and
//! derived option reads, and the runtime-exception tests. The `CoreM` actions themselves run on
//! slean-core's monad runtime (`rt::core_m`).

use crate::data::data::options;
use lean_obj::{LeanLazy, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::core_m::{DeclNameGenerator, DeclNameGeneratorApi};
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::Options;
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};

/// `DeclNameGenerator.ofPrefix namePrefix`.
#[lean_obj::lean_export("Lean.DeclNameGenerator.ofPrefix")]
pub fn decl_name_gen_of_prefix(n: Name) -> DeclNameGenerator {
    DeclNameGenerator::mk(n, Nat::small(1), List::nil())
}
/// `DeclNameGenerator.idxs g` (private): its index, then its parents'.
#[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.DeclNameGenerator.idxs", boxed)]
pub fn decl_name_gen_idxs(g: &DeclNameGenerator) -> List<Nat> {
    List::cons(g.idx().clone(), g.parent_idxs().clone())
}
/// `DeclNameGenerator.next g`.
#[lean_obj::lean_export("Lean.DeclNameGenerator.next")]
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

fn mk_name(s: &str) -> Name {
    crate::data::vocab::closed::mk_name(s)
}
macro_rules! names {
    ($($id:ident = $s:literal;)*) => {$(
        static $id: LeanLazy<Name> = LeanLazy::new(|| mk_name($s));
    )*};
}
names! {
    MAX_HEARTBEATS = "maxHeartbeats";
    DIAGNOSTICS = "diagnostics";
    RUNTIME_MAX_HEARTBEATS = "runtime.maxHeartbeats";
    RESPECT_TRANSPARENCY = "backward.isDefEq.respectTransparency";
    RESPECT_TRANSPARENCY_TYPES = "backward.isDefEq.respectTransparency.types";
    RESPECT_TRANSPARENCY_INST = "backward.isDefEq.respectTransparency.instanceSearchTypes";
    IMPLICIT_BUMP = "backward.isDefEq.implicitBump";
    REDUCIBLE_CLASS_FIELD = "backward.whnf.reducibleClassField";
    LAZY_PROJ_DELTA = "backward.isDefEq.lazyProjDelta";
    LAZY_WHNF_CORE = "backward.isDefEq.lazyWhnfCore";
    SMART_UNFOLDING = "smartUnfolding";
    THROW_ON_STUCK = "backward.isDefEq.throwOnStuckAfterApp";
}
/// The default of `maxHeartbeats` (`register_builtin_option maxHeartbeats : Nat := 200000`).
const MAX_HEARTBEATS_DEFAULT: u64 = 200000;

/// `Core.getMaxHeartbeats opts`: `maxHeartbeats` thousands of heartbeats.
#[lean_obj::lean_export("Lean.Core.getMaxHeartbeats", boxed)]
pub fn get_max_heartbeats(opts: &Options) -> Nat {
    let n = match options::find_q(opts, MAX_HEARTBEATS.get())
        .get()
        .map(|v| v.view())
    {
        Some(DataValueView::OfNat { v }) => v.clone(),
        _ => Nat::from_u64(MAX_HEARTBEATS_DEFAULT),
    };
    n.mul(&Nat::small(1000))
}
/// `getDiag opts`: the `diagnostics` option.
#[lean_obj::lean_export("Lean.getDiag", boxed)]
pub fn get_diag(opts: &Options) -> bool {
    options::get_bool(opts, DIAGNOSTICS.get(), false)
}
/// `OptionFlags.ofOptions opts`: the definitional-equality flags and `diagnostics`, as bits.
#[lean_obj::lean_export("Lean.OptionFlags.ofOptions", boxed)]
pub fn option_flags_of_options(opts: &Options) -> u16 {
    // `((opts.find? n).bind KVMap.Value.ofDataValue?).getD d` at `Bool`.
    let get_b = |n: &'static LeanLazy<Name>, d: bool| match options::find_q(opts, n.get())
        .get()
        .map(|v| v.view())
    {
        Some(DataValueView::OfBool { v }) => v,
        _ => d,
    };
    let flag = |b: bool, mask: u16| if b { mask } else { 0 };
    flag(get_b(&RESPECT_TRANSPARENCY, true), 0x001)
        | flag(get_b(&RESPECT_TRANSPARENCY_TYPES, true), 0x002)
        | flag(get_b(&RESPECT_TRANSPARENCY_INST, true), 0x004)
        | flag(get_b(&IMPLICIT_BUMP, true), 0x008)
        | flag(get_b(&REDUCIBLE_CLASS_FIELD, true), 0x010)
        | flag(get_b(&LAZY_PROJ_DELTA, true), 0x020)
        | flag(get_b(&LAZY_WHNF_CORE, true), 0x040)
        | flag(get_b(&SMART_UNFOLDING, true), 0x080)
        | flag(get_b(&THROW_ON_STUCK, false), 0x100)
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

/// `OptionFlags.flag b mask` (private): `mask` when `b`.
#[lean_obj::lean_export("_private.Lean.CoreM.0.Lean.OptionFlags.flag", boxed)]
pub fn option_flags_flag(b: bool, mask: u16) -> u16 {
    if b { mask } else { 0 }
}
/// `OptionFlags.respectTransparency f`.
#[lean_obj::lean_export("Lean.OptionFlags.respectTransparency", boxed)]
pub fn option_flags_respect_transparency(f: u16) -> bool {
    f & 0x001 != 0
}
/// `OptionFlags.respectTransparencyTypes f`.
#[lean_obj::lean_export("Lean.OptionFlags.respectTransparencyTypes", boxed)]
pub fn option_flags_respect_transparency_types(f: u16) -> bool {
    f & 0x002 != 0
}
/// `OptionFlags.respectTransparencyInstanceSearchTypes f`.
#[lean_obj::lean_export("Lean.OptionFlags.respectTransparencyInstanceSearchTypes", boxed)]
pub fn option_flags_respect_transparency_instance_search_types(f: u16) -> bool {
    f & 0x004 != 0
}
/// `OptionFlags.implicitBump f`.
#[lean_obj::lean_export("Lean.OptionFlags.implicitBump", boxed)]
pub fn option_flags_implicit_bump(f: u16) -> bool {
    f & 0x008 != 0
}
/// `OptionFlags.reducibleClassField f`.
#[lean_obj::lean_export("Lean.OptionFlags.reducibleClassField", boxed)]
pub fn option_flags_reducible_class_field(f: u16) -> bool {
    f & 0x010 != 0
}
/// `OptionFlags.lazyProjDelta f`.
#[lean_obj::lean_export("Lean.OptionFlags.lazyProjDelta", boxed)]
pub fn option_flags_lazy_proj_delta(f: u16) -> bool {
    f & 0x020 != 0
}
/// `OptionFlags.lazyWhnfCore f`.
#[lean_obj::lean_export("Lean.OptionFlags.lazyWhnfCore", boxed)]
pub fn option_flags_lazy_whnf_core(f: u16) -> bool {
    f & 0x040 != 0
}
/// `OptionFlags.smartUnfolding f`.
#[lean_obj::lean_export("Lean.OptionFlags.smartUnfolding", boxed)]
pub fn option_flags_smart_unfolding(f: u16) -> bool {
    f & 0x080 != 0
}
/// `OptionFlags.throwOnStuckAfterApp f`.
#[lean_obj::lean_export("Lean.OptionFlags.throwOnStuckAfterApp", boxed)]
pub fn option_flags_throw_on_stuck_after_app(f: u16) -> bool {
    f & 0x100 != 0
}
/// `OptionFlags.diag f`.
#[lean_obj::lean_export("Lean.OptionFlags.diag", boxed)]
pub fn option_flags_diag(f: u16) -> bool {
    f & 0x200 != 0
}
