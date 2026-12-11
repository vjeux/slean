//! Exported entry points that let a Lean test file reach the generated forwarders
//! (crates/lean-abi/tests/lean, `cargo xtask abi-selftest`). Each is the compiled symbol of an
//! `@[extern]` declaration of `namespace SleanAbi` in that file and calls one forwarder, so the
//! file can compare what the forwarder returns with what the compiled Lean function returns.

use crate::init::system::st::ESTOut;
use crate::lean::exception::Exception;
use crate::lean::{core_m, expr::Expr, meta};
use crate::monad::{CoreM, MetaM, StateRef};
use crate::{Boxed, Handle, Obj, lean_object};
use core::mem::ManuallyDrop;

/// The arguments an `@[extern]` `CoreM` function receives after its own: borrowed (the compiler
/// marks a monad's contexts and state cells `@&` in an extern's signature too).
struct Core {
    ctx: ManuallyDrop<core_m::Context>,
    st: ManuallyDrop<StateRef<core_m::State>>,
}

impl Core {
    unsafe fn new(ctx: *mut lean_object, st: *mut lean_object) -> Core {
        unsafe {
            Core {
                ctx: borrowed(ctx),
                st: borrowed(st),
            }
        }
    }
    fn m(&self) -> CoreM<'_> {
        CoreM {
            ctx: &self.ctx,
            st: &self.st,
        }
    }
}

/// The arguments an `@[extern]` `MetaM` function receives after its own (borrowed).
struct Meta {
    ctx: ManuallyDrop<meta::basic::Context>,
    st: ManuallyDrop<StateRef<meta::basic::State>>,
    core: Core,
}

impl Meta {
    unsafe fn new(
        ctx: *mut lean_object,
        st: *mut lean_object,
        core_ctx: *mut lean_object,
        core_st: *mut lean_object,
    ) -> Meta {
        unsafe {
            Meta {
                ctx: borrowed(ctx),
                st: borrowed(st),
                core: Core::new(core_ctx, core_st),
            }
        }
    }
    fn m(&self) -> MetaM<'_> {
        MetaM {
            ctx: &self.ctx,
            st: &self.st,
            core: self.core.m(),
        }
    }
}

/// `r` as the `EST.Out` an `EIO` function returns.
fn out<T: Handle>(r: Result<T, Exception>) -> *mut lean_object {
    match r {
        Ok(v) => ESTOut::<Exception, Obj, T>::ok(v).into_raw(),
        Err(e) => ESTOut::<Exception, Obj, T>::error(e).into_raw(),
    }
}

/// An argument the extern declaration borrows (`@&`).
unsafe fn borrowed<T: Handle>(p: *mut lean_object) -> ManuallyDrop<T> {
    ManuallyDrop::new(unsafe { T::from_raw(p) })
}

/// `SleanAbi.getLevel : Expr → MetaM Level` (`Lean.Meta.getLevel`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_getLevel(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
) -> *mut lean_object {
    let (h, e) = unsafe { (Meta::new(ctx, st, core_ctx, core_st), Expr::from_raw(e)) };
    out(meta::infer_type::get_level(h.m(), e))
}

/// `SleanAbi.isProp : Expr → MetaM Bool` (`Lean.Meta.isProp`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_isProp(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
) -> *mut lean_object {
    let (h, e) = unsafe { (Meta::new(ctx, st, core_ctx, core_st), Expr::from_raw(e)) };
    out(meta::infer_type::is_prop(h.m(), e).map(Boxed::new))
}

/// `SleanAbi.isType : Expr → MetaM Bool` (`Lean.Meta.isType`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_isType(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
) -> *mut lean_object {
    let (h, e) = unsafe { (Meta::new(ctx, st, core_ctx, core_st), Expr::from_raw(e)) };
    out(meta::infer_type::is_type(h.m(), e).map(Boxed::new))
}

/// `SleanAbi.typeFormerTypeLevel : Expr → MetaM (Option Level)`
/// (`Lean.Meta.typeFormerTypeLevel`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_typeFormerTypeLevel(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
) -> *mut lean_object {
    let (h, e) = unsafe { (Meta::new(ctx, st, core_ctx, core_st), Expr::from_raw(e)) };
    out(meta::infer_type::type_former_type_level(h.m(), e))
}

/// `SleanAbi.instantiateTypeLevelParams : ConstantVal → List Level → CoreM Expr`
/// (`Lean.Core.instantiateTypeLevelParams`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_instantiateTypeLevelParams(
    c: *mut lean_object,
    us: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
) -> *mut lean_object {
    let (h, c, us) = unsafe {
        (
            Core::new(core_ctx, core_st),
            Handle::from_raw(c),
            Handle::from_raw(us),
        )
    };
    out(core_m::instantiate_type_level_params(h.m(), c, us))
}

/// `SleanAbi.getMaxHeartbeats : @& Options → Nat` (`Lean.Core.getMaxHeartbeats`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_getMaxHeartbeats(opts: *mut lean_object) -> *mut lean_object {
    let opts = unsafe { borrowed(opts) };
    core_m::get_max_heartbeats(&opts).into_raw()
}

/// `SleanAbi.typeFormerTypeLevelQuick : @& Expr → Option Level`
/// (`Lean.Meta.typeFormerTypeLevelQuick`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_typeFormerTypeLevelQuick(
    e: *mut lean_object,
) -> *mut lean_object {
    let e = unsafe { borrowed(e) };
    meta::infer_type::type_former_type_level_quick(&e).into_raw()
}

/// `SleanAbi.ofOptions : @& Options → OptionFlags` (`Lean.OptionFlags.ofOptions`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_ofOptions(opts: *mut lean_object) -> u16 {
    let opts = unsafe { borrowed(opts) };
    core_m::of_options(&opts)
}

/// `SleanAbi.smartUnfolding : OptionFlags → Bool` (`Lean.OptionFlags.smartUnfolding`).
#[unsafe(no_mangle)]
pub extern "C" fn l_SleanAbi_smartUnfolding(f: u16) -> u8 {
    core_m::smart_unfolding(f) as u8
}

/// `SleanAbi.isMaxHeartbeat : Exception → Bool` (`Lean.Exception.isMaxHeartbeat`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_isMaxHeartbeat(ex: *mut lean_object) -> u8 {
    core_m::is_max_heartbeat(unsafe { Handle::from_raw(ex) }) as u8
}

// The boxed forms (`<symbol>___boxed`) the interpreter calls, as Lean's `_boxed` wrappers do:
// every argument owned (the ones the unboxed form borrows are released after the call), scalars
// boxed. Compiled code would generate them; the test file is interpreted.

fn release(p: *mut lean_object) {
    drop(unsafe { Obj::from_raw(p) });
}

/// Releases the monad arguments the unboxed form borrowed.
fn release_all(ps: &[*mut lean_object]) {
    ps.iter().for_each(|p| release(*p));
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_getLevel___boxed(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe { l_SleanAbi_getLevel(e, ctx, st, core_ctx, core_st) };
    release_all(&[ctx, st, core_ctx, core_st]);
    r
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_isProp___boxed(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe { l_SleanAbi_isProp(e, ctx, st, core_ctx, core_st) };
    release_all(&[ctx, st, core_ctx, core_st]);
    r
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_isType___boxed(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe { l_SleanAbi_isType(e, ctx, st, core_ctx, core_st) };
    release_all(&[ctx, st, core_ctx, core_st]);
    r
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_typeFormerTypeLevel___boxed(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe { l_SleanAbi_typeFormerTypeLevel(e, ctx, st, core_ctx, core_st) };
    release_all(&[ctx, st, core_ctx, core_st]);
    r
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_instantiateTypeLevelParams___boxed(
    c: *mut lean_object,
    us: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe { l_SleanAbi_instantiateTypeLevelParams(c, us, core_ctx, core_st) };
    release_all(&[core_ctx, core_st]);
    r
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_getMaxHeartbeats___boxed(
    opts: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe { l_SleanAbi_getMaxHeartbeats(opts) };
    release(opts);
    r
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_typeFormerTypeLevelQuick___boxed(
    e: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe { l_SleanAbi_typeFormerTypeLevelQuick(e) };
    release(e);
    r
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_ofOptions___boxed(opts: *mut lean_object) -> *mut lean_object {
    let r = unsafe { l_SleanAbi_ofOptions(opts) };
    release(opts);
    Boxed::new(r).into_raw()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_smartUnfolding___boxed(
    f: *mut lean_object,
) -> *mut lean_object {
    let f = unsafe { Boxed::<u16>::from_raw(f) }.get();
    Boxed::new(l_SleanAbi_smartUnfolding(f) != 0).into_raw()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_isMaxHeartbeat___boxed(
    ex: *mut lean_object,
) -> *mut lean_object {
    Boxed::new(unsafe { l_SleanAbi_isMaxHeartbeat(ex) } != 0).into_raw()
}

/// spec 016 FR7: `SleanAbi.invalidExtMsg : Unit → String`, the private string constant
/// `Lean.EnvExtension.invalidExtMsg` read through its skeleton function (its global variable).
/// Before the fix, the skeleton called the variable as a function.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_invalidExtMsg(_unit: *mut lean_object) -> *mut lean_object {
    crate::lean::environment::invalid_ext_msg().into_raw()
}

/// spec 016 FR7: `SleanAbi.defaultOptionFlags : Unit → OptionFlags`, the scalar constant
/// `Lean.instInhabitedOptionFlags` read through its skeleton function.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_defaultOptionFlags(_unit: *mut lean_object) -> u16 {
    core_m::inst_inhabited_option_flags()
}

#[unsafe(no_mangle)]
pub extern "C" fn l_SleanAbi_defaultOptionFlags___boxed(
    _unit: *mut lean_object,
) -> *mut lean_object {
    Boxed::new(core_m::inst_inhabited_option_flags()).into_raw()
}

/// spec 016 FR9: `SleanAbi.callsInferType : Expr → MetaM Expr`, Lean's `inferType` called through
/// lean-calls' generated `import!` with lean-types' MetaM handle (built from the four trailing
/// arguments, as export! will).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_callsInferType(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
) -> *mut lean_object {
    let slots = [ctx, st, core_ctx, core_st];
    let (mut m, e) = unsafe {
        (
            <lean_types::monad::MetaM<'_> as lean_obj::monad::FromArgs>::from_args(&slots),
            lean_obj::ffi::from_raw::<lean_types::lean::expr::Expr>(e),
        )
    };
    let r = lean_calls::lean::meta::basic::infer_type(&mut m, e);
    lean_obj::ffi::into_raw(lean_obj::closure::est_out(
        r.map(lean_obj::Value::into_obj)
            .map_err(lean_obj::Value::into_obj),
    ))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_callsInferType___boxed(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe { l_SleanAbi_callsInferType(e, ctx, st, core_ctx, core_st) };
    release_all(&[ctx, st, core_ctx, core_st]);
    r
}

/// spec 016 FR9: `SleanAbi.callsIsProp : Expr → MetaM Bool`, `Lean.Meta.isProp` through lean-calls
/// (an `EIO` result of a boxed scalar).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_callsIsProp(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
) -> *mut lean_object {
    let slots = [ctx, st, core_ctx, core_st];
    let (mut m, e) = unsafe {
        (
            <lean_types::monad::MetaM<'_> as lean_obj::monad::FromArgs>::from_args(&slots),
            lean_obj::ffi::from_raw::<lean_types::lean::expr::Expr>(e),
        )
    };
    let r = lean_calls::lean::meta::infer_type::is_prop(&mut m, e);
    lean_obj::ffi::into_raw(lean_obj::closure::est_out(
        r.map(|b| lean_obj::Obj::boxed(b as usize))
            .map_err(lean_obj::Value::into_obj),
    ))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_callsIsProp___boxed(
    e: *mut lean_object,
    ctx: *mut lean_object,
    st: *mut lean_object,
    core_ctx: *mut lean_object,
    core_st: *mut lean_object,
    _world: *mut lean_object,
) -> *mut lean_object {
    let r = unsafe { l_SleanAbi_callsIsProp(e, ctx, st, core_ctx, core_st) };
    release_all(&[ctx, st, core_ctx, core_st]);
    r
}

/// spec 016 FR9: `SleanAbi.callsHeadBeta : Expr → Expr`, the pure `Lean.Expr.headBeta` through
/// lean-calls.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanAbi_callsHeadBeta(e: *mut lean_object) -> *mut lean_object {
    let e = unsafe { lean_obj::ffi::from_raw::<lean_types::lean::expr::Expr>(e) };
    lean_obj::ffi::into_raw(lean_calls::lean::expr::head_beta(e))
}

/// spec 016 FR7, FR9: `SleanAbi.callsNatMkInstAdd : Unit → Expr`, the constant `Lean.Nat.mkInstAdd`
/// read through lean-calls' generated `global!` (its global variable, never called).
#[unsafe(no_mangle)]
pub extern "C" fn l_SleanAbi_callsNatMkInstAdd(_unit: *mut lean_object) -> *mut lean_object {
    lean_obj::ffi::into_raw(lean_calls::lean::expr::NAT_MK_INST_ADD.get().clone())
}

// spec 016 FR13: C entries without an original (`export!`'s `native` form), called by the
// `@[extern]` declarations of tests/lean/skeleton.lean.
lean_obj::export! {
    native fn l_SleanAbi_nativeHeadBeta(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr = crate::selftest::native_head_beta;
    native fn l_SleanAbi_nativeIsProp(e: &lean_types::lean::expr::Expr) -> bool = crate::selftest::native_is_prop boxed l_SleanAbi_nativeIsProp___boxed;
    native fn l_SleanAbi_nativeInferType(e: lean_types::lean::expr::Expr, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::Expr via lean_types::monad::MetaM<'_> = crate::selftest::native_infer_type boxed l_SleanAbi_nativeInferType___boxed;
    native fn l_SleanAbi_nativeHash(e: &lean_types::lean::expr::Expr) -> u64 = crate::selftest::native_hash boxed l_SleanAbi_nativeHash___boxed;
    native fn l_SleanAbi_nativeHashM(e: lean_types::lean::expr::Expr, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio u64 via lean_types::monad::MetaM<'_> = crate::selftest::native_hash_m boxed l_SleanAbi_nativeHashM___boxed;
    native fn l_SleanAbi_nativeHalf(x: f64) -> f64 = crate::selftest::native_half boxed l_SleanAbi_nativeHalf___boxed;
    native fn slean_abi_hook_original(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr = crate::selftest::hook_original;
    hook fn l_SleanAbi_hookHeadBeta(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr = crate::selftest::hook_head_beta original slean_abi_hook_original module "SleanAbi.Hook";
    hook fn l_SleanAbi_hookHeadBetaB(e: &lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr = crate::selftest::hook_head_beta_b original slean_abi_hook_original owned module "SleanAbi.Hook" boxed l_SleanAbi_hookHeadBetaB___boxed;
    native fn l_SleanAbi_papNameAppend(n: lean_types::init::prelude::Name) -> lean_obj::closure::Closure = crate::selftest::pap_name_append;
    native fn l_SleanAbi_registrations(u: lean_obj::Obj) -> lean_obj::LString = crate::selftest::registrations;
}

lean_obj::import! {
    /// `Name.append n`: the closure of a partial application (spec 016 FR21).
    pub pap fn name_append_pap(n: lean_types::init::prelude::Name) -> lean_obj::closure::Closure = "l_Lean_Name_append" / 2;
}

/// `SleanAbi.papNameAppend n`: Lean's `Name.append n`, a closure built in Rust over the compiled
/// function, which Lean applies.
pub fn pap_name_append(n: lean_types::init::prelude::Name) -> lean_obj::closure::Closure {
    name_append_pap(n)
}

/// `SleanAbi.registrations ()`: the startup check of registrations (spec 016 FR23), run after
/// every initializer; its report starts with `registrations ok` or `registrations FAILED`.
pub fn registrations(_u: lean_obj::Obj) -> lean_obj::LString {
    match slean_leanobj::port::check_registrations() {
        Ok(r) | Err(r) => lean_obj::LString::new(&r),
    }
}

/// `SleanAbi.hookHeadBetaB`'s Rust side: a hook whose entry borrows its argument while its
/// original (an `@[export]` function) takes it owned.
pub fn hook_head_beta_b(e: &lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr {
    lean_calls::lean::expr::head_beta(e.clone())
}

/// The original of the selftest's hook (a lean-patch would export Lean's body under this name):
/// `Expr.headBeta`.
pub fn hook_original(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr {
    lean_calls::lean::expr::head_beta(e)
}

/// `SleanAbi.hookHeadBeta`'s Rust side: `Expr.headBeta`, run when module `SleanAbi.Hook` is on.
pub fn hook_head_beta(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr {
    lean_calls::lean::expr::head_beta(e)
}

/// `SleanAbi.nativeHash`: `Expr.hash`, a UInt64 result (boxed by the boxed form).
pub fn native_hash(e: &lean_types::lean::expr::Expr) -> u64 {
    lean_calls::lean::expr::hash_ex(e.clone())
}

/// `SleanAbi.nativeHashM`: `Expr.hash` in MetaM, a UInt64 inside the `EST.Out`.
pub fn native_hash_m(
    _m: &mut lean_types::monad::MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> Result<u64, lean_types::lean::exception::Exception> {
    Ok(lean_calls::lean::expr::hash_ex(e))
}

/// `SleanAbi.nativeHalf`: a Float argument and result (boxed by the boxed form).
pub fn native_half(x: f64) -> f64 {
    x / 2.0
}

/// `SleanAbi.nativeInferType`: `Lean.Meta.inferType` (through lean-calls) on the handle a
/// native entry builds over the trailing arguments.
pub fn native_infer_type(
    m: &mut lean_types::monad::MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    lean_calls::lean::meta::basic::infer_type(m, e)
}

/// `SleanAbi.nativeHeadBeta`: `Lean.Expr.headBeta` (through lean-calls).
pub fn native_head_beta(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr {
    lean_calls::lean::expr::head_beta(e)
}

/// `SleanAbi.nativeIsProp`: `Lean.Expr.isProp` (through lean-calls), on a borrowed argument.
pub fn native_is_prop(e: &lean_types::lean::expr::Expr) -> bool {
    lean_calls::lean::expr::is_prop(e)
}

/// The entry points, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_SleanAbi_nativeHeadBeta as *const (),
        l_SleanAbi_nativeIsProp as *const (),
        l_SleanAbi_nativeIsProp___boxed as *const (),
        l_SleanAbi_nativeInferType as *const (),
        l_SleanAbi_nativeInferType___boxed as *const (),
        l_SleanAbi_nativeHash as *const (),
        l_SleanAbi_nativeHash___boxed as *const (),
        l_SleanAbi_nativeHashM as *const (),
        l_SleanAbi_nativeHashM___boxed as *const (),
        l_SleanAbi_nativeHalf as *const (),
        l_SleanAbi_nativeHalf___boxed as *const (),
        slean_abi_hook_original as *const (),
        l_SleanAbi_hookHeadBeta as *const (),
        l_SleanAbi_hookHeadBetaB as *const (),
        l_SleanAbi_hookHeadBetaB___boxed as *const (),
        l_SleanAbi_papNameAppend as *const (),
        l_SleanAbi_registrations as *const (),
        l_SleanAbi_callsNatMkInstAdd as *const (),
        l_SleanAbi_callsInferType as *const (),
        l_SleanAbi_callsInferType___boxed as *const (),
        l_SleanAbi_callsIsProp as *const (),
        l_SleanAbi_callsIsProp___boxed as *const (),
        l_SleanAbi_callsHeadBeta as *const (),
        l_SleanAbi_invalidExtMsg as *const (),
        l_SleanAbi_defaultOptionFlags as *const (),
        l_SleanAbi_defaultOptionFlags___boxed as *const (),
        l_SleanAbi_getLevel as *const (),
        l_SleanAbi_isProp as *const (),
        l_SleanAbi_isType as *const (),
        l_SleanAbi_typeFormerTypeLevel as *const (),
        l_SleanAbi_instantiateTypeLevelParams as *const (),
        l_SleanAbi_getMaxHeartbeats as *const (),
        l_SleanAbi_typeFormerTypeLevelQuick as *const (),
        l_SleanAbi_ofOptions as *const (),
        l_SleanAbi_smartUnfolding as *const (),
        l_SleanAbi_isMaxHeartbeat as *const (),
        l_SleanAbi_getLevel___boxed as *const (),
        l_SleanAbi_isProp___boxed as *const (),
        l_SleanAbi_isType___boxed as *const (),
        l_SleanAbi_typeFormerTypeLevel___boxed as *const (),
        l_SleanAbi_instantiateTypeLevelParams___boxed as *const (),
        l_SleanAbi_getMaxHeartbeats___boxed as *const (),
        l_SleanAbi_typeFormerTypeLevelQuick___boxed as *const (),
        l_SleanAbi_ofOptions___boxed as *const (),
        l_SleanAbi_smartUnfolding___boxed as *const (),
        l_SleanAbi_isMaxHeartbeat___boxed as *const (),
    ]
}
