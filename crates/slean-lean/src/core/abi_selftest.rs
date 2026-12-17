//! Exported entry points that let a Lean test file reach the generated glue (crates/slean-core/
//! tests/abi, `cargo xtask abi-selftest`). Each is the compiled symbol of an `@[extern]` declaration
//! of `namespace SleanAbi` in that file, so the file can compare what the glue returns with what
//! the compiled Lean function returns: hand-written `import!`/`global!` items (spec 016 FR7, FR9),
//! export!'s native entries and hooks (FR13), an `import!` pap (FR21) and the startup check of
//! registrations (FR23).

// spec 016 FR7, FR9: the `import!` and `global!` items below, reached from the
// `@[extern]` declarations of tests/abi/skeleton.lean (`export!`'s `native` form makes their C
// entries).
lean_obj::export! {
    native fn l_SleanAbi_invalidExtMsg(u: lean_obj::Obj) -> lean_obj::LString = crate::core::abi_selftest::invalid_ext_msg;
    native fn l_SleanAbi_callsInferType(e: lean_types::lean::expr::Expr, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::Expr via lean_types::monad::MetaM<'_> = crate::core::abi_selftest::calls_infer_type boxed l_SleanAbi_callsInferType___boxed;
    native fn l_SleanAbi_callsIsProp(e: lean_types::lean::expr::Expr, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio bool via lean_types::monad::MetaM<'_> = crate::core::abi_selftest::calls_is_prop boxed l_SleanAbi_callsIsProp___boxed;
    native fn l_SleanAbi_callsHeadBeta(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr = crate::core::abi_selftest::calls_head_beta;
    native fn l_SleanAbi_callsNatMkInstAdd(u: lean_obj::Obj) -> lean_types::lean::expr::Expr = crate::core::abi_selftest::calls_nat_mk_inst_add;
}

lean_obj::import! {
    /// `Lean.Meta.inferType`.
    fn infer_type(m: &mut lean_types::monad::MetaM<'_>, a0: lean_types::lean::expr::Expr) -> core::result::Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> = "lean_infer_type"(a0, m..4 owned(0, 1, 2, 3));
    /// `Lean.Meta.isProp`.
    fn meta_is_prop(m: &mut lean_types::monad::MetaM<'_>, e0: lean_types::lean::expr::Expr) -> core::result::Result<bool, lean_types::lean::exception::Exception> = "l_Lean_Meta_isProp"(e0, m..4);
    /// `Lean.Expr.headBeta`.
    fn head_beta(e0: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr = "l_Lean_Expr_headBeta";
    /// `Lean.Expr.isProp`.
    fn expr_is_prop(a0: &lean_types::lean::expr::Expr) -> bool = "l_Lean_Expr_isProp";
    /// `Lean.Expr.hash`.
    fn hash_ex(a0: lean_types::lean::expr::Expr) -> u64 = "lean_expr_hash";
}

lean_obj::global! {
    /// `_private.Lean.Environment.0.Lean.EnvExtension.invalidExtMsg`.
    pub static INVALID_EXT_MSG: lean_obj::LString = "l___private_Lean_Environment_0__Lean_EnvExtension_invalidExtMsg";
    /// `Lean.Nat.mkInstAdd`.
    pub static NAT_MK_INST_ADD: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstAdd";
}

/// spec 016 FR7: `SleanAbi.invalidExtMsg : Unit → String`, the private string constant
/// `Lean.EnvExtension.invalidExtMsg` read through a `global!` item (its global
/// variable, never called).
pub fn invalid_ext_msg(_u: lean_obj::Obj) -> lean_obj::LString {
    INVALID_EXT_MSG.get().clone()
}

/// spec 016 FR9: `SleanAbi.callsInferType : Expr → MetaM Expr`, Lean's `inferType` called through
/// an `import!` item with lean-types' MetaM handle.
pub fn calls_infer_type(
    m: &mut lean_types::monad::MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    infer_type(m, e)
}

/// spec 016 FR9: `SleanAbi.callsIsProp : Expr → MetaM Bool`, `Lean.Meta.isProp` through an
/// `import!` item (an `EIO` result of a boxed scalar).
pub fn calls_is_prop(
    m: &mut lean_types::monad::MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> Result<bool, lean_types::lean::exception::Exception> {
    meta_is_prop(m, e)
}

/// spec 016 FR9: `SleanAbi.callsHeadBeta : Expr → Expr`, the pure `Lean.Expr.headBeta` through
/// an `import!` item.
pub fn calls_head_beta(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr {
    head_beta(e)
}

/// spec 016 FR7, FR9: `SleanAbi.callsNatMkInstAdd : Unit → Expr`, the constant `Lean.Nat.mkInstAdd`
/// read through a `global!` item (its global variable, never called).
pub fn calls_nat_mk_inst_add(_u: lean_obj::Obj) -> lean_types::lean::expr::Expr {
    NAT_MK_INST_ADD.get().clone()
}

// spec 016 FR13: C entries without an original (`export!`'s `native` form), called by the
// `@[extern]` declarations of tests/abi/skeleton.lean.
lean_obj::export! {
    native fn l_SleanAbi_nativeHeadBeta(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr = crate::core::abi_selftest::native_head_beta;
    native fn l_SleanAbi_nativeIsProp(e: &lean_types::lean::expr::Expr) -> bool = crate::core::abi_selftest::native_is_prop boxed l_SleanAbi_nativeIsProp___boxed;
    native fn l_SleanAbi_nativeInferType(e: lean_types::lean::expr::Expr, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio lean_types::lean::expr::Expr via lean_types::monad::MetaM<'_> = crate::core::abi_selftest::native_infer_type boxed l_SleanAbi_nativeInferType___boxed;
    native fn l_SleanAbi_nativeHash(e: &lean_types::lean::expr::Expr) -> u64 = crate::core::abi_selftest::native_hash boxed l_SleanAbi_nativeHash___boxed;
    native fn l_SleanAbi_nativeHashM(e: lean_types::lean::expr::Expr, s0: slot, s1: slot, s2: slot, s3: slot, w: void) -> eio u64 via lean_types::monad::MetaM<'_> = crate::core::abi_selftest::native_hash_m boxed l_SleanAbi_nativeHashM___boxed;
    native fn l_SleanAbi_nativeHalf(x: f64) -> f64 = crate::core::abi_selftest::native_half boxed l_SleanAbi_nativeHalf___boxed;
    native fn slean_abi_hook_original(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr = crate::core::abi_selftest::hook_original;
    hook fn l_SleanAbi_hookHeadBeta(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr = crate::core::abi_selftest::hook_head_beta original slean_abi_hook_original module "SleanAbi.Hook";
    hook fn l_SleanAbi_hookHeadBetaB(e: &lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr = crate::core::abi_selftest::hook_head_beta_b original slean_abi_hook_original owned module "SleanAbi.Hook" boxed l_SleanAbi_hookHeadBetaB___boxed;
    native fn l_SleanAbi_papNameAppend(n: lean_types::init::prelude::Name) -> lean_obj::closure::Closure = crate::core::abi_selftest::pap_name_append;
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

/// `SleanAbi.hookHeadBetaB`'s Rust side: a hook whose entry borrows its argument while its
/// original (an `@[export]` function) takes it owned.
pub fn hook_head_beta_b(e: &lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr {
    head_beta(e.clone())
}

/// The original of the selftest's hook (a lean-patch would export Lean's body under this name):
/// `Expr.headBeta`.
pub fn hook_original(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr {
    head_beta(e)
}

/// `SleanAbi.hookHeadBeta`'s Rust side: `Expr.headBeta`, run when module `SleanAbi.Hook` is on.
pub fn hook_head_beta(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr {
    head_beta(e)
}

/// `SleanAbi.nativeHash`: `Expr.hash`, a UInt64 result (boxed by the boxed form).
pub fn native_hash(e: &lean_types::lean::expr::Expr) -> u64 {
    hash_ex(e.clone())
}

/// `SleanAbi.nativeHashM`: `Expr.hash` in MetaM, a UInt64 inside the `EST.Out`.
pub fn native_hash_m(
    _m: &mut lean_types::monad::MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> Result<u64, lean_types::lean::exception::Exception> {
    Ok(hash_ex(e))
}

/// `SleanAbi.nativeHalf`: a Float argument and result (boxed by the boxed form).
pub fn native_half(x: f64) -> f64 {
    x / 2.0
}

/// `SleanAbi.nativeInferType`: `Lean.Meta.inferType` (through an `import!` item) on the handle a
/// native entry builds over the trailing arguments.
pub fn native_infer_type(
    m: &mut lean_types::monad::MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> Result<lean_types::lean::expr::Expr, lean_types::lean::exception::Exception> {
    infer_type(m, e)
}

/// `SleanAbi.nativeHeadBeta`: `Lean.Expr.headBeta` (through an `import!` item).
pub fn native_head_beta(e: lean_types::lean::expr::Expr) -> lean_types::lean::expr::Expr {
    head_beta(e)
}

/// `SleanAbi.nativeIsProp`: `Lean.Expr.isProp` (through an `import!` item), on a borrowed argument.
pub fn native_is_prop(e: &lean_types::lean::expr::Expr) -> bool {
    expr_is_prop(e)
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
        l_SleanAbi_callsNatMkInstAdd as *const (),
        l_SleanAbi_callsInferType as *const (),
        l_SleanAbi_callsInferType___boxed as *const (),
        l_SleanAbi_callsIsProp as *const (),
        l_SleanAbi_callsIsProp___boxed as *const (),
        l_SleanAbi_callsHeadBeta as *const (),
        l_SleanAbi_invalidExtMsg as *const (),
    ]
}
