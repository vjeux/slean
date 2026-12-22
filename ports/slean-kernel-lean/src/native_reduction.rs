//! spec 014 FR43: the compiled code Lean v4.34.1's kernel runs for `Lean.reduceBool` and
//! `Lean.reduceNat` (v4.35.0 deleted this): the only part of this crate that is this Lean version's
//! own, with the import of [`crate::ffi`] its environment differs by. slean-kernel's side is
//! `nbe/native.rs`.

use crate::environment::Environment;
use lean_obj::{LString, Obj, Value as _};
use lean_types::init::prelude::Name;
use slean_kernel::{NativeError, NativeValue};

lean_obj::import! {
    fn lean_elab_environment_of_kernel_env(env: Obj) -> Obj = "lean_elab_environment_of_kernel_env";
}

lean_obj::import! {
    fn lean_eval_const(env: &Obj, opts: &Obj, c: &Obj) -> Obj = "lean_eval_const";
}

lean_obj::import! {
    fn lean_options_get_empty(u: Obj) -> Obj = "lean_options_get_empty";
}

/// The tag of a big number's object (`LeanMPZ`).
const MPZ_TAG: u8 = 250;

/// Lean's `ir::run_boxed_kernel(env, options(), c, 0, nullptr)` (src/library/ir_interpreter.cpp):
/// `c`'s value by the IR interpreter over the elaboration environment of the kernel environment
/// `env`, which `reduce_native` takes as a `Bool` (`nat` false: a scalar, `false` for 0) or a `Nat`
/// (a scalar or a big number), with Lean's message for any other value; the interpreter's error
/// refuses with its message.
pub(crate) fn eval(env: &Environment, c: &Name, nat: bool) -> Result<NativeValue, NativeError> {
    // spec 014 FR41: a speculative check's reads of its environment are compared with the real
    // environment's; the compiled code a native reduction runs is not such a read, so the real
    // check runs it.
    if crate::spec::recording() {
        crate::spec::poison();
        return Err(NativeError::Unavailable(
            "a native reduction in a speculative check".into(),
        ));
    }
    let elab = lean_elab_environment_of_kernel_env(env.obj().clone());
    // `options()`: `Options.empty`, by its export `lean_options_get_empty` (src/util/options.cpp).
    let opts = lean_options_get_empty(Obj::boxed(0));
    let r = lean_eval_const(&elab, &opts, c.obj());
    let Some(except) = r.ctor() else {
        return Err(NativeError::Refused(
            "lean_eval_const: not an `Except`".into(),
        ));
    };
    let v = except.field(0);
    if except.tag() == 0 {
        return Err(NativeError::Refused(
            LString::cast_ref(v).as_str().to_owned(),
        ));
    }
    let unexpected = |f: &str| {
        Err(NativeError::Refused(format!(
            "type checker failure, unexpected result value for '{f}'"
        )))
    };
    if !nat {
        return match v.unbox() {
            Some(b) => Ok(NativeValue::Bool(b != 0)),
            None => unexpected("Lean.reduceBool"),
        };
    }
    if v.unbox().is_none() && v.tag() != Some(MPZ_TAG) {
        return unexpected("Lean.reduceNat");
    }
    match big_of_nat(lean_obj::Nat::cast_ref(v)) {
        Some(n) => Ok(NativeValue::Nat(n)),
        None => unexpected("Lean.reduceNat"),
    }
}

/// The value of the `Nat` object `n`; `None` for an object that is no number.
pub fn big_of_nat(n: &lean_obj::Nat) -> Option<num_bigint::BigUint> {
    match n.as_obj().unbox() {
        Some(k) => Some(num_bigint::BigUint::from(k)),
        None => n.limbs().map(crate::nbe_bridge::big_of_limbs),
    }
}
