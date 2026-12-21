//! Port of Lake's `Lake.DSL.Attributes` (`src/lake/Lake/DSL/Attributes.lean`): its startup code,
//! the deprecated `@[test_runner]` attribute, which warns and forwards to `@[test_driver]`. Lake
//! code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;

// `Lake.testDriverAttr` (`Lake.DSL.AttributesCore`'s, set before this module's startup).
lean_obj::global! {
    pub static TEST_DRIVER_ATTR: Obj = "l_Lake_testDriverAttr";
}

lean_obj::import! {
    /// The `add` lambda over `testDriverAttr.attr.add`: the deprecation warning at the syntax,
    /// then `add decl stx attrKind`.
    pap fn test_runner_add(add: Obj) -> lean_obj::closure::Closure = "l___private_Lake_DSL_Attributes_0__Lake_initFn___lam__1_00___x40_Lake_DSL_Attributes_945171751____hygCtx___hyg_2____boxed" / 7;
    /// The `erase` lambda over `testDriverAttr.attr.erase`.
    pap fn test_runner_erase(erase: Obj) -> lean_obj::closure::Closure = "l___private_Lake_DSL_Attributes_0__Lake_initFn___lam__2_00___x40_Lake_DSL_Attributes_945171751____hygCtx___hyg_2____boxed" / 5;
}

/// Field `i` of a constructor object.
fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor object").field(i)
}

/// `Lake.initFn._@.Lake.DSL.Attributes._hyg.2` (`builtin_initialize registerBuiltinAttribute
/// { ref := decl_name%, name := `test_runner, … }`): the attribute `test_runner`, with
/// `testDriverAttr`'s description and application time, whose `add` logs "@[test_runner] has been
/// deprecated, use @[test_driver] instead" and then adds `@[test_driver]`, and whose `erase` erases
/// it. Its `ref` is the initFn's own name.
#[lean_obj::lean_export(
    "_private.Lake.DSL.Attributes.0.Lake.initFn._@.Lake.DSL.Attributes.945171751._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_test_runner() -> Result<Obj, IoError> {
    let test_driver = TEST_DRIVER_ATTR.get();
    let attr = field(test_driver, 0);
    let core = attr.ctor().expect("an AttributeImpl").field(0);
    let add = field(attr, 1).clone();
    let erase = field(attr, 2).clone();
    let descr = field(core, 2).clone();
    let application_time = core.ctor().expect("an AttributeImplCore").u8(0);
    let r = slean_lean::core::rt::names::hygienic_private_name(
        &["Lake", "DSL", "Attributes"],
        &["Lake", "initFn"],
        945171751,
        2,
    );
    let name = crate::dsl::quote::name("test_runner");
    let core = Obj::new_ctor(0, [r.into_obj(), name.into_obj(), descr], 1)
        .u8(0, application_time)
        .finish();
    let impl_ = Obj::new_ctor(
        0,
        [
            core,
            test_runner_add(add).into_obj(),
            test_runner_erase(erase).into_obj(),
            slean_lean::env::attributes::default_forwarded_attrs(),
        ],
        0,
    )
    .finish();
    // The attribute table keeps it for the process: shared, as the original's persistent terms.
    let impl_ = lean_obj::Shared::new(impl_).into_inner();
    slean_lean::env::attributes::register_builtin_attribute(
        lean_types::lean::attributes::AttributeImpl::from_obj(impl_),
    )
}

/// `initFn._lam_0` (`test_runner`'s default `forwardedAttrs`): `fun _ => #[]`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.Attributes.0.Lake.initFn._lam_0._@.Lake.DSL.Attributes.945171751._hygCtx._hyg.2",
    boxed
)]
pub fn test_runner_fwd_lam(_stx: &Obj) -> Obj {
    lean_obj::LArray::<Obj>::new().into_obj()
}

/// `initFn._lam_1 add decl stx attrKind` (`test_runner`'s `add`): "@[test_runner] has been
/// deprecated, use @[test_driver] instead" logged at the syntax, then
/// `testDriverAttr.attr.add decl stx attrKind`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.Attributes.0.Lake.initFn._lam_1._@.Lake.DSL.Attributes.945171751._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn test_runner_add_lam(
    m: &mut CoreM<'_>,
    add: Obj,
    decl: Obj,
    stx: Obj,
    attr_kind: u8,
) -> Result<Obj, Exception> {
    slean_lean::core::rt::log::log_warning_at(
        m,
        Syntax::cast_ref(&stx),
        slean_lean::core::rt::message::of_text(
            "@[test_runner] has been deprecated, use @[test_driver] instead",
        ),
    )?;
    Closure::cast_ref(&add)
        .call(m, vec![decl, stx, Obj::boxed(attr_kind as usize)])
        .map_err(Exception::from_obj)
}

/// `initFn._lam_2 erase decl` (`test_runner`'s `erase`): `testDriverAttr.attr.erase decl`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.Attributes.0.Lake.initFn._lam_2._@.Lake.DSL.Attributes.945171751._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn test_runner_erase_lam(m: &mut CoreM<'_>, erase: Obj, decl: Obj) -> Result<Obj, Exception> {
    Closure::cast_ref(&erase)
        .call(m, vec![decl])
        .map_err(Exception::from_obj)
}
