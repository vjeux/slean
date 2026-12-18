//! Port of Lean v4.34.1's `src/Lean/Linter/Deprecated.lean` (`builtin_initialize
//! deprecatedAttr : ParametricAttribute DeprecationEntry ← registerParametricAttribute { … }`).

use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value as _};

type IoResult<T> = Result<T, lean_types::init::system::io_error::Error>;

/// `builtin_initialize deprecatedAttr : ParametricAttribute DeprecationEntry ←
/// registerParametricAttribute { name := `deprecated, descr := "mark declaration as deprecated",
/// getParam := … }` (v4.34.1).
#[lean_obj::lean_export(
    "_private.Lean.Linter.Deprecated.0.Lean.Linter.initFn._@.Lean.Linter.Deprecated.2338762012._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_deprecated_attr() -> IoResult<Obj> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImplCore, AttributeImplCoreApi as _,
        ParametricAttributeImpl, ParametricAttributeImplApi as _,
    };
    let get_param = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(2, |c, args| {
        crate::elab::linter::deprecated_attr_lams::deprecated_get_param(
            c,
            args[0].clone(),
            args[1].clone(),
        )
        .map_err(lean_obj::Value::into_obj)
    });
    let after_set =
        Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(2, |_, _| Ok(Obj::boxed(0)));
    let filter_export = Closure::from_fn(3, |args| {
        let b = crate::env::environment::contains(
            lean_types::lean::environment::LeanEnvironment::from_obj(args[0].clone()),
            lean_types::init::prelude::Name::from_obj(args[1].clone()),
            false,
        );
        Obj::boxed(usize::from(b))
    });
    let core = AttributeImplCore::mk(
        name(&["Lean", "Linter", "deprecatedAttr"]),
        name(&["deprecated"]),
        LString::new("mark declaration as deprecated"),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let r#impl = ParametricAttributeImpl::<Obj>::mk(
        core,
        get_param.into_obj(),
        after_set.into_obj(),
        false,
        filter_export.into_obj(),
    );
    crate::env::attributes::register_parametric_attribute(r#impl).map(lean_obj::Value::into_obj)
}
