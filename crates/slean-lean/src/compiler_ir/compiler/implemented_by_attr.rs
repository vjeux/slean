//! Port of `Lean.Compiler.ImplementedByAttr` (`src/Lean/Compiler/ImplementedByAttr.lean`): the
//! `@[implemented_by]` queries and the attribute's registration (its `initFn`). The
//! monad-generic `Lean.setImplementedBy` stays Lean's.

use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Except, Name, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::ParametricAttribute;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;

/// `Lean.Compiler.getImplementedBy?`: `implementedByAttr.getParam? env declName`.
#[lean_obj::lean_export("Lean.Compiler.getImplementedBy?")]
pub fn get_implemented_by_q(env: LeanEnvironment, decl_name: Name) -> LOption<Name> {
    let attr = ParametricAttribute::<Obj>::cast_ref(
        crate::lean_globals::lean::compiler::implemented_by_attr::IMPLEMENTED_BY_ATTR
            .get()
            .as_obj(),
    );
    let r = crate::env::attributes::get_param_q(
        crate::compiler_ir::unused_inhabited(),
        attr,
        env,
        decl_name,
    );
    LOption::from_obj(r.into_obj())
}

/// `Lean.Compiler.setImplementedBy`: `implementedByAttr.setParam env declName impName`.
#[lean_obj::lean_export("Lean.Compiler.setImplementedBy")]
pub fn set_implemented_by(
    env: LeanEnvironment,
    decl_name: Name,
    imp_name: Name,
) -> Except<LString, LeanEnvironment> {
    crate::env::attributes::set_param(
        crate::compiler_ir::recast(
            crate::lean_globals::lean::compiler::implemented_by_attr::IMPLEMENTED_BY_ATTR
                .get()
                .clone(),
        ),
        env,
        decl_name,
        imp_name.into_obj(),
    )
}

crate::static_name! {
    IMPLEMENTED_BY = "implemented_by";
    LEAN_COMPILER_IMPLEMENTED_BY_ATTR = "Lean.Compiler.implementedByAttr";
}

// `builtin_initialize implementedByAttr : ParametricAttribute Name ←
// registerParametricAttribute {…}`: its `initFn`, the defaults spelled out (`ref := decl_name%`,
// `applicationTime := .afterTypeChecking`, `afterSet := fun _ _ _ => pure ()`,
// `preserveOrder := false`, `filterExport := fun env n _ => env.contains (skipRealize := false) n`).
// Its `@[builtin_doc]`: the doc string below and the declaration's ranges.
/// Instructs the compiler to use a different function as the implementation of a function. With the
/// exception of tactics that call native code such as `native_decide`, the kernel and type checking
/// are unaffected. When this attribute is used on a function, the function is not compiled and all
/// compiler-related attributes (e.g. `noncomputable`, `@[inline]`) are ignored. Calls to this
/// function are replaced by calls to its implementation.
///
/// The most common use cases of `@[implemented_by]` are to provide an efficient unsafe implementation
/// and to make an unsafe function accessible in safe code through an opaque function:
///
/// ```
/// unsafe def testEqImpl (as bs : Array Nat) : Bool :=
///   ptrEq as bs || as == bs
///
/// @[implemented_by testEqImpl]
/// def testEq (as bs : Array Nat) : Bool :=
///   as == bs
///
/// unsafe def printAddrImpl {α : Type u} (x : α) : IO Unit :=
///   IO.println s!"Address: {ptrAddrUnsafe x}"
///
/// @[implemented_by printAddrImpl]
/// opaque printAddr {α : Type u} (x : α) : IO Unit
/// ```
///
/// The provided implementation is not checked to be equivalent to the original definition. This makes
/// it possible to prove `False` with `native_decide` using incorrect implementations. For a safer
/// variant of this attribute that however doesn't work for unsafe implementations, see `@[csimp]`,
/// which requires a proof that the two functions are equal.
#[lean_obj::builtin_doc(
    decl = "Lean.Compiler.implementedByAttr",
    lean_src = "Lean/Compiler/ImplementedByAttr.lean:15",
    doc,
    range = "15:0-65:1",
    selection = "46:19-46:36"
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ImplementedByAttr.0.Lean.Compiler.initFn._@.Lean.Compiler.ImplementedByAttr.2873759278._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<ParametricAttribute<Name>, IoError> {
    // v4.37 renamed and rewrote this initFn (and renumbered its lambdas): ports-compat holds it
    // there, so Lean's compiled initFn registers the attribute and this port is never called.

    {
        use lean_types::lean::attributes::{
            AttributeApplicationTime, AttributeImplCore, AttributeImplCoreApi as _,
            ParametricAttributeImpl, ParametricAttributeImplApi as _,
        };
        let core = AttributeImplCore::mk(
            LEAN_COMPILER_IMPLEMENTED_BY_ATTR.get().clone(),
            IMPLEMENTED_BY.get().clone(),
            LString::new(
                "name of the Lean (probably unsafe) function that implements opaque constant",
            ),
            AttributeApplicationTime::AfterTypeChecking,
        );
        let r#impl = ParametricAttributeImpl::<lean_obj::Obj>::mk(
            core,
            init_fn_get_param().into_obj(),
            init_fn_after_set().into_obj(),
            false,
            init_fn_filter_export(0).into_obj(),
        );
        crate::env::attributes::register_parametric_attribute(crate::compiler_ir::shared(r#impl))
            .map(crate::compiler_ir::recast)
    }
}

/// `withoutExporting x` in `CoreM` (`withExporting (isExporting := false)`): the environment
/// updates are skipped when they would be no-ops.
pub(crate) fn without_exporting<T>(
    m: &mut CoreM<'_>,
    k: impl FnOnce(&mut CoreM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let env = CoreOps::env(m);
    let (is_module, old) = (
        crate::env::environment::header(&env).is_module(),
        env.is_exporting(),
    );
    if !is_module || !old {
        return k(m);
    }
    CoreOps::modify_env(m, |env| crate::env::environment::set_exporting(env, false));
    let r = k(m);
    CoreOps::modify_env(m, |env| crate::env::environment::set_exporting(env, old));
    r
}

/// `initFn`'s `getParam`: the implementation's name, which must have the declaration's universe
/// level parameters and type.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ImplementedByAttr.0.Lean.Compiler.initFn._lam_1._@.Lean.Compiler.ImplementedByAttr.2873759278._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_1(m: &mut CoreM<'_>, decl_name: Obj, stx: Obj) -> Result<Obj, Exception> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::{ListApi as _, OptionApi as _};
    let decl_name = Name::from_obj(decl_name);
    let decl = get_const_info(m, decl_name.clone())?;
    let fn_name_stx = crate::env::attributes::get_ident(m, Syntax::from_obj(stx))?;
    // IR is (currently) exported always, so access to private decls is fine here.
    let fn_name = without_exporting(m, |m| {
        let realize =
            lean_calls::lean::elab::info_tree::main::realize_global_const_no_overload_with_info; // lean-calls: slean-elab is above slean-compiler-ir
        let fn_name = realize(m, fn_name_stx, LOption::none())?;
        let fn_decl = get_const_val(m, fn_name.clone())?;
        let decl_val = crate::data::vocab::declaration::to_constant_val(&decl);
        let decl_level_params = decl_val.level_params().clone();
        let n_decl = decl_level_params.iter().count();
        let n_fn = fn_decl.level_params().iter().count();
        if n_decl != n_fn {
            let msg = crate::m!(
                "Invalid `implemented_by` argument `",
                fn_name.clone(),
                "`: `",
                fn_name.clone(),
                "` has ",
                n_fn.to_string(),
                " universe level parameter(s), but `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` has ",
                n_decl.to_string()
            );
            return crate::compiler_ir::throw_error(m, msg);
        }
        let decl_type = decl_val.r#type().clone();
        let us = lean_types::List::from_vec(
            decl_level_params
                .iter()
                .map(|p| crate::data::vocab::level::mk_level_param(p.clone()))
                .collect(),
        );
        let fn_type =
            crate::env::core_m_ops::instantiate_type_level_params(m, fn_decl.clone(), us)?;
        if !slean_leanobj::expr_eq::expr_eqv(&decl_type, &fn_type) {
            let msg = crate::m!(
                "Invalid `implemented_by` argument `",
                fn_name.clone(),
                "`: `",
                fn_name.clone(),
                "` has type",
                crate::data::vocab::message_format::indent_expr_port(fn_type),
                "\nbut `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` has type",
                crate::data::vocab::message_format::indent_expr_port(decl_type)
            );
            return crate::compiler_ir::throw_error(m, msg);
        }
        if decl_val.name() == fn_decl.name() {
            let msg = crate::m!(
                "Invalid `implemented_by` argument `",
                fn_name.clone(),
                "`: Definition cannot be implemented by itself"
            );
            return crate::compiler_ir::throw_error(m, msg);
        }
        Ok(fn_name)
    })?;
    Ok(fn_name.into_obj())
}

/// `initFn`'s `afterSet := fun _ _ _ => pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ImplementedByAttr.0.Lean.Compiler.initFn._lam_2._@.Lean.Compiler.ImplementedByAttr.2873759278._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_2(_m: &mut CoreM<'_>, _decl: &Obj, _param: &Obj) -> Result<Obj, Exception> {
    Ok(Obj::boxed(0))
}

/// `initFn`'s `filterExport := fun env n _ => env.contains (skipRealize := false) n`, its
/// `skipRealize` argument passed in.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ImplementedByAttr.0.Lean.Compiler.initFn._lam_3._@.Lean.Compiler.ImplementedByAttr.2873759278._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_3(skip_realize: u8, env: Obj, n: Obj, _param: &Obj) -> u8 {
    crate::env::environment::contains(
        LeanEnvironment::from_obj(env),
        Name::from_obj(n),
        skip_realize != 0,
    ) as u8
}

/// `getConstInfo` at `CoreM`.
fn get_const_info(
    m: &mut CoreM<'_>,
    c: Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    crate::core::rt::monad_env::get_const_info(m, c)
}

/// `getConstVal` at `CoreM`: slean-core's.
use crate::core::rt::monad_env::get_const_val;

lean_obj::import! {
    pap fn init_fn_get_param() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_ImplementedByAttr_0__Lean_Compiler_initFn___lam__1_00___x40_Lean_Compiler_ImplementedByAttr_2873759278____hygCtx___hyg_2____boxed" / 5;
    pap fn init_fn_after_set() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_ImplementedByAttr_0__Lean_Compiler_initFn___lam__2_00___x40_Lean_Compiler_ImplementedByAttr_2873759278____hygCtx___hyg_2____boxed" / 5;
    pap fn init_fn_filter_export(skip_realize: u8) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_ImplementedByAttr_0__Lean_Compiler_initFn___lam__3_00___x40_Lean_Compiler_ImplementedByAttr_2873759278____hygCtx___hyg_2____boxed" / 4;
}
