//! Port of `Lean.Compiler.InitAttr` (`src/Lean/Compiler/InitAttr.lean`): the `@[init]` and
//! `@[builtin_init]` queries. The attributes' registration (`registerInitAttrUnsafe`, whose
//! parameter elaboration runs `realizeGlobalConstNoOverloadWithInfo`), `declareBuiltin` and the
//! interpreter-side initializer runs (`runInitAttrs`, `runInitAttrForMod`) stay Lean's.

use lean_calls::lean::compiler::init_attr::{BUILTIN_INIT_ATTR, REGULAR_INIT_ATTR};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, Name, NameView};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::{ParametricAttribute, ParametricAttributeApi};
use lean_types::lean::environment::{LeanEnvironment, PersistentEnvExtension};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::setup::IRPhases;
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};

/// `n == c` for a name `c` with one string component.
fn is_name1(n: &Name, c: &str) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            matches!(pre.view(), NameView::Anonymous) && str.as_str() == c
        }
        _ => false,
    }
}

/// `Lean.getIOTypeArg` (private): `α` of `IO α`.
pub fn get_io_type_arg(e: &Expr) -> Option<&Expr> {
    match e.view() {
        ExprView::App { r#fn, arg } => match r#fn.view() {
            ExprView::Const { decl_name, .. } if is_name1(decl_name, "IO") => Some(arg),
            _ => None,
        },
        _ => None,
    }
}

/// `Lean.getIOTypeArg` (private), with an owned result.
pub fn get_io_type_arg_entry(e: &Expr) -> LOption<Expr> {
    LOption::from_option(get_io_type_arg(e).cloned())
}

/// `Lean.isUnitType` (private).
pub fn is_unit_type(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if is_name1(decl_name, "Unit"))
}

/// `Lean.isIOUnit` (private).
pub fn is_io_unit(e: &Expr) -> bool {
    get_io_type_arg(e).is_some_and(is_unit_type)
}

/// `Lean.runModInit` (private): runs the module's native initializer, if it is linked.
pub fn run_mod_init(
    module: Name,
    pkg_q: &LOption<LString>,
    phases: IRPhases,
) -> Result<bool, IoError> {
    let sym = crate::compiler::name_mangling::mk_module_initialization_function_name(
        module, pkg_q, phases,
    );
    lean_calls::lean::compiler::init_attr::run_mod_init_core(&sym)
}

/// `attr.getParam? env fn`.
fn init_param(env: LeanEnvironment, attr: &ParametricAttribute<Name>, fn_: Name) -> Option<Name> {
    let attr = ParametricAttribute::<Obj>::cast_ref(attr.as_obj());
    let r = slean_env::attributes::get_param_q(crate::unused_inhabited(), attr, env, fn_);
    r.get().map(|o| Name::cast_ref(o).clone())
}

/// `Lean.getInitFnNameForCore?`: the initialization function, if `fn` has one (not an `IO Unit`
/// initializer).
pub fn get_init_fn_name_for_core_q(
    env: LeanEnvironment,
    attr: &ParametricAttribute<Name>,
    fn_: Name,
) -> LOption<Name> {
    match init_param(env, attr, fn_) {
        Some(n) if !matches!(n.view(), NameView::Anonymous) => LOption::some(n),
        _ => LOption::none(),
    }
}

/// `Lean.getBuiltinInitFnNameFor?`.
pub fn get_builtin_init_fn_name_for_q(env: LeanEnvironment, fn_: Name) -> LOption<Name> {
    get_init_fn_name_for_core_q(env, BUILTIN_INIT_ATTR.get(), fn_)
}

/// `Lean.getRegularInitFnNameFor?`.
pub fn get_regular_init_fn_name_for_q(env: LeanEnvironment, fn_: Name) -> LOption<Name> {
    get_init_fn_name_for_core_q(env, REGULAR_INIT_ATTR.get(), fn_)
}

/// `Lean.getInitFnNameFor?`: the builtin initializer, else the regular one.
pub fn get_init_fn_name_for_q(env: LeanEnvironment, fn_: Name) -> LOption<Name> {
    let b = get_builtin_init_fn_name_for_q(env.clone(), fn_.clone());
    if b.get().is_some() {
        return b;
    }
    get_regular_init_fn_name_for_q(env, fn_)
}

/// `Lean.isIOUnitInitFnCore`: `fn` is an `IO Unit` initializer of `attr`.
pub fn is_io_unit_init_fn_core(
    env: LeanEnvironment,
    attr: &ParametricAttribute<Name>,
    fn_: Name,
) -> bool {
    matches!(init_param(env, attr, fn_), Some(n) if matches!(n.view(), NameView::Anonymous))
}

/// `Lean.isIOUnitRegularInitFn`.
pub fn is_io_unit_regular_init_fn(env: LeanEnvironment, fn_: Name) -> bool {
    is_io_unit_init_fn_core(env, REGULAR_INIT_ATTR.get(), fn_)
}

/// `Lean.isIOUnitBuiltinInitFn`.
pub fn is_io_unit_builtin_init_fn(env: LeanEnvironment, fn_: Name) -> bool {
    is_io_unit_init_fn_core(env, BUILTIN_INIT_ATTR.get(), fn_)
}

/// `Lean.isIOUnitInitFn`.
pub fn is_io_unit_init_fn(env: LeanEnvironment, fn_: Name) -> bool {
    is_io_unit_builtin_init_fn(env.clone(), fn_.clone()) || is_io_unit_regular_init_fn(env, fn_)
}

/// `Lean.hasInitAttr`.
pub fn has_init_attr(env: LeanEnvironment, fn_: Name) -> bool {
    get_init_fn_name_for_q(env, fn_).get().is_some()
}

/// `Lean.setBuiltinInitAttr`: `builtinInitAttr.setParam env declName initFnName`.
pub fn set_builtin_init_attr(
    env: LeanEnvironment,
    decl_name: Name,
    init_fn_name: Name,
) -> Except<LString, LeanEnvironment> {
    lean_calls::lean::attributes::set_param(
        BUILTIN_INIT_ATTR.get().clone(),
        env,
        decl_name,
        init_fn_name,
    )
}

/// `Lean.getRegularInitAttrModIdxs`: the modules with `[init]` entries (in the `.olean` or the
/// `.ir`), for `--incr-load`.
pub fn get_regular_init_attr_mod_idxs(env: &LeanEnvironment) -> LArray<Nat> {
    let attr = REGULAR_INIT_ATTR.get();
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(attr.ext().as_obj());
    let n = slean_env::environment::header(env).modules().len();
    let mut idxs = Vec::with_capacity(n);
    for mod_idx in 0..n {
        let m = Nat::small(mod_idx);
        let entries = slean_env::environment::get_module_entries(
            crate::unused_inhabited(),
            ext,
            env,
            &m,
            lean_types::lean::environment::OLeanLevel::Exported,
        );
        if !entries.is_empty()
            || !slean_env::environment::get_module_ir_entries(
                crate::unused_inhabited(),
                ext,
                env,
                &m,
            )
            .is_empty()
        {
            idxs.push(m);
        }
    }
    LArray::from_vec(idxs)
}
