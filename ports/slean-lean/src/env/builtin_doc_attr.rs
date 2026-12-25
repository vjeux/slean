//! `Lean.BuiltinDocAttr` (`src/Lean/BuiltinDocAttr.lean`): `declareBuiltinDocStringAndRanges`, the
//! `builtin_doc` attribute's registration (`builtin_initialize`, its `add`/`erase` lambdas exported
//! entries, spec 002 FR26) and the attribute's own `@[builtin_doc]` docstring registration
//! (FR24). Ported by kernel perf for olean/db (the all-Rust finish line's unported modules).

use crate::core::rt::names::name;
use crate::data::vocab::expr::{mk_app_n, mk_const, mk_str_lit};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value as _};
use lean_types::ListApi as _;
use lean_types::OptionApi as _;
use lean_types::init::prelude::{Name, NameApi as _, Syntax};
use lean_types::lean::core_m::StateApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::CoreM;

type IoResult<T> = Result<T, lean_types::init::system::io_error::Error>;

lean_obj::import! {
    /// The attribute's `add` (`initFn._lam_0`).
    pap fn add_pap() -> Closure = "l___private_Lean_BuiltinDocAttr_0__Lean_initFn___lam__0_00___x40_Lean_BuiltinDocAttr_939411776____hygCtx___hyg_2____boxed" / 6;
    /// The attribute's default `erase` (`initFn._lam_1`, over the attribute's name).
    pap fn erase_pap(attr: Obj) -> Closure = "l___private_Lean_BuiltinDocAttr_0__Lean_initFn___lam__1_00___x40_Lean_BuiltinDocAttr_939411776____hygCtx___hyg_2____boxed" / 5;
}

/// `_private.Lean.BuiltinDocAttr.0.Lean.initFn._@.Lean.BuiltinDocAttr.939411776._hygCtx._hyg.2`:
/// the `builtin_initialize`'s declaration, the attribute's `ref` (`decl_name%`).
fn init_fn_name() -> Name {
    let n = Name::num(
        name(&["_private", "Lean", "BuiltinDocAttr"]),
        lean_obj::Nat::from_u64(0),
    );
    let n = Name::str(Name::str(n, LString::new("Lean")), LString::new("initFn"));
    let n = Name::str(Name::str(n, LString::new("_@")), LString::new("Lean"));
    let n = Name::num(
        Name::str(n, LString::new("BuiltinDocAttr")),
        lean_obj::Nat::from_u64(939411776),
    );
    let n = Name::str(Name::str(n, LString::new("_hygCtx")), LString::new("_hyg"));
    Name::num(n, lean_obj::Nat::from_u64(2))
}

/// `toExpr declName` (`Name.toExprAux`).
fn name_to_expr(n: Name) -> Expr {
    crate::data::vocab::to_expr::name_to_expr_aux(n)
}

/// `mkAppN (mkConst c) #[a, b]`.
fn app2(c: Name, a: Expr, b: Expr) -> Expr {
    mk_app_n(
        mk_const(c, lean_types::List::from_vec(vec![])),
        &LArray::from_vec(vec![a, b]),
    )
}

/// `declName ++ `s` (`Name.append`): a hygienic `declName` (an unnamed `builtin_initialize`'s
/// `initFn._@.M.<n>._hygCtx._hyg.2`) keeps its macro scopes last, `initFn.docString._@…`, as
/// Lean names the declaration (`Name.str` put the suffix after them, so a library built from
/// source lacked the release's `_regBuiltin…initFn.docString_1._@…` in the 11 core modules that
/// document such an initializer: spec 040 FR63).
fn suffixed(decl_name: &Name, s: &str) -> Name {
    slean_init::core_data::init::prelude::name_append(
        decl_name.clone(),
        Name::str(Name::anonymous(), LString::new(s)),
    )
}

/// `declareBuiltinDocStringAndRanges declName`: declares `declName ++ `docString` (adding its
/// docstring, leading spaces removed) and `declName ++ `declRange` (adding its ranges) as builtins,
/// for whichever of the two the environment has.
#[lean_obj::lean_export("Lean.declareBuiltinDocStringAndRanges", boxed)]
pub fn declare_builtin_doc_string_and_ranges(
    m: &mut CoreM<'_>,
    decl_name: Name,
) -> Result<(), Exception> {
    let env = m.with_state(|s| s.env().clone());
    let doc = crate::parser::safe::markdown::render::find_simple_doc_string_q(
        env.clone(),
        decl_name.clone(),
        false,
        crate::data::data::options::consts::options_empty(),
        Name::anonymous(),
        lean_types::List::from_vec(vec![]),
        lean_types::Option::none(),
    );
    let doc = match doc {
        Ok(d) => d,
        Err(e) => return Err(crate::env::core_m_ops::io_error_to_exception(m, e)),
    };
    if let Some(doc) = doc.get() {
        // v4.36 strips the docstring's leading spaces; up to v4.35 it is declared as written.
        let doc = slean_init::core_data::init::data::string::extra::string_remove_leading_spaces(
            doc.clone(),
        );
        let value = app2(
            name(&["Lean", "addBuiltinDocString"]),
            name_to_expr(decl_name.clone()),
            mk_str_lit(doc),
        );
        crate::compiler_ir::compiler::init_attr::declare_builtin(
            m,
            suffixed(&decl_name, "docString"),
            value,
        )?;
    }
    let env = m.with_state(|s| s.env().clone());
    if let Some(ranges) =
        crate::env::declaration_range::find_declaration_ranges_env(env, &decl_name)
    {
        // (into a term, and most often its own)
        crate::env::raw_fields::wrote_its_line();
        let inst =
            crate::lean_globals::lean::data::declaration_range::INST_TO_EXPR_DECLARATION_RANGES
                .get()
                .clone();
        let to_expr = inst.obj().ctor().expect("ToExpr instance").field(0).clone();
        let ranges = Expr::from_obj(Closure::from_obj(to_expr).into_apply1(ranges));
        let value = app2(
            name(&["Lean", "addBuiltinDeclarationRanges"]),
            name_to_expr(decl_name.clone()),
            ranges,
        );
        crate::compiler_ir::compiler::init_attr::declare_builtin(
            m,
            suffixed(&decl_name, "declRange"),
            value,
        )?;
    }
    Ok(())
}

/// The attribute's `add decl stx _ := do Attribute.Builtin.ensureNoArgs stx;
/// declareBuiltinDocStringAndRanges decl` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.BuiltinDocAttr.0.Lean.initFn._lam_0._@.Lean.BuiltinDocAttr.939411776._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn add(m: &mut CoreM<'_>, decl: Obj, stx: Obj, _kind: u8) -> Result<Obj, Exception> {
    crate::env::attributes::ensure_no_args(m, Syntax::from_obj(stx))?;
    declare_builtin_doc_string_and_ranges(m, Name::from_obj(decl))?;
    Ok(Obj::boxed(0))
}

/// The attribute's default `erase`: ``throwError m!"Attribute `[{name}]` cannot be erased"``
/// (`initFn._lam_1`, over the attribute's name).
#[lean_obj::lean_export(
    "_private.Lean.BuiltinDocAttr.0.Lean.initFn._lam_1._@.Lean.BuiltinDocAttr.939411776._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn erase(m: &mut CoreM<'_>, attr: Obj, _decl: &Obj) -> Result<Obj, Exception> {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let msg = MessageData::compose(
        MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "Attribute `[",
            )),
            crate::data::vocab::message::message_of_name(Name::from_obj(attr)),
        ),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "]` cannot be erased",
        )),
    );
    crate::core::rt::monad_env::throw_error(m, msg)
}

/// `builtin_initialize registerBuiltinAttribute { name := `builtin_doc, descr := …, add := …,
/// applicationTime := .afterCompilation }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.BuiltinDocAttr.0.Lean.initFn._@.Lean.BuiltinDocAttr.939411776._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> IoResult<()> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let attr = name(&["builtin_doc"]);
    let core = AttributeImplCore::mk(
        init_fn_name(),
        attr.clone(),
        LString::new("make the docs and location of this declaration available as a builtin"),
        AttributeApplicationTime::AfterCompilation,
    );
    let r#impl = AttributeImpl::mk(
        core,
        add_pap().into_obj(),
        erase_pap(attr.into_obj()).into_obj(),
    );
    crate::env::attributes::register_builtin_attribute(r#impl).map(|_| ())
}

/// `@[builtin_doc] builtin_initialize …`: the attribute's own docstring as a builtin
/// (`initFn._regBuiltin…docString_1`).
#[lean_obj::lean_export(
    "_private.Lean.BuiltinDocAttr.0.Lean.initFn._regBuiltin._private.Lean.BuiltinDocAttr.0.Lean.initFn.docString_1._@.Lean.BuiltinDocAttr.939411776._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_doc_string() -> IoResult<()> {
    crate::parser::safe::doc_extension::rest::add_builtin_doc_string(
        init_fn_name(),
        LString::new(DOC),
    )
    .map(|_| ())
}

const DOC: &str = "Makes the documentation and location of a declaration available as a builtin.\n\nThis allows the documentation of core Lean features to be visible without importing the file they\nare defined in. This is only useful during bootstrapping and should not be used outside of\nthe Lean source code.";
