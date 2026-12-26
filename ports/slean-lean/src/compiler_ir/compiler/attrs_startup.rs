//! Startup code of `Lean.Compiler.Specialize` (src/Lean/Compiler/Specialize.lean: the
//! `@[nospecialize]`, `@[weak_specialize]` and `@[specialize]` attributes, with `elabSpecArgs`)
//! and `Lean.Compiler.InlineAttrs` (src/Lean/Compiler/InlineAttrs.lean: the `inlineAttrs` enum
//! attributes and their validation). The attributes' queries are specialize.rs's and
//! inline_attrs.rs's.

use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::attributes::{AttributeApplicationTime, TagAttribute};
use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::{CoreM, MetaM};
use lean_types::{ListApi as _, OptionApi as _, ProdApi as _};

type IoError = lean_types::init::system::io_error::Error;
type Res<T> = Result<T, Exception>;

/// `stringToMessageData s` (an `m!` literal's piece).
fn smd(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// The messages composed left to right (`m!` interpolation).
fn cat(parts: Vec<MessageData>) -> MessageData {
    use lean_types::lean::message::MessageDataApi as _;
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| smd(""));
    it.fold(first, MessageData::compose)
}

/// A natural number interpolated in `m!` (`MessageData.ofFormat (.text (toString n))`).
fn nat_msg(n: usize) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(&n.to_string())))
}

/// `n - 1` for a positive `n`, interpolated in `m!` (a decimal decrement for a big `n`).
fn pred_text(n: &Nat) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let s = match n.to_small() {
        Some(i) => (i - 1).to_string(),
        None => {
            let mut d: Vec<u8> = n.to_string().into_bytes();
            let mut i = d.len();
            while i > 0 {
                i -= 1;
                if d[i] == b'0' {
                    d[i] = b'9';
                } else {
                    d[i] -= 1;
                    break;
                }
            }
            let s = String::from_utf8(d).unwrap_or_default();
            let t = s.trim_start_matches('0');
            if t.is_empty() {
                "0".to_string()
            } else {
                t.to_string()
            }
        }
    };
    crate::data::vocab::message::message_of_format(Format::text(LString::new(&s)))
}

lean_obj::import! {
    /// The tag attributes' `validate := fun _ => pure ()` (`initFn._lam_0`, shared by both).
    pap fn tag_attr_validate_pap() -> Closure = "l___private_Lean_Compiler_Specialize_0__Lean_Compiler_initFn___lam__0_00___x40_Lean_Compiler_Specialize_250634751____hygCtx___hyg_2____boxed" / 4;
    /// `specializeAttr`'s `afterSet` (`initFn._lam_0`).
    pap fn specialize_after_set_pap() -> Closure = "l___private_Lean_Compiler_Specialize_0__Lean_Compiler_initFn___lam__0_00___x40_Lean_Compiler_Specialize_149776412____hygCtx___hyg_2____boxed" / 5;
    /// `specializeAttr`'s `getParam` (`initFn._lam_1`, over `{}`).
    pap fn specialize_get_param_pap(empty: Obj) -> Closure = "l___private_Lean_Compiler_Specialize_0__Lean_Compiler_initFn___lam__1_00___x40_Lean_Compiler_Specialize_149776412____hygCtx___hyg_2____boxed" / 6;
    /// `specializeAttr`'s `filterExport` (`initFn._lam_2`, over `false`).
    pap fn specialize_filter_export_pap(b: Obj) -> Closure = "l___private_Lean_Compiler_Specialize_0__Lean_Compiler_initFn___lam__2_00___x40_Lean_Compiler_Specialize_149776412____hygCtx___hyg_2____boxed" / 4;
    /// `inlineAttrs`' validation (`initFn._lam_1`, over `_lam_0`, `getEnv`).
    pap fn inline_attrs_validate_pap(get_env: Obj) -> Closure = "l___private_Lean_Compiler_InlineAttrs_0__Lean_Compiler_initFn___lam__1_00___x40_Lean_Compiler_InlineAttrs_1525986753____hygCtx___hyg_2____boxed" / 6;
    /// `getEnv` in `CoreM` (`initFn._lam_0`).
    pap fn inline_attrs_get_env_pap() -> Closure = "l___private_Lean_Compiler_InlineAttrs_0__Lean_Compiler_initFn___lam__0_00___x40_Lean_Compiler_InlineAttrs_1525986753____hygCtx___hyg_2____boxed" / 3;
}

/// `registerTagAttribute name descr` with its defaults (`validate := fun _ => pure ()`,
/// `applicationTime := .afterTypeChecking`, `asyncMode := .mainOnly`), `ref` the attribute's
/// declaration.
fn tag_attribute(attr: &str, descr: &str, decl: &str) -> Result<TagAttribute, IoError> {
    crate::env::attributes::register_tag_attribute(
        name(&[attr]),
        crate::compiler_ir::shared(LString::new(descr)),
        crate::compiler_ir::shared(tag_attr_validate_pap().into_obj()),
        name(&["Lean", "Compiler", decl]),
        AttributeApplicationTime::AfterTypeChecking,
        AsyncMode::main_only(),
    )
}

/// Marks a definition to never be specialized during code generation.
#[lean_obj::builtin_doc(
    decl = "Lean.Compiler.nospecializeAttr",
    lean_src = "Lean/Compiler/Specialize.lean:24",
    doc,
    doc_end = "\n",
    range = "20:0-25:78",
    selection = "24:19-24:35"
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.Specialize.0.Lean.Compiler.initFn._@.Lean.Compiler.Specialize.250634751._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_nospecialize_attr() -> Result<TagAttribute, IoError> {
    tag_attribute(
        "nospecialize",
        "mark definition to never be specialized",
        "nospecializeAttr",
    )
}

/// Marks a type for weak specialization: Parameters of this type are only specialized when
/// another argument already triggers specialization. Unlike `@[nospecialize]`, if specialization
/// happens for other reasons, parameters of this type will participate in the specialization
/// rather than being ignored.
#[lean_obj::builtin_doc(
    decl = "Lean.Compiler.weakSpecializeAttr",
    lean_src = "Lean/Compiler/Specialize.lean:34",
    doc,
    doc_end = "\n",
    range = "27:0-36:125",
    selection = "34:19-34:37"
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.Specialize.0.Lean.Compiler.initFn._@.Lean.Compiler.Specialize.1607742496._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_weak_specialize_attr() -> Result<TagAttribute, IoError> {
    tag_attribute(
        "weak_specialize",
        "mark type for weak specialization: instances are only specialized when another argument already triggers specialization",
        "weakSpecializeAttr",
    )
}

/// The tag attributes' `validate` (`initFn._lam_0`): `fun _ => pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.Specialize.0.Lean.Compiler.initFn._lam_0._@.Lean.Compiler.Specialize.250634751._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn tag_attr_validate(_m: &mut CoreM<'_>, _decl: &Obj) -> Res<Obj> {
    Ok(Obj::boxed(0))
}

/// Marks a definition to always be specialized during code generation.
///
/// Specialization is an optimization in the code generator for generating variants of a function that
/// are specialized to specific parameter values. This is in particular useful for functions that take
/// other functions as parameters: Usually when passing functions as parameters, a closure needs to be
/// allocated that will then be called. Using `@[specialize]` prevents both of these operations by
/// using the provided function directly in the specialization of the inner function.
///
/// `@[specialize]` can take additional arguments for the parameter names or indices (starting at 1) of
/// the parameters that should be specialized. By default, instance and function parameters are
/// specialized.
#[lean_obj::builtin_doc(
    decl = "Lean.Compiler.specializeAttr",
    lean_src = "Lean/Compiler/Specialize.lean:78",
    doc,
    doc_end = "\n",
    range = "64:0-85:3",
    selection = "78:19-78:33"
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.Specialize.0.Lean.Compiler.initFn._@.Lean.Compiler.Specialize.149776412._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_specialize_attr()
-> Result<lean_types::lean::attributes::ParametricAttribute<Obj>, IoError> {
    use lean_types::lean::attributes::{
        AttributeImplCore, AttributeImplCoreApi as _, ParametricAttributeImpl,
        ParametricAttributeImplApi as _,
    };
    let core = AttributeImplCore::mk(
        name(&["Lean", "Compiler", "specializeAttr"]),
        name(&["specialize"]),
        LString::new("mark definition to always be specialized"),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let r#impl = ParametricAttributeImpl::mk(
        core,
        // `{}`: a tree map's leaf.
        specialize_get_param_pap(Obj::boxed(1)).into_obj(),
        specialize_after_set_pap().into_obj(),
        false,
        specialize_filter_export_pap(Obj::boxed(0)).into_obj(),
    );
    crate::env::attributes::register_parametric_attribute(crate::compiler_ir::shared(r#impl))
}

/// `specializeAttr`'s `afterSet` (`initFn._lam_0`): the default, `fun _ _ => pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.Specialize.0.Lean.Compiler.initFn._lam_0._@.Lean.Compiler.Specialize.149776412._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn specialize_after_set(_m: &mut CoreM<'_>, _decl: &Obj, _args: &Obj) -> Res<Obj> {
    Ok(Obj::boxed(0))
}

/// `specializeAttr`'s `filterExport b env declName _` (`initFn._lam_2`): `env.contains declName`
/// (`skipRealize := b`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.Specialize.0.Lean.Compiler.initFn._lam_2._@.Lean.Compiler.Specialize.149776412._hygCtx._hyg.2",
    boxed
)]
pub fn specialize_filter_export(b: u8, env: Obj, decl_name: Obj, _args: &Obj) -> u8 {
    u8::from(crate::env::environment::contains(
        lean_types::lean::environment::LeanEnvironment::from_obj(env),
        Name::from_obj(decl_name),
        b != 0,
    ))
}

/// `specializeAttr`'s `getParam declName stx` (`initFn._lam_1`): `elabSpecArgs declName
/// stx[1].getArgs |>.run'`, over `{}`'s `MetaM` context and state.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.Specialize.0.Lean.Compiler.initFn._lam_1._@.Lean.Compiler.Specialize.149776412._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn specialize_get_param(c: &mut CoreM<'_>, _empty: Obj, decl_name: Obj, stx: &Obj) -> Res<Obj> {
    use lean_obj::monad::MonadHandle as _;
    let args: Vec<Syntax> = match Syntax::cast_ref(stx).view() {
        lean_types::init::prelude::SyntaxView::Node { args, .. } => match args.iter().nth(1) {
            Some(a) => match a.view() {
                lean_types::init::prelude::SyntaxView::Node { args, .. } => {
                    args.iter().cloned().collect()
                }
                _ => Vec::new(),
            },
            None => Vec::new(),
        },
        _ => Vec::new(),
    };
    let decl_name = Name::from_obj(decl_name);
    let ctx = crate::core::rt::defaults::meta_context();
    let st = crate::core::rt::defaults::meta_state();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, c.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        elab_spec_args(&mut m3, decl_name, LArray::from_vec(args))
    });
    r.map(|a| a.into_obj())
}

/// `elabSpecArgs declName args` (private): the parameters `args` name (by name, or by index from
/// 1) among the declaration's, sorted; the errors Lean's gives for index 0, an index out of range,
/// a parameter named twice and an unknown name.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.Specialize.0.Lean.Compiler.elabSpecArgs",
    boxed
)]
pub fn elab_spec_args(
    m: &mut MetaM<'_>,
    decl_name: Name,
    args: LArray<Syntax>,
) -> Res<LArray<Nat>> {
    if args.is_empty() {
        return Ok(LArray::from_vec(Vec::new()));
    }
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let k = Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![decl_name.into_obj(), args.into_obj()],
        2,
        |meta, caps, mut a| {
            let decl_name = Name::cast_ref(&caps[0]);
            let args = LArray::<Syntax>::cast_ref(&caps[1]);
            spec_args_body(
                meta,
                decl_name,
                args,
                &LArray::<lean_types::lean::expr::Expr>::from_obj(a[0].take()),
            )
            .map(|r| r.into_obj())
            .map_err(|e| e.into_obj())
        },
    );
    crate::meta::scoped::exports::forall_telescope_reducing_imp(m, ty, k.into_obj(), false, false)
        .map(LArray::<Nat>::from_obj)
}

/// `elabSpecArgs`' telescope body (`_lam_0`): the parameters' user names, then each argument.
fn spec_args_body(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    args: &LArray<Syntax>,
    xs: &LArray<lean_types::lean::expr::Expr>,
) -> Res<LArray<Nat>> {
    use lean_types::lean::expr::ExprView;
    let mut arg_names: Vec<Name> = Vec::new();
    for x in xs.iter() {
        let ExprView::Fvar { fvar_id } = x.view() else {
            unreachable!("forallTelescopeReducing: a parameter is a free variable");
        };
        arg_names.push(crate::meta::meta_basic::exports::fvar_id_get_user_name(
            m,
            fvar_id.clone(),
        )?);
    }
    let throw_at = |m: &mut MetaM<'_>, arg: &Syntax, msg: MessageData| -> Res<()> {
        crate::core::rt::monad_env::throw_error_at(m, arg, msg)
    };
    let mut result: Vec<usize> = Vec::new();
    for arg in args.iter() {
        if let Some(idx) = slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(arg)
            .get()
            .cloned()
        {
            if idx == Nat::small(0) {
                throw_at(
                    m,
                    arg,
                    smd("Invalid specialization argument index `0`: Index must be greater than 0"),
                )?;
            }
            let idx_msg = pred_text(&idx);
            let idx = idx.to_small().map_or(usize::MAX, |i| i - 1);
            if idx >= arg_names.len() {
                throw_at(
                    m,
                    arg,
                    cat(vec![
                        smd("Invalid argument index `"),
                        idx_msg,
                        smd("`: `"),
                        crate::data::vocab::message_format::of_const_name_port(
                            decl_name.clone(),
                            false,
                        ),
                        smd("` has only "),
                        nat_msg(arg_names.len()),
                        smd(" arguments"),
                    ]),
                )?;
                continue;
            }
            if result.contains(&idx) {
                throw_at(
                    m,
                    arg,
                    cat(vec![
                        smd("Invalid specialization argument index `"),
                        nat_msg(idx + 1),
                        smd("`: The argument at this index (`"),
                        crate::data::vocab::message::message_of_name(arg_names[idx].clone()),
                        smd("`) has already been specified as a specialization candidate"),
                    ]),
                )?;
            }
            result.push(idx);
        } else {
            let arg_name = slean_init::core_data::init::prelude::syntax_get_id(arg);
            match arg_names.iter().position(|n| *n == arg_name) {
                Some(idx) => {
                    if result.contains(&idx) {
                        throw_at(
                            m,
                            arg,
                            cat(vec![
                                smd("Invalid specialization argument name `"),
                                crate::data::vocab::message::message_of_name(arg_name.clone()),
                                smd(
                                    "`: It has already been specified as a specialization candidate",
                                ),
                            ]),
                        )?;
                    }
                    result.push(idx);
                }
                None => {
                    throw_at(
                        m,
                        arg,
                        cat(vec![
                            smd("Invalid specialization argument name `"),
                            crate::data::vocab::message::message_of_name(arg_name),
                            smd("`: `"),
                            crate::data::vocab::message_format::of_const_name_port(
                                decl_name.clone(),
                                false,
                            ),
                            smd("` does not have an argument with this name"),
                        ]),
                    )?;
                }
            }
        }
    }
    slean_base::sort::qsort(&mut result, |a, b| a < b);
    Ok(LArray::from_vec(
        result.into_iter().map(Nat::small).collect(),
    ))
}

/// Changes the inlining behavior. This attribute comes in several variants:
/// - `@[inline]`: marks the definition to be inlined when it is appropriate.
/// - `@[inline_if_reduce]`: marks the definition to be inlined if an application of it after inlining
///   and applying reduction isn't a `match` expression. This attribute can be used for inlining
///   structurally recursive functions.
/// - `@[noinline]`: marks the definition to never be inlined.
/// - `@[always_inline]`: marks the definition to always be inlined.
/// - `@[macro_inline]`: marks the definition to always be inlined at the beginning of compilation.
///   This makes it possible to define functions that evaluate some of their parameters lazily.
///   Example:
///   ```
///   @[macro_inline]
///   def test (x y : Nat) : Nat :=
///     if x = 42 then x else y
///
///   #eval test 42 (2^1000000000000) -- doesn't compute 2^1000000000000
///   ```
///   Only non-recursive functions may be marked `@[macro_inline]`.
#[lean_obj::builtin_doc(
    decl = "Lean.Compiler.inlineAttrs",
    lean_src = "Lean/Compiler/InlineAttrs.lean:63",
    doc,
    doc_end = "\n",
    range = "42:0-78:63",
    selection = "63:19-63:30"
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.InlineAttrs.0.Lean.Compiler.initFn._@.Lean.Compiler.InlineAttrs.1525986753._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_inline_attrs() -> Result<lean_types::lean::attributes::EnumAttributes<Obj>, IoError>
{
    let descrs: [(&str, &str, u8); 5] = [
        ("inline", "mark definition to be inlined", 0),
        (
            "inline_if_reduce",
            "mark definition to be inlined when resultant term after reduction is not a `cases_on` application",
            3,
        ),
        ("noinline", "mark definition to never be inlined", 1),
        (
            "macro_inline",
            "mark definition to always be inlined before ANF conversion",
            2,
        ),
        ("always_inline", "mark definition to be always inlined", 4),
    ];
    let list = lean_types::List::from_vec(
        descrs
            .iter()
            .map(|(n, d, k)| {
                lean_types::Prod::new(
                    name(&[n]),
                    lean_types::Prod::new(LString::new(d), Obj::boxed(*k as usize)),
                )
            })
            .collect(),
    );
    crate::env::attributes::register_enum_attributes(
        list,
        inline_attrs_validate_pap(inline_attrs_get_env_pap().into_obj()).into_obj(),
        AttributeApplicationTime::AfterTypeChecking,
        name(&["Lean", "Compiler", "inlineAttrs"]),
    )
}

/// `getEnv` in `CoreM` (`inlineAttrs`' `initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.InlineAttrs.0.Lean.Compiler.initFn._lam_0._@.Lean.Compiler.InlineAttrs.1525986753._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn inline_attrs_get_env(m: &mut CoreM<'_>) -> Res<Obj> {
    use crate::core::rt::core_m::CoreOps as _;
    Ok(m.env().into_obj())
}

/// `InlineAttributeKind.toAttrString` (private).
fn to_attr_string(kind: u8) -> &'static str {
    match kind {
        0 => "inline",
        1 => "noinline",
        2 => "macro_inline",
        3 => "inline_if_reduce",
        _ => "always_inline",
    }
}

/// `isValidMacroInline declName` (private): a non-recursive definition, not in a mutual block.
fn is_valid_macro_inline(m: &mut CoreM<'_>, decl_name: &Name) -> Res<bool> {
    use lean_types::lean::declaration::{ConstantInfoView, DefinitionValApi as _};
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::DefnInfo { val } = info.view() else {
        return Ok(false);
    };
    if val.all().iter().count() != 1 {
        return Ok(false);
    }
    if crate::meta::completion_name::exports::is_recursive_definition(m, decl_name.clone())? {
        return Ok(false);
    }
    Ok(true)
}

/// `inlineAttrs`' validation (`initFn._lam_1`): `[macro_inline]` on an exposed, non-recursive
/// definition outside a mutual block; the other kinds on a definition (checked without
/// exporting).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.InlineAttrs.0.Lean.Compiler.initFn._lam_1._@.Lean.Compiler.InlineAttrs.1525986753._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn inline_attrs_validate(
    m: &mut CoreM<'_>,
    _get_env: Obj,
    decl_name: Obj,
    kind: u8,
) -> Res<Obj> {
    use crate::core::rt::core_m::CoreOps as _;
    let decl_name = Name::from_obj(decl_name);
    let check =
        |env| crate::compiler_ir::compiler::old::check_is_definition(env, decl_name.clone());
    if kind == 2 {
        if matches!(
            check(m.env()).view(),
            lean_types::init::prelude::ExceptView::Error { .. }
        ) {
            return crate::core::rt::monad_env::throw_error(
                m,
                cat(vec![
                    smd("invalid `[macro_inline]` attribute, `"),
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false,
                    ),
                    smd("` must be an exposed definition"),
                ]),
            );
        }
        if !is_valid_macro_inline(m, &decl_name)? {
            return crate::core::rt::monad_env::throw_error(
                m,
                cat(vec![
                    smd("Cannot add `[macro_inline]` attribute to `"),
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false,
                    ),
                    smd(
                        "`: This attribute does not support this kind of declaration; only non-recursive definitions are supported",
                    ),
                ]),
            );
        }
        return Ok(Obj::boxed(0));
    }
    let env =
        crate::compiler_ir::compiler::implemented_by_attr::without_exporting(m, |m| Ok(m.env()))?;
    match check(env).view() {
        lean_types::init::prelude::ExceptView::Error { a0: e } => {
            crate::core::rt::monad_env::throw_error(
                m,
                smd(&format!(
                    "Cannot add attribute `[{}]`: {}",
                    to_attr_string(kind),
                    e.as_str()
                )),
            )
        }
        _ => Ok(Obj::boxed(0)),
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "attrs_startup/derived.rs"]
pub mod derived;
