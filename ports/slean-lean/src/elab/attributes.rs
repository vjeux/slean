//! Port of Lean v4.37.0's `src/Lean/Elab/Attributes.lean` (Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0; author Leonardo de Moura): attribute syntax to `Attribute`.

use lean_obj::Obj;
use lean_types::init::prelude::{Context, State, Syntax};
use lean_types::lean::elab::attributes::AttributeApi as _;
use lean_types::{BoxedApi as _, OptionApi as _};

type MacroResult<T> =
    lean_types::init::prelude::Result<lean_types::init::prelude::Exception, State, T>;

/// `instToFormatAttribute`'s `format attr` (its `_lam_0`): `@[kind name stx]`.
#[lean_obj::lean_export("Lean.Elab.instToFormatAttribute._lam_0")]
pub fn inst_to_format_attribute_format(attr: Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::elab::attributes::{Attribute, AttributeApi as _};
    let attr = Attribute::from_obj(attr);
    let kind = match attr.kind() as u8 {
        0 => "",
        1 => "local ",
        _ => "scoped ",
    };
    let name = slean_init::core_data::init::data::to_string::name::name_to_string(
        attr.name().clone(),
        true,
    );
    let stx = slean_init::core_data::init::data::format::basic::pretty(
        slean_init::core_data::init::data::format::syntax::syntax_format_stx(
            attr.stx().clone(),
            lean_types::Option::none(),
            false,
        ),
        slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
        lean_obj::Nat::from_u64(0),
        lean_obj::Nat::from_u64(0),
    );
    let inner = Format::append(
        Format::append(
            Format::text(lean_obj::LString::new(kind)),
            Format::text(name),
        ),
        Format::text(stx),
    );
    slean_init::core_data::init::data::format::basic::bracket(
        lean_obj::LString::new("@["),
        inner,
        lean_obj::LString::new("]"),
    )
    .into_obj()
}

/// `toAttributeKind attrKindStx`: global without a kind, `scoped` (inside a namespace only) or
/// `local`.
#[lean_obj::lean_export("Lean.Elab.toAttributeKind", boxed)]
pub fn to_attribute_kind(
    attr_kind_stx: &Syntax,
    ctx: &Context,
    st: State,
) -> MacroResult<lean_types::Boxed<lean_types::lean::attributes::AttributeKind>> {
    use lean_types::init::prelude::{
        ContextApi as _, ExceptionApi as _, ResultApi as _, ResultView,
    };
    use lean_types::lean::attributes::AttributeKind;
    let kind = |k: AttributeKind| lean_types::Boxed::new(k);
    let k0 = crate::elab::quot::arg(attr_kind_stx, 0);
    if slean_init::core_data::init::meta::defs::syntax_is_none(&k0) {
        return MacroResult::ok(kind(AttributeKind::Global), st);
    }
    let scoped = crate::elab::quot::name(&["Lean", "Parser", "Term", "scoped"]);
    if !crate::elab::quot::is_of_kind(&crate::elab::quot::arg(&k0, 0), &scoped) {
        return MacroResult::ok(kind(AttributeKind::Local), st);
    }
    let r = slean_init::core_data::init::prelude::macro_get_curr_namespace(ctx, st);
    match r.view() {
        ResultView::Ok { a0: ns, a1: st } => {
            if matches!(ns.view(), lean_types::init::prelude::NameView::Anonymous) {
                let ex = lean_types::init::prelude::Exception::error(
                    ctx.r#ref().clone(),
                    lean_obj::LString::new("Scoped attributes must be used inside namespaces"),
                );
                MacroResult::error(ex, st.clone())
            } else {
                MacroResult::ok(kind(AttributeKind::Scoped), st.clone())
            }
        }
        ResultView::Error { a0: ex, a1: st } => MacroResult::error(ex.clone(), st.clone()),
        #[allow(unreachable_patterns)]
        _ => unreachable!("EStateM.Result has two constructors"),
    }
}

type Exception = lean_types::lean::exception::Exception;
type Attribute = lean_types::lean::elab::attributes::Attribute;

/// `elabAttr attrInstance` (Lean/Elab/Attributes.lean) over `liftMacroM`'s instances, without
/// its `withoutExporting` (each monad's [`elab_attrs_cmd`] and [`elab_attrs_term`] run it outside
/// the exporting scope): the kind (`toAttributeKind`), the attribute syntax with its macros
/// expanded, and its name; the attribute must exist, and an attribute declared by `initialize`
/// must come from a module loaded with its data (#13599), which is then recorded as a `meta` use.
pub fn elab_attr<H: crate::elab::util::MacroLiftM>(
    m: &mut H,
    attr_instance: &Syntax,
) -> core::result::Result<Attribute, Exception> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{ExceptView, InhabitedApi as _, Name, NameApi as _, NameView};
    use lean_types::lean::attributes::{AttributeImplApi as _, AttributeImplCoreApi as _};
    use lean_types::lean::environment::{EffectiveImportApi as _, EnvironmentHeaderApi as _};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let text = |s: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
    };
    let compose = |parts: Vec<MessageData>| {
        parts
            .into_iter()
            .reduce(MessageData::compose)
            .expect("nonempty")
    };
    let kind_stx = crate::elab::quot::arg(attr_instance, 0);
    let to_kind = lean_obj::closure::Closure::from_fn_local(2, move |args| {
        to_attribute_kind(
            &kind_stx,
            Context::cast_ref(&args[0]),
            State::from_obj(args[1].clone()),
        )
        .into_obj()
    });
    let attr_kind = lean_types::Boxed::<lean_types::lean::attributes::AttributeKind>::from_obj(
        crate::elab::util::lift_macro_m(m, &to_kind.into_obj())?,
    )
    .get();
    let attr = crate::elab::quot::arg(attr_instance, 1);
    // `expandMacros attr` with its default filter (stopping at `by` blocks).
    let by_tactic = crate::elab::quot::name(&["Lean", "Parser", "Term", "byTactic"]);
    let p = lean_obj::closure::Closure::from_fn_local(1, move |args| {
        Obj::boxed((Name::cast_ref(&args[0]) != &by_tactic) as usize)
    })
    .into_obj();
    let expand = lean_obj::closure::Closure::from_fn_local(2, move |args| {
        slean_init::core_data::init::meta::defs::expand_macros(
            attr.clone(),
            p.clone(),
            Context::from_obj(args[0].clone()),
            State::from_obj(args[1].clone()),
        )
        .into_obj()
    });
    let attr = Syntax::from_obj(crate::elab::util::lift_macro_m(m, &expand.into_obj())?);
    let k = slean_init::core_data::init::prelude::syntax_get_kind(attr.clone());
    let attr_name = if k == crate::elab::quot::name(&["Lean", "Parser", "Attr", "simple"]) {
        slean_init::core_data::init::prelude::name_erase_macro_scopes(
            &slean_init::core_data::init::prelude::syntax_get_id(&crate::elab::quot::arg(&attr, 0)),
        )
    } else {
        match k.view() {
            NameView::Str { str: s, .. } => Name::str(Name::anonymous(), s.clone()),
            _ => return Err(m.macro_error_at(attr, text("Unknown attribute"))),
        }
    };
    let env = m.macro_env();
    let r#impl =
        match crate::env::attributes::get_attribute_impl(env.clone(), attr_name.clone()).view() {
            ExceptView::Ok { a0 } => a0.clone(),
            _ => {
                let msg = compose(vec![
                    text("Unknown attribute `["),
                    crate::data::vocab::message::message_of_name(attr_name),
                    text("]`"),
                ]);
                let r = m.macro_ref();
                return Err(m.macro_error_at(r, msg));
            }
        };
    let impl_ref = r#impl.to_attribute_impl_core().r#ref().clone();
    // skip `builtin_initialize` attributes: `regularInitAttr.getParam? env impl.ref |>.isSome`
    // (an `initialize` block's own `IO Unit` init function included: its parameter is anonymous,
    // which `getRegularInitFnNameFor?` would drop).
    if crate::env::attributes::get_param_q(
        lean_types::init::prelude::Inhabited::mk(::lean_obj::Value::from_obj(
            ::lean_obj::Value::into_obj(Name::anonymous()),
        )),
        crate::lean_globals::lean::compiler::init_attr::REGULAR_INIT_ATTR.get(),
        env.clone(),
        impl_ref.clone(),
    )
    .get()
    .is_some()
    {
        if let Some(idx) = crate::env::environment::get_module_idx_for_q(&env, &impl_ref).get() {
            let header = crate::env::environment::header(&env);
            if let Some(module) = idx.to_small().and_then(|i| header.modules().get(i)) {
                if !module.has_data() {
                    let mod_name = {
                        use lean_types::lean::setup::ImportApi as _;
                        module.to_import().module().clone()
                    };
                    let msg = compose(vec![
                        text("Cannot use attribute `["),
                        crate::data::vocab::message::message_of_name(attr_name),
                        text("]`: module `"),
                        crate::data::vocab::message::message_of_name(mod_name.clone()),
                        text(
                            "` is loaded for IR only (reached as a private `meta` dependency). Add an import of `",
                        ),
                        crate::data::vocab::message::message_of_name(mod_name),
                        text("`."),
                    ]);
                    let r = m.macro_ref();
                    return Err(m.macro_error_at(r, msg));
                }
            }
        }
        m.macro_record_extra_mod_use(impl_ref)?;
    }
    let mut forwarded = Vec::new();
    let fwd_fn = r#impl.forwarded_attrs().clone();
    let fwd_stxs = lean_obj::LArray::<Syntax>::from_obj(
        lean_obj::closure::Closure::cast_ref(&fwd_fn).apply(vec![attr.clone().into_obj()]),
    );
    for inst in fwd_stxs.iter() {
        if let Ok(a) = elab_attr(m, inst) {
            forwarded.push(a);
        }
    }
    Ok(lean_types::lean::elab::attributes::Attribute::mk(
        attr_kind,
        attr_name,
        attr,
        lean_types::Option::none(),
        lean_obj::LArray::from_vec(forwarded),
    ))
}

/// `elabAttrs attrInstances` (Lean/Elab/Attributes.lean) at `CommandElabM`: each instance
/// elaborated (`elabAttr`, outside the exporting scope) at its own reference, an error logged
/// (`logException`; `EIO`'s `try` catches everything) and the instance dropped.
pub fn elab_attrs_cmd(
    m: &mut lean_types::monad::CommandM<'_>,
    attr_instances: &[Syntax],
) -> core::result::Result<lean_obj::LArray<Attribute>, Exception> {
    use lean_types::lean::elab::command::ContextApi as _;
    let mut attrs = Vec::new();
    for attr in attr_instances {
        let r = slean_init::core_data::init::prelude::replace_ref(attr, m.ctx().r#ref());
        let ctx = m.ctx().clone().with_ref(r);
        let a = m.with_ctx(&ctx, |m| {
            crate::elab::mutual_def::with_exporting_cmd(m, false, |m| elab_attr(m, attr))
        });
        // `try .. catch ex => logException ex` (`Command.tryCatch`).
        let a = lean_obj::except::try_catch_runtime(
            m,
            |_| a.map(Some),
            |m, ex| crate::elab::command::log_exception(m, ex).map(|()| None),
        )?;
        attrs.extend(a);
    }
    Ok(lean_obj::LArray::from_vec(attrs))
}

/// `elabAttrs attrInstances` (Lean/Elab/Attributes.lean) at `TermElabM`: each instance
/// elaborated (`elabAttr`, outside the exporting scope) at its own reference, an error logged
/// (`logException`) and the instance dropped; interrupts and runtime exceptions propagate (Core's
/// `tryCatch`).
pub fn elab_attrs_term(
    m: &mut lean_types::monad::TermM<'_>,
    attr_instances: &[Syntax],
) -> core::result::Result<lean_obj::LArray<Attribute>, Exception> {
    let mut attrs = Vec::new();
    for attr in attr_instances {
        let a = crate::elab::term::term_elab_m::with_ref(m, attr, |m| {
            crate::elab::mutual_def::with_exporting_term(m, false, |m| elab_attr(m, attr))
        });
        match a {
            Ok(a) => attrs.push(a),
            Err(ex) => {
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone())
                {
                    return Err(ex);
                }
                crate::core::rt::log::log_exception(m, &ex)?;
            }
        }
    }
    Ok(lean_obj::LArray::from_vec(attrs))
}

/// `elabDeclAttrs stx` (`@[attr,*]`) at `CommandElabM`: `elabAttrs stx[1].getSepArgs`.
pub fn elab_decl_attrs_cmd(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: &Syntax,
) -> core::result::Result<lean_obj::LArray<Attribute>, Exception> {
    let insts: Vec<Syntax> = slean_init::core_data::init::meta::defs::syntax_get_sep_args(
        &crate::elab::quot::arg(stx, 1),
    )
    .iter()
    .cloned()
    .collect();
    elab_attrs_cmd(m, &insts).map(|attrs| with_decl_attrs_stx(attrs, stx))
}

/// `elabDeclAttrs stx` (`@[attr,*]`) at `TermElabM`: `elabAttrs stx[1].getSepArgs`.
pub fn elab_decl_attrs_term(
    m: &mut lean_types::monad::TermM<'_>,
    stx: &Syntax,
) -> core::result::Result<lean_obj::LArray<Attribute>, Exception> {
    let insts: Vec<Syntax> = slean_init::core_data::init::meta::defs::syntax_get_sep_args(
        &crate::elab::quot::arg(stx, 1),
    )
    .iter()
    .cloned()
    .collect();
    elab_attrs_term(m, &insts).map(|attrs| with_decl_attrs_stx(attrs, stx))
}

/// v4.37's `.map ({ · with declAttrsStx? := stx })` in `elabDeclAttrs` (Lean/Elab/Attributes.lean):
/// each attribute keeps the whole `@[…]` list, from which `applyAttributesCore` builds the hint
/// to remove an automation attribute from a deprecated declaration
/// (tests/elab/redundantDeprecatedWarnings, deprecated_automation_attr). Nothing up to v4.36.
fn with_decl_attrs_stx(
    attrs: lean_obj::LArray<Attribute>,
    stx: &Syntax,
) -> lean_obj::LArray<Attribute> {
    {
        use lean_types::lean::elab::attributes::AttributeApi as _;
        lean_obj::LArray::from_vec(
            attrs
                .iter()
                .map(|a| {
                    a.clone()
                        .with_decl_attrs_stx_q(lean_types::Option::some(stx.clone()))
                })
                .collect(),
        )
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_elab_insttoformatattribute_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Elab_instToFormatAttribute___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.instToFormatAttribute", module = "Lean.Elab.Attributes")] pub c_l_lean_elab_insttoformatattribute "Lean.Elab.instToFormatAttribute" = { obj(p_l_lean_elab_insttoformatattribute_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.mkAttrKindGlobal", module = "Lean.Elab.Attributes")] pub c_l_lean_elab_mkattrkindglobal "Lean.Elab.mkAttrKindGlobal" = {
        let _x_1 = nat(0);
        let v394_x_1 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v393_x_1 = s("null");
        let v394_x_2 = f_l_lean_name_mkstr1(v393_x_1.clone());
        let v394_x_3 = boxed(2);
        let v395_x_1 = ctor(1, [v394_x_3.clone(), v394_x_2.clone(), v394_x_1.clone()], 0).finish();
        let _x_2 = nat(1);
        let v395_x_3 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v396_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v395_x_3.clone()).push(v395_x_1.clone()));
        let v390_x_1 = s("attrKind");
        let v390_x_2 = s("Term");
        let v390_x_3 = s("Parser");
        let v390_x_4 = s("Lean");
        let v396_x_2 = f_l_lean_name_mkstr4(v390_x_4.clone(), v390_x_3.clone(), v390_x_2.clone(), v390_x_1.clone());
        let v396_x_3 = boxed(2);
        ctor(1, [v396_x_3.clone(), v396_x_2.clone(), v396_x_1.clone()], 0).finish()
    } }
}
