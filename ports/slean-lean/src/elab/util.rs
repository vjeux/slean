//! Port of Lean v4.37.0's `src/Lean/Elab/Util.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): `MacroScopesView.equalScope`/`format`, `getBetterRef`, `Syntax.prettyPrint`, `mkUnusedBaseName`,
//! `expandOptNamedPrio`, `checkSyntaxNodeKindAtCurrentNamespaces` and `syntaxNodeKindOfAttrParam`. The
//! rest of the module stays compiled.

use lean_obj::{HashEq, Value};
use lean_types::init::prelude::{MacroScopesView, MacroScopesViewApi, Name, Syntax};
use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi};
use lean_types::{List, ListApi, OptionApi};

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `MacroScopesView.equalScope a b`: whether two names come from the same lexical scope (their
/// scopes, context and imported prefix agree).
#[lean_obj::lean_export("Lean.MacroScopesView.equalScope", boxed)]
pub fn macro_scopes_view_equal_scope(a: &MacroScopesView, b: &MacroScopesView) -> bool {
    a.scopes().len() == b.scopes().len()
        && a.scopes()
            .iter()
            .zip(b.scopes().iter())
            .all(|(x, y)| x == y)
        && name_beq(a.ctx(), b.ctx())
        && name_beq(a.imported(), b.imported())
}

/// `getBetterRef ref macroStack`: `ref`, or when it has no position the first macro expansion
/// input that has one.
#[lean_obj::lean_export("Lean.Elab.getBetterRef", boxed)]
pub fn get_better_ref(r#ref: &Syntax, macro_stack: &List<MacroStackElem>) -> Syntax {
    if slean_init::core_data::init::prelude::syntax_get_pos_q(r#ref, false)
        .get()
        .is_some()
    {
        return r#ref.clone();
    }
    macro_stack
        .iter()
        .find(|e| {
            slean_init::core_data::init::prelude::syntax_get_pos_q(e.before(), false)
                .get()
                .is_some()
        })
        .map(|e| e.before().clone())
        .unwrap_or_else(|| r#ref.clone())
}

/// `withRef ref x` in `MetaM`: `x` with `replaceRef ref` as the reference.
pub(crate) fn meta_with_ref<R>(
    m: &mut lean_types::monad::MetaM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), |m| f(m))
}

type Format = lean_types::init::data::format::basic::Format;
type MacroResult<T> = lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    T,
>;

/// `Syntax.prettyPrint stx`: the reprinted source (trailing whitespace dropped), else the
/// syntax tree.
#[lean_obj::lean_export("Lean.Syntax.prettyPrint")]
pub fn syntax_pretty_print(stx: Syntax) -> Format {
    let unset = slean_init::core_data::init::meta::defs::syntax_unset_trailing(stx.clone());
    match crate::data::vocab::syntax::reprint(unset).get().cloned() {
        Some(s) => slean_init::core_data::init::data::format::instances::string_to_format(s),
        None => slean_init::core_data::init::data::format::syntax::syntax_format_stx(
            stx,
            lean_types::Option::none(),
            false,
        ),
    }
}

/// `MacroScopesView.format view mainModule`: the name with its macro scopes (the context
/// omitted when it is the main module).
#[lean_obj::lean_export("Lean.MacroScopesView.format", boxed)]
pub fn macro_scopes_view_format(view: MacroScopesView, main_module: &Name) -> Format {
    use lean_types::init::data::format::basic::FormatApi as _;
    use lean_types::init::prelude::NameApi as _;
    let append = |a: &Name, b: &Name| {
        slean_init::core_data::init::prelude::name_append(a.clone(), b.clone())
    };
    let scopes: Vec<lean_obj::Nat> = view.scopes().iter().cloned().collect();
    let n = if scopes.is_empty() {
        view.name().clone()
    } else {
        let base = append(view.name(), view.imported());
        let base = if name_beq(view.ctx(), main_module) {
            base
        } else {
            append(&base, view.ctx())
        };
        scopes.into_iter().fold(base, |acc, s| Name::num(acc, s))
    };
    Format::text(slean_init::core_data::init::data::to_string::name::name_to_string(n, true))
}

/// `mkUnusedBaseName.loop baseName currNamespace idx` (private in Lean): the first
/// `baseName_idx'` (from `idx` on) not declared in the current namespace.
#[lean_obj::lean_export("_private.Lean.Elab.Util.0.Lean.Elab.mkUnusedBaseName.loop", boxed)]
pub fn mk_unused_base_name_loop(
    base_name: Name,
    curr_namespace: Name,
    idx: lean_obj::Nat,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> MacroResult<Name> {
    use lean_types::BoxedApi as _;
    use lean_types::init::prelude::ResultApi as _;
    let mut m = lean_types::monad::MacroM::new(ctx, st);
    let mut idx = idx;
    loop {
        let name = slean_init::core_data::init::meta::defs::name_append_index_after(
            base_name.clone(),
            idx.clone(),
        );
        let full =
            slean_init::core_data::init::prelude::name_append(curr_namespace.clone(), name.clone());
        match macro_has_decl(&mut m, full) {
            Ok(b) if b.get() => idx = idx.add(&lean_obj::Nat::from_u64(1)),
            Ok(_) => return MacroResult::ok(name, m.take_state()),
            Err(e) => return MacroResult::error(e, m.take_state()),
        }
    }
}

/// `mkUnusedBaseName baseName`: `baseName`, or `baseName_i` for the first `i` that is not declared
/// in the current namespace.
#[lean_obj::lean_export("Lean.Elab.mkUnusedBaseName", boxed)]
pub fn mk_unused_base_name(
    base_name: Name,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> MacroResult<Name> {
    use lean_types::BoxedApi as _;
    use lean_types::init::prelude::ResultApi as _;
    let mut m = lean_types::monad::MacroM::new(ctx, st);
    let ns = match macro_get_curr_namespace(&mut m) {
        Ok(ns) => ns,
        Err(e) => return MacroResult::error(e, m.take_state()),
    };
    match macro_has_decl(
        &mut m,
        slean_init::core_data::init::prelude::name_append(ns.clone(), base_name.clone()),
    ) {
        Ok(b) if b.get() => mk_unused_base_name_loop(
            base_name,
            ns,
            lean_obj::Nat::from_u64(1),
            ctx,
            m.take_state(),
        ),
        Ok(_) => MacroResult::ok(base_name, m.take_state()),
        Err(e) => MacroResult::error(e, m.take_state()),
    }
}

/// `expandOptNamedPrio stx`: the priority of `(priority := p)`, the default (1000) when absent.
#[lean_obj::lean_export("Lean.Elab.expandOptNamedPrio", boxed)]
pub fn expand_opt_named_prio(
    stx: &Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> MacroResult<lean_obj::Nat> {
    use lean_types::init::prelude::ResultApi as _;
    if crate::elab::quot::is_none(stx) {
        return MacroResult::ok(lean_obj::Nat::from_u64(1000), st);
    }
    let p = crate::elab::quot::arg(stx, 0);
    if !crate::elab::quot::is_of_kind(
        &p,
        &crate::elab::quot::name(&["Lean", "Parser", "Command", "namedPrio"]),
    ) {
        return ::lean_obj::retype(
            slean_init::core_data::init::prelude::macro_throw_unsupported(ctx, st),
        );
    }
    slean_init::core_data::init::meta::defs::eval_prio(crate::elab::quot::arg(&p, 3), ctx, st)
}

/// `checkSyntaxNodeKindAtCurrentNamespaces k`: `k` resolved as a syntax node kind in the current
/// namespace or one of its parents.
#[lean_obj::lean_export("Lean.Elab.checkSyntaxNodeKindAtCurrentNamespaces", boxed)]
pub fn check_syntax_node_kind_at_current_namespaces(
    m: &mut lean_types::monad::CoreM<'_>,
    k: Name,
) -> core::result::Result<Name, lean_types::lean::exception::Exception> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ns = m.ctx().to_cold().curr_namespace().clone();
    core_check_syntax_node_kind_at_namespaces(m, k, ns)
}

/// `syntaxNodeKindOfAttrParam defaultParserNamespace stx`: the syntax node kind an attribute
/// argument names, in the current namespaces or the default parser namespace.
#[lean_obj::lean_export("Lean.Elab.syntaxNodeKindOfAttrParam", boxed)]
pub fn syntax_node_kind_of_attr_param(
    m: &mut lean_types::monad::CoreM<'_>,
    default_parser_namespace: Name,
    stx: Syntax,
) -> core::result::Result<Name, lean_types::lean::exception::Exception> {
    let recoverable = |e: &lean_types::lean::exception::Exception| {
        !crate::env::exception::is_interrupt(e) && !crate::env::core_m::is_runtime(e.clone())
    };
    let k = crate::env::attributes::get_id(m, stx)?;
    match check_syntax_node_kind_at_current_namespaces(m, k.clone()) {
        Err(e) if recoverable(&e) => {}
        r => return r,
    }
    let full =
        slean_init::core_data::init::prelude::name_append(default_parser_namespace, k.clone());
    match core_check_syntax_node_kind(m, full) {
        Err(e) if recoverable(&e) => {}
        r => return r,
    }
    use lean_types::lean::message::MessageDataApi as _;
    let text = |s: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
    };
    let msg = lean_types::lean::message::MessageData::compose(
        lean_types::lean::message::MessageData::compose(
            text("invalid syntax node kind `"),
            crate::data::vocab::message::message_of_name(k),
        ),
        text("`"),
    );
    core_throw_error(m, msg)
}

/// Direct Rust macro expansion over a precomputed `kind`: skips `lift_macro_m_with` (and all 5
/// `macro_methods` closures) when `MACRO_ATTRIBUTE` has no entries for `kind`, and avoids the
/// second `lift_macro_m` round-trip when expansion succeeds with `Except.ok`.
pub(crate) fn expand_macro_r<H: MacroLiftM>(
    h: &mut H,
    env: lean_types::lean::environment::LeanEnvironment,
    stx: &Syntax,
    kind: &Name,
) -> Result<Option<(Name, Syntax)>, lean_types::lean::exception::Exception> {
    use lean_types::init::prelude::{ExceptView, ExceptionView};
    use lean_types::lean::exception::ExceptionApi as _;
    use lean_types::{OptionApi as _, ProdApi as _};
    type Ex = lean_types::init::prelude::Except<lean_types::init::prelude::Exception, Syntax>;
    let entries = crate::env::keyed_decls_attribute::get_entries(
        crate::lean_globals::lean::elab::util::MACRO_ATTRIBUTE.get(),
        env,
        kind,
    );
    if entries.is_nil() {
        return Ok(None);
    }
    let expanded = lift_macro_m_with(h, |ctx, st| {
        expand_macro_impl_q_entries(&entries, stx.clone(), &ctx, st).into_obj()
    })?;
    let Some(p) = lean_types::Option::<lean_types::Prod<Name, Ex>>::from_obj(expanded)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let decl = p.fst().clone();
    match p.snd().view() {
        ExceptView::Ok { a0 } => Ok(Some((decl, a0.clone()))),
        ExceptView::Error { a0: ex } => {
            let text = |s: &lean_obj::LString| {
                use lean_types::init::data::format::basic::FormatApi as _;
                crate::data::vocab::message::message_of_format(
                    lean_types::init::data::format::basic::Format::text(s.clone()),
                )
            };
            Err(match ex.view() {
                ExceptionView::Error { a0: r#ref, a1: msg } => {
                    if msg.as_str()
                        == slean_init::lean_globals::init::prelude::MAX_REC_DEPTH_ERROR_MESSAGE
                            .get()
                            .as_str()
                    {
                        crate::core::rt::core_m::max_rec_depth_error(r#ref.clone())
                    } else {
                        h.macro_error_at(r#ref.clone(), text(msg))
                    }
                }
                _ => lean_types::lean::exception::Exception::internal(
                    crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
                        .get()
                        .clone(),
                    <lean_types::lean::data::kv_map::KVMap as lean_types::lean::data::kv_map::KVMapApi>::mk(
                        List::nil(),
                    ),
                ),
            })
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!("Except has two constructors"),
    }
}

fn expand_macro_impl_q_entries(
    entries: &List<lean_types::lean::keyed_decls_attribute::AttributeEntry<lean_obj::Obj>>,
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> MacroResult<
    lean_types::Option<
        lean_types::Prod<
            Name,
            lean_types::init::prelude::Except<lean_types::init::prelude::Exception, Syntax>,
        >,
    >,
> {
    use lean_types::ProdApi as _;
    use lean_types::init::prelude::{
        ContextApi as _, ExceptApi as _, ResultApi as _, StateApi as _,
    };
    use lean_types::lean::keyed_decls_attribute::{AttributeEntryApi as _, OLeanEntryApi as _};
    type Ex = lean_types::init::prelude::Except<lean_types::init::prelude::Exception, Syntax>;
    let mut st = st;
    for e in entries.iter() {
        let decl_name = e.to_o_lean_entry().decl_name().clone();
        let fresh = st.macro_scope().clone();
        let st1 = st
            .clone()
            .with_macro_scope(fresh.add(&lean_obj::Nat::from_u64(1)));
        let ctx1 = ctx.clone().with_curr_macro_scope(fresh);
        let r = lean_obj::closure::Closure::cast_ref(e.value()).apply3(
            stx.clone().into_obj(),
            ctx1.into_obj(),
            st1.into_obj(),
        );
        let c = r.ctor().expect("EStateM.Result: a constructor object");
        let (ok, a, s) = (
            c.tag() == 0,
            c.field(0).clone(),
            lean_types::init::prelude::State::from_obj(c.field(1).clone()),
        );
        if ok {
            let s = if e.is_builtin() {
                s
            } else {
                let decls = s.expanded_macro_decls().clone();
                s.with_expanded_macro_decls(List::cons(decl_name.clone(), decls))
            };
            let res = lean_types::Prod::new(decl_name, Ex::ok(Syntax::from_obj(a)));
            return MacroResult::ok(lean_types::Option::some(res), s);
        }
        // `Macro.Exception.unsupportedSyntax` (the boxed constructor 1): try the next macro.
        if a.unbox() == Some(1) {
            st = s;
            continue;
        }
        let res = lean_types::Prod::new(
            decl_name,
            Ex::error(lean_types::init::prelude::Exception::from_obj(a)),
        );
        return MacroResult::ok(lean_types::Option::some(res), s);
    }
    MacroResult::ok(lean_types::Option::none(), st)
}

/// `expandMacroImpl? env stx`: the first macro registered for `stx`'s kind that does not throw
/// `unsupportedSyntax`, with its expansion (under a fresh macro scope) or the exception it threw;
/// a non-builtin macro that expands is recorded in `expandedMacroDecls`.
#[lean_obj::lean_export("Lean.Elab.expandMacroImpl?", boxed)]
pub fn expand_macro_impl_q(
    env: lean_types::lean::environment::LeanEnvironment,
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> MacroResult<
    lean_types::Option<
        lean_types::Prod<
            Name,
            lean_types::init::prelude::Except<lean_types::init::prelude::Exception, Syntax>,
        >,
    >,
> {
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    let entries = crate::env::keyed_decls_attribute::get_entries(
        crate::lean_globals::lean::elab::util::MACRO_ATTRIBUTE.get(),
        env,
        &kind,
    );
    expand_macro_impl_q_entries(&entries, stx, ctx, st)
}

static SYNTAX_NAME: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["Lean", "Syntax"]));

/// `evalSyntaxConstantUnsafe env opts constName` (private in Lean): the value of the `Syntax`
/// constant `constName` (`evalConstCheck`, so a constant of another type is an error).
#[lean_obj::lean_export("_private.Lean.Elab.Util.0.Lean.Elab.evalSyntaxConstantUnsafe", boxed)]
pub fn eval_syntax_constant_unsafe(
    env: lean_types::lean::environment::LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    const_name: Name,
) -> lean_obj::Obj {
    crate::env::environment::eval_const_check(env, opts, SYNTAX_NAME.get().clone(), const_name)
}

/// `mkMacroAttributeUnsafe ref`: the `macro` attribute (builtin `builtin_macro`) of `Macro`s.
#[lean_obj::lean_export("Lean.Elab.mkMacroAttributeUnsafe", io, boxed)]
pub fn mk_macro_attribute_unsafe(
    r#ref: Name,
) -> core::result::Result<
    lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj>,
    lean_types::init::system::io_error::Error,
> {
    use crate::elab::options::name_of;
    use lean_types::init::prelude::NameApi as _;
    crate::elab::util::mk_elab_attribute(
        name_of(&["builtin_macro"]),
        name_of(&["macro"]),
        Name::anonymous(),
        name_of(&["Lean", "Macro"]),
        lean_obj::LString::new("macro"),
        r#ref,
    )
}

mod elab_attribute_imports {
    lean_obj::import! {
        /// `declareBuiltinDocStringAndRanges declName` (`AttrM`).
        pub fn declare_builtin_doc_string_and_ranges(m: &mut lean_types::monad::CoreM<'_>, decl_name: lean_types::init::prelude::Name) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_declareBuiltinDocStringAndRanges"(decl_name, m..2);
        pub pap fn on_added() -> lean_obj::closure::Closure = "l_Lean_Elab_mkElabAttribute___redArg___lam__0___boxed" / 6;
        /// `evalKey` over `parserNamespace`: a closure over the exported symbol (its Rust port,
        /// [`super::mk_elab_attribute_eval_key_entry`]), which images can compact, unlike a Rust closure.
        pub pap fn eval_key(parser_namespace: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_mkElabAttribute___redArg___lam__1___boxed" / 6;
    }
}

/// The `onAdded` of `mkElabAttribute`'s attributes (its `_lam_0`): a builtin elaborator's doc
/// string and ranges are declared.
#[lean_obj::lean_export(
    "Lean.Elab.mkElabAttribute._redArg._lam_0",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn mk_elab_attribute_on_added(
    m: &mut lean_types::monad::CoreM<'_>,
    builtin: u8,
    decl_name: lean_obj::Obj,
    _kind: &lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    if builtin == 0 {
        return Ok(lean_obj::Obj::boxed(0));
    }
    elab_attribute_imports::declare_builtin_doc_string_and_ranges(m, Name::from_obj(decl_name))
}

/// `mkElabAttribute γ attrBuiltinName attrName parserNamespace typeName kind attrDeclName` without
/// its erased type (its `_redArg`): [`mk_elab_attribute`] on raw objects.
#[lean_obj::lean_export("Lean.Elab.mkElabAttribute._redArg", world, boxed)]
pub fn mk_elab_attribute_red_arg(
    attr_builtin_name: lean_obj::Obj,
    attr_name: lean_obj::Obj,
    parser_namespace: lean_obj::Obj,
    type_name: lean_obj::Obj,
    kind: lean_obj::Obj,
    attr_decl_name: lean_obj::Obj,
) -> lean_obj::Obj {
    let r = mk_elab_attribute(
        Name::from_obj(attr_builtin_name),
        Name::from_obj(attr_name),
        Name::from_obj(parser_namespace),
        Name::from_obj(type_name),
        lean_obj::LString::from_obj(kind),
        Name::from_obj(attr_decl_name),
    );
    lean_obj::closure::est_out(
        r.map(lean_obj::Value::into_obj)
            .map_err(lean_obj::Value::into_obj),
    )
}

/// `mkElabAttribute γ attrBuiltinName attrName parserNamespace typeName kind attrDeclName`: the
/// keyed attribute of `kind` elaborators (keys resolved by the compiled `evalKey` lambda, as an
/// `import!` pap).
#[lean_obj::lean_export("Lean.Elab.mkElabAttribute", erased = [0], io, boxed)]
pub fn mk_elab_attribute(
    attr_builtin_name: Name,
    attr_name: Name,
    parser_namespace: Name,
    type_name: Name,
    kind: lean_obj::LString,
    attr_decl_name: Name,
) -> core::result::Result<
    lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj>,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::lean::keyed_decls_attribute::{Def, DefApi as _};
    let descr = lean_obj::LString::new(&format!("{} elaborator", kind.as_str()));
    let def = Def::<lean_obj::Obj>::mk(
        attr_builtin_name,
        attr_name,
        descr,
        type_name,
        elab_attribute_imports::eval_key(parser_namespace.into_obj()).into_obj(),
        elab_attribute_imports::on_added().into_obj(),
    );
    crate::env::keyed_decls_attribute::init(def, attr_decl_name)
}

mod logging_paps {
    lean_obj::import! {
        pub pap fn log(inst1: lean_obj::Obj, inst2: lean_obj::Obj, inst4: lean_obj::Obj, inst5: lean_obj::Obj, inst6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withLogging___redArg___lam__0" / 6;
        pub pap fn nested(inst_monad: lean_obj::Obj, inst_log: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_throwErrorWithNestedErrors___redArg___lam__0" / 3;
        pub pap fn throw_with(msg: lean_obj::Obj, inst_monad: lean_obj::Obj, inst_error: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_throwErrorWithNestedErrors___redArg___lam__1" / 4;
    }
}

/// `withLogging`'s handler (its `_lam_0`): `logException ex`.
#[lean_obj::lean_export("Lean.Elab.withLogging._redArg._lam_0")]
pub fn with_logging_handler(
    inst1: lean_obj::Obj,
    inst2: lean_obj::Obj,
    inst4: lean_obj::Obj,
    inst5: lean_obj::Obj,
    inst6: lean_obj::Obj,
    ex: lean_obj::Obj,
) -> lean_obj::Obj {
    crate::elab::util::log_exception_red_arg(inst1, inst2, inst4, inst5, inst6, ex)
}

/// `withLogging x` without its erased monad (its `_redArg`): `try x catch ex => logException ex`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withLogging._redArg")]
pub fn with_logging_red_arg(
    inst_monad: lean_obj::Obj,
    inst_log: lean_obj::Obj,
    inst_except: lean_obj::Obj,
    inst_add_message_context: lean_obj::Obj,
    inst_options: lean_obj::Obj,
    inst_lift_io: lean_obj::Obj,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{MonadExcept, MonadExceptApi as _};
    let try_catch = MonadExcept::<lean_obj::Obj>::cast_ref(&inst_except)
        .try_catch()
        .clone();
    let h = logging_paps::log(
        inst_monad,
        inst_log,
        inst_add_message_context,
        inst_options,
        inst_lift_io,
    );
    lean_obj::closure::Closure::from_obj(try_catch).into_apply(vec![
        lean_obj::Obj::boxed(0),
        x,
        h.into_obj(),
    ])
}

/// `throwErrorWithNestedErrors`'s per-exception message (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.throwErrorWithNestedErrors._redArg._lam_0")]
pub fn throw_error_with_nested_errors_nested(
    inst_monad: lean_obj::Obj,
    inst_log: lean_obj::Obj,
    ex: lean_obj::Obj,
) -> lean_obj::Obj {
    crate::elab::util::nested_exception_to_message_data_red_arg(inst_monad, inst_log, ex)
}

/// `throwErrorWithNestedErrors`'s `throwError "{msg}, errors {toMessageList msgs}"` (its `_lam_1`).
#[lean_obj::lean_export("Lean.Elab.throwErrorWithNestedErrors._redArg._lam_1")]
pub fn throw_error_with_nested_errors_throw(
    msg: lean_obj::Obj,
    inst_monad: lean_obj::Obj,
    inst_error: lean_obj::Obj,
    msgs: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let m = MessageData::compose(
        MessageData::compose(
            MessageData::from_obj(msg),
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new(", errors "),
            ),
        ),
        crate::data::vocab::message_format::to_message_list(lean_obj::Value::from_obj(msgs)),
    );
    crate::env::exception::throw_error(
        lean_obj::Value::from_obj(inst_monad),
        lean_obj::Value::from_obj(inst_error),
        m,
    )
}

/// `throwErrorWithNestedErrors msg exs` without its erased types (its `_redArg`).
#[lean_obj::lean_export("Lean.Elab.throwErrorWithNestedErrors._redArg")]
pub fn throw_error_with_nested_errors_red_arg(
    inst_error: lean_obj::Obj,
    inst_monad: lean_obj::Obj,
    inst_log: lean_obj::Obj,
    msg: lean_obj::Obj,
    exs: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{Monad, MonadApi as _};
    let to_bind = Monad::<lean_obj::Obj>::cast_ref(&inst_monad)
        .to_bind()
        .clone()
        .into_obj();
    let f = logging_paps::nested(inst_monad.clone(), inst_log);
    let msgs = slean_init::core_data::init::data::array::basic::array_map_m_unsafe(
        lean_obj::Value::from_obj(inst_monad.clone()),
        f.into_obj(),
        lean_obj::Value::from_obj(exs),
    );
    let k = logging_paps::throw_with(msg, inst_monad, inst_error);
    lean_obj::closure::Closure::from_obj(to_bind).into_apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        msgs,
        k.into_obj(),
    ])
}

/// `adaptMacro x stx` without its erased monad (its `_redArg`): `liftMacroM (x stx)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.adaptMacro._redArg")]
pub fn adapt_macro_red_arg(
    inst1: lean_obj::Obj,
    inst2: lean_obj::Obj,
    inst3: lean_obj::Obj,
    inst4: lean_obj::Obj,
    inst5: lean_obj::Obj,
    inst6: lean_obj::Obj,
    inst7: lean_obj::Obj,
    inst8: lean_obj::Obj,
    inst9: lean_obj::Obj,
    x: lean_obj::Obj,
    stx: lean_obj::Obj,
) -> lean_obj::Obj {
    let act = lean_obj::closure::Closure::from_obj(x).into_apply(vec![stx]);
    // `liftMacroM._redArg`: the entry without its erased monads and its unused `MonadLiftT IO m`.
    use lean_obj::Value as _;
    lift_macro_m_entry(
        lean_obj::Value::from_obj(inst1),
        lean_obj::Value::from_obj(inst2),
        lean_obj::Value::from_obj(inst3),
        lean_obj::Value::from_obj(inst4),
        lean_obj::Value::from_obj(inst5),
        lean_obj::Value::from_obj(inst6),
        lean_obj::Value::from_obj(inst7),
        lean_obj::Value::from_obj(inst8),
        lean_obj::Value::from_obj(inst9),
        &lean_obj::Value::from_obj(lean_obj::Obj::boxed(0)),
        act,
    )
}

/// `withLogging x` (its erased monad dropped).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.withLogging", erased = [0])]
pub fn with_logging_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_log: lean_types::lean::log::MonadLog<lean_obj::Obj>,
    inst_except: lean_types::init::prelude::MonadExcept<lean_obj::Obj>,
    inst_add_message_context: lean_types::lean::message::AddMessageContext<lean_obj::Obj>,
    inst_options: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    inst_lift_io: lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    with_logging_red_arg(
        inst_monad.into_obj(),
        inst_log.into_obj(),
        inst_except.into_obj(),
        inst_add_message_context.into_obj(),
        inst_options.into_obj(),
        inst_lift_io.into_obj(),
        x,
    )
}

/// `throwErrorWithNestedErrors msg exs` (its erased types dropped).
#[lean_obj::lean_export("Lean.Elab.throwErrorWithNestedErrors", erased = [0, 1])]
pub fn throw_error_with_nested_errors_entry(
    inst_error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_log: lean_types::lean::log::MonadLog<lean_obj::Obj>,
    msg: lean_types::lean::message::MessageData,
    exs: lean_obj::LArray<lean_types::lean::exception::Exception>,
) -> lean_obj::Obj {
    throw_error_with_nested_errors_red_arg(
        inst_error.into_obj(),
        inst_monad.into_obj(),
        inst_log.into_obj(),
        msg.into_obj(),
        exs.into_obj(),
    )
}

/// `adaptMacro x stx` (its erased monad dropped; the unused `MonadLiftT IO m` instance too, as the
/// compiled code drops it).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.adaptMacro", erased = [0], boxed)]
pub fn adapt_macro_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_macro_adapter: lean_types::lean::elab::util::MonadMacroAdapter<lean_obj::Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst_rec_depth: lean_types::lean::exception::MonadRecDepth<lean_obj::Obj>,
    inst_error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    inst_resolve_name: lean_types::lean::resolve_name::MonadResolveName<lean_obj::Obj>,
    inst_trace: lean_types::lean::util::trace::MonadTrace<lean_obj::Obj>,
    inst_options: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    inst_add_message_context: lean_types::lean::message::AddMessageContext<lean_obj::Obj>,
    _inst_lift_io: &lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>,
    x: lean_obj::Obj,
    stx: Syntax,
) -> lean_obj::Obj {
    adapt_macro_red_arg(
        inst_monad.into_obj(),
        inst_macro_adapter.into_obj(),
        inst_env.into_obj(),
        inst_rec_depth.into_obj(),
        inst_error.into_obj(),
        inst_resolve_name.into_obj(),
        inst_trace.into_obj(),
        inst_options.into_obj(),
        inst_add_message_context.into_obj(),
        x,
        stx.into_obj(),
    )
}

mod log_exception_paps {
    lean_obj::import! {
        pub pap fn log_internal(inst1: lean_obj::Obj, inst2: lean_obj::Obj, inst3: lean_obj::Obj, inst4: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_logException___redArg___lam__0" / 5;
        pub pap fn get_name(id: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_InternalExceptionId_getName___boxed" / 2;
    }
}

/// `logException`'s `logError m!"internal exception: {name}"` (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.logException._redArg._lam_0")]
pub fn log_exception_internal(
    inst1: lean_obj::Obj,
    inst2: lean_obj::Obj,
    inst3: lean_obj::Obj,
    inst4: lean_obj::Obj,
    name: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let msg = MessageData::compose(
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            "internal exception: ",
        )),
        crate::data::vocab::message::message_of_name(Name::from_obj(name)),
    );
    crate::env::log::log_error(
        lean_obj::Value::from_obj(inst1),
        lean_obj::Value::from_obj(inst2),
        lean_obj::Value::from_obj(inst3),
        lean_obj::Value::from_obj(inst4),
        msg,
    )
}

/// `logException ex` without its erased monad (its `_redArg`): an error logged at its reference,
/// an internal exception logged by name unless it is an abort or an interrupt.
#[lean_obj::lean_export("Lean.Elab.logException._redArg")]
pub fn log_exception_red_arg(
    inst_monad: lean_obj::Obj,
    inst_log: lean_obj::Obj,
    inst_add_message_context: lean_obj::Obj,
    inst_options: lean_obj::Obj,
    inst_lift_io: lean_obj::Obj,
    ex: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    use lean_types::lean::exception::{Exception, ExceptionView};
    let m = Monad::<lean_obj::Obj>::cast_ref(&inst_monad);
    let (to_bind, to_pure) = (
        m.to_bind().clone().into_obj(),
        m.to_applicative().to_pure().clone().into_obj(),
    );
    let ex = Exception::from_obj(ex);
    match ex.view() {
        ExceptionView::Error { r#ref, msg } => crate::env::log::log_error_at(
            lean_obj::Value::from_obj(inst_monad.clone()),
            lean_obj::Value::from_obj(inst_log),
            lean_obj::Value::from_obj(inst_add_message_context),
            lean_obj::Value::from_obj(inst_options),
            r#ref.clone(),
            msg.clone(),
        ),
        ExceptionView::Internal { id, .. } => {
            if crate::elab::exception::is_abort_exception_id(id)
                || crate::env::exception::is_interrupt(&ex)
            {
                return lean_obj::closure::Closure::from_obj(to_pure)
                    .into_apply(vec![lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0)]);
            }
            let get = log_exception_paps::get_name(id.clone().into_obj());
            let name = lean_obj::closure::Closure::from_obj(inst_lift_io)
                .into_apply(vec![lean_obj::Obj::boxed(0), get.into_obj()]);
            let k = log_exception_paps::log_internal(
                inst_monad,
                inst_log,
                inst_add_message_context,
                inst_options,
            );
            lean_obj::closure::Closure::from_obj(to_bind).into_apply(vec![
                lean_obj::Obj::boxed(0),
                lean_obj::Obj::boxed(0),
                name,
                k.into_obj(),
            ])
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!("Exception has two constructors"),
    }
}

/// `logException ex` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.logException", erased = [0])]
pub fn log_exception_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_log: lean_types::lean::log::MonadLog<lean_obj::Obj>,
    inst_add_message_context: lean_types::lean::message::AddMessageContext<lean_obj::Obj>,
    inst_options: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    inst_lift_io: lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>,
    ex: lean_types::lean::exception::Exception,
) -> lean_obj::Obj {
    log_exception_red_arg(
        inst_monad.into_obj(),
        inst_log.into_obj(),
        inst_add_message_context.into_obj(),
        inst_options.into_obj(),
        inst_lift_io.into_obj(),
        ex.into_obj(),
    )
}

mod nested_exception_paps {
    lean_obj::import! {
        pub pap fn with_position(ex_pos: lean_obj::Obj, ex: lean_obj::Obj, to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_nestedExceptionToMessageData___redArg___lam__0___boxed" / 4;
        pub pap fn at_pos(ex: lean_obj::Obj, to_pure: lean_obj::Obj, to_bind: lean_obj::Obj, get_file_map: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_nestedExceptionToMessageData___redArg___lam__1___boxed" / 5;
    }
}

/// `nestedExceptionToMessageData`'s `m!"{exPosition.line}:{exPosition.column} {ex.toMessageData}"`
/// (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.nestedExceptionToMessageData._redArg._lam_0", boxed)]
pub fn nested_exception_with_position(
    ex_pos: &lean_obj::Obj,
    ex: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    file_map: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::data::position::PositionApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let p = crate::data::data::position::to_position(
        lean_obj::Value::from_obj(file_map),
        lean_obj::Value::cast_ref(ex_pos),
    );
    use lean_types::init::data::format::basic::FormatApi as _;
    let num = |n: &lean_obj::Nat| {
        crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(lean_obj::LString::new(
                &n.to_string(),
            )),
        )
    };
    let text = |s: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
    };
    let msg = MessageData::compose(
        MessageData::compose(
            MessageData::compose(
                MessageData::compose(num(p.line()), text(":")),
                num(p.column()),
            ),
            text(" "),
        ),
        crate::env::exception::to_message_data(lean_obj::Value::from_obj(ex)),
    );
    lean_obj::closure::Closure::from_obj(to_pure)
        .into_apply(vec![lean_obj::Obj::boxed(0), msg.into_obj()])
}

/// `nestedExceptionToMessageData` after `getRefPos` (its `_lam_1`): the exception's message, with
/// its position in front when it is not at the current reference's.
#[lean_obj::lean_export("Lean.Elab.nestedExceptionToMessageData._redArg._lam_1", boxed)]
pub fn nested_exception_at_pos(
    ex: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    get_file_map: lean_obj::Obj,
    pos: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::{PosRaw, PosRawApi as _};
    use lean_types::lean::exception::Exception;
    let e = Exception::cast_ref(&ex);
    let ex_pos = slean_init::core_data::init::prelude::syntax_get_pos_q(
        &crate::env::exception::get_ref(e),
        false,
    );
    match ex_pos.get().cloned() {
        Some(p) if p.byte_idx() != PosRaw::cast_ref(pos).byte_idx() => {
            let k = nested_exception_paps::with_position(p.into_obj(), ex, to_pure);
            lean_obj::closure::Closure::from_obj(to_bind).into_apply(vec![
                lean_obj::Obj::boxed(0),
                lean_obj::Obj::boxed(0),
                get_file_map,
                k.into_obj(),
            ])
        }
        _ => {
            let msg = crate::env::exception::to_message_data(Exception::from_obj(ex));
            lean_obj::closure::Closure::from_obj(to_pure)
                .into_apply(vec![lean_obj::Obj::boxed(0), msg.into_obj()])
        }
    }
}

/// `nestedExceptionToMessageData ex` without its erased monad (its `_redArg`).
#[lean_obj::lean_export("Lean.Elab.nestedExceptionToMessageData._redArg")]
pub fn nested_exception_to_message_data_red_arg(
    inst_monad: lean_obj::Obj,
    inst_log: lean_obj::Obj,
    ex: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    use lean_types::lean::log::{MonadLog, MonadLogApi as _};
    let m = Monad::<lean_obj::Obj>::cast_ref(&inst_monad);
    let (to_bind, to_pure) = (
        m.to_bind().clone().into_obj(),
        m.to_applicative().to_pure().clone().into_obj(),
    );
    let get_file_map = MonadLog::<lean_obj::Obj>::cast_ref(&inst_log)
        .to_monad_file_map()
        .clone()
        .into_obj();
    let pos = crate::env::log::get_ref_pos(
        lean_obj::Value::from_obj(inst_monad),
        lean_obj::Value::from_obj(inst_log),
    );
    let k = nested_exception_paps::at_pos(ex, to_pure, to_bind.clone(), get_file_map);
    lean_obj::closure::Closure::from_obj(to_bind).into_apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        pos,
        k.into_obj(),
    ])
}

/// `nestedExceptionToMessageData ex` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.nestedExceptionToMessageData", erased = [0])]
pub fn nested_exception_to_message_data_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_log: lean_types::lean::log::MonadLog<lean_obj::Obj>,
    ex: lean_types::lean::exception::Exception,
) -> lean_obj::Obj {
    nested_exception_to_message_data_red_arg(
        inst_monad.into_obj(),
        inst_log.into_obj(),
        ex.into_obj(),
    )
}

mod check_kind_paps {
    lean_obj::import! {
        pub pap fn fail(inst_monad: lean_obj::Obj, inst_error: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_checkSyntaxNodeKind___redArg___lam__0" / 3;
        pub pap fn check_private(k: lean_obj::Obj, fail: lean_obj::Obj, to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_checkSyntaxNodeKind___redArg___lam__1" / 4;
        pub pap fn private_name(k: lean_obj::Obj, fail: lean_obj::Obj, to_pure: lean_obj::Obj, to_bind: lean_obj::Obj, get_env: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_checkSyntaxNodeKind___redArg___lam__2___boxed" / 6;
        pub pap fn try_private(fail: lean_obj::Obj, k: lean_obj::Obj, to_bind: lean_obj::Obj, get_env: lean_obj::Obj, f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_checkSyntaxNodeKind___redArg___lam__3___boxed" / 6;
        pub pap fn check(k: lean_obj::Obj, fail: lean_obj::Obj, to_bind: lean_obj::Obj, get_env: lean_obj::Obj, f: lean_obj::Obj, to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_checkSyntaxNodeKind___redArg___lam__4" / 7;
        pub pap fn at_prefix(inst_monad: lean_obj::Obj, inst_env: lean_obj::Obj, inst_error: lean_obj::Obj, k: lean_obj::Obj, pre: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_checkSyntaxNodeKindAtNamespaces___redArg___lam__0___boxed" / 6;
    }
}

/// `throwError "failed"` (the message of the syntax node kind checks).
fn throw_failed(inst_monad: lean_obj::Obj, inst_error: lean_obj::Obj) -> lean_obj::Obj {
    crate::env::exception::throw_error(
        lean_obj::Value::from_obj(inst_monad),
        lean_obj::Value::from_obj(inst_error),
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            "failed",
        )),
    )
}

/// `checkSyntaxNodeKind`'s failure (its `_lam_0`): `throwError "failed"`.
#[lean_obj::lean_export("Lean.Elab.checkSyntaxNodeKind._redArg._lam_0")]
pub fn check_syntax_node_kind_fail(
    inst_monad: lean_obj::Obj,
    inst_error: lean_obj::Obj,
    _r: lean_obj::Obj,
) -> lean_obj::Obj {
    throw_failed(inst_monad, inst_error)
}

/// `checkSyntaxNodeKind`'s private-name check (its `_lam_1`).
#[lean_obj::lean_export("Lean.Elab.checkSyntaxNodeKind._redArg._lam_1")]
pub fn check_syntax_node_kind_private(
    k: lean_obj::Obj,
    fail: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    env: lean_obj::Obj,
) -> lean_obj::Obj {
    if crate::parser::safe::extension::wrap_entries::is_valid_syntax_node_kind(
        lean_obj::Value::from_obj(env),
        Name::from_obj(k.clone()),
    ) {
        return lean_obj::closure::Closure::from_obj(to_pure)
            .into_apply(vec![lean_obj::Obj::boxed(0), k]);
    }
    lean_obj::closure::Closure::from_obj(fail).into_apply(vec![lean_obj::Obj::boxed(0)])
}

/// `checkSyntaxNodeKind`'s `mkPrivateName (← getEnv) k` (its `_lam_2`).
#[lean_obj::lean_export("Lean.Elab.checkSyntaxNodeKind._redArg._lam_2", boxed)]
pub fn check_syntax_node_kind_private_name(
    k: lean_obj::Obj,
    fail: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    get_env: lean_obj::Obj,
    env: &lean_obj::Obj,
) -> lean_obj::Obj {
    let k =
        crate::core::modifiers::mk_private_name(lean_obj::Value::cast_ref(env), Name::from_obj(k));
    let f = check_kind_paps::check_private(k.into_obj(), fail, to_pure);
    lean_obj::closure::Closure::from_obj(to_bind).into_apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        get_env,
        f.into_obj(),
    ])
}

/// `checkSyntaxNodeKind`'s `if !(← getEnv).isExporting && !isPrivateName k` (its `_lam_3`).
#[lean_obj::lean_export("Lean.Elab.checkSyntaxNodeKind._redArg._lam_3", boxed)]
pub fn check_syntax_node_kind_try_private(
    fail: lean_obj::Obj,
    k: &lean_obj::Obj,
    to_bind: lean_obj::Obj,
    get_env: lean_obj::Obj,
    f: lean_obj::Obj,
    env: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::environment::{LeanEnvironment, LeanEnvironmentApi as _};
    if !LeanEnvironment::cast_ref(env).is_exporting()
        && !crate::core::private_name::is_private_name(Name::cast_ref(k))
    {
        return lean_obj::closure::Closure::from_obj(to_bind).into_apply(vec![
            lean_obj::Obj::boxed(0),
            lean_obj::Obj::boxed(0),
            get_env,
            f,
        ]);
    }
    lean_obj::closure::Closure::from_obj(fail).into_apply(vec![lean_obj::Obj::boxed(0)])
}

/// `checkSyntaxNodeKind`'s first check (its `_lam_4`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.checkSyntaxNodeKind._redArg._lam_4")]
pub fn check_syntax_node_kind_check(
    k: lean_obj::Obj,
    fail: lean_obj::Obj,
    to_bind: lean_obj::Obj,
    get_env: lean_obj::Obj,
    f: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    env: lean_obj::Obj,
) -> lean_obj::Obj {
    if crate::parser::safe::extension::wrap_entries::is_valid_syntax_node_kind(
        lean_obj::Value::from_obj(env),
        Name::from_obj(k.clone()),
    ) {
        return lean_obj::closure::Closure::from_obj(to_pure)
            .into_apply(vec![lean_obj::Obj::boxed(0), k]);
    }
    let g = check_kind_paps::try_private(fail, k, to_bind.clone(), get_env.clone(), f);
    lean_obj::closure::Closure::from_obj(to_bind).into_apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        get_env,
        g.into_obj(),
    ])
}

/// `checkSyntaxNodeKind k` without its erased monad (its `_redArg`): `k` when it is a syntax node
/// kind, else its private version when that is one, else `throwError "failed"`.
#[lean_obj::lean_export("Lean.Elab.checkSyntaxNodeKind._redArg")]
pub fn check_syntax_node_kind_red_arg(
    inst_monad: lean_obj::Obj,
    inst_env: lean_obj::Obj,
    inst_error: lean_obj::Obj,
    k: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi as _};
    let m = Monad::<lean_obj::Obj>::cast_ref(&inst_monad);
    let (to_bind, to_pure) = (
        m.to_bind().clone().into_obj(),
        m.to_applicative().to_pure().clone().into_obj(),
    );
    let get_env = MonadEnv::<lean_obj::Obj>::cast_ref(&inst_env)
        .get_env()
        .clone();
    let fail = check_kind_paps::fail(inst_monad, inst_error).into_obj();
    let f2 = check_kind_paps::private_name(
        k.clone(),
        fail.clone(),
        to_pure.clone(),
        to_bind.clone(),
        get_env.clone(),
    );
    let f4 = check_kind_paps::check(
        k,
        fail,
        to_bind.clone(),
        get_env.clone(),
        f2.into_obj(),
        to_pure,
    );
    lean_obj::closure::Closure::from_obj(to_bind).into_apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        get_env,
        f4.into_obj(),
    ])
}

/// `checkSyntaxNodeKind k` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.checkSyntaxNodeKind", erased = [0])]
pub fn check_syntax_node_kind_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst_error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    k: Name,
) -> lean_obj::Obj {
    check_syntax_node_kind_red_arg(
        inst_monad.into_obj(),
        inst_env.into_obj(),
        inst_error.into_obj(),
        k.into_obj(),
    )
}

/// `checkSyntaxNodeKindAtNamespaces`'s fallback to the parent namespace (its `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.checkSyntaxNodeKindAtNamespaces._redArg._lam_0", boxed)]
pub fn check_syntax_node_kind_at_namespaces_prefix(
    inst_monad: lean_obj::Obj,
    inst_env: lean_obj::Obj,
    inst_error: lean_obj::Obj,
    k: lean_obj::Obj,
    pre: lean_obj::Obj,
    _ex: &lean_obj::Obj,
) -> lean_obj::Obj {
    check_syntax_node_kind_at_namespaces_red_arg(inst_monad, inst_env, inst_error, k, pre)
}

/// `checkSyntaxNodeKindAtNamespaces k ns` without its erased monad (its `_redArg`): `k` checked
/// under `ns` and each of its parents (`<|>`), then at the root.
#[lean_obj::lean_export("Lean.Elab.checkSyntaxNodeKindAtNamespaces._redArg")]
pub fn check_syntax_node_kind_at_namespaces_red_arg(
    inst_monad: lean_obj::Obj,
    inst_env: lean_obj::Obj,
    inst_error: lean_obj::Obj,
    k: lean_obj::Obj,
    ns: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{MonadExceptOfApi as _, NameView};
    use lean_types::lean::exception::{MonadError, MonadErrorApi as _};
    let ns = Name::from_obj(ns);
    match ns.view() {
        NameView::Str { pre, .. } => {
            let try_catch = MonadError::<lean_obj::Obj>::cast_ref(&inst_error)
                .to_monad_except_of()
                .try_catch()
                .clone();
            let h = check_kind_paps::at_prefix(
                inst_monad.clone(),
                inst_env.clone(),
                inst_error.clone(),
                k.clone(),
                pre.clone().into_obj(),
            );
            let full =
                slean_init::core_data::init::prelude::name_append(ns.clone(), Name::from_obj(k));
            let x =
                check_syntax_node_kind_red_arg(inst_monad, inst_env, inst_error, full.into_obj());
            lean_obj::closure::Closure::from_obj(try_catch).into_apply(vec![
                lean_obj::Obj::boxed(0),
                x,
                h.into_obj(),
            ])
        }
        NameView::Anonymous => check_syntax_node_kind_red_arg(inst_monad, inst_env, inst_error, k),
        _ => throw_failed(inst_monad, inst_error),
    }
}

/// `checkSyntaxNodeKindAtNamespaces k ns` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.checkSyntaxNodeKindAtNamespaces", erased = [0])]
pub fn check_syntax_node_kind_at_namespaces_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    inst_error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    k: Name,
    ns: Name,
) -> lean_obj::Obj {
    check_syntax_node_kind_at_namespaces_red_arg(
        inst_monad.into_obj(),
        inst_env.into_obj(),
        inst_error.into_obj(),
        k.into_obj(),
        ns.into_obj(),
    )
}

mod macro_stack_paps {
    lean_obj::import! {
        pub pap fn add(inst_value_bool: lean_obj::Obj, to_pure: lean_obj::Obj, msg_data: lean_obj::Obj, macro_stack: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_addMacroStack___redArg___lam__1___boxed" / 5;
    }
}

/// `MessageData.ofFormat (.text s)`.
fn format_text(s: &str) -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(s)))
}

/// `MessageData.ofFormat .line`.
fn format_line() -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    crate::data::vocab::message::message_of_format(Format::line())
}

/// `addMacroStack`'s fold step (its `_lam_0`): `msgData ++ Format.line ++ "while expanding" ++
/// indentD elem.before`.
#[lean_obj::lean_export("Lean.Elab.addMacroStack._redArg._lam_0")]
pub fn add_macro_stack_while_expanding(
    line: lean_obj::Obj,
    msg_data: lean_obj::Obj,
    elem: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi as _};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let elem = MacroStackElem::from_obj(elem);
    MessageData::compose(
        MessageData::compose(
            MessageData::compose(MessageData::from_obj(msg_data), MessageData::from_obj(line)),
            format_text("while expanding"),
        ),
        crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
            elem.before().clone(),
        )),
    )
    .into_obj()
}

/// `addMacroStack`'s body after `getOptions` (its `_lam_1`): the macro stack appended when
/// `pp.macroStack` is set.
#[lean_obj::lean_export("Lean.Elab.addMacroStack._redArg._lam_1", boxed)]
pub fn add_macro_stack_add(
    _inst_value_bool: lean_obj::Obj,
    to_pure: lean_obj::Obj,
    msg_data: lean_obj::Obj,
    macro_stack: lean_obj::Obj,
    opts: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::util::MacroStackElem;
    let m = add_macro_stack_msg(
        lean_types::lean::data::options::Options::cast_ref(opts),
        lean_types::lean::message::MessageData::from_obj(msg_data),
        &lean_types::List::<MacroStackElem>::from_obj(macro_stack),
    );
    lean_obj::closure::Closure::from_obj(to_pure)
        .into_apply(vec![lean_obj::Obj::boxed(0), m.into_obj()])
}

/// `addMacroStack msgData macroStack` given the options (the body after `getOptions`): the macro
/// stack appended when `pp.macroStack` is set.
pub fn add_macro_stack_msg(
    opts: &lean_types::lean::data::options::Options,
    msg_data: lean_types::lean::message::MessageData,
    stack: &lean_types::List<lean_types::lean::elab::util::MacroStackElem>,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::elab::util::MacroStackElemApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let pp = crate::elab::options::name_of(&["pp", "macroStack"]);
    if !crate::core::rt::options::get_bool(opts, &pp, false) {
        return msg_data;
    }
    let Some(top) = stack.iter().next().cloned() else {
        return msg_data;
    };
    let mut m = MessageData::compose(
        MessageData::compose(
            MessageData::compose(msg_data, format_line()),
            format_text("with resulting expansion"),
        ),
        crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
            top.after().clone(),
        )),
    )
    .into_obj();
    let line = format_line().into_obj();
    for elem in stack.iter() {
        m = add_macro_stack_while_expanding(line.clone(), m, elem.clone().into_obj());
    }
    MessageData::from_obj(m)
}

/// What `AddErrorMessageContext.add` does at `TermElabM` and `CommandElabM` after their
/// `addMessageContext`: the macro stack's better reference, and the stack added to the message.
pub fn add_macro_stack_to_error(
    opts: &lean_types::lean::data::options::Options,
    r: Syntax,
    msg: lean_types::lean::message::MessageData,
    stack: &List<MacroStackElem>,
) -> (Syntax, lean_types::lean::message::MessageData) {
    let msg = add_macro_stack_msg(opts, msg, stack);
    (get_better_ref(&r, stack), msg)
}

/// `addMacroStack msgData macroStack` without its erased monad (its `_redArg`).
#[lean_obj::lean_export("Lean.Elab.addMacroStack._redArg")]
pub fn add_macro_stack_red_arg(
    inst_monad: lean_obj::Obj,
    inst_options: lean_obj::Obj,
    msg_data: lean_obj::Obj,
    macro_stack: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    use lean_types::lean::data::options::{MonadOptions, MonadOptionsApi as _};
    let m = Monad::<lean_obj::Obj>::cast_ref(&inst_monad);
    let (to_bind, to_pure) = (
        m.to_bind().clone().into_obj(),
        m.to_applicative().to_pure().clone().into_obj(),
    );
    let get_options = MonadOptions::<lean_obj::Obj>::cast_ref(&inst_options)
        .get_options()
        .clone();
    let value_bool = crate::lean_globals::lean::data::kv_map::INST_VALUE_BOOL
        .get()
        .clone()
        .into_obj();
    let k = macro_stack_paps::add(value_bool, to_pure, msg_data, macro_stack);
    lean_obj::closure::Closure::from_obj(to_bind).into_apply(vec![
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        get_options,
        k.into_obj(),
    ])
}

/// `addMacroStack msgData macroStack` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.addMacroStack", erased = [0])]
pub fn add_macro_stack_entry(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_options: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    msg_data: lean_types::lean::message::MessageData,
    macro_stack: lean_types::List<lean_types::lean::elab::util::MacroStackElem>,
) -> lean_obj::Obj {
    add_macro_stack_red_arg(
        inst_monad.into_obj(),
        inst_options.into_obj(),
        msg_data.into_obj(),
        macro_stack.into_obj(),
    )
}

mod macro_adapter_paps {
    lean_obj::import! {
        pub pap fn set_next(set_next_macro_scope: lean_obj::Obj, lift: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_instMonadMacroAdapterOfMonadLiftOfMonadQuotation___redArg___lam__0" / 3;
    }
}

/// `instMonadMacroAdapterOfMonadLiftOfMonadQuotation`'s adapter of `inst_adapter`'s monad lifted
/// through the monad lifts `lifts`, innermost first, with `inst_quotation`: what the compiled
/// `inferInstance` of a transformer stack builds (`Term.instMonadMacroAdapterTermElabM`).
pub(crate) fn lift_monad_macro_adapter(
    inst_adapter: lean_obj::Obj,
    lifts: &[lean_obj::Obj],
    inst_quotation: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::util::{MonadMacroAdapter, MonadMacroAdapterApi as _};
    let a = MonadMacroAdapter::<lean_obj::Obj>::from_obj(inst_adapter);
    let mut get = a.get_next_macro_scope().clone();
    let mut set = a.set_next_macro_scope().clone();
    for lift in lifts {
        get = lean_obj::closure::Closure::cast_ref(lift).apply(vec![lean_obj::Obj::boxed(0), get]);
        set = macro_adapter_paps::set_next(set, lift.clone()).into_obj();
    }
    MonadMacroAdapter::<lean_obj::Obj>::mk(lean_obj::Value::from_obj(inst_quotation), get, set)
        .into_obj()
}

/// The lifted `setNextMacroScope` (its `_lam_0`): `liftM (setNextMacroScope s)`.
#[lean_obj::lean_export(
    "Lean.Elab.instMonadMacroAdapterOfMonadLiftOfMonadQuotation._redArg._lam_0"
)]
pub fn inst_monad_macro_adapter_lift_set_next(
    set_next_macro_scope: lean_obj::Obj,
    lift: lean_obj::Obj,
    s: lean_obj::Obj,
) -> lean_obj::Obj {
    let x = lean_obj::closure::Closure::from_obj(set_next_macro_scope).into_apply(vec![s]);
    lean_obj::closure::Closure::from_obj(lift).into_apply(vec![lean_obj::Obj::boxed(0), x])
}

/// `instMonadMacroAdapterOfMonadLiftOfMonadQuotation` without its erased monads (its `_redArg`):
/// the adapter of `m` lifted to `n`.
#[lean_obj::lean_export("Lean.Elab.instMonadMacroAdapterOfMonadLiftOfMonadQuotation._redArg")]
pub fn inst_monad_macro_adapter_lift_red_arg(
    lift: lean_obj::Obj,
    inst_quotation: lean_obj::Obj,
    inst_adapter: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::elab::util::{MonadMacroAdapter, MonadMacroAdapterApi as _};
    let a = MonadMacroAdapter::<lean_obj::Obj>::from_obj(inst_adapter);
    let get = lean_obj::closure::Closure::cast_ref(&lift).apply(vec![
        lean_obj::Obj::boxed(0),
        a.get_next_macro_scope().clone(),
    ]);
    let set = macro_adapter_paps::set_next(a.set_next_macro_scope().clone(), lift);
    MonadMacroAdapter::<lean_obj::Obj>::mk(
        lean_obj::Value::from_obj(inst_quotation),
        get,
        set.into_obj(),
    )
    .into_obj()
}

/// `instMonadMacroAdapterOfMonadLiftOfMonadQuotation` (its erased monads dropped).
#[lean_obj::lean_export("Lean.Elab.instMonadMacroAdapterOfMonadLiftOfMonadQuotation", erased = [0, 1])]
pub fn inst_monad_macro_adapter_lift_entry(
    lift: lean_types::init::prelude::MonadLift<lean_obj::Obj>,
    inst_quotation: lean_types::init::prelude::MonadQuotation<lean_obj::Obj>,
    inst_adapter: lean_types::lean::elab::util::MonadMacroAdapter<lean_obj::Obj>,
) -> lean_types::lean::elab::util::MonadMacroAdapter<lean_obj::Obj> {
    lean_obj::Value::from_obj(inst_monad_macro_adapter_lift_red_arg(
        lift.into_obj(),
        inst_quotation.into_obj(),
        inst_adapter.into_obj(),
    ))
}

/// What `liftMacroM` reads and does in its monad (Lean's instances of `MonadMacroAdapter`,
/// `MonadEnv`, `MonadRecDepth`, `MonadError`, `MonadResolveName`, `MonadTrace`, `MonadOptions`,
/// `AddMessageContext` and `MonadLiftT IO` there). [`lift_macro_m`] runs a `MacroM` action with
/// them.
pub trait MacroLiftM {
    /// `getEnv`.
    fn macro_env(&mut self) -> lean_types::lean::environment::LeanEnvironment;
    /// `getOptions`.
    fn macro_options(&mut self) -> lean_types::lean::data::options::Options;
    /// `getCurrNamespace`.
    fn macro_curr_namespace(&mut self) -> Name;
    /// `getOpenDecls`.
    fn macro_open_decls(&mut self) -> List<lean_types::lean::data::open_decl::OpenDecl>;
    /// `getRef`.
    fn macro_ref(&mut self) -> Syntax;
    /// `MonadQuotation.getCurrMacroScope`.
    fn macro_curr_macro_scope(&mut self) -> lean_obj::Nat;
    /// `MonadQuotation.getContext`.
    fn macro_quot_context(&mut self) -> Name;
    /// `MonadRecDepth.getRecDepth`.
    fn macro_rec_depth(&mut self) -> lean_obj::Nat;
    /// `MonadRecDepth.getMaxRecDepth`.
    fn macro_max_rec_depth(&mut self) -> lean_obj::Nat;
    /// `MonadMacroAdapter.getNextMacroScope`.
    fn next_macro_scope(&mut self) -> lean_obj::Nat;
    /// `MonadMacroAdapter.setNextMacroScope s`.
    fn set_next_macro_scope(&mut self, s: lean_obj::Nat);
    /// The exception `throwErrorAt ref msg` throws.
    fn macro_error_at(
        &mut self,
        r: Syntax,
        msg: lean_types::lean::message::MessageData,
    ) -> lean_types::lean::exception::Exception;
    /// `recordExtraModUseFromDecl (isMeta := true) declName`.
    fn macro_record_extra_mod_use(
        &mut self,
        decl_name: Name,
    ) -> Result<(), lean_types::lean::exception::Exception>;
    /// `trace cls fun _ => msg`.
    fn macro_trace(
        &mut self,
        cls: Name,
        msg: lean_types::lean::message::MessageData,
    ) -> Result<(), lean_types::lean::exception::Exception>;
}

/// `liftMacroM`'s instances at `CoreM` (Lean v4.37.0's `instance : MonadMacroAdapter CoreM`: the
/// next macro scope is Core's state's).
impl MacroLiftM for lean_types::monad::CoreM<'_> {
    fn macro_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        use lean_types::lean::core_m::StateApi as _;
        self.with_state(|s| s.env().clone())
    }
    fn macro_options(&mut self) -> lean_types::lean::data::options::Options {
        crate::env::core_m_ops::checked_options(self.ctx())
    }
    fn macro_curr_namespace(&mut self) -> Name {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.ctx().to_cold().curr_namespace().clone()
    }
    fn macro_open_decls(&mut self) -> List<lean_types::lean::data::open_decl::OpenDecl> {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.ctx().to_cold().open_decls().clone()
    }
    fn macro_ref(&mut self) -> Syntax {
        use lean_types::lean::core_m::ContextApi as _;
        self.ctx().r#ref().clone()
    }
    fn macro_curr_macro_scope(&mut self) -> lean_obj::Nat {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.ctx().to_cold().curr_macro_scope().clone()
    }
    fn macro_quot_context(&mut self) -> Name {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.ctx().to_cold().quot_context().clone()
    }
    fn macro_rec_depth(&mut self) -> lean_obj::Nat {
        use lean_types::lean::core_m::ContextApi as _;
        self.ctx().curr_rec_depth().clone()
    }
    fn macro_max_rec_depth(&mut self) -> lean_obj::Nat {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        self.ctx().to_cold().max_rec_depth().clone()
    }
    fn next_macro_scope(&mut self) -> lean_obj::Nat {
        use lean_types::lean::core_m::StateApi as _;
        self.with_state(|s| s.next_macro_scope().clone())
    }
    fn set_next_macro_scope(&mut self, n: lean_obj::Nat) {
        use lean_types::lean::core_m::StateApi as _;
        self.state().update(|s| s.with_next_macro_scope(n));
    }
    fn macro_error_at(
        &mut self,
        r: Syntax,
        msg: lean_types::lean::message::MessageData,
    ) -> lean_types::lean::exception::Exception {
        use crate::core::rt::core_m::CoreOps as _;
        match self.with_ref(r, |c| {
            crate::core::rt::monad_env::throw_error::<_, ()>(c, msg)
        }) {
            Err(e) => e,
            Ok(()) => unreachable!("throwError returns no value"),
        }
    }
    fn macro_record_extra_mod_use(
        &mut self,
        decl_name: Name,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::env::extra_mod_uses::record_extra_mod_use_from_decl(self, &decl_name, true)
    }
    fn macro_trace(
        &mut self,
        cls: Name,
        msg: lean_types::lean::message::MessageData,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::core::rt::trace::trace(self, &cls, || msg)
    }
}

/// An `EStateM.Result` of `MacroM`: `ok a s`.
fn macro_ok(a: lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::init::prelude::ResultApi as _;
    MacroResult::<lean_obj::Obj>::ok(a, lean_types::init::prelude::State::from_obj(s)).into_obj()
}

/// The `Macro.Methods` of `liftMacroM` (its `_lam_4` to `_lam_7` and `getCurrNamespace`), over the
/// environment, options, namespace and open declarations it read.
fn macro_methods(
    env: lean_types::lean::environment::LeanEnvironment,
    opts: lean_types::lean::data::options::Options,
    ns: Name,
    open_decls: List<lean_types::lean::data::open_decl::OpenDecl>,
) -> lean_types::init::prelude::Methods {
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::{ExceptView, MethodsApi as _, ResultApi as _, ResultView};
    use lean_types::{OptionApi as _, ProdApi as _};
    // expandMacro? := fun stx => do match (← expandMacroImpl? env stx) with
    //   | some (_, stx?) => liftExcept stx? | none => return none
    let expand = Closure::from_fn_with(vec![env.clone().into_obj()], 3, |c, mut args| {
        let stx = Syntax::from_obj(args[0].take());
        let st = lean_types::init::prelude::State::from_obj(args[2].take());
        let env = lean_types::lean::environment::LeanEnvironment::cast_ref(&c[0]).clone();
        let ctx = lean_types::init::prelude::Context::cast_ref(&args[1]);
        let r = expand_macro_impl_q(env, stx, ctx, st);
        let out = match r.view() {
            ResultView::Ok { a0, a1 } => match a0.get() {
                None => macro_ok(
                    lean_types::Option::<Syntax>::none().into_obj(),
                    a1.clone().into_obj(),
                ),
                Some(p) => match p.snd().view() {
                    ExceptView::Ok { a0: stx } => macro_ok(
                        lean_types::Option::some(stx.clone()).into_obj(),
                        a1.clone().into_obj(),
                    ),
                    ExceptView::Error { a0: ex } => {
                        MacroResult::<lean_obj::Obj>::error(ex.clone(), a1.clone()).into_obj()
                    }
                    #[allow(unreachable_patterns)]
                    _ => unreachable!("Except has two constructors"),
                },
            },
            _ => return r.into_obj(),
        };
        out
    });
    // getCurrNamespace := return currNamespace
    let get_ns = Closure::from_fn_with(vec![ns.clone().into_obj()], 2, |c, mut args| {
        macro_ok(c[0].take(), args[1].take())
    });
    // hasDecl := fun declName => do let env := env.setExporting false
    //   return env.contains (mkPrivateName env declName) || env.contains (privateToUserName declName)
    let has_decl = Closure::from_fn_with(vec![env.clone().into_obj()], 3, |c, mut args| {
        let env = crate::env::environment::set_exporting(
            lean_types::lean::environment::LeanEnvironment::cast_ref(&c[0]).clone(),
            false,
        );
        let decl = Name::from_obj(args[0].take());
        let r = crate::env::environment::contains(
            env.clone(),
            crate::core::modifiers::mk_private_name(&env, decl.clone()),
            true,
        ) || crate::env::environment::contains(
            env,
            crate::core::private_name::private_to_user_name(decl),
            true,
        );
        macro_ok(lean_obj::Obj::boxed(r as usize), args[2].clone())
    });
    // resolveNamespace := fun n => return ResolveName.resolveNamespace env currNamespace openDecls n
    let caps = vec![
        env.clone().into_obj(),
        ns.clone().into_obj(),
        open_decls.clone().into_obj(),
    ];
    let resolve_ns = Closure::from_fn_with(caps, 3, |c, mut args| {
        let r = crate::env::resolve_name::resolve_namespace(
            lean_types::lean::environment::LeanEnvironment::cast_ref(&c[0]).clone(),
            Name::cast_ref(&c[1]).clone(),
            List::<lean_types::lean::data::open_decl::OpenDecl>::cast_ref(&c[2]).clone(),
            Name::from_obj(args[0].take()),
        );
        macro_ok(r.into_obj(), args[2].take())
    });
    // resolveGlobalName := fun n => return ResolveName.resolveGlobalName env opts currNamespace openDecls n
    let caps = vec![
        env.into_obj(),
        opts.into_obj(),
        ns.into_obj(),
        open_decls.into_obj(),
    ];
    let resolve_global = Closure::from_fn_with(caps, 3, |c, mut args| {
        let r = crate::env::resolve_name::resolve_global_name(
            lean_types::lean::environment::LeanEnvironment::cast_ref(&c[0]).clone(),
            lean_types::lean::data::options::Options::cast_ref(&c[1]),
            Name::cast_ref(&c[2]).clone(),
            List::<lean_types::lean::data::open_decl::OpenDecl>::cast_ref(&c[3]).clone(),
            Name::from_obj(args[0].take()),
        );
        macro_ok(r.into_obj(), args[2].take())
    });
    lean_types::init::prelude::Methods::mk(
        expand.into_obj(),
        get_ns.into_obj(),
        has_decl.into_obj(),
        resolve_ns.into_obj(),
        resolve_global.into_obj(),
    )
}

/// `liftMacroM x` (Lean.Elab.Util) in a monad with [`MacroLiftM`]: `x` run with the macro methods
/// over the monad's environment and names, its reference, macro scopes and recursion depth; an
/// `unsupportedSyntax` exception becomes `throwUnsupportedSyntax`, a macro error at the maximum
/// recursion depth `throwMaxRecDepthAt`, any other `throwErrorAt`; on success the expanded macros'
/// modules are recorded, the next macro scope is stored and the macro's traces added, oldest
/// first.
pub fn lift_macro_m<H: MacroLiftM>(
    h: &mut H,
    x: &lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    lift_macro_m_with(h, |ctx, st| {
        lean_obj::closure::Closure::cast_ref(x).apply(vec![ctx.into_obj(), st.into_obj()])
    })
}

/// The instances [`lift_macro_m_entry`]'s continuations capture, and then what it reads, in order:
/// indices into their `caps`.
mod lift_caps {
    pub const MONAD: usize = 0;
    pub const ADAPTER: usize = 1;
    pub const ENV_INST: usize = 2;
    pub const REC_DEPTH: usize = 3;
    pub const ERROR: usize = 4;
    pub const RESOLVE: usize = 5;
    pub const TRACE: usize = 6;
    pub const OPTIONS: usize = 7;
    pub const MSG_CTX: usize = 8;
    pub const X: usize = 9;
    /// The values read, in `liftMacroM`'s order: the environment, the options, the current
    /// namespace, the open declarations, the reference, the current macro scope, the quotation
    /// context, the recursion depth, the maximum recursion depth, the next macro scope.
    pub const READ: usize = 10;
    pub const N_READ: usize = 10;
}

/// `liftMacroM x` over its instances (Lean.Elab.Util; its erased monad and type dropped), as
/// compiled code calls it (`adaptMacro`, and user code that inlines it): [`lift_macro_m_with`]'s
/// steps through the monad's dictionaries. It reads the environment, options, namespace and open
/// declarations, the reference (`MonadError`'s), the macro scope and quotation context
/// (`MonadMacroAdapter`'s `MonadQuotation`), the recursion depths and the next macro scope, in
/// that order; runs `x` with the macro methods over them; then throws as `liftMacroM` does
/// (`throwUnsupportedSyntax`, `throwMaxRecDepthAt`, `throwErrorAt`), or records the expanded
/// macros' modules (`recordExtraModUseFromDecl (isMeta := true)`), stores the next macro scope
/// and traces the macro's messages, oldest first, before returning the value. `MonadLiftT IO m`
/// is unused, as in Lean's. Its `_redArg` (which `adaptMacro` calls) is this entry, through the
/// export glue.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.liftMacroM", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6, x7, x8, x9, x10, x12))]
pub fn lift_macro_m_entry(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    adapter: lean_types::lean::elab::util::MonadMacroAdapter<lean_obj::Obj>,
    menv: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    rec_depth: lean_types::lean::exception::MonadRecDepth<lean_obj::Obj>,
    error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    resolve: lean_types::lean::resolve_name::MonadResolveName<lean_obj::Obj>,
    trace: lean_types::lean::util::trace::MonadTrace<lean_obj::Obj>,
    options: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    msg_ctx: lean_types::lean::message::AddMessageContext<lean_obj::Obj>,
    _lift_io: &lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>,
    x: lean_obj::Obj,
) -> lean_obj::Obj {
    let caps = vec![
        monad.into_obj(),
        adapter.into_obj(),
        menv.into_obj(),
        rec_depth.into_obj(),
        error.into_obj(),
        resolve.into_obj(),
        trace.into_obj(),
        options.into_obj(),
        msg_ctx.into_obj(),
        x,
    ];
    lift_macro_m_read(caps)
}

/// The next read of [`lift_macro_m_entry`] (`caps` holds the instances and the earlier reads),
/// then the one after, then the run.
fn lift_macro_m_read(caps: Vec<lean_obj::Obj>) -> lean_obj::Obj {
    use lean_types::init::prelude::{
        MonadQuotation, MonadQuotationApi as _, MonadRef, MonadRefApi as _,
    };
    use lean_types::lean::data::options::{MonadOptions, MonadOptionsApi as _};
    use lean_types::lean::elab::util::{MonadMacroAdapter, MonadMacroAdapterApi as _};
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi as _};
    use lean_types::lean::exception::{
        MonadError, MonadErrorApi as _, MonadRecDepth, MonadRecDepthApi as _,
    };
    use lean_types::lean::resolve_name::{MonadResolveName, MonadResolveNameApi as _};
    use lift_caps::*;
    let i = caps.len() - READ;
    if i == N_READ {
        return lift_macro_m_run(&caps);
    }
    let quotation = |c: &[lean_obj::Obj]| -> MonadQuotation<lean_obj::Obj> {
        MonadMacroAdapter::<lean_obj::Obj>::cast_ref(&c[ADAPTER])
            .to_monad_quotation()
            .clone()
    };
    let action = match i {
        0 => MonadEnv::<lean_obj::Obj>::cast_ref(&caps[ENV_INST])
            .get_env()
            .clone(),
        1 => MonadOptions::<lean_obj::Obj>::cast_ref(&caps[OPTIONS])
            .get_options()
            .clone(),
        2 => MonadResolveName::<lean_obj::Obj>::cast_ref(&caps[RESOLVE])
            .get_curr_namespace()
            .clone(),
        3 => MonadResolveName::<lean_obj::Obj>::cast_ref(&caps[RESOLVE])
            .get_open_decls()
            .clone(),
        4 => {
            let r: MonadRef<lean_obj::Obj> = MonadError::<lean_obj::Obj>::cast_ref(&caps[ERROR])
                .to_monad_ref()
                .clone();
            r.get_ref().clone()
        }
        5 => quotation(&caps).get_curr_macro_scope().clone(),
        6 => quotation(&caps).get_context().clone(),
        7 => MonadRecDepth::<lean_obj::Obj>::cast_ref(&caps[REC_DEPTH])
            .get_rec_depth()
            .clone(),
        8 => MonadRecDepth::<lean_obj::Obj>::cast_ref(&caps[REC_DEPTH])
            .get_max_rec_depth()
            .clone(),
        _ => MonadMacroAdapter::<lean_obj::Obj>::cast_ref(&caps[ADAPTER])
            .get_next_macro_scope()
            .clone(),
    };
    let d = crate::data::monad::Dict::of(&caps[MONAD]);
    d.bind_with(action, caps, |c, v| {
        let mut caps = c.to_vec();
        caps.push(v);
        lift_macro_m_read(caps)
    })
}

/// [`lift_macro_m_entry`] once everything is read: `x` run, and its result turned into the
/// monad's.
fn lift_macro_m_run(c: &[lean_obj::Obj]) -> lean_obj::Obj {
    use lean_types::ProdApi as _;
    use lean_types::init::prelude::{ContextApi as _, ExceptionView, ResultView, StateApi as _};
    use lean_types::lean::elab::util::{MonadMacroAdapter, MonadMacroAdapterApi as _};
    use lean_types::lean::exception::{MonadError, MonadErrorApi as _};
    use lift_caps::*;
    let r = |k: usize| c[READ + k].clone();
    let methods = macro_methods(
        Value::from_obj(r(0)),
        Value::from_obj(r(1)),
        Name::from_obj(r(2)),
        Value::from_obj(r(3)),
    );
    // `Macro.Context`: methods, quotation context, macro scope, recursion depths, reference.
    let ctx = lean_types::init::prelude::Context::mk(
        methods.into_obj(),
        Value::from_obj(r(6)),
        Value::from_obj(r(5)),
        Value::from_obj(r(7)),
        Value::from_obj(r(8)),
        Value::from_obj(r(4)),
    );
    let st = lean_types::init::prelude::State::mk(Value::from_obj(r(9)), List::nil(), List::nil());
    let res =
        lean_obj::closure::Closure::cast_ref(&c[X]).apply(vec![ctx.into_obj(), st.into_obj()]);
    let res = lean_types::init::prelude::Result::<
        lean_types::init::prelude::Exception,
        lean_types::init::prelude::State,
        lean_obj::Obj,
    >::from_obj(res);
    let error = MonadError::<lean_obj::Obj>::cast_ref(&c[ERROR]);
    let text = |s: &lean_obj::LString| {
        use lean_types::init::data::format::basic::FormatApi as _;
        crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(s.clone()),
        )
    };
    match res.view() {
        ResultView::Error { a0: ex, .. } => match ex.view() {
            ExceptionView::Error { a0: r#ref, a1: msg } => {
                if msg.as_str()
                    == slean_init::lean_globals::init::prelude::MAX_REC_DEPTH_ERROR_MESSAGE
                        .get()
                        .as_str()
                {
                    crate::env::exception::throw_max_rec_depth_at(error.clone(), r#ref.clone())
                } else {
                    crate::env::exception::throw_error_at(
                        Value::from_obj(c[MONAD].clone()),
                        error.clone(),
                        r#ref.clone(),
                        text(msg),
                    )
                }
            }
            _ => {
                crate::elab::exception::throw_unsupported_syntax(error.to_monad_except_of().clone())
            }
        },
        ResultView::Ok { a0: a, a1: s } => {
            let d = crate::data::monad::Dict::of(&c[MONAD]);
            let decls: Vec<lean_obj::Obj> = s
                .expanded_macro_decls()
                .iter()
                .map(|n| n.clone().into_obj())
                .collect();
            // the traces, oldest first, as `(class, message)` pairs
            let traces: Vec<lean_obj::Obj> = {
                let msgs: Vec<_> = s.trace_msgs().iter().cloned().collect();
                msgs.into_iter()
                    .rev()
                    .map(|m| {
                        lean_types::Prod::<Name, lean_types::lean::message::MessageData>::new(
                            m.fst().clone(),
                            text(m.snd()),
                        )
                        .into_obj()
                    })
                    .collect()
            };
            let set_scope = lean_obj::closure::Closure::cast_ref(
                MonadMacroAdapter::<lean_obj::Obj>::cast_ref(&c[ADAPTER]).set_next_macro_scope(),
            )
            .apply1(s.macro_scope().clone().into_obj());
            // the instances, then the traces, the scope's update and the value
            let mut caps = c[..X].to_vec();
            caps.push(lean_obj::LArray::from_vec(traces).into_obj());
            caps.push(set_scope);
            caps.push(a.clone());
            let recorded = d.fold_with(
                lean_obj::LArray::from_vec(decls),
                0,
                lean_obj::Obj::boxed(0),
                c[..X].to_vec(),
                lift_macro_m_record,
            );
            d.bind_with(recorded, caps, |c, _| {
                let d = crate::data::monad::Dict::of(&c[MONAD]);
                let set_scope = c[c.len() - 2].clone();
                d.bind_with(set_scope, c.to_vec(), |c, _| {
                    let d = crate::data::monad::Dict::of(&c[MONAD]);
                    let n = c.len();
                    let traced = d.fold_with(
                        lean_obj::LArray::from_obj(c[n - 3].clone()),
                        0,
                        lean_obj::Obj::boxed(0),
                        c[..X].to_vec(),
                        lift_macro_m_trace,
                    );
                    d.bind_with(traced, vec![c[MONAD].clone(), c[n - 1].clone()], |c, _| {
                        crate::data::monad::Dict::of(&c[0]).pure(c[1].take())
                    })
                })
            })
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!("EStateM.Result has two constructors"),
    }
}

/// `recordExtraModUseFromDecl (isMeta := true) n` for an expanded macro's declaration `n`
/// ([`lift_macro_m_run`]'s fold; `c`: the instances).
fn lift_macro_m_record(
    _: &crate::data::monad::Dict,
    c: &[lean_obj::Obj],
    _: lean_obj::Obj,
    n: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::exception::{MonadError, MonadErrorApi as _};
    use lift_caps::*;
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl_m(
        Value::from_obj(c[MONAD].clone()),
        Value::from_obj(c[ENV_INST].clone()),
        Value::from_obj(c[TRACE].clone()),
        Value::from_obj(c[OPTIONS].clone()),
        MonadError::<lean_obj::Obj>::cast_ref(&c[ERROR])
            .to_monad_ref()
            .clone(),
        Value::from_obj(c[MSG_CTX].clone()),
        Name::from_obj(n.clone()),
        true,
    )
}

/// `trace cls fun _ => msg` for one of the macro's traces, a `(cls, msg)` pair
/// ([`lift_macro_m_run`]'s fold; `c`: the instances).
fn lift_macro_m_trace(
    _: &crate::data::monad::Dict,
    c: &[lean_obj::Obj],
    _: lean_obj::Obj,
    m: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::ProdApi as _;
    use lean_types::lean::exception::{MonadError, MonadErrorApi as _};
    use lift_caps::*;
    let m = lean_types::Prod::<Name, lean_types::lean::message::MessageData>::cast_ref(m);
    let msg =
        lean_obj::closure::Closure::from_fn_with(vec![m.snd().clone().into_obj()], 1, |c, _| {
            c[0].take()
        });
    crate::data::util::trace::trace(
        Value::from_obj(c[MONAD].clone()),
        Value::from_obj(c[TRACE].clone()),
        MonadError::<lean_obj::Obj>::cast_ref(&c[ERROR])
            .to_monad_ref()
            .clone(),
        Value::from_obj(c[MSG_CTX].clone()),
        Value::from_obj(c[OPTIONS].clone()),
        m.fst().clone(),
        msg.into_obj(),
    )
}

/// [`lift_macro_m`] of a `MacroM` computation given as a Rust function of the macro context and
/// state, giving the `EStateM.Result` object.
pub fn lift_macro_m_with<H: MacroLiftM>(
    h: &mut H,
    x: impl FnOnce(
        lean_types::init::prelude::Context,
        lean_types::init::prelude::State,
    ) -> lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_types::ProdApi as _;
    use lean_types::init::prelude::{ContextApi as _, ExceptionView, ResultView, StateApi as _};
    use lean_types::lean::exception::ExceptionApi as _;
    let env = h.macro_env();
    let opts = h.macro_options();
    let ns = h.macro_curr_namespace();
    let open_decls = h.macro_open_decls();
    let methods = macro_methods(env, opts, ns, open_decls);
    let ctx = lean_types::init::prelude::Context::mk(
        methods.into_obj(),
        h.macro_quot_context(),
        h.macro_curr_macro_scope(),
        h.macro_rec_depth(),
        h.macro_max_rec_depth(),
        h.macro_ref(),
    );
    let st = lean_types::init::prelude::State::mk(h.next_macro_scope(), List::nil(), List::nil());
    let r = x(ctx, st);
    let r = lean_types::init::prelude::Result::<
        lean_types::init::prelude::Exception,
        lean_types::init::prelude::State,
        lean_obj::Obj,
    >::from_obj(r);
    let text = |s: &lean_obj::LString| {
        use lean_types::init::data::format::basic::FormatApi as _;
        crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(s.clone()),
        )
    };
    match r.view() {
        ResultView::Error { a0: ex, .. } => Err(match ex.view() {
            ExceptionView::Error { a0: r#ref, a1: msg } => {
                if msg.as_str() == slean_init::lean_globals::init::prelude::MAX_REC_DEPTH_ERROR_MESSAGE.get().as_str() {
                    crate::core::rt::core_m::max_rec_depth_error(r#ref.clone())
                } else {
                    h.macro_error_at(r#ref.clone(), text(msg))
                }
            }
            // throwUnsupportedSyntax
            _ => lean_types::lean::exception::Exception::internal(
                crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID.get().clone(),
                <lean_types::lean::data::kv_map::KVMap as lean_types::lean::data::kv_map::KVMapApi>::mk(List::nil()),
            ),
        }),
        ResultView::Ok { a0: a, a1: s } => {
            for n in s.expanded_macro_decls().iter() {
                h.macro_record_extra_mod_use(n.clone())?;
            }
            h.set_next_macro_scope(s.macro_scope().clone());
            let msgs: Vec<_> = s.trace_msgs().iter().cloned().collect();
            for m in msgs.into_iter().rev() {
                h.macro_trace(m.fst().clone(), text(m.snd()))?;
            }
            Ok(a.clone())
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!("EStateM.Result has two constructors"),
    }
}

/// `throwError msg` in `CoreM` (`Lean.throwError` through CoreM's `addMessageContextPartial`).
fn core_throw_error<T>(
    m: &mut lean_types::monad::CoreM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> core::result::Result<T, lean_types::lean::exception::Exception> {
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    let r = m.ctx().r#ref().clone();
    let msg = crate::core::rt::trace::TraceM::add_message_context(m, msg)?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `checkSyntaxNodeKind k` in `CoreM`: `k` when it is a syntax node kind, else its private
/// version when that is one (outside an exporting environment, `k` not private), else
/// `throwError "failed"`.
fn core_check_syntax_node_kind(
    m: &mut lean_types::monad::CoreM<'_>,
    k: Name,
) -> core::result::Result<Name, lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::environment::LeanEnvironmentApi as _;
    let env = m.env();
    if crate::parser::safe::extension::wrap_entries::is_valid_syntax_node_kind(
        env.clone(),
        k.clone(),
    ) {
        return Ok(k);
    }
    if !env.is_exporting() && !crate::core::private_name::is_private_name(&k) {
        let k = crate::core::modifiers::mk_private_name(&env, k);
        if crate::parser::safe::extension::wrap_entries::is_valid_syntax_node_kind(env, k.clone()) {
            return Ok(k);
        }
    }
    core_throw_error(
        m,
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            "failed",
        )),
    )
}

/// `checkSyntaxNodeKindAtNamespaces k ns` in `CoreM`: `k` under `ns` and each of its parents
/// (`<|>`: an exception other than an interrupt or a runtime one tries the parent), then at the
/// root.
fn core_check_syntax_node_kind_at_namespaces(
    m: &mut lean_types::monad::CoreM<'_>,
    k: Name,
    ns: Name,
) -> core::result::Result<Name, lean_types::lean::exception::Exception> {
    use lean_types::init::prelude::NameView;
    match ns.view() {
        NameView::Str { pre, .. } => {
            let full = slean_init::core_data::init::prelude::name_append(ns.clone(), k.clone());
            match core_check_syntax_node_kind(m, full) {
                Err(e)
                    if !crate::env::exception::is_interrupt(&e)
                        && !crate::env::core_m::is_runtime(e.clone()) =>
                {
                    core_check_syntax_node_kind_at_namespaces(m, k, pre.clone())
                }
                r => r,
            }
        }
        NameView::Anonymous => core_check_syntax_node_kind(m, k),
        _ => core_throw_error(
            m,
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new("failed"),
            ),
        ),
    }
}

/// `mkElabAttribute`'s `evalKey` (its `_lam_1`): the attribute parameter's syntax node kind;
/// a kind naming a declaration is recorded as a module use, with its constant info when info
/// trees are on.
pub fn mk_elab_attribute_eval_key(
    m: &mut lean_types::monad::CoreM<'_>,
    parser_namespace: Name,
    _builtin: u8,
    stx: Syntax,
) -> core::result::Result<Name, lean_types::lean::exception::Exception> {
    use lean_types::lean::core_m::StateApi as _;
    let kind = syntax_node_kind_of_attr_param(m, parser_namespace, stx.clone())?;
    let env = m.with_state(|s| s.env().clone());
    if crate::env::environment::contains(env, kind.clone(), true) {
        crate::elab::error_explanation::core_record_extra_mod_use(m, kind.clone(), 0)?;
        use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
        if crate::elab::info_tree::main::InfoTreeM::get_info_state(m).enabled() {
            crate::elab::info_tree::main::add_const_info(
                m,
                &crate::elab::quot::arg(&stx, 1),
                &kind,
                None,
            )?;
        }
    }
    Ok(kind)
}

/// The port entry of `mkElabAttribute`'s `evalKey` lambda: [`mk_elab_attribute_eval_key`].
#[lean_obj::lean_export(
    "Lean.Elab.mkElabAttribute._redArg._lam_1",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn mk_elab_attribute_eval_key_entry(
    m: &mut lean_types::monad::CoreM<'_>,
    parser_namespace: lean_obj::Obj,
    builtin: u8,
    stx: lean_obj::Obj,
) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    mk_elab_attribute_eval_key(
        m,
        Name::from_obj(parser_namespace),
        builtin,
        Syntax::from_obj(stx),
    )
    .map(lean_obj::Value::into_obj)
}

/// `instMonadMacroAdapterCoreM`'s `getNextMacroScope := return (← get).nextMacroScope` (its
/// `_lam_0`).
#[lean_obj::lean_export("Lean.Elab.instMonadMacroAdapterCoreM._lam_0", world, boxed)]
pub fn inst_monad_macro_adapter_core_m_lam_0(
    _ctx: &lean_obj::Obj,
    st: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::core_m::StateApi as _;
    let next = crate::env::globals::core_state(st)
        .get()
        .next_macro_scope()
        .clone();
    crate::env::globals::core_ok(next.into_obj())
}

/// `instMonadMacroAdapterCoreM`'s `setNextMacroScope next := modify fun s => { s with
/// nextMacroScope := next }` (its `_lam_1`).
#[lean_obj::lean_export("Lean.Elab.instMonadMacroAdapterCoreM._lam_1", world, boxed)]
pub fn inst_monad_macro_adapter_core_m_lam_1(
    next: lean_obj::Obj,
    _ctx: &lean_obj::Obj,
    st: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::core_m::StateApi as _;
    let next = lean_obj::Nat::from_obj(next);
    crate::env::globals::core_state(st).modify(|s| s.with_next_macro_scope(next));
    crate::env::globals::core_ok(lean_obj::Obj::boxed(0))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_elab_instmonadmacroadaptercorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_instMonadMacroAdapterCoreM___lam__0___boxed" / 3;
        pap fn p_l_lean_elab_instmonadmacroadaptercorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_instMonadMacroAdapterCoreM___lam__1___boxed" / 4;
    }
    lean_obj::global! {
        pub static G_L_LEAN_CORE_INSTMONADQUOTATIONCOREM: lean_obj::Obj = "l_Lean_Core_instMonadQuotationCoreM";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.instMonadMacroAdapterCoreM", module = "Lean.Elab.Util")] pub c_l_lean_elab_instmonadmacroadaptercorem "Lean.Elab.instMonadMacroAdapterCoreM" = {
        let x_1 = obj(p_l_lean_elab_instmonadmacroadaptercorem_lam_1_boxed_0());
        let x_2 = obj(p_l_lean_elab_instmonadmacroadaptercorem_lam_0_boxed_0());
        let x_3 = G_L_LEAN_CORE_INSTMONADQUOTATIONCOREM.get().clone();
        ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_expandoptnamedprio_closed_0 "Lean.Elab.expandOptNamedPrio._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_expandoptnamedprio_closed_1 "Lean.Elab.expandOptNamedPrio._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.mkElabAttribute._auto_1", module = "Lean.Elab.Util")] pub c_l_lean_elab_mkelabattribute_auto_1 "Lean.Elab.mkElabAttribute._auto_1" = {
        let v404_x_1 = s("decl_name%");
        let v405_x_1 = f_l_lean_mkatom(v404_x_1.clone());
        let v405_x_2 = c_l_lean_elab_mkelabattribute_auto_1_closed_3();
        let v406_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v405_x_2.clone()).push(v405_x_1.clone()));
        let v402_x_1 = s("declName");
        let v402_x_2 = s("Term");
        let v402_x_3 = c_l_lean_elab_expandoptnamedprio_closed_1();
        let v402_x_4 = c_l_lean_elab_expandoptnamedprio_closed_0();
        let v406_x_2 = f_l_lean_name_mkstr4(v402_x_4.clone(), v402_x_3.clone(), v402_x_2.clone(), v402_x_1.clone());
        let v406_x_3 = boxed(2);
        let v407_x_1 = ctor(1, [v406_x_3.clone(), v406_x_2.clone(), v406_x_1.clone()], 0).finish();
        let v398_x_1 = c_l_lean_elab_mkelabattribute_auto_1_closed_8();
        let v399_x_1 = f_l_lean_mkatom(v398_x_1.clone());
        let v399_x_2 = c_l_lean_elab_mkelabattribute_auto_1_closed_3();
        let v407_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v399_x_2.clone()).push(v399_x_1.clone()));
        let v409_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v407_x_2.clone()).push(v407_x_1.clone()));
        let v420_x_1 = c_l_lean_elab_mkelabattribute_auto_1_closed_8();
        let v420_x_2 = c_l_lean_elab_mkelabattribute_auto_1_closed_0();
        let v420_x_3 = c_l_lean_elab_expandoptnamedprio_closed_1();
        let v420_x_4 = c_l_lean_elab_expandoptnamedprio_closed_0();
        let v409_x_2 = f_l_lean_name_mkstr4(v420_x_4.clone(), v420_x_3.clone(), v420_x_2.clone(), v420_x_1.clone());
        let v409_x_3 = boxed(2);
        let v410_x_1 = ctor(1, [v409_x_3.clone(), v409_x_2.clone(), v409_x_1.clone()], 0).finish();
        let v410_x_2 = c_l_lean_elab_mkelabattribute_auto_1_closed_3();
        let v411_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v410_x_2.clone()).push(v410_x_1.clone()));
        let v419_x_1 = s("null");
        let v411_x_2 = f_l_lean_name_mkstr1(v419_x_1.clone());
        let v411_x_3 = boxed(2);
        let v412_x_1 = ctor(1, [v411_x_3.clone(), v411_x_2.clone(), v411_x_1.clone()], 0).finish();
        let v412_x_2 = c_l_lean_elab_mkelabattribute_auto_1_closed_3();
        let v413_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v412_x_2.clone()).push(v412_x_1.clone()));
        let v417_x_1 = s("tacticSeq1Indented");
        let v417_x_2 = c_l_lean_elab_mkelabattribute_auto_1_closed_0();
        let v417_x_3 = c_l_lean_elab_expandoptnamedprio_closed_1();
        let v417_x_4 = c_l_lean_elab_expandoptnamedprio_closed_0();
        let v413_x_2 = f_l_lean_name_mkstr4(v417_x_4.clone(), v417_x_3.clone(), v417_x_2.clone(), v417_x_1.clone());
        let v413_x_3 = boxed(2);
        let v414_x_1 = ctor(1, [v413_x_3.clone(), v413_x_2.clone(), v413_x_1.clone()], 0).finish();
        let v414_x_2 = c_l_lean_elab_mkelabattribute_auto_1_closed_3();
        let v415_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v414_x_2.clone()).push(v414_x_1.clone()));
        let v408_x_1 = s("tacticSeq");
        let v408_x_2 = c_l_lean_elab_mkelabattribute_auto_1_closed_0();
        let v408_x_3 = c_l_lean_elab_expandoptnamedprio_closed_1();
        let v408_x_4 = c_l_lean_elab_expandoptnamedprio_closed_0();
        let v415_x_2 = f_l_lean_name_mkstr4(v408_x_4.clone(), v408_x_3.clone(), v408_x_2.clone(), v408_x_1.clone());
        let v415_x_3 = boxed(2);
        ctor(1, [v415_x_3.clone(), v415_x_2.clone(), v415_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_mkelabattribute_auto_1_closed_0 "Lean.Elab.mkElabAttribute._auto_1._closed_0" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_mkelabattribute_auto_1_closed_3 "Lean.Elab.mkElabAttribute._auto_1._closed_3" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_mkelabattribute_auto_1_closed_8 "Lean.Elab.mkElabAttribute._auto_1._closed_8" = { s("exact") } }
}

/// `Lean.Macro.hasDecl declName` on a `MacroM` handle: slean-init's port on the handle's context
/// and state, the result's state kept as the handle's (spec 016).
fn macro_has_decl(
    m: &mut lean_types::monad::MacroM<'_>,
    decl_name: Name,
) -> Result<lean_types::Boxed<bool>, lean_types::init::prelude::Exception> {
    let st = m.take_state();
    let r = slean_init::core_data::init::prelude::macro_has_decl(decl_name, m.ctx(), st);
    m.finish(lean_obj::Value::into_obj(r))
}

/// `Lean.Macro.getCurrNamespace` on a `MacroM` handle (as [`macro_has_decl`]).
fn macro_get_curr_namespace(
    m: &mut lean_types::monad::MacroM<'_>,
) -> Result<Name, lean_types::init::prelude::Exception> {
    let st = m.take_state();
    let r = slean_init::core_data::init::prelude::macro_get_curr_namespace(m.ctx(), st);
    m.finish(lean_obj::Value::into_obj(r))
}
