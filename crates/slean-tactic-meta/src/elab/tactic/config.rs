//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Config` (Lean/Elab/Tactic/Config.lean): the views of
//! a tactic's configuration items, and `expandFieldName`/`expandField` (a configuration field
//! resolved through the structure's parents). Not ported yet (the compiled originals run):
//! `elabConfig` (structure-instance quotations around a nested `Unhygienic.run` quotation) and the
//! `declare_config_elab` macros' `mkConfigElaborator`.

use lean_obj::{LArray, Value as _};
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::tactic::config::{ConfigItemView, ConfigItemViewApi as _};
use lean_types::lean::expr::Expr;
#[allow(unused_imports)]
use lean_types::prelude::*;
use slean_tactic::syntax;

slean_sym::name! {
    K_CONFIG_ITEM = "Lean.Parser.Tactic.configItem",
    K_CONFIG = "Lean.Parser.Tactic.config",
    K_VAL_CONFIG_ITEM = "Lean.Parser.Tactic.valConfigItem",
    K_POS_CONFIG_ITEM = "Lean.Parser.Tactic.posConfigItem",
    K_NEG_CONFIG_ITEM = "Lean.Parser.Tactic.negConfigItem",
    K_IDENT = "ident",
    N_CONFIG = "config",
    N_BOOL_TRUE = "Bool.true",
    N_BOOL_FALSE = "Bool.false",
}

fn ts(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

fn view(item: &Syntax, option: Syntax, value: Syntax, bool: bool) -> ConfigItemView {
    ConfigItemView::mk(item.clone(), ts(option), ts(value), bool)
}

/// `mkConfigItemViews c`: each configuration item as its option, value and whether it was
/// written `+opt`/`-opt` (unrecognized items get `missing` for both).
pub fn mk_config_item_views(c: &LArray<TSyntax>) -> LArray<ConfigItemView> {
    use lean_types::init::prelude::TSyntaxApi as _;
    let missing = syntax::missing;
    LArray::from_vec(
        c.iter()
            .map(|item| {
                let item = item.raw();
                if !syntax::is_of_kind(item, K_CONFIG_ITEM.get()) {
                    if !syntax::is_of_kind(item, K_CONFIG.get()) {
                        return view(item, missing(), missing(), false);
                    }
                    // `(config%$tk := $value)`
                    let tk = syntax::arg(item, 1);
                    let option = lean_calls::init::meta::defs::mk_c_ident_from(
                        &tk,
                        N_CONFIG.get().clone(),
                        false,
                    );
                    return view(item, option.raw().clone(), syntax::arg(item, 3), false);
                }
                let inner = syntax::arg(item, 0);
                if syntax::is_of_kind(&inner, K_VAL_CONFIG_ITEM.get()) {
                    // `($option:ident := $value)`
                    let option = syntax::arg(&inner, 1);
                    if !syntax::is_of_kind(&option, K_IDENT.get()) {
                        return view(item, missing(), missing(), false);
                    }
                    return view(item, option, syntax::arg(&inner, 3), false);
                }
                let value = if syntax::is_of_kind(&inner, K_POS_CONFIG_ITEM.get()) {
                    N_BOOL_TRUE.get()
                } else if syntax::is_of_kind(&inner, K_NEG_CONFIG_ITEM.get()) {
                    N_BOOL_FALSE.get()
                } else {
                    return view(item, missing(), missing(), false);
                };
                let value =
                    lean_calls::init::meta::defs::mk_c_ident_from(item, value.clone(), false);
                view(item, syntax::arg(&inner, 1), value.raw().clone(), true)
            })
            .collect(),
    )
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn mk_config_item_views(c: lean_obj::Obj) -> LArray<ConfigItemView> {
        use lean_obj::Value as _;
        super::mk_config_item_views(&LArray::<TSyntax>::from_obj(c))
    }

    #[allow(dead_code)]
    fn _unused(_: Name) {}
}

type Res<T> = Result<T, lean_types::lean::exception::Exception>;

fn throw<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Res<T> {
    slean_meta::synth_instance::throw_error(m, msg)
}

fn of_const_name(n: &Name) -> lean_types::lean::message::MessageData {
    lean_calls::lean::message::of_const_name(n.clone(), false)
}

/// `expandFieldName structName fieldName`: the field's access through the structure's parents
/// (`toB.toA.x`) and the last projection function, for `x` itself.
pub fn expand_field_name(
    m: &mut lean_types::monad::MetaM<'_>,
    struct_name: Name,
    field_name: Name,
) -> Res<lean_types::Prod<Name, Name>> {
    use lean_types::lean::structure::StructureFieldInfoApi as _;
    use slean_core::rt::core_m::CoreOps as _;
    let env = m.inner().env();
    if !lean_calls::lean::structure::is_structure(env.clone(), struct_name.clone()) {
        return throw(
            m,
            slean_core::m!("`", of_const_name(&struct_name), "` is not a structure"),
        );
    }
    let Some(base_struct_name) =
        lean_calls::lean::structure::find_field_q(env.clone(), struct_name.clone(), &field_name)
            .get()
            .cloned()
    else {
        return throw(
            m,
            slean_core::m!(
                "Structure `",
                of_const_name(&struct_name),
                "` does not have a field named `",
                lean_calls::lean::message::of_name(field_name),
                "`"
            ),
        );
    };
    let Some(path) = lean_calls::lean::structure::get_path_to_base_structure_q(
        env.clone(),
        &base_struct_name,
        struct_name,
    )
    .get()
    .cloned() else {
        return throw(
            m,
            slean_core::m!(
                "Internal error: Failed to access field `",
                lean_calls::lean::message::of_name(field_name),
                "` in parent structure"
            ),
        );
    };
    let prefix = path.iter().fold(Name::anonymous(), |acc, s| {
        let simple =
            lean_calls::init::prelude::mk_simple(lean_calls::lean::data::name::get_string_bang(s));
        lean_calls::init::prelude::name_append_core(&acc, simple)
    });
    let field = lean_calls::init::prelude::name_append(prefix, field_name.clone());
    let info = lean_calls::lean::structure::get_field_info_q(env, base_struct_name, field_name);
    let info = info
        .get()
        .cloned()
        .expect("getFieldInfo?: findField? found the field");
    Ok(lean_types::Prod::new(field, info.proj_fn().clone()))
}

/// `expandField structName field`: a hierarchical field name (`a.b.c`) expanded one component
/// at a time, each through the structure its predecessor's projection returns.
pub fn expand_field(
    m: &mut lean_types::monad::MetaM<'_>,
    struct_name: Name,
    field: Name,
) -> Res<lean_types::Prod<Name, Name>> {
    use lean_types::init::prelude::NameView;
    use slean_core::rt::core_m::CoreOps as _;
    match field.view() {
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
            let simple = lean_calls::init::prelude::mk_simple(str.clone());
            expand_field_name(m, struct_name, simple)
        }
        NameView::Str { pre, str } => {
            let p = expand_field(m, struct_name.clone(), pre.clone())?;
            let (field1, proj_fn) = (p.fst().clone(), p.snd().clone());
            let not_structure =
                |m: &mut lean_types::monad::MetaM<'_>| -> Res<lean_types::Prod<Name, Name>> {
                    throw(
                        m,
                        slean_core::m!(
                            "Field `",
                            lean_calls::lean::message::of_name(field1.clone()),
                            "` of structure `",
                            of_const_name(&struct_name),
                            "` is not a structure"
                        ),
                    )
                };
            let info =
                lean_calls::lean::elab::tactic::config::get_const_info_at_expand_field(m, proj_fn)?;
            let body = lean_calls::lean::expr::get_forall_body(
                &lean_calls::lean::declaration::r_type(&info),
            );
            let lean_types::lean::expr::ExprView::Const {
                decl_name: struct_name2,
                ..
            } = body.view()
            else {
                return not_structure(m);
            };
            let struct_name2 = struct_name2.clone();
            if !lean_calls::lean::structure::is_structure(m.inner().env(), struct_name2.clone()) {
                return not_structure(m);
            }
            let simple = lean_calls::init::prelude::mk_simple(str.clone());
            let p2 = expand_field_name(m, struct_name2, simple)?;
            Ok(lean_types::Prod::new(
                lean_calls::init::prelude::name_append(field1, p2.fst().clone()),
                p2.snd().clone(),
            ))
        }
        _ => throw(m, slean_core::m!("Invalid configuration field")),
    }
}

// ----- `elabConfig` and the missing-docs handlers of the legacy `declare_config_elab` macros -----

slean_sym::name! {
    K_STRUCT_INST = "Lean.Parser.Term.structInst",
    K_STRUCT_INST_FIELDS = "Lean.Parser.Term.structInstFields",
    K_OPT_ELLIPSIS = "Lean.Parser.Term.optEllipsis",
    K_TYPE_ASCRIPTION = "Lean.Parser.Term.typeAscription",
    K_HYGIENIC_LPAREN = "Lean.Parser.Term.hygienicLParen",
    K_HYGIENE_INFO = "hygieneInfo",
    K_STRUCT_INST_FIELD = "Lean.Parser.Term.structInstField",
    K_STRUCT_INST_LVAL = "Lean.Parser.Term.structInstLVal",
    K_STRUCT_INST_FIELD_DEF = "Lean.Parser.Term.structInstFieldDef",
    K_BY_TACTIC = "Lean.Parser.Term.byTactic",
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq",
    K_APP = "Lean.Parser.Term.app",
    K_DYNAMIC_QUOT = "Lean.Parser.Term.dynamicQuot",
    N_UNHYGIENIC_RUN = "Unhygienic.run",
    N_LEAN_UNHYGIENIC_RUN = "Lean.Unhygienic.run",
    N_TACTIC_SEQ = "tacticSeq",
    N_BOOL = "Bool",
    NS_ELAB_TACTIC = "Lean.Elab.Tactic",
    NS_META_COMMAND = "Lean.Meta.Command",
    NS_ELAB_COMMAND = "Lean.Elab.Command",
    NS_PARSER_TACTIC = "Lean.Parser.Tactic",
    NS_META = "Lean.Meta",
}

lean_obj::import! {
    // This module's specializations at `TermElabM` (`logException`, `addCompletionInfo`,
    // `getConstInfo`, `throwErrorAt`, `withoutModifyingStateWithInfoAndMessages`).
    #[slot]
    fn log_exception(m: &mut lean_types::monad::TermM<'_>, ex: lean_types::lean::exception::Exception) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l_Lean_Elab_logException___at___00Lean_Elab_Tactic_elabConfig_spec__0"(ex, m..6);
    #[slot]
    fn add_completion_info(m: &mut lean_types::monad::TermM<'_>, info: lean_obj::Obj) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l_Lean_Elab_addCompletionInfo___at___00Lean_Elab_Tactic_elabConfig_spec__1"(info, m..6);
    #[slot]
    fn get_const_info(m: &mut lean_types::monad::TermM<'_>, n: Name) -> core::result::Result<lean_types::lean::declaration::ConstantInfo, lean_types::lean::exception::Exception> = "l_Lean_getConstInfo___at___00Lean_Elab_Tactic_elabConfig_spec__2"(n, m..6);
    #[slot]
    fn throw_error_at(m: &mut lean_types::monad::TermM<'_>, r: Syntax, msg: lean_types::lean::message::MessageData) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_elabConfig_spec__3___redArg"(r, msg, m..6);
    #[slot]
    fn without_modifying_state_with_info_and_messages(m: &mut lean_types::monad::TermM<'_>, x: lean_obj::Obj) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l_Lean_Elab_withoutModifyingStateWithInfoAndMessages___at___00Lean_Elab_Tactic_elabConfig_spec__8___redArg"(x, m..6);
    // The actions `elabConfig` wraps (as compiled Lean builds them): `withSaveInfoContext x`,
    // `withLCtx lctx localInsts x`, `Term.elabTermEnsuringType stx expectedType? ...`.
    pap fn with_save_info_context_pap(alpha: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_withSaveInfoContext___at___00Lean_Elab_Tactic_elabConfig_spec__6___boxed" / 9;
    pap fn with_lctx_pap(alpha: lean_obj::Obj, lctx: lean_obj::Obj, local_insts: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_withLCtx___at___00Lean_Elab_Tactic_elabConfig_spec__7___boxed" / 11;
    pap fn elab_term_ensuring_type_pap(stx: lean_obj::Obj, expected_type: lean_obj::Obj, catch_ex_postpone: lean_obj::Obj, implicit_lambda: lean_obj::Obj, error_msg_header: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Term_elabTermEnsuringType___boxed" / 12;
    fn with_synthesize_imp(m: &mut lean_types::monad::TermM<'_>, alpha: lean_obj::Obj, k: lean_obj::Obj, postpone: u8) -> core::result::Result<Expr, lean_types::lean::exception::Exception> = "l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp"(alpha, k, postpone, m..6);
}

fn core_ctx<'a>(t: &'a lean_types::monad::TermM<'_>) -> &'a lean_types::lean::core_m::Context {
    t.inner().inner().ctx()
}

/// A quotation's context, its source info from `ref` replacing the current reference
/// (`withRef ref`) when given.
fn quot(t: &lean_types::monad::TermM<'_>, with_ref: Option<&Syntax>) -> slean_tactic::quote::Q {
    use lean_types::lean::core_m::ContextApi as _;
    let mut q = slean_tactic::quote::Q::new(core_ctx(t));
    if let Some(r) = with_ref {
        let r = lean_calls::init::prelude::replace_ref(r, core_ctx(t).r#ref());
        q.info = lean_calls::init::prelude::from_ref(&r, false);
    }
    q
}

/// `mkStructInst source? fields`: `{$source with $fields* : $(mkCIdent structName)}`, or
/// `{$fields* : $(mkCIdent structName)}` without a source.
fn mk_struct_inst(
    t: &lean_types::monad::TermM<'_>,
    struct_name: &Name,
    source: Option<Syntax>,
    fields: &[Syntax],
) -> Syntax {
    let q = quot(t, None);
    // `$fields*` in a `sepByIndent` (`Syntax.SepArray.ofElems ""`): null nodes between them.
    let mut sep = Vec::with_capacity(fields.len() * 2);
    for (i, f) in fields.iter().enumerate() {
        if i > 0 {
            sep.push(Syntax::node(
                lean_types::init::prelude::SourceInfo::none(),
                syntax::null_kind().clone(),
                LArray::new(),
            ));
        }
        sep.push(f.clone());
    }
    let empty = q.null(vec![]);
    let (sources, ellipsis_null) = match source {
        // The empty null node is shared by the sources and `optEllipsis`, as compiled Lean
        // shares it.
        None => (empty.clone(), empty),
        Some(s) => (
            q.null(vec![q.null(vec![s]), q.atom("with")]),
            q.null(vec![]),
        ),
    };
    q.node_of(
        K_STRUCT_INST.get(),
        vec![
            q.atom("{"),
            sources,
            q.node_of(K_STRUCT_INST_FIELDS.get(), vec![q.null(sep)]),
            q.node_of(K_OPT_ELLIPSIS.get(), vec![ellipsis_null]),
            q.null(vec![
                q.atom(":"),
                slean_tactic::quote::mk_c_ident(struct_name),
            ]),
            q.atom("}"),
        ],
    )
}

/// The loop state of `elabConfig`: `source?`, `seenFields` and `fields`.
#[derive(Clone)]
struct ConfigState {
    source: Option<Syntax>,
    seen_fields: lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    fields: Vec<Syntax>,
}

impl ConfigState {
    fn flush(&mut self, t: &lean_types::monad::TermM<'_>, struct_name: &Name) {
        self.source = Some(mk_struct_inst(
            t,
            struct_name,
            self.source.take(),
            &self.fields,
        ));
        self.seen_fields = lean_calls::lean::data::name_map::basic::NAME_SET_EMPTY
            .get()
            .clone();
        self.fields = Vec::new();
    }
}

/// One configuration item, as `elabConfig`'s loop body (inside its `try`).
fn elab_config_item(
    t: &mut lean_types::monad::TermM<'_>,
    struct_name: &Name,
    item: &ConfigItemView,
    st: &mut ConfigState,
) -> Res<()> {
    use lean_types::init::prelude::PreresolvedApi;
    use lean_types::lean::core_m::ContextApi as _;
    let option_stx = Syntax::from_obj(item.option().clone().into_obj());
    let value = Syntax::from_obj(item.value().clone().into_obj());
    let option = lean_calls::init::prelude::erase_macro_scopes(&syntax::get_id(&option_stx));
    if &option == N_CONFIG.get() {
        if !st.fields.is_empty() {
            st.flush(t, struct_name);
        }
        let q = quot(t, Some(&value));
        let lparen = q.node_of(
            K_HYGIENIC_LPAREN.get(),
            vec![
                q.atom("("),
                q.node_of(
                    K_HYGIENE_INFO.get(),
                    vec![
                        q.ident(
                            "",
                            &Name::anonymous(),
                            [
                                NS_ELAB_TACTIC.get(),
                                NS_META_COMMAND.get(),
                                NS_ELAB_COMMAND.get(),
                                NS_PARSER_TACTIC.get(),
                                NS_META.get(),
                            ]
                            .iter()
                            .map(|n| {
                                lean_types::init::prelude::Preresolved::namespace((*n).clone())
                            })
                            .collect(),
                        ),
                    ],
                ),
            ],
        );
        // The `:` atom and the type's identifier are shared with the instance below, as
        // compiled Lean shares them.
        let colon = q.atom(":");
        let cident = slean_tactic::quote::mk_c_ident(struct_name);
        let ty = q.null(vec![cident.clone()]);
        let val_src = q.node_of(
            K_TYPE_ASCRIPTION.get(),
            vec![lparen, value.clone(), colon.clone(), ty, q.atom(")")],
        );
        st.source = Some(match st.source.take() {
            None => val_src,
            // `{$valSrc, $source with : $(mkCIdent structName)}` (still at `item.value`).
            Some(source) => {
                let srcs = q.null(vec![val_src, q.atom(","), source]);
                let empty = q.null(vec![]);
                q.node_of(
                    K_STRUCT_INST.get(),
                    vec![
                        q.atom("{"),
                        q.null(vec![srcs, q.atom("with")]),
                        q.node_of(K_STRUCT_INST_FIELDS.get(), vec![empty.clone()]),
                        q.node_of(K_OPT_ELLIPSIS.get(), vec![empty]),
                        q.null(vec![colon, cident]),
                        q.atom("}"),
                    ],
                )
            }
        });
        return Ok(());
    }
    // `addCompletionInfo <| CompletionInfo.fieldId item.option option {} structName`.
    let info = <lean_types::lean::elab::info_tree::types::CompletionInfo as lean_types::lean::elab::info_tree::types::CompletionInfoApi>::field_id(
        option_stx.clone(),
        lean_types::Option::some(option.clone()),
        lean_calls::lean::local_context::EMPTY.get().clone(),
        struct_name.clone(),
    );
    add_completion_info(t, info.into_obj())?;
    // `withRef item.option <| expandField structName option`.
    let r = lean_calls::init::prelude::replace_ref(&option_stx, core_ctx(t).r#ref());
    let p = {
        let ctx = core_ctx(t).clone().with_ref(r);
        let m = t.inner_mut();
        m.with_inner(
            |core| core.rebind(&ctx),
            |m| expand_field(m, struct_name.clone(), option.clone()),
        )?
    };
    let (path, proj_fn) = (p.fst().clone(), p.snd().clone());
    if item.bool() {
        let ci = get_const_info(t, proj_fn)?;
        let body =
            lean_calls::lean::expr::binding_body_bang(&lean_calls::lean::declaration::r_type(&ci));
        let bool_ty = Expr::r#const(N_BOOL.get().clone(), lean_types::List::nil());
        if !slean_tactic::calls::expr_eqv(&body, &bool_ty) {
            let msg = slean_core::m!(
                "Option is not boolean-valued, so `(",
                lean_calls::lean::message::of_name(option.clone()),
                " := ...)` syntax must be used"
            );
            throw_error_at(t, item.r#ref().clone(), msg)?;
        }
    }
    // `(opt := by tacs)` uses the `tacs` syntax itself: `Unhygienic.run `(tacticSeq| $seq)`.
    let value = if syntax::is_of_kind(&value, K_BY_TACTIC.get())
        && syntax::is_of_kind(&syntax::arg(&value, 1), K_TACTIC_SEQ.get())
    {
        let seq = syntax::arg(&value, 1);
        let q = quot(t, Some(&value));
        let run = q.ident(
            "Unhygienic.run",
            N_UNHYGIENIC_RUN.get(),
            vec![lean_types::init::prelude::Preresolved::decl(
                N_LEAN_UNHYGIENIC_RUN.get().clone(),
                lean_types::List::nil(),
            )],
        );
        let tactic_seq = q.ident(
            "tacticSeq",
            N_TACTIC_SEQ.get(),
            vec![
                lean_types::init::prelude::Preresolved::decl(
                    K_TACTIC_SEQ.get().clone(),
                    lean_types::List::nil(),
                ),
                lean_types::init::prelude::Preresolved::namespace(K_TACTIC_SEQ.get().clone()),
            ],
        );
        let quot_node = q.node_of(
            K_DYNAMIC_QUOT.get(),
            vec![q.atom("`("), tactic_seq, q.atom("|"), seq, q.atom(")")],
        );
        q.node_of(K_APP.get(), vec![run, q.null(vec![quot_node])])
    } else {
        value
    };
    if lean_calls::lean::data::name_map::basic::name_set_contains(&st.seen_fields, &path) {
        st.flush(t, struct_name);
    }
    // `(Parser.Term.structInstField| $(mkCIdentFrom item.option path (canonical := true)):ident
    // := $value)`; its empty null node is one object, as compiled Lean shares it.
    let q = quot(t, None);
    let empty = q.null(vec![]);
    let id = Syntax::from_obj(
        lean_calls::init::meta::defs::mk_c_ident_from(&option_stx, path.clone(), true).into_obj(),
    );
    let lval = q.node_of(K_STRUCT_INST_LVAL.get(), vec![id, empty.clone()]);
    let def = q.node_of(
        K_STRUCT_INST_FIELD_DEF.get(),
        vec![q.atom(":="), empty.clone(), value],
    );
    let rest = q.null(vec![empty.clone(), empty, def]);
    st.fields
        .push(q.node_of(K_STRUCT_INST_FIELD.get(), vec![lval, rest]));
    st.seen_fields =
        lean_calls::lean::data::name_map::basic::name_set_insert(st.seen_fields.clone(), path);
    Ok(())
}

/// `elabConfig recover structName items`: the configuration as a structure instance elaborated
/// against `structName`, without changing the state except for the info trees and messages.
/// A failing item is logged and skipped when `recover`.
pub fn elab_config(
    t: &mut lean_types::monad::TermM<'_>,
    recover: bool,
    struct_name: Name,
    items: LArray<ConfigItemView>,
) -> Res<Expr> {
    use lean_obj::closure::Closure;
    let caps = vec![
        struct_name.into_obj(),
        lean_obj::Obj::boxed(recover as usize),
        items.into_obj(),
    ];
    let body =
        Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(caps, 0, |t, c, _| {
            let struct_name = Name::cast_ref(&c[0]).clone();
            let recover = c[1].unbox() != Some(0);
            let items = LArray::<ConfigItemView>::cast_ref(&c[2]).clone();
            elab_config_body(t, &struct_name, recover, &items)
                .map(|e| e.into_obj())
                .map_err(|e| e.into_obj())
        });
    let x = with_save_info_context_pap(lean_obj::Obj::boxed(0), body.into_obj());
    let x = with_lctx_pap(
        lean_obj::Obj::boxed(0),
        lean_calls::lean::local_context::EMPTY
            .get()
            .clone()
            .into_obj(),
        LArray::<lean_obj::Obj>::new().into_obj(),
        x.into_obj(),
    );
    without_modifying_state_with_info_and_messages(t, x.into_obj()).map(Expr::from_obj)
}

fn elab_config_body(
    t: &mut lean_types::monad::TermM<'_>,
    struct_name: &Name,
    recover: bool,
    items: &LArray<ConfigItemView>,
) -> Res<Expr> {
    let mut st = ConfigState {
        source: None,
        seen_fields: lean_calls::lean::data::name_map::basic::NAME_SET_EMPTY
            .get()
            .clone(),
        fields: Vec::new(),
    };
    for item in items.iter() {
        let saved = st.clone();
        if let Err(ex) = elab_config_item(t, struct_name, item, &mut st) {
            if lean_calls::lean::exception::is_interrupt(&ex)
                || lean_calls::lean::core_m::is_runtime(ex.clone())
                || !recover
            {
                return Err(ex);
            }
            log_exception(t, ex)?;
            st = saved;
        }
    }
    let stx = mk_struct_inst(t, struct_name, st.source, &st.fields);
    let ty = lean_calls::lean::expr::mk_const(struct_name.clone(), lean_types::List::nil());
    let k = elab_term_ensuring_type_pap(
        stx.into_obj(),
        lean_types::Option::some(ty).into_obj(),
        lean_obj::Obj::boxed(1),
        lean_obj::Obj::boxed(1),
        lean_obj::Obj::boxed(0),
    );
    // `Term.withSynthesize` (postpone := .no).
    let e = with_synthesize_imp(t, lean_obj::Obj::boxed(0), k.into_obj(), 1)?;
    use slean_meta::basic::MetaOps as _;
    Ok(t.inner_mut().instantiate_mvars(e))
}

/// `checkConfigElab`: the missing-docs handler of `declare_config_elab_legacy`.
pub fn check_config_elab(c: &mut lean_types::monad::CommandM<'_>, stx: &Syntax) -> Res<()> {
    slean_linter::missing_docs::mk_simple_handler(c, "config elab", 2, stx)
}

/// `checkCommandConfigElab`: the missing-docs handler of `declare_command_config_elab_legacy`.
pub fn check_command_config_elab(c: &mut lean_types::monad::CommandM<'_>, stx: &Syntax) -> Res<()> {
    slean_linter::missing_docs::mk_simple_handler(c, "config elab", 2, stx)
}

/// Exported entry points of `elabConfig` and the handlers (Lean's ABI shapes).
pub mod config_exports {
    use super::*;

    pub fn elab_config(
        t: &mut lean_types::monad::TermM<'_>,
        recover: bool,
        struct_name: Name,
        items: LArray<ConfigItemView>,
    ) -> Res<Expr> {
        super::elab_config(t, recover, struct_name, items)
    }

    pub fn check_config_elab(c: &mut lean_types::monad::CommandM<'_>, stx: &Syntax) -> Res<()> {
        super::check_config_elab(c, stx)
    }

    pub fn check_command_config_elab(
        c: &mut lean_types::monad::CommandM<'_>,
        stx: &Syntax,
    ) -> Res<()> {
        super::check_command_config_elab(c, stx)
    }
}
