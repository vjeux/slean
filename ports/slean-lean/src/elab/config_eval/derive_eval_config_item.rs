//! Port of Lean v4.36.0's `src/Lean/Elab/ConfigEval/DeriveEvalConfigItem.lean` (Copyright Lean
//! FRO, LLC, Apache 2.0) on lean-obj's safe API: the runtime helpers of derived
//! `EvalConfigItem` setters (`evalBoolItem`, `addConstInfo'`).

#![forbid(unsafe_code)]

use super::basic::eval_term_or_expr_with_elab;
use lean_obj::Obj;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::config_eval::types::{ConfigItem, ConfigItemApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::monad::TermM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// `addConstInfo stx n expectedType?` at `TermElabM`.
fn add_const_info(
    m: &mut TermM<'_>,
    stx: Syntax,
    n: Name,
    expected: Obj,
) -> Result<Obj, Exception> {
    crate::elab::log::term_add_const_info(m, &stx, &n, lean_types::Option::from_obj(expected))
        .map(|()| Obj::boxed(0))
}

lean_obj::global! {
    pub static EVAL_TERM_BOOL: Obj = "l_Lean_Elab_ConfigEval_EvalTerm_instBool";
    pub static EVAL_EXPR_BOOL: Obj = "l_Lean_Elab_ConfigEval_EvalExpr_instBool";
}

fn info_enabled(m: &TermM<'_>) -> bool {
    use crate::elab::info_tree::main::InfoTreeM as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    m.get_info_state().enabled()
}

/// `evalBoolItem item`: the item's cached boolean (with term information), else its value
/// evaluated as a `Bool`.
pub fn eval_bool_item(m: &mut TermM<'_>, item: &ConfigItem) -> R<bool> {
    if let Some(b) = item.bool_q().get().map(|b| {
        use lean_types::BoxedApi as _;
        b.get()
    }) {
        if info_enabled(m) {
            let e = Expr::r#const(
                Name::str(
                    Name::str(Name::anonymous(), lean_obj::LString::new("Bool")),
                    lean_obj::LString::new(if b { "true" } else { "false" }),
                ),
                lean_types::List::nil(),
            );
            crate::elab::term::term_elab_m::add_term_info_prime(
                m,
                item.value().clone(),
                e,
                lean_types::Option::none(),
                lean_types::Option::none(),
                Name::anonymous(),
                false,
                false,
            )?;
        }
        return Ok(b);
    }
    let v =
        eval_term_or_expr_with_elab(m, EVAL_TERM_BOOL.get(), EVAL_EXPR_BOOL.get(), item.value())?;
    Ok(v.unbox() == Some(1))
}

/// `addConstInfo' ref projFn`: constant information for `projFn` when info trees are on and it
/// exists.
pub fn add_const_info_prime(m: &mut TermM<'_>, r: &Syntax, proj_fn: &Name) -> R<()> {
    use lean_types::lean::core_m::StateApi as _;
    if info_enabled(m) {
        let env = m.inner().inner().with_state(|s| s.env().clone());
        if crate::env::environment::contains(env, proj_fn.clone(), true) {
            add_const_info(
                m,
                r.clone(),
                proj_fn.clone(),
                lean_types::Option::<Expr>::none().into_obj(),
            )?;
        }
    }
    Ok(())
}

/// Port entries of the derived setters' helpers.
pub mod entries {
    use super::*;

    /// `evalBoolItem`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.evalBoolItem", boxed)]
    pub fn eval_bool_item(m: &mut TermM<'_>, item: ConfigItem) -> R<bool> {
        super::eval_bool_item(m, &item)
    }
    /// `addConstInfo'`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.addConstInfo'", boxed)]
    pub fn add_const_info_prime(m: &mut TermM<'_>, r: Syntax, proj_fn: Name) -> R<()> {
        super::add_const_info_prime(m, &r, &proj_fn)
    }
}

// ---------------------------------------------------------------------------------------------
// `defEvalConfigItem`: the derived `EvalConfigItem` of a structure.

use crate::elab::quot::{Quot, name};
use lean_obj::{LArray, LString, Value as _};
use lean_types::init::prelude::{NameView, Preresolved, TSyntax};
use lean_types::lean::elab::config_eval::derive_eval_config_item::{
    EvalConfigItemHandler, EvalConfigItemHandlerKind as Kind, EvalConfigItemView, HandlerTrie,
};
use lean_types::lean::message::MessageData;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use slean_rt::containers::hash_set::HashSetExt as _;

/// `Name.getRoot`.
fn get_root(n: &Name) -> Name {
    slean_init::core_data::init::meta::defs::name_get_root(n)
}

/// `n.replacePrefix root .anonymous`.
fn drop_root(n: &Name, root: &Name) -> Name {
    slean_init::core_data::init::meta::defs::name_replace_prefix(
        n.clone(),
        root,
        &Name::anonymous(),
    )
}

fn name_eq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

/// `HandlerTrie.find? trie key kind`: the handler that applies to `key` and its trie key.
pub fn handler_trie_find_q(
    trie: &HandlerTrie,
    key: &Name,
    kind: Kind,
) -> Option<(Name, EvalConfigItemHandler)> {
    let root = get_root(key);
    if matches!(root.view(), NameView::Anonymous) {
        let h = match kind {
            Kind::Exact => trie.exact_q().get().cloned(),
            Kind::Wildcard => trie.wildcard_q().get().cloned(),
        }?;
        return Some((Name::anonymous(), h));
    }
    let s = crate::data::data::name::get_string_bang(&root);
    let found = (|| {
        let child = trie
            .children()
            .iter()
            .find(|p| p.fst().as_str() == s.as_str())?
            .snd()
            .clone();
        let (key2, h) = handler_trie_find_q(&child, &drop_root(key, &root), kind)?;
        Some((
            slean_init::core_data::init::prelude::name_append_core(&root, key2),
            h,
        ))
    })();
    match found {
        Some(r) => Some(r),
        None => trie.wildcard_q().get().cloned().map(|h| (key.clone(), h)),
    }
}

fn opt_or(a: &lean_types::Option<Name>, b: &lean_types::Option<Name>) -> lean_types::Option<Name> {
    if a.get().is_some() {
        a.clone()
    } else {
        b.clone()
    }
}

fn empty_trie() -> HandlerTrie {
    HandlerTrie::mk(
        lean_types::Option::none(),
        LArray::from_vec(vec![]),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    )
}

/// `HandlerTrie.insert trie h key`: the handler installed at `key` (replacing one there).
pub fn handler_trie_insert(trie: HandlerTrie, h: EvalConfigItemHandler, key: Name) -> HandlerTrie {
    let root = get_root(&key);
    if matches!(root.view(), NameView::Anonymous) {
        let proj_fn_q = opt_or(trie.proj_fn_q(), h.proj_fn_q());
        let struct_q = opt_or(trie.struct_q(), h.struct_q());
        let trie = trie.with_proj_fn_q(proj_fn_q).with_struct_q(struct_q);
        return match h.kind() {
            Kind::Exact => trie.with_exact_q(lean_types::Option::some(h)),
            Kind::Wildcard => trie.with_wildcard_q(lean_types::Option::some(h)),
        };
    }
    let s = crate::data::data::name::get_string_bang(&root);
    let key2 = drop_root(&key, &root);
    let mut children: Vec<lean_types::Prod<LString, HandlerTrie>> =
        trie.children().iter().cloned().collect();
    if let Some(idx) = children.iter().position(|p| p.fst().as_str() == s.as_str()) {
        let (s0, child) = (children[idx].fst().clone(), children[idx].snd().clone());
        children[idx] = lean_types::Prod::new(s0, handler_trie_insert(child, h, key2));
        trie.with_children(LArray::from_vec(children))
    } else {
        let child = handler_trie_insert(empty_trie(), h, key2);
        children.push(lean_types::Prod::new(s, child));
        trie.with_children(LArray::from_vec(children))
    }
}

/// `HandlerTrie.insertStruct trie key struct`: the structure for field completion at `key`.
pub fn handler_trie_insert_struct(trie: HandlerTrie, key: Name, st: Name) -> HandlerTrie {
    let root = get_root(&key);
    if matches!(root.view(), NameView::Anonymous) {
        let st = trie.struct_q().get().cloned().unwrap_or(st);
        return trie.with_struct_q(lean_types::Option::some(st));
    }
    let s = crate::data::data::name::get_string_bang(&root);
    let key2 = drop_root(&key, &root);
    let mut children: Vec<lean_types::Prod<LString, HandlerTrie>> =
        trie.children().iter().cloned().collect();
    if let Some(idx) = children.iter().position(|p| p.fst().as_str() == s.as_str()) {
        let (s0, child) = (children[idx].fst().clone(), children[idx].snd().clone());
        children[idx] = lean_types::Prod::new(s0, handler_trie_insert_struct(child, key2, st));
        trie.with_children(LArray::from_vec(children))
    } else {
        let child = handler_trie_insert_struct(empty_trie(), key2, st);
        children.push(lean_types::Prod::new(s, child));
        trie.with_children(LArray::from_vec(children))
    }
}

/// `defEvalConfigItem`'s state (`M := StateRefT State TermElabM`): the types to derive
/// `EvalTerm` and `EvalExpr` instances for (its `toDerive`, whose only classes these are) and the
/// omitted fields not seen yet.
struct DState {
    eval_term: Option<HashSet<Expr>>,
    eval_expr: Option<HashSet<Expr>>,
    to_omit: Vec<(Syntax, Name)>,
}

fn eval_term_class() -> Name {
    name(&["Lean", "Elab", "ConfigEval", "EvalTerm"])
}

fn eval_expr_class() -> Name {
    name(&["Lean", "Elab", "ConfigEval", "EvalExpr"])
}

/// `addToDerive cls ty`.
fn add_to_derive(st: &mut DState, cls: &Name, ty: &Expr) {
    let slot = if name_eq(cls, &eval_term_class()) {
        &mut st.eval_term
    } else {
        &mut st.eval_expr
    };
    let set = slot.take().unwrap_or_else(HashSet::empty);
    *slot = Some(set.insert(ty.clone()));
}

/// `hasToOmit key projFn`: whether `key` is omitted (its reference getting `projFn`'s constant
/// information, the entry consumed).
fn has_to_omit(m: &mut TermM<'_>, st: &mut DState, key: &Name, proj_fn: &Name) -> R<bool> {
    let Some(idx) = st.to_omit.iter().position(|(_, n)| name_eq(n, key)) else {
        return Ok(false);
    };
    let r = st.to_omit[idx].0.clone();
    add_const_info(
        m,
        r,
        proj_fn.clone(),
        lean_types::Option::<Expr>::none().into_obj(),
    )?;
    st.to_omit.remove(idx);
    Ok(true)
}

/// `try … catch _ => …` in `TermElabM`: interrupts and runtime exceptions are not caught.
fn caught(e: &Exception) -> bool {
    !crate::env::exception::is_interrupt(e) && !crate::env::core_m::is_runtime(e.clone())
}

/// `hasInstance cls ty`: whether `cls ty` synthesizes; when not, `ty` is recorded for deriving
/// (unless it has free variables).
fn has_instance(m: &mut TermM<'_>, st: &mut DState, cls: &Name, ty: &Expr) -> R<bool> {
    let r = (|| -> R<()> {
        let goal = crate::meta::app_builder::exports::mk_app_m(
            m.inner_mut(),
            cls.clone(),
            LArray::from_vec(vec![ty.clone()]),
        )?;
        crate::meta::synth_instance::exports::synth_instance(
            m.inner_mut(),
            goal,
            lean_types::Option::none(),
        )?;
        Ok(())
    })();
    match r {
        Ok(()) => Ok(true),
        Err(e) if caught(&e) => {
            if !crate::data::vocab::expr::has_fvar(ty) {
                add_to_derive(st, cls, ty);
            }
            Ok(false)
        }
        Err(e) => Err(e),
    }
}

/// `throwErrorAt ref msg` in `MetaM`.
fn meta_throw_error_at<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    r: &Syntax,
    msg: MessageData,
) -> R<T> {
    crate::elab::port_util::throw_error_at(m, r, msg)
}

/// `` m!"`{.ofConstName n}`{suffix}" ``.
fn const_msg(n: &Name, suffix: &str) -> MessageData {
    let m = MessageData::compose(
        text("`"),
        crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
    );
    MessageData::compose(m, text(suffix))
}

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// `checkStruct structName` (`MetaM`): a structure without parameters, indices or universe
/// parameters, else an error at the structure's identifier.
fn check_struct(m: &mut lean_types::monad::MetaM<'_>, struct_id: &Syntax, sn: &Name) -> R<()> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, InductiveValApi as _,
    };
    let env = m.inner().with_state(|s| s.env().clone());
    let env2 = env.clone();
    if !crate::env::structure::is_structure(env, sn.clone()) {
        return meta_throw_error_at(m, struct_id, const_msg(sn, "` is not a structure"));
    }
    let ci = match crate::meta::imports::environment_find_q(&env2, sn) {
        Some(c) => c,
        None => {
            crate::meta::imports::throw_unknown_constant::<Obj>(m, sn.clone())?;
            unreachable!("throwUnknownConstant returned")
        }
    };
    let ConstantInfoView::InductInfo { val } = ci.view() else {
        return meta_throw_error_at(m, struct_id, const_msg(sn, "` is not a structure"));
    };
    let ok = val.to_constant_val().level_params().iter().next().is_none()
        && val.num_indices().to_small() == Some(0)
        && val.num_params().to_small() == Some(0);
    if !ok {
        return meta_throw_error_at(
            m,
            struct_id,
            const_msg(
                sn,
                "` must not have parameters, indices, or universe parameters",
            ),
        );
    }
    Ok(())
}

/// The namespaces open at `defEvalConfigItem`'s quotations (their `hygieneInfo`).
const OPENS: &[&[&str]] = &[
    &["Lean", "Elab", "ConfigEval"],
    &["Lean", "Meta", "Command"],
    &["Lean", "Elab", "Command"],
    &["Lean", "Elab", "Term"],
    &["Lean", "Meta"],
];

fn term_kind(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

fn decl_pre(parts: &[&str]) -> Preresolved {
    Preresolved::decl(name(parts), lean_types::List::nil())
}

fn ns_pre(parts: &[&str]) -> Preresolved {
    Preresolved::namespace(name(parts))
}

fn app(q: &Quot, f: Syntax, xs: Vec<Syntax>) -> Syntax {
    q.node(term_kind("app"), vec![f, q.null(xs)])
}

/// `fun $binders* => $body` (`basicFun`, no type).
fn fun(q: &Quot, binders: Vec<Syntax>, body: Syntax) -> Syntax {
    q.node(
        term_kind("fun"),
        vec![
            q.atom("fun"),
            q.node(
                term_kind("basicFun"),
                vec![q.null(binders), q.null(vec![]), q.atom("=>"), body],
            ),
        ],
    )
}

fn hole(q: &Quot) -> Syntax {
    q.node(term_kind("hole"), vec![q.atom("_")])
}

/// `$x >>= $f`.
fn bind(q: &Quot, x: Syntax, f: Syntax) -> Syntax {
    q.node(name(&["term_>>=_"]), vec![x, q.atom(">>="), f])
}

/// `$f ⟨item.value⟩`.
fn on_item_value(q: &Quot, f: Syntax) -> Syntax {
    let anon = q.node(
        term_kind("anonymousCtor"),
        vec![
            q.atom("⟨"),
            q.null(vec![q.ident_pre(
                "item.value",
                name(&["item", "value"]),
                vec![],
            )]),
            q.atom("⟩"),
        ],
    );
    app(q, f, vec![anon])
}

/// `(… : TermElabM $struct)`'s `TermElabM` identifier.
fn term_elab_m_id(q: &Quot) -> Syntax {
    q.ident_pre(
        "TermElabM",
        name(&["TermElabM"]),
        vec![
            decl_pre(&["Lean", "Elab", "Term", "TermElabM"]),
            ns_pre(&["Lean", "Elab", "Term", "TermElabM"]),
        ],
    )
}

fn config_item_id(q: &Quot) -> Syntax {
    q.ident_pre(
        "ConfigItem",
        name(&["ConfigItem"]),
        vec![
            decl_pre(&["Lean", "Elab", "ConfigEval", "ConfigItem"]),
            ns_pre(&["Lean", "Elab", "ConfigEval", "ConfigItem"]),
        ],
    )
}

fn elab_config_eval(s: &str) -> Name {
    name(&["Lean", "Elab", "ConfigEval", s])
}

fn trace_cls() -> Name {
    name(&["Elab", "ConfigEval"])
}

/// `trace[Elab.ConfigEval] msg` in `TermElabM`.
fn trace(m: &mut TermM<'_>, msg: impl FnOnce() -> MessageData) -> R<()> {
    let cls = trace_cls();
    if crate::core::rt::trace::is_tracing_enabled_for(m.inner().inner(), &cls) {
        crate::core::rt::trace::add_trace(m, &cls, msg())?;
    }
    Ok(())
}

fn bool_text(b: bool) -> MessageData {
    use lean_types::init::data::format::basic::Format;
    crate::data::vocab::message::message_of_format(Format::text(LString::new(if b {
        "true"
    } else {
        "false"
    })))
}

/// A synthesized handler for `key`.
fn handler(struct_id: &Syntax, key: &Name, body: Syntax, proj_fn: &Name) -> EvalConfigItemHandler {
    EvalConfigItemHandler::mk(
        struct_id.clone(),
        key.clone(),
        Kind::Exact,
        TSyntax::from_obj(body.into_obj()),
        lean_types::Option::some(proj_fn.clone()),
        lean_types::Option::none(),
    )
}

/// `visitStruct trie keyPrefix structName allowFailure`: handlers synthesized for the fields of
/// `structName` (recursively for structure-valued fields) where none is given.
fn visit_struct(
    m: &mut TermM<'_>,
    st: &mut DState,
    struct_id: &Syntax,
    trie: HandlerTrie,
    key_prefix: &Name,
    sn: &Name,
    allow_failure: bool,
) -> R<HandlerTrie> {
    let cls = trace_cls();
    let (sn2, kp2) = (sn.clone(), key_prefix.clone());
    crate::core::rt::trace::with_trace_node(
        m,
        &cls,
        |r| crate::core::rt::trace::default_trace_result(r),
        move |_, _| {
            let mm = MessageData::compose(
                text("adding handlers for fields of `"),
                crate::data::vocab::message_format::of_const_name_port(sn2, false),
            );
            let mm = MessageData::compose(mm, text("` with prefix `"));
            let mm = MessageData::compose(mm, crate::data::vocab::message::message_of_name(kp2));
            let mm = MessageData::compose(mm, text("`, allowFailure: "));
            Ok(MessageData::compose(mm, bool_text(allow_failure)))
        },
        |m| visit_struct_body(m, st, struct_id, trie, key_prefix, sn, allow_failure),
        true,
        "",
    )
}

fn visit_struct_body(
    m: &mut TermM<'_>,
    st: &mut DState,
    struct_id: &Syntax,
    trie: HandlerTrie,
    key_prefix: &Name,
    sn: &Name,
    allow_failure: bool,
) -> R<HandlerTrie> {
    use lean_types::lean::core_m::StateApi as _;
    check_struct(m.inner_mut(), struct_id, sn)?;
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let fields = crate::env::structure::get_structure_fields_flattened(env, sn.clone(), false);
    let (ctx, self_) = crate::elab::port_util::local_decl_ctx(
        m.inner_mut(),
        name(&["self"]),
        0,
        Expr::r#const(sn.clone(), lean_types::List::nil()),
        0,
    )?;
    crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, move |m| {
        let mut trie = trie;
        for field in fields.iter() {
            let key = slean_init::core_data::init::prelude::name_append(
                key_prefix.clone(),
                field.clone(),
            );
            let proj = crate::meta::app_builder::exports::mk_projection(
                m.inner_mut(),
                self_.clone(),
                field.clone(),
            )?;
            let Some(proj_fn) = crate::data::vocab::expr::const_name_q(
                &crate::data::vocab::expr::get_app_fn(&proj),
            )
            .get()
            .cloned() else {
                // `panic!`: Lean reports it and the loop goes on.
                let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Lean.Elab.ConfigEval.DeriveEvalConfigItem"),
                    &LString::new(
                        "_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.defEvalConfigItem.visitStruct",
                    ),
                    lean_obj::Nat::small(253),
                    lean_obj::Nat::small(54),
                    &LString::new("(Internal error) Invalid projection {inlineExpr proj}"),
                );
                lean_types::externs::init::prelude::panic_core(
                    &lean_types::init::prelude::Inhabited::mk(Obj::boxed(0)),
                    msg,
                );
                continue;
            };
            if has_to_omit(m, st, &key, &proj_fn)? {
                let k = key.clone();
                trace(m, move || {
                    let mm = MessageData::compose(
                        text("key `"),
                        crate::data::vocab::message::message_of_name(k),
                    );
                    MessageData::compose(mm, text("` was excluded, skipping"))
                })?;
                continue;
            }
            let field_ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), proj)?;
            let exact_handler_q = handler_trie_find_q(&trie, &key, Kind::Exact);
            let mut has_exact = exact_handler_q
                .as_ref()
                .is_some_and(|(k2, _)| name_eq(&key, k2));
            let has_wildcard = handler_trie_find_q(&trie, &key, Kind::Wildcard).is_some();
            {
                let k = key.clone();
                trace(m, move || {
                    let mm = MessageData::compose(
                        text("key `"),
                        crate::data::vocab::message::message_of_name(k),
                    );
                    let mm = MessageData::compose(mm, text("` hasExact: "));
                    let mm = MessageData::compose(mm, bool_text(has_exact));
                    let mm = MessageData::compose(mm, text(", hasWildcard: "));
                    MessageData::compose(mm, bool_text(has_wildcard))
                })?;
            }
            let mut synthesized_handler = false;
            if !has_exact {
                // `(pure { config with $(mkIdent key):ident := value })`
                let q = crate::elab::syntax::term_quot(m);
                let lval = q.node(
                    term_kind("structInstLVal"),
                    vec![
                        slean_init::core_data::init::meta::defs::mk_ident(key.clone())
                            .raw()
                            .clone(),
                        q.null(vec![]),
                    ],
                );
                let field_def = q.node(
                    term_kind("structInstFieldDef"),
                    vec![q.atom(":="), q.null(vec![]), q.ident("value")],
                );
                let field_stx = q.node(
                    term_kind("structInstField"),
                    vec![
                        lval,
                        q.null(vec![q.null(vec![]), q.null(vec![]), field_def]),
                    ],
                );
                let inst = q.node(
                    term_kind("structInst"),
                    vec![
                        q.atom("{"),
                        q.null(vec![q.null(vec![q.ident("config")]), q.atom("with")]),
                        q.node(term_kind("structInstFields"), vec![q.null(vec![field_stx])]),
                        q.node(term_kind("optEllipsis"), vec![q.null(vec![])]),
                        q.null(vec![]),
                        q.atom("}"),
                    ],
                );
                let pure = q.ident_pre("pure", name(&["pure"]), vec![decl_pre(&["Pure", "pure"])]);
                let body = app(&q, pure, vec![inst]);
                let bool_ty = Expr::r#const(name(&["Bool"]), lean_types::List::nil());
                let is_bool = {
                    use crate::meta::basic::MetaOps as _;
                    let ft = field_ty.clone();
                    m.inner_mut().with_reducible(|mm| {
                        crate::meta::meta_basic::exports::is_expr_def_eq(mm, ft, bool_ty)
                    })?
                };
                if is_bool {
                    let pf = proj_fn.clone();
                    trace(m, move || {
                        let mm = MessageData::compose(
                            text("field `"),
                            crate::data::vocab::message_format::of_const_name_port(pf, false),
                        );
                        let mm = MessageData::compose(mm, text("`, using "));
                        MessageData::compose(
                            mm,
                            crate::data::vocab::message_format::of_const_name_port(
                                elab_config_eval("evalBoolItem"),
                                false,
                            ),
                        )
                    })?;
                    // `(fun config item => evalBoolItem item >>= fun value => $body:term)`
                    let q = crate::elab::syntax::term_quot(m);
                    let item = q.ident("item");
                    let eval_bool = q.ident_pre(
                        "evalBoolItem",
                        name(&["evalBoolItem"]),
                        vec![
                            decl_pre(&["Lean", "Elab", "ConfigEval", "evalBoolItem"]),
                            ns_pre(&["Lean", "Elab", "ConfigEval", "evalBoolItem"]),
                        ],
                    );
                    let inner = bind(
                        &q,
                        app(&q, eval_bool, vec![item.clone()]),
                        fun(&q, vec![q.ident("value")], body),
                    );
                    let body = fun(&q, vec![q.ident("config"), item], inner);
                    trie = handler_trie_insert(
                        trie,
                        handler(struct_id, &key, body, &proj_fn),
                        key.clone(),
                    );
                    has_exact = true;
                    synthesized_handler = true;
                } else {
                    let has_eval_term = has_instance(m, st, &eval_term_class(), &field_ty)?;
                    let has_eval_expr = has_instance(m, st, &eval_expr_class(), &field_ty)?;
                    let pf = proj_fn.clone();
                    trace(m, move || {
                        let mm = MessageData::compose(
                            text("field `"),
                            crate::data::vocab::message_format::of_const_name_port(pf, false),
                        );
                        let mm = MessageData::compose(mm, text("`, hasEvalTerm: "));
                        let mm = MessageData::compose(mm, bool_text(has_eval_term));
                        let mm = MessageData::compose(mm, text(", hasEvalExpr: "));
                        MessageData::compose(mm, bool_text(has_eval_expr))
                    })?;
                    has_exact = has_eval_term || has_eval_expr;
                    synthesized_handler = synthesized_handler || has_eval_term || has_eval_expr;
                    // `mkHandler eval`: `(item.checkNotBool >>= fun _ => $eval:term >>= fun value => $body)`
                    let mk_handler = |m: &mut TermM<'_>, eval: Syntax| -> Syntax {
                        let q = crate::elab::syntax::term_quot(m);
                        let check = q.ident_pre(
                            "item.checkNotBool",
                            name(&["item", "checkNotBool"]),
                            vec![],
                        );
                        let then = bind(&q, eval, fun(&q, vec![q.ident("value")], body.clone()));
                        bind(&q, check, fun(&q, vec![hole(&q)], then))
                    };
                    let eval_id = |q: &Quot, s: &str, with_ns: bool| {
                        let mut pre = vec![decl_pre(&["Lean", "Elab", "ConfigEval", s])];
                        if with_ns {
                            pre.push(ns_pre(&["Lean", "Elab", "ConfigEval", s]));
                        }
                        q.ident_pre(s, name(&[s]), pre)
                    };
                    let body2 = match (has_eval_term, has_eval_expr) {
                        (true, true) => {
                            let q = crate::elab::syntax::term_quot(m);
                            let e = on_item_value(&q, eval_id(&q, "evalTermOrExprWithElab", false));
                            mk_handler(m, e)
                        }
                        (false, true) => {
                            let q = crate::elab::syntax::term_quot(m);
                            let e = on_item_value(&q, eval_id(&q, "evalExprWithElab", true));
                            mk_handler(m, e)
                        }
                        (true, false) => {
                            let q = crate::elab::syntax::term_quot(m);
                            let e = on_item_value(&q, eval_id(&q, "evalTermWithRef", false));
                            mk_handler(m, e)
                        }
                        (false, false) => {
                            let q = crate::elab::syntax::term_quot(m);
                            let f = q.ident_pre(
                                "item.throwCannotSetOption",
                                name(&["item", "throwCannotSetOption"]),
                                vec![],
                            );
                            app(&q, f, vec![crate::elab::quot::quote_name(sn)])
                        }
                    };
                    // `(fun _ item => $body)`
                    let q = crate::elab::syntax::term_quot(m);
                    let body3 = fun(&q, vec![hole(&q), q.ident("item")], body2);
                    trie = handler_trie_insert(
                        trie,
                        handler(struct_id, &key, body3, &proj_fn),
                        key.clone(),
                    );
                }
            }
            let w = crate::meta::meta_basic::exports::whnf_r(m.inner_mut(), field_ty.clone())?;
            if let Some(sn2) = crate::data::vocab::expr::const_name_q(&w).get().cloned() {
                let env = m.inner().inner().with_state(|s| s.env().clone());
                if crate::env::structure::is_structure(env, sn2.clone()) {
                    trie = handler_trie_insert_struct(trie, key.clone(), sn2.clone());
                    let ok = match check_struct(m.inner_mut(), struct_id, &sn2) {
                        Ok(()) => true,
                        Err(e) if caught(&e) => false,
                        Err(e) => return Err(e),
                    };
                    if ok {
                        let af = allow_failure || has_exact || exact_handler_q.is_some();
                        trie = visit_struct(m, st, struct_id, trie, &key, &sn2, af)?;
                    }
                }
            }
            if !(allow_failure || has_exact || has_wildcard || synthesized_handler) {
                let mm = MessageData::compose(
                    text("Field `"),
                    crate::data::vocab::message::message_of_name(key.clone()),
                );
                let mm = MessageData::compose(mm, text("` of type"));
                let mm = MessageData::compose(
                    mm,
                    crate::data::vocab::message_inline::inline_expr(
                        field_ty,
                        lean_obj::Nat::small(30),
                    ),
                );
                let mm = MessageData::compose(mm, text("is missing both `"));
                let mm = MessageData::compose(
                    mm,
                    crate::data::vocab::message_format::of_const_name_port(
                        eval_term_class(),
                        false,
                    ),
                );
                let mm = MessageData::compose(mm, text("` and `"));
                let mm = MessageData::compose(
                    mm,
                    crate::data::vocab::message_format::of_const_name_port(
                        eval_expr_class(),
                        false,
                    ),
                );
                let mm = MessageData::compose(mm, text("` instances."));
                let note = crate::data::vocab::message::message_note(text(
                    "The scoped `ensure_eval_term_instance` and `ensure_eval_expr_instance` commands in `Lean.Elab.ConfigEval` were not able to derive instances.",
                ));
                return super::basic::throw_error_at(
                    m,
                    struct_id.clone(),
                    MessageData::compose(mm, note),
                );
            }
        }
        Ok(trie)
    })
}

/// `mkTrie structName allowFailure`: the given handlers, then the synthesized ones, then a
/// `config` handler through an `EvalExpr` instance of the structure itself.
fn mk_trie(
    m: &mut TermM<'_>,
    st: &mut DState,
    tk: &Syntax,
    struct_id: &Syntax,
    view: &EvalConfigItemView,
    sn: &Name,
    allow_failure: bool,
) -> R<HandlerTrie> {
    let mut trie = handler_trie_insert_struct(empty_trie(), Name::anonymous(), sn.clone());
    for h in view.handlers().iter() {
        if matches!(h.key().view(), NameView::Anonymous) && h.kind() == Kind::Exact {
            return super::basic::throw_error_at(
                m,
                h.r#ref().clone(),
                text("Unexpected empty key for handler"),
            );
        }
        if let Some((key, _)) = handler_trie_find_q(&trie, h.key(), h.kind()) {
            let mm = MessageData::compose(
                text("Duplicate handler for key `"),
                crate::data::vocab::message::message_of_name(key),
            );
            return super::basic::throw_error_at(
                m,
                h.r#ref().clone(),
                MessageData::compose(mm, text("`")),
            );
        }
        let key = h.key().clone();
        trie = handler_trie_insert(trie, h.clone(), key);
    }
    trie = visit_struct(
        m,
        st,
        struct_id,
        trie,
        &Name::anonymous(),
        sn,
        allow_failure,
    )?;
    let config = name(&["config"]);
    let omitted = has_to_omit(m, st, &config, sn)?;
    if !(omitted || handler_trie_find_q(&trie, &config, Kind::Exact).is_some()) {
        let ty = Expr::r#const(sn.clone(), lean_types::List::nil());
        if has_instance(m, st, &eval_expr_class(), &ty)? {
            // `(fun _ item => (evalExprWithElab ⟨item.value⟩ : TermElabM $struct))`
            let q = crate::elab::syntax::term_quot(m);
            let eval = q.ident_pre(
                "evalExprWithElab",
                name(&["evalExprWithElab"]),
                vec![
                    decl_pre(&["Lean", "Elab", "ConfigEval", "evalExprWithElab"]),
                    ns_pre(&["Lean", "Elab", "ConfigEval", "evalExprWithElab"]),
                ],
            );
            let lp = q.node(
                term_kind("hygienicLParen"),
                vec![
                    q.atom("("),
                    q.node(name(&["hygieneInfo"]), vec![q.hygiene_ident(OPENS)]),
                ],
            );
            let ascr = q.node(
                term_kind("typeAscription"),
                vec![
                    lp,
                    on_item_value(&q, eval),
                    q.atom(":"),
                    q.null(vec![app(&q, term_elab_m_id(&q), vec![struct_id.clone()])]),
                    q.atom(")"),
                ],
            );
            let body = fun(&q, vec![hole(&q), q.ident("item")], ascr);
            let h = EvalConfigItemHandler::mk(
                tk.clone(),
                config.clone(),
                Kind::Exact,
                TSyntax::from_obj(body.into_obj()),
                lean_types::Option::none(),
                lean_types::Option::none(),
            );
            trie = handler_trie_insert(trie, h, config);
        }
    }
    Ok(trie)
}

/// `$x >>= fun _ => $body` after `$f $(quote n)`.
fn info_then(m: &mut TermM<'_>, raw: &str, val: &[&str], n: &Name, body: Syntax) -> Syntax {
    let q = crate::elab::syntax::term_quot(m);
    let f = q.ident_pre(raw, name(val), vec![]);
    let x = app(&q, f, vec![crate::elab::quot::quote_name(n)]);
    bind(&q, x, fun(&q, vec![hole(&q)], body))
}

/// `assemble trie onFail`: the key matcher of the trie (using `item` of the current macro scope).
fn assemble(
    m: &mut TermM<'_>,
    struct_id: &Syntax,
    trie: &HandlerTrie,
    on_fail: Syntax,
) -> R<Syntax> {
    let children: Vec<lean_types::Prod<LString, HandlerTrie>> =
        trie.children().iter().cloned().collect();
    // `bodyApplied h`: `(($h.body : $struct → ConfigItem → TermElabM $struct) config item')`.
    let body_applied = |m: &mut TermM<'_>, h: &EvalConfigItemHandler| -> Syntax {
        let q = crate::elab::syntax::term_quot(m);
        let lp = q.node(
            term_kind("hygienicLParen"),
            vec![
                q.atom("("),
                q.node(name(&["hygieneInfo"]), vec![q.hygiene_ident(OPENS)]),
            ],
        );
        let ret = app(&q, term_elab_m_id(&q), vec![struct_id.clone()]);
        let arrow2 = q.node(
            term_kind("arrow"),
            vec![config_item_id(&q), q.atom("→"), ret],
        );
        let arrow = q.node(
            term_kind("arrow"),
            vec![struct_id.clone(), q.atom("→"), arrow2],
        );
        let ascr = q.node(
            term_kind("typeAscription"),
            vec![
                lp,
                h.body().raw().clone(),
                q.atom(":"),
                q.null(vec![arrow]),
                q.atom(")"),
            ],
        );
        app(&q, ascr, vec![q.ident("config"), q.ident("item'")])
    };
    // `handleChildren onFail`.
    let handle_children = |m: &mut TermM<'_>, on_fail: Syntax| -> R<Syntax> {
        if children.is_empty() {
            return Ok(on_fail);
        }
        let mut cases = Vec::new();
        for c in &children {
            cases.push((
                c.fst().clone(),
                assemble(m, struct_id, c.snd(), on_fail.clone())?,
            ));
        }
        let q = crate::elab::syntax::term_quot(m);
        let root = q.ident("root");
        let body = super::util::make_string_matcher(m, &root, cases, &on_fail)?;
        let let_config = q.node(term_kind("letConfig"), vec![q.null(vec![])]);
        let let_decl = |id: Syntax, val: Syntax| {
            q.node(
                term_kind("letDecl"),
                vec![q.node(
                    term_kind("letIdDecl"),
                    vec![
                        q.node(term_kind("letId"), vec![id]),
                        q.null(vec![]),
                        q.null(vec![]),
                        q.atom(":="),
                        val,
                    ],
                )],
            )
        };
        let have = |decl: Syntax, body: Syntax| {
            q.node(
                term_kind("have"),
                vec![
                    q.atom("have"),
                    let_config.clone(),
                    decl,
                    q.null(vec![]),
                    body,
                ],
            )
        };
        let item = q.ident("item");
        let shift = have(
            let_decl(
                item.clone(),
                q.ident_pre("item.shift", name(&["item", "shift"]), vec![]),
            ),
            body,
        );
        let keep = have(let_decl(q.ident("item'"), item), shift);
        Ok(have(
            let_decl(
                root,
                q.ident_pre("item.getRootStr", name(&["item", "getRootStr"]), vec![]),
            ),
            keep,
        ))
    };
    // `handleWildcard`.
    let body = match trie.wildcard_q().get().cloned() {
        Some(h) => {
            let body = body_applied(m, &h);
            if children.is_empty() {
                body
            } else {
                let jp = crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, |m| {
                    crate::elab::syntax::term_quot(m).ident("doWildcard")
                });
                let q = crate::elab::syntax::term_quot(m);
                let lp = q.node(
                    term_kind("hygienicLParen"),
                    vec![
                        q.atom("("),
                        q.node(name(&["hygieneInfo"]), vec![q.hygiene_ident(OPENS)]),
                    ],
                );
                let unit = q.node(term_kind("tuple"), vec![lp, q.null(vec![]), q.atom(")")]);
                let call = app(&q, jp.clone(), vec![unit]);
                let body2 = handle_children(m, call)?;
                // `(have $jp (_ : Unit) := $body; $body')`
                let q = crate::elab::syntax::term_quot(m);
                let unit_id = q.ident_pre(
                    "Unit",
                    name(&["Unit"]),
                    vec![decl_pre(&["Unit"]), ns_pre(&["Unit"])],
                );
                let binder = q.node(
                    term_kind("explicitBinder"),
                    vec![
                        q.atom("("),
                        q.null(vec![hole(&q)]),
                        q.null(vec![q.atom(":"), unit_id]),
                        q.null(vec![]),
                        q.atom(")"),
                    ],
                );
                let decl = q.node(
                    term_kind("letDecl"),
                    vec![q.node(
                        term_kind("letIdDecl"),
                        vec![
                            q.node(term_kind("letId"), vec![jp]),
                            q.null(vec![binder]),
                            q.null(vec![]),
                            q.atom(":="),
                            body,
                        ],
                    )],
                );
                q.node(
                    term_kind("have"),
                    vec![
                        q.atom("have"),
                        q.node(term_kind("letConfig"), vec![q.null(vec![])]),
                        decl,
                        q.atom(";"),
                        body2,
                    ],
                )
            }
        }
        None => handle_children(m, on_fail.clone())?,
    };
    // `handleExact`: `(if item.isAnonymous then $onAnon else $body)`.
    let on_anon = match trie.exact_q().get().cloned() {
        Some(h) => body_applied(m, &h),
        None => on_fail,
    };
    let q = crate::elab::syntax::term_quot(m);
    let is_anon = q.ident_pre("item.isAnonymous", name(&["item", "isAnonymous"]), vec![]);
    let mut body = q.node(
        name(&["termIfThenElse"]),
        vec![
            q.atom("if"),
            is_anon,
            q.atom("then"),
            on_anon,
            q.atom("else"),
            body,
        ],
    );
    if let Some(proj_fn) = trie.proj_fn_q().get().cloned() {
        body = info_then(
            m,
            "item'.addConstInfo",
            &["item'", "addConstInfo"],
            &proj_fn,
            body,
        );
    }
    if let Some(st) = trie.struct_q().get().cloned() {
        body = info_then(
            m,
            "item.addCompletionInfo",
            &["item", "addCompletionInfo"],
            &st,
            body,
        );
    }
    Ok(body)
}

/// `mkCmd structName`: `def $fnIdent $extraBinders* : EvalConfigItem $struct where set config
/// item := …` with the assembled matcher.
#[allow(clippy::too_many_arguments)]
fn mk_cmd(
    m: &mut TermM<'_>,
    doc_q: &lean_types::Option<TSyntax>,
    vis_q: &lean_types::Option<TSyntax>,
    tk: &Syntax,
    struct_id: &Syntax,
    fn_ident: &Syntax,
    extra_binders: &LArray<Syntax>,
    view: &EvalConfigItemView,
    sn: &Name,
) -> R<Syntax> {
    let mut st = DState {
        eval_term: None,
        eval_expr: None,
        to_omit: view
            .omit_fields()
            .iter()
            .map(|p| (p.fst().raw().clone(), p.snd().clone()))
            .collect(),
    };
    let trie = mk_trie(m, &mut st, tk, struct_id, view, sn, false)?;
    let q = crate::elab::syntax::term_quot(m);
    let invalid_option = q.ident("invalidOption");
    let item = q.ident("item");
    let on_fail = app(&q, invalid_option.clone(), vec![item.clone()]);
    let body = assemble(m, struct_id, &trie, on_fail)?;
    let none = || q.null(vec![]);
    let opt = |o: &lean_types::Option<TSyntax>| match o.get() {
        Some(s) => q.null(vec![s.raw().clone()]),
        None => q.null(vec![]),
    };
    let command = |k: &str| name(&["Lean", "Parser", "Command", k]);
    let mods = q.node(
        command("declModifiers"),
        vec![
            opt(doc_q),
            none(),
            opt(vis_q),
            none(),
            none(),
            none(),
            none(),
        ],
    );
    let no_info = lean_types::init::prelude::SourceInfo::none();
    let decl_id = Syntax::node(
        no_info.clone(),
        command("declId"),
        LArray::from_vec(vec![
            fn_ident.clone(),
            Syntax::node(
                no_info,
                crate::elab::quot::null_kind(),
                LArray::from_vec(vec![]),
            ),
        ]),
    );
    let eval_config_item = q.ident_pre(
        "EvalConfigItem",
        name(&["EvalConfigItem"]),
        vec![
            decl_pre(&["Lean", "Elab", "ConfigEval", "EvalConfigItem"]),
            ns_pre(&["Lean", "Elab", "ConfigEval", "EvalConfigItem"]),
        ],
    );
    let sig = q.node(
        command("optDeclSig"),
        vec![
            q.null(extra_binders.iter().cloned().collect()),
            q.null(vec![q.node(
                term_kind("typeSpec"),
                vec![
                    q.atom(":"),
                    app(&q, eval_config_item, vec![struct_id.clone()]),
                ],
            )]),
        ],
    );
    let set = q.ident_pre(
        "set",
        name(&["set"]),
        vec![decl_pre(&["MonadStateOf", "set"])],
    );
    let binder = |id: Syntax, ty: Syntax| {
        q.node(
            term_kind("explicitBinder"),
            vec![
                q.atom("("),
                q.null(vec![id]),
                q.null(vec![q.atom(":"), ty]),
                none(),
                q.atom(")"),
            ],
        )
    };
    let item_binder = binder(item.clone(), config_item_id(&q));
    let binders = q.null(vec![
        binder(q.ident("config"), struct_id.clone()),
        item_binder.clone(),
    ]);
    let ret_ty = q.null(vec![q.node(
        term_kind("typeSpec"),
        vec![
            q.atom(":"),
            app(&q, term_elab_m_id(&q), vec![struct_id.clone()]),
        ],
    )]);
    // `have invalidOption (item : ConfigItem) : TermElabM $struct := item.throwInvalidOption (some $(quote structName))`
    let lp = q.node(
        term_kind("hygienicLParen"),
        vec![
            q.atom("("),
            q.node(name(&["hygieneInfo"]), vec![q.hygiene_ident(OPENS)]),
        ],
    );
    let some = q.ident_pre("some", name(&["some"]), vec![decl_pre(&["Option", "some"])]);
    let some_app = app(&q, some, vec![crate::elab::quot::quote_name(sn)]);
    let throw = app(
        &q,
        q.ident_pre(
            "item.throwInvalidOption",
            name(&["item", "throwInvalidOption"]),
            vec![],
        ),
        vec![q.node(term_kind("paren"), vec![lp, some_app, q.atom(")")])],
    );
    let let_config = q.node(term_kind("letConfig"), vec![none()]);
    let have_decl = q.node(
        term_kind("letDecl"),
        vec![q.node(
            term_kind("letIdDecl"),
            vec![
                q.node(term_kind("letId"), vec![invalid_option]),
                q.null(vec![item_binder]),
                ret_ty.clone(),
                q.atom(":="),
                throw,
            ],
        )],
    );
    let have = q.node(
        term_kind("doHave"),
        vec![q.atom("have"), let_config.clone(), have_decl],
    );
    // `let item' := item`
    let let_decl = q.node(
        term_kind("letDecl"),
        vec![q.node(
            term_kind("letIdDecl"),
            vec![
                q.node(term_kind("letId"), vec![q.ident("item'")]),
                none(),
                none(),
                q.atom(":="),
                item,
            ],
        )],
    );
    let do_let = q.node(
        term_kind("doLet"),
        vec![q.atom("let"), none(), let_config, let_decl],
    );
    let seq_item = |x: Syntax| q.node(term_kind("doSeqItem"), vec![x, none()]);
    let do_expr = q.node(term_kind("doExpr"), vec![body]);
    let do_block = q.node(
        term_kind("do"),
        vec![
            q.atom("do"),
            q.node(
                term_kind("doSeqIndent"),
                vec![q.null(vec![seq_item(have), seq_item(do_let), seq_item(do_expr)])],
            ),
        ],
    );
    let field_def = q.node(
        term_kind("structInstFieldDef"),
        vec![q.atom(":="), none(), do_block],
    );
    let field = q.node(
        term_kind("structInstField"),
        vec![
            q.node(term_kind("structInstLVal"), vec![set, none()]),
            q.null(vec![binders, ret_ty, field_def]),
        ],
    );
    let where_ = q.node(
        command("whereStructInst"),
        vec![
            q.atom("where"),
            q.node(term_kind("structInstFields"), vec![q.null(vec![field])]),
            none(),
        ],
    );
    let def = q.node(
        command("definition"),
        vec![q.atom("def"), decl_id, sig, where_, none()],
    );
    Ok(q.node(command("declaration"), vec![mods, def]))
}

/// `logErrorAt ref msg` at `CommandElabM`.
fn log_error_at(
    m: &mut lean_types::monad::CommandM<'_>,
    r: Syntax,
    msg: MessageData,
) -> Result<Obj, Exception> {
    crate::elab::log::log_error_at(m, &r, msg).map(|()| Obj::boxed(0))
}

lean_obj::import! {
    /// `realizeGlobalConstNoOverloadWithInfo id expectedType?` (CoreM).
    fn realize_global_const_no_overload_with_info(m: &mut lean_types::monad::CoreM<'_>, id: Syntax, expected: Obj) -> Result<Name, Exception> =
        "l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo"(id, expected, m..2);
    /// `ensureEvalExpr vis? kind tk t type` (CommandElabM).
    fn ensure_eval_expr(m: &mut lean_types::monad::CommandM<'_>, vis: Obj, kind: Syntax, tk: Syntax, t: Syntax, ty: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_ConfigEval_ensureEvalExpr"(vis, kind, tk, t, ty, m..2);
}

/// `liftTermElabM x` with a Rust `x` over `caps`: the Lean values `x` needs ride as the Lean
/// closure's fixed arguments (a Lean closure can cross threads and `lean_mark_mt` cannot see
/// what a Rust closure captures, spec 003 FR13); `x`'s result is a Lean value.
fn lift_term(
    m: &mut lean_types::monad::CommandM<'_>,
    caps: Vec<Obj>,
    x: impl Fn(&mut TermM<'_>, &[Obj]) -> R<Obj> + Send + Sync + 'static,
) -> R<Obj> {
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        caps,
        0,
        move |m, caps, _| x(m, caps).map_err(|e| e.into_obj()),
    );
    crate::elab::macro_arg_util::imports::lift_term_elab_m(m, k.into_obj())
}

/// `defEvalConfigItem doc? vis? kind tk struct fnIdent extraBinders view`: derives the missing
/// `EvalTerm`/`EvalExpr` instances of the structure's fields, then defines the `EvalConfigItem`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.ConfigEval.defEvalConfigItem", boxed)]
pub fn def_eval_config_item(
    m: &mut lean_types::monad::CommandM<'_>,
    doc_q: lean_types::Option<TSyntax>,
    vis_q: lean_types::Option<TSyntax>,
    kind: TSyntax,
    tk: Syntax,
    struct_id: TSyntax,
    fn_ident: TSyntax,
    extra_binders: Obj,
    view: EvalConfigItemView,
) -> R<()> {
    let extra_binders = LArray::<Syntax>::from_obj(extra_binders);
    let struct_stx = struct_id.raw().clone();
    let sn = Name::from_obj(lift_term(
        m,
        vec![struct_stx.clone().into_obj()],
        |m, caps| {
            realize_global_const_no_overload_with_info(
                m.inner_mut().inner_mut(),
                Syntax::from_obj(caps[0].clone()),
                lean_types::Option::<Expr>::none().into_obj(),
            )
            .map(|n| n.into_obj())
        },
    )?);
    // Pass one: the trie, collecting the missing instances (back as
    // `(evalTerm?, evalExpr?, toOmit)`, Lean values).
    let caps = vec![
        tk.clone().into_obj(),
        struct_stx.clone().into_obj(),
        view.clone().into_obj(),
        sn.clone().into_obj(),
    ];
    let st = lift_term(m, caps, |m, caps| {
        let tk1 = Syntax::from_obj(caps[0].clone());
        let s2 = Syntax::from_obj(caps[1].clone());
        let v1 = EvalConfigItemView::from_obj(caps[2].clone());
        let sn1 = Name::from_obj(caps[3].clone());
        let mut st = DState {
            eval_term: None,
            eval_expr: None,
            to_omit: v1
                .omit_fields()
                .iter()
                .map(|p| (p.fst().raw().clone(), p.snd().clone()))
                .collect(),
        };
        mk_trie(m, &mut st, &tk1, &s2, &v1, &sn1, true)?;
        let opt = |s: Option<HashSet<Expr>>| match s {
            Some(s) => lean_types::Option::some(s),
            None => lean_types::Option::none(),
        };
        let omit: Vec<lean_types::Prod<Syntax, Name>> = st
            .to_omit
            .into_iter()
            .map(|(r, n)| lean_types::Prod::new(r, n))
            .collect();
        Ok(lean_types::Prod::new(
            opt(st.eval_term),
            lean_types::Prod::new(opt(st.eval_expr), LArray::from_vec(omit)),
        )
        .into_obj())
    })?;
    let st = lean_types::Prod::<
        lean_types::Option<HashSet<Expr>>,
        lean_types::Prod<lean_types::Option<HashSet<Expr>>, LArray<lean_types::Prod<Syntax, Name>>>,
    >::from_obj(st);
    let eval_term: Option<HashSet<Expr>> = st.fst().get().cloned();
    let eval_expr: Option<HashSet<Expr>> = st.snd().fst().get().cloned();
    let to_omit: Vec<(Syntax, Name)> = st
        .snd()
        .snd()
        .iter()
        .map(|p| (p.fst().clone(), p.snd().clone()))
        .collect();
    for (r, n) in &to_omit {
        let mm = MessageData::compose(
            text("No such field `"),
            crate::data::vocab::message::message_of_name(n.clone()),
        );
        let mm = MessageData::compose(mm, text("` of `"));
        let mm = MessageData::compose(
            mm,
            crate::data::vocab::message_format::of_const_name_port(sn.clone(), false),
        );
        log_error_at(m, r.clone(), MessageData::compose(mm, text("`")))?;
    }
    // Back in CommandElabM: derive the instances.
    let derive = |m: &mut lean_types::monad::CommandM<'_>,
                  set: &Option<HashSet<Expr>>,
                  term: bool|
     -> R<()> {
        let tys: Vec<Expr> = match set {
            Some(s) => s.fold(Vec::new(), |mut v, e| {
                v.push(e.clone());
                v
            }),
            None => Vec::new(),
        };
        for ty in tys {
            let r = if term {
                super::derive_eval_term::ensure_eval_term(
                    m,
                    vis_q.clone(),
                    kind.clone(),
                    tk.clone(),
                    struct_stx.clone(),
                    ty.clone(),
                )
            } else {
                ensure_eval_expr(
                    m,
                    vis_q.clone().into_obj(),
                    kind.raw().clone(),
                    tk.clone(),
                    struct_stx.clone(),
                    ty.clone().into_obj(),
                )
                .map(|_| ())
            };
            match r {
                Ok(()) => {}
                Err(e) if !crate::env::exception::is_interrupt(&e) => {
                    if crate::elab::def_view::cmd_tracing_enabled(
                        m,
                        &name(&["trace", "Elab", "ConfigEval"]),
                    )? {
                        let head = if term {
                            "Deriving EvalTerm instance for `"
                        } else {
                            "Deriving EvalEval instance for `"
                        };
                        let mm = MessageData::compose(
                            text(head),
                            crate::data::vocab::message_format::of_expr_port(ty),
                        );
                        let mm = MessageData::compose(mm, text("` failed: "));
                        let mm =
                            MessageData::compose(mm, crate::env::exception::to_message_data(e));
                        crate::elab::def_view::cmd_add_trace(m, trace_cls(), mm)?;
                    }
                }
                Err(e) => return Err(e),
            }
        }
        Ok(())
    };
    derive(m, &eval_term, true)?;
    derive(m, &eval_expr, false)?;
    // Pass two: the trie rebuilt with these instances, and the command.
    let caps = vec![
        doc_q.clone().into_obj(),
        vis_q.clone().into_obj(),
        tk.clone().into_obj(),
        struct_id.raw().clone().into_obj(),
        fn_ident.raw().clone().into_obj(),
        extra_binders.clone().into_obj(),
        view.clone().into_obj(),
        sn.clone().into_obj(),
    ];
    let cmd = Syntax::from_obj(lift_term(m, caps, |m, caps| {
        let doc_q2 = lean_types::Option::<TSyntax>::from_obj(caps[0].clone());
        let vis_q2 = lean_types::Option::<TSyntax>::from_obj(caps[1].clone());
        let tk2 = Syntax::from_obj(caps[2].clone());
        let s3 = Syntax::from_obj(caps[3].clone());
        let fi = Syntax::from_obj(caps[4].clone());
        let eb = LArray::<Syntax>::from_obj(caps[5].clone());
        let v2 = EvalConfigItemView::from_obj(caps[6].clone());
        let sn2 = Name::from_obj(caps[7].clone());
        crate::elab::term::term_elab_m::with_fresh_macro_scope_r(m, |m| {
            mk_cmd(m, &doc_q2, &vis_q2, &tk2, &s3, &fi, &eb, &v2, &sn2)
        })
        .map(|s| s.into_obj())
    })?);
    // v4.37: `Command.withoutCheckDeprecated <| elabCommand cmd`: the generated code sets every
    // field, deprecated ones included; their uses in configuration syntax are reported when the
    // configuration is elaborated.
    {
        use lean_types::lean::elab::command::ContextApi as _;
        let ctx = m
            .ctx()
            .clone()
            .with_check_deprecated(lean_types::lean::core_m::DeprecationCheck::None);
        m.with_ctx(&ctx, |m| crate::elab::command::elab_command(m, cmd))?;
    }
    Ok(())
}

/// Port entries of `defEvalConfigItem`'s helpers, with abi-gen's signatures.
pub mod entries2 {
    use super::*;

    fn tsyn(s: Syntax) -> TSyntax {
        TSyntax::from_obj(s.into_obj())
    }

    /// `HandlerTrie.find?`.
    #[lean_obj::lean_export("_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.find?", boxed, repr(x2 = u8))]
    pub fn handler_trie_find_q(
        trie: HandlerTrie,
        key: Name,
        kind: Kind,
    ) -> lean_types::Option<lean_types::Prod<Name, EvalConfigItemHandler>> {
        match super::handler_trie_find_q(&trie, &key, kind) {
            Some((k, h)) => lean_types::Option::some(lean_types::Prod::new(k, h)),
            None => lean_types::Option::none(),
        }
    }
    /// `HandlerTrie.insert`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.insert"
    )]
    pub fn handler_trie_insert(
        trie: HandlerTrie,
        h: EvalConfigItemHandler,
        key: Name,
    ) -> HandlerTrie {
        super::handler_trie_insert(trie, h, key)
    }
    /// `HandlerTrie.insertStruct`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.insertStruct"
    )]
    pub fn handler_trie_insert_struct(trie: HandlerTrie, key: Name, st: Name) -> HandlerTrie {
        super::handler_trie_insert_struct(trie, key, st)
    }
    /// `defEvalConfigItem.checkStruct`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.defEvalConfigItem.checkStruct",
        boxed
    )]
    pub fn check_struct(
        m: &mut lean_types::monad::MetaM<'_>,
        struct_id: &TSyntax,
        sn: Name,
    ) -> R<()> {
        super::check_struct(m, struct_id.raw(), &sn)
    }
    /// `defEvalConfigItem.assemble`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.defEvalConfigItem.assemble",
        boxed
    )]
    pub fn assemble(
        m: &mut TermM<'_>,
        struct_id: TSyntax,
        trie: HandlerTrie,
        on_fail: TSyntax,
    ) -> R<TSyntax> {
        super::assemble(m, struct_id.raw(), &trie, on_fail.raw().clone()).map(tsyn)
    }
    /// `defEvalConfigItem.mkCmd`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.defEvalConfigItem.mkCmd",
        boxed
    )]
    pub fn mk_cmd(
        m: &mut TermM<'_>,
        doc_q: lean_types::Option<TSyntax>,
        vis_q: lean_types::Option<TSyntax>,
        tk: Syntax,
        struct_id: TSyntax,
        fn_ident: TSyntax,
        extra_binders: Obj,
        view: EvalConfigItemView,
        sn: Name,
    ) -> R<TSyntax> {
        let eb = LArray::<Syntax>::from_obj(extra_binders);
        super::mk_cmd(
            m,
            &doc_q,
            &vis_q,
            &tk,
            struct_id.raw(),
            fn_ident.raw(),
            &eb,
            &view,
            &sn,
        )
        .map(tsyn)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "derive_eval_config_item/derived.rs"]
pub mod derived;
