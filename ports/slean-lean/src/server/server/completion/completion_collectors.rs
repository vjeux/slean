//! Port of Lean v4.36.0's `src/Lean/Server/Completion/CompletionCollectors.lean` (Copyright Lean
//! FRO, Apache 2.0) on SAFETY.md's safe API, first part: the name matching and type helpers of
//! the collectors (`normPrivateName?`, `matchDecl?`, `matchAtomic`, `truncate`,
//! `stripPrivatePrefix`, `cmpModPrivate`, `NameSetModPrivate.ofArray`,
//! `getDotCompletionTypeNameSet`, `isDefEqToAppOf`, `isDotCompletionMethod`,
//! `isDotIdCompletionMethod`) and the collectors outside the module's private monad
//! (`endSectionCompletion`, `tacticCompletion`), and in the module's private
//! `M := ReaderT Context (StateRefT State (CancellableT MetaM))` (lean-types' `CompletionM`, whose
//! results are `Except RequestCancellation α`): the item builders, `bestLabelForDecl?`, `runM` and
//! `fieldIdCompletion`. `idCompletionCore`, `completeNamespaces`, `dotCompletion`,
//! `dotIdCompletion` and the option and error-name collectors stay compiled.

#![forbid(unsafe_code)]

use crate::meta::basic::MetaOps;
use lean_obj::{LArray, LString, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt as _;
use std::cmp::Ordering;

type R<T> = Result<T, lean_types::lean::exception::Exception>;

fn mk_simple(s: &LString) -> Name {
    Name::str(Name::anonymous(), s.clone())
}

/// `normPrivateName? declName`.
pub fn norm_private_name_q(m: &mut MetaM<'_>, decl_name: &Name) -> R<Option<Name>> {
    match crate::core::private_name::private_to_user_name_q(decl_name.clone()).get() {
        None => Ok(Some(decl_name.clone())),
        Some(user_name) => {
            if crate::core::modifiers::mk_private_name(&m.env(), user_name.clone()) == *decl_name {
                Ok(Some(user_name.clone()))
            } else {
                Ok(None)
            }
        }
    }
}

/// `matchDecl? ns id danglingDot declName`.
pub fn match_decl_q(
    m: &mut MetaM<'_>,
    ns: &Name,
    id: &Name,
    dangling_dot: bool,
    decl_name: &Name,
) -> R<Option<Name>> {
    let Some(decl_name) = norm_private_name_q(m, decl_name)? else {
        return Ok(None);
    };
    if !crate::data::data::name::is_prefix_of(ns, &decl_name) {
        return Ok(None);
    }
    let decl_name = slean_init::core_data::init::meta::defs::name_replace_prefix(
        decl_name,
        ns,
        &Name::anonymous(),
    );
    if dangling_dot {
        if crate::data::data::name::is_prefix_of(id, &decl_name) {
            let decl_name = slean_init::core_data::init::meta::defs::name_replace_prefix(
                decl_name,
                id,
                &Name::anonymous(),
            );
            if crate::data::data::name::is_atomic(&decl_name)
                && !matches!(decl_name.view(), NameView::Anonymous)
            {
                return Ok(Some(decl_name));
            }
        }
    } else if let (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) =
        (id.view(), decl_name.view())
    {
        if p1 == p2 {
            return Ok(
                if crate::server::server::completion::completion_utils::string_characters_in(s1, s2)
                {
                    Some(mk_simple(s2))
                } else {
                    None
                },
            );
        } else if matches!(p1.view(), NameView::Anonymous) {
            return Ok(
                if crate::server::server::completion::completion_utils::string_characters_in(s1, s2)
                {
                    Some(decl_name.clone())
                } else {
                    None
                },
            );
        }
    }
    Ok(None)
}

/// `matchAtomic id declName danglingDot`.
pub fn match_atomic(id: &Name, decl_name: &Name, dangling_dot: bool) -> bool {
    if dangling_dot {
        return false;
    }
    match (id.view(), decl_name.view()) {
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 })
            if matches!(p1.view(), NameView::Anonymous)
                && matches!(p2.view(), NameView::Anonymous) =>
        {
            crate::server::server::completion::completion_utils::string_characters_in(s1, s2)
        }
        _ => false,
    }
}

/// `truncate.go newLen id`.
fn truncate_go(id: &Name, new_len: usize) -> (Name, usize) {
    match id.view() {
        NameView::Anonymous => (id.clone(), 0),
        NameView::Num { .. } => {
            let _: lean_obj::Nat = lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
                LString::new(
                    "PANIC at _private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.truncate.go Lean.Server.Completion.CompletionCollectors:177:26: unreachable code has been reached",
                ),
            );
            (Name::anonymous(), 0)
        }
        NameView::Str { pre: p, str: s } => {
            let (p2, len) = truncate_go(p, new_len);
            if len + 1 >= new_len {
                (p2, len)
            } else {
                let opt_dot = if matches!(p.view(), NameView::Anonymous) {
                    0
                } else {
                    1
                };
                let len2 = len + opt_dot + s.as_str().chars().count();
                if len2 <= new_len {
                    (id.clone(), len2)
                } else {
                    // `String.Pos.Raw.extract s 0 ⟨newLen - optDot - len⟩` (a byte position).
                    let stop = (new_len - opt_dot - len).min(s.as_str().len());
                    let st = s.as_str();
                    let stop = if st.is_char_boundary(stop) {
                        stop
                    } else {
                        st.len()
                    };
                    (Name::str(p.clone(), LString::new(&st[..stop])), new_len)
                }
            }
        }
    }
}

/// `truncate id newLen`.
pub fn truncate(id: &Name, new_len: usize) -> Name {
    truncate_go(id, new_len).0
}

/// `stripPrivatePrefix n`.
pub fn strip_private_prefix(n: &Name) -> Name {
    match n.view() {
        NameView::Num { i, .. } if i.to_small() == Some(0) => {
            if crate::core::private_name::is_private_prefix(n) {
                Name::anonymous()
            } else {
                n.clone()
            }
        }
        _ => n.clone(),
    }
}

/// `cmpModPrivate n₁ n₂`.
pub fn cmp_mod_private(n1: &Name, n2: &Name) -> Ordering {
    let n1 = strip_private_prefix(n1);
    let n2 = strip_private_prefix(n2);
    match (n1.view(), n2.view()) {
        (NameView::Anonymous, NameView::Anonymous) => Ordering::Equal,
        (NameView::Anonymous, _) => Ordering::Less,
        (_, NameView::Anonymous) => Ordering::Greater,
        (NameView::Num { pre: p1, i: i1 }, NameView::Num { pre: p2, i: i2 }) => match i1.cmp(i2) {
            Ordering::Equal => cmp_mod_private(p1, p2),
            o => o,
        },
        (NameView::Num { .. }, NameView::Str { .. }) => Ordering::Less,
        (NameView::Str { .. }, NameView::Num { .. }) => Ordering::Greater,
        (NameView::Str { pre: p1, str: s1 }, NameView::Str { pre: p2, str: s2 }) => {
            // `compare` on strings: `String.lt`, the lexicographic order of characters.
            match s1.as_str().chars().cmp(s2.as_str().chars()) {
                Ordering::Equal => cmp_mod_private(p1, p2),
                o => o,
            }
        }
        _ => unreachable!(),
    }
}

/// `NameSetModPrivate.ofArray names`.
pub fn name_set_mod_private_of_array(names: &LArray<Name>) -> TreeSet<Name> {
    names.iter().fold(TreeSet::<Name>::empty(), |s, n| {
        if s.contains(cmp_mod_private, n) {
            s
        } else {
            s.insert(cmp_mod_private, n.clone())
        }
    })
}

/// `getDotCompletionTypeNameSet type`.
pub fn get_dot_completion_type_name_set(m: &mut MetaM<'_>, ty: Expr) -> R<TreeSet<Name>> {
    let names =
        crate::server::server::completion::completion_utils::get_dot_completion_type_names(m, ty)?;
    Ok(name_set_mod_private_of_array(&names))
}

/// `isDefEqToAppOf e declName`.
pub fn is_def_eq_to_app_of(m: &mut MetaM<'_>, e: Expr, decl_name: &Name) -> R<bool> {
    let mut e = e;
    loop {
        let is_const_of = match crate::data::vocab::expr::get_app_fn(&e).view() {
            ExprView::Const {
                decl_name: name, ..
            } => {
                let user = crate::core::private_name::private_to_user_name_q(name.clone())
                    .get()
                    .cloned();
                user.unwrap_or_else(|| name.clone()) == *decl_name
            }
            _ => false,
        };
        if is_const_of {
            return Ok(true);
        }
        match crate::server::server::completion::completion_utils::unfold_definition_guarded_q(
            m, e,
        )?
        .get()
        {
            Some(e2) => e = e2.clone(),
            None => return Ok(false),
        }
    }
}

/// `isDotCompletionMethod typeName info`.
pub fn is_dot_completion_method(
    m: &mut MetaM<'_>,
    type_name: &Name,
    info: &ConstantInfo,
) -> R<bool> {
    let ty = crate::data::vocab::declaration::ci_type(info);
    m.forall_telescope_reducing(ty, false, false, |m, xs, _| {
        for x in xs {
            let fvar_id = crate::data::vocab::expr::fvar_id_bang(x);
            let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(m, fvar_id)?;
            let ty = crate::data::vocab::expr::consume_mdata(
                &crate::data::vocab::local_context::ty(&decl),
            );
            if is_def_eq_to_app_of(m, ty, type_name)? {
                return Ok(true);
            }
        }
        Ok(false)
    })
}

/// `isDotIdCompletionMethod.visit typeNameSet type`.
fn is_dot_id_completion_method_visit(
    m: &mut MetaM<'_>,
    type_name_set: &TreeSet<Name>,
    ty: Expr,
) -> R<bool> {
    let t0 = ty.clone();
    let ty = lean_obj::except::try_catch(
        m,
        |m| crate::meta::whnf::exports::whnf_core_unfolding_annotations(m, ty),
        |_, _| Ok(t0),
    )?;
    if matches!(ty.view(), ExprView::ForallE { .. }) {
        return m.forall_telescope(ty, false, |m, _, ty| {
            is_dot_id_completion_method_visit(m, type_name_set, ty)
        });
    }
    let ty = m.instantiate_mvars(ty);
    let head = crate::data::vocab::expr::get_app_fn(&ty);
    let ExprView::Const {
        decl_name: type_name,
        ..
    } = head.view()
    else {
        return Ok(false);
    };
    if type_name_set.contains(cmp_mod_private, type_name) {
        return Ok(true);
    }
    match crate::server::server::completion::completion_utils::unfold_definition_guarded_q(m, ty)?
        .get()
    {
        Some(t) => is_dot_id_completion_method_visit(m, type_name_set, t.clone()),
        None => Ok(false),
    }
}

/// `isDotIdCompletionMethod typeNameSet info`.
pub fn is_dot_id_completion_method(
    m: &mut MetaM<'_>,
    type_name_set: &TreeSet<Name>,
    info: &ConstantInfo,
) -> R<bool> {
    let ty = crate::data::vocab::declaration::ci_type(info);
    is_dot_id_completion_method_visit(m, type_name_set, ty)
}

// ---------------------------------------------------------------------------------------------
// The collectors outside `M`

use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::lsp::basic::{MarkupContent, MarkupKind};
use lean_types::lean::data::lsp::basic_aux::Position;
use lean_types::lean::data::lsp::language_features::{
    CompletionItemKind, ResolvableCompletionItem, ResolvableCompletionItemData,
};
use lean_types::lean::elab::info_tree::types::ContextInfo;

/// `{ uri, pos, cPos? := completionInfoPos, id? := none : ResolvableCompletionItemData }`.
fn item_data(
    uri: &LString,
    pos: &Position,
    completion_info_pos: &lean_obj::Nat,
) -> ResolvableCompletionItemData {
    ResolvableCompletionItemData::mk(
        uri.clone(),
        pos.clone(),
        lean_types::Option::some(completion_info_pos.clone()),
        lean_types::Option::none(),
    )
}

/// `findEndSectionCompletionCandidates.mkCandidate scopeNames idx`.
fn mk_candidate(scope_names: &[String], idx: usize) -> String {
    scope_names
        .get(idx..)
        .map(|s| s.join("."))
        .unwrap_or_default()
}

/// `findEndSectionCompletionCandidates idComponents scopeNames`.
pub fn find_end_section_completion_candidates(
    id_components: &[String],
    scope_names: &[String],
) -> Vec<String> {
    let mut r = Vec::new();
    let n = id_components.len();
    for i in 0..scope_names.len() {
        let Some(partial_id) = id_components.get(n.saturating_sub(1)) else {
            r.push(mk_candidate(scope_names, i));
            continue;
        };
        let Some(partial_scope) = scope_names.get(i + n - 1) else {
            continue;
        };
        if !crate::server::server::completion::completion_utils::string_characters_in(
            &LString::new(partial_id),
            &LString::new(partial_scope),
        ) {
            continue;
        }
        let mut is_prefix_match = true;
        for j in 0..n - 1 {
            let Some(scope_name) = scope_names.get(i + j) else {
                is_prefix_match = false;
                break;
            };
            if id_components[j] != *scope_name {
                is_prefix_match = false;
                break;
            }
        }
        if is_prefix_match {
            r.push(mk_candidate(scope_names, i + n - 1));
        }
    }
    r
}

/// `endSectionCompletion uri pos completionInfoPos id? danglingDot scopeNames`.
pub fn end_section_completion(
    uri: &LString,
    pos: &Position,
    completion_info_pos: &lean_obj::Nat,
    id: Option<&Name>,
    dangling_dot: bool,
    scope_names: &[String],
) -> Vec<ResolvableCompletionItem> {
    let mut id_components: Vec<String> = match id {
        Some(id) => crate::data::data::name::components(id.clone())
            .iter()
            .map(|c| {
                slean_init::core_data::init::data::to_string::name::name_to_string(c.clone(), true)
                    .as_str()
                    .to_string()
            })
            .collect(),
        None => Vec::new(),
    };
    if dangling_dot {
        id_components.push(String::new());
    }
    let mut names: Vec<String> = scope_names.to_vec();
    names.pop();
    let mut names: Vec<String> = names.into_iter().take_while(|s| !s.is_empty()).collect();
    names.reverse();
    find_end_section_completion_candidates(&id_components, &names)
        .into_iter()
        .map(|candidate| {
            ResolvableCompletionItem::mk(
                LString::new(&candidate),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::some(lean_types::Boxed::new(CompletionItemKind::Module)),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::some(item_data(uri, pos, completion_info_pos)),
                lean_types::Option::none(),
            )
        })
        .collect()
}

/// `tacticCompletion uri pos completionInfoPos ctx`.
pub fn tactic_completion(
    uri: LString,
    pos: Position,
    completion_info_pos: lean_obj::Nat,
    ctx: ContextInfo,
) -> Result<LArray<ResolvableCompletionItem>, IoError> {
    use lean_obj::closure::Closure;
    use lean_types::monad::MetaFamily;
    // The item data's parts are the closure's captures (spec 003 FR13).
    let kaps = vec![
        uri.into_obj(),
        pos.into_obj(),
        completion_info_pos.into_obj(),
    ];
    let act = Closure::from_monadic_fn_with::<MetaFamily>(kaps, 0, |m, kaps, _| {
        let uri = LString::cast_ref(&kaps[0]);
        let pos = Position::cast_ref(&kaps[1]);
        let completion_info_pos = lean_obj::Nat::cast_ref(&kaps[2]);
        let docs = crate::tactic::elab::tactic::doc::exports::all_tactic_docs(m, false)
            .map_err(lean_obj::Value::into_obj)?;
        let items: Vec<ResolvableCompletionItem> = docs
            .iter()
            .map(|d| {
                let documentation = match d.doc_string().get() {
                    Some(ds) => lean_types::Option::some(MarkupContent::mk(
                        MarkupKind::Markdown,
                        ds.clone(),
                    )),
                    None => lean_types::Option::none(),
                };
                ResolvableCompletionItem::mk(
                    d.user_name().clone(),
                    lean_types::Option::none(),
                    documentation,
                    lean_types::Option::some(lean_types::Boxed::new(CompletionItemKind::Keyword)),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::some(item_data(uri, pos, completion_info_pos)),
                    lean_types::Option::none(),
                )
            })
            .collect();
        Ok(LArray::from_vec(items).into_obj())
    });
    let lctx = crate::lean_globals::lean::local_context::EMPTY
        .get()
        .clone();
    ::lean_obj::retype_result(crate::elab::info_tree::main::context_info_run_meta_m(
        ctx,
        lctx,
        act.into_obj(),
    ))
}

// ---------------------------------------------------------------------------------------------
// The private monad `M` (`CompletionM`)

use lean_types::init::prelude::{Except, ExceptView};
use lean_types::lean::data::lsp::language_features::{
    CompletionIdentifier, CompletionItem, CompletionItemTag,
};
use lean_types::lean::server::completion::completion_collectors::{
    Context as MContext, State as MState,
};
use lean_types::lean::server::request_cancellation::{
    RequestCancellation, RequestCancellationToken,
};
use lean_types::monad::CompletionM;

type CR<T> = Result<Except<RequestCancellation, T>, lean_types::lean::exception::Exception>;
type Unit = lean_obj::Obj;

fn unit() -> Unit {
    lean_obj::Obj::boxed(0)
}

fn meta<'a, 'b>(m: &'a mut CompletionM<'b>) -> &'a mut MetaM<'b> {
    m.inner_mut().inner_mut()
}

/// `addItem item id?`.
pub fn add_item(
    m: &mut CompletionM<'_>,
    item: &CompletionItem,
    id: lean_types::Option<CompletionIdentifier>,
) -> CR<Unit> {
    let ctx = m.ctx().clone();
    let data = ResolvableCompletionItemData::mk(
        ctx.uri().clone(),
        ctx.pos().clone(),
        lean_types::Option::some(ctx.completion_info_pos().clone()),
        id,
    );
    let item = ResolvableCompletionItem::mk(
        item.label().clone(),
        item.detail_q().clone(),
        item.documentation_q().clone(),
        item.kind_q().clone(),
        item.text_edit_q().clone(),
        item.sort_text_q().clone(),
        lean_types::Option::some(data),
        item.tags_q().clone(),
    );
    // `State` is represented by its only field: the items, taken by value so that the push
    // reuses the array (exclusive) instead of copying it, which made completing over many
    // declarations quadratic.
    m.state().update(|s: MState| {
        let items: LArray<ResolvableCompletionItem> = lean_obj::retype(s);
        MState::mk(items.push(item))
    });
    Ok(Except::ok(unit()))
}

fn completion_item(
    label: LString,
    detail: Option<&str>,
    kind: CompletionItemKind,
    tags: Option<LArray<CompletionItemTag>>,
) -> CompletionItem {
    CompletionItem::mk(
        label,
        lean_types::Option::from_option(detail.map(LString::new)),
        lean_types::Option::none(),
        lean_types::Option::some(lean_types::Boxed::new(kind)),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::from_option(tags),
    )
}

fn name_string(n: &Name) -> LString {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
}

/// `addUnresolvedCompletionItem label id kind tags`.
pub fn add_unresolved_completion_item(
    m: &mut CompletionM<'_>,
    label: &Name,
    id: CompletionIdentifier,
    kind: CompletionItemKind,
    tags: LArray<CompletionItemTag>,
) -> CR<Unit> {
    let item = completion_item(name_string(label), None, kind, Some(tags));
    add_item(m, &item, lean_types::Option::some(id))
}

/// `addUnresolvedCompletionItemForDecl label declName`.
pub fn add_unresolved_completion_item_for_decl(
    m: &mut CompletionM<'_>,
    label: &Name,
    decl_name: &Name,
) -> CR<Unit> {
    let env = meta(m).env();
    let Some(c) = crate::meta::imports::environment_find_q(&env, decl_name) else {
        return Ok(Except::ok(unit()));
    };
    use crate::server::server::completion::eligible_header_decls as ehd;
    let kind = ehd::get_completion_kind_for_decl(meta(m), &c)?;
    let tags = ehd::get_completion_tags_for_decl(meta(m), decl_name.clone())?;
    add_unresolved_completion_item(
        m,
        label,
        CompletionIdentifier::r#const(decl_name.clone()),
        kind,
        tags,
    )
}

fn completion_item_kind_of(k: u8) -> CompletionItemKind {
    lean_types::Boxed::<CompletionItemKind>::from_obj(lean_obj::Obj::boxed(k as usize)).get()
}

/// `addKeywordCompletionItem keyword`.
pub fn add_keyword_completion_item(m: &mut CompletionM<'_>, keyword: LString) -> CR<Unit> {
    let item = completion_item(keyword, Some("keyword"), CompletionItemKind::Keyword, None);
    add_item(m, &item, lean_types::Option::none())
}

/// `addNamespaceCompletionItem ns`.
pub fn add_namespace_completion_item(m: &mut CompletionM<'_>, ns: &Name) -> CR<Unit> {
    let item = completion_item(
        name_string(ns),
        Some("namespace"),
        CompletionItemKind::Module,
        None,
    );
    add_item(m, &item, lean_types::Option::none())
}

/// `bestLabelForDecl? ctx declName id danglingDot`.
pub fn best_label_for_decl_q(
    m: &mut CompletionM<'_>,
    ctx: &ContextInfo,
    decl_name: &Name,
    id: &Name,
    dangling_dot: bool,
) -> CR<lean_types::Option<Name>> {
    use lean_types::lean::data::open_decl::OpenDeclView;
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi as _, ContextInfoApi as _,
    };
    let mut best: Option<Name> = None;
    let match_using_namespace =
        |m: &mut CompletionM<'_>, ns: &Name, best: &mut Option<Name>| -> R<()> {
            let Some(label) = match_decl_q(meta(m), ns, id, dangling_dot, decl_name)? else {
                return Ok(());
            };
            *best = Some(match best.take() {
                None => label,
                Some(b) => {
                    if crate::data::data::name::is_suffix_of(&label, &b) {
                        label
                    } else {
                        b
                    }
                }
            });
            Ok(())
        };
    let cctx = ctx.to_command_context_info();
    let mut ns = cctx.curr_namespace().clone();
    while let NameView::Str { pre, .. } = ns.view() {
        let p = pre.clone();
        match_using_namespace(m, &ns, &mut best)?;
        ns = p;
    }
    for d in cctx.open_decls().iter() {
        let OpenDeclView::Simple { ns, except } = d.view() else {
            continue;
        };
        if except.iter().any(|e| e == decl_name) {
            continue;
        }
        let ns = ns.clone();
        match_using_namespace(m, &ns, &mut best)?;
    }
    match_using_namespace(m, &Name::anonymous(), &mut best)?;
    Ok(Except::ok(lean_types::Option::from_option(best)))
}

thread_local! {
    /// The actions of this thread's `run_m` calls in progress, innermost last (spec 003 FR13).
    #[allow(clippy::type_complexity)]
    static RUN_M_ACTIONS: std::cell::RefCell<
        Vec<Box<dyn FnOnce(&mut MetaM<'_>) -> Result<lean_obj::Obj, lean_obj::Obj>>>,
    > = const { std::cell::RefCell::new(Vec::new()) };
}

/// `runM uri pos completionInfoPos ctx lctx x` (`CancellableM`, the token last).
pub fn run_m(
    uri: LString,
    pos: Position,
    completion_info_pos: lean_obj::Nat,
    ctx: ContextInfo,
    lctx: lean_types::lean::local_context::LocalContext,
    tk: &RequestCancellationToken,
    x: impl FnOnce(&mut CompletionM<'_>) -> CR<Unit> + 'static,
) -> Result<Except<RequestCancellation, LArray<ResolvableCompletionItem>>, IoError> {
    use lean_obj::closure::Closure;
    use lean_obj::monad::{Layer, MonadHandle as _, ReaderLayer};
    use lean_types::monad::MetaFamily;
    let tk = tk.clone();
    let action = move |m: &mut MetaM<'_>| -> Result<lean_obj::Obj, lean_obj::Obj> {
        let rctx = MContext::mk(uri, pos, completion_info_pos);
        let st = MState::mk(LArray::new());
        let mut rl = ReaderLayer::new(&tk, m.reborrow());
        let (r, s) = Layer::run(&rctx, st, rl.reborrow(), |c| {
            let mut c2 = c.reborrow();
            x(&mut c2)
        });
        // `CancellableT.run`: `Except RequestCancellation (Unit × State)`.
        let r = r.map_err(Value::into_obj)?;
        let out: Except<RequestCancellation, lean_types::Prod<lean_obj::Obj, MState>> = match r
            .view()
        {
            ExceptView::Ok { .. } => Except::ok(lean_types::Prod::new(lean_obj::Obj::boxed(0), s)),
            ExceptView::Error { a0 } => Except::error(a0.clone()),
            _ => unreachable!(),
        };
        Ok(out.into_obj())
    };
    // `ContextInfo.runMetaM` applies the closure on this thread before it returns: the action
    // waits in this thread's stack, so the closure captures no Lean value (spec 003 FR13).
    let depth = RUN_M_ACTIONS.with(|a| {
        let mut a = a.borrow_mut();
        a.push(Box::new(action));
        a.len()
    });
    let act = Closure::from_monadic_fn::<MetaFamily>(0, |m, _| {
        let f = RUN_M_ACTIONS
            .with(|a| a.borrow_mut().pop())
            .expect("runM: the action of this thread's ContextInfo.runMetaM call");
        f(m)
    });
    let r: Result<Except<RequestCancellation, lean_types::Prod<lean_obj::Obj, MState>>, IoError> =
        ::lean_obj::retype_result(crate::elab::info_tree::main::context_info_run_meta_m(
            ctx,
            lctx,
            act.into_obj(),
        ));
    RUN_M_ACTIONS.with(|a| a.borrow_mut().truncate(depth - 1));
    let r = r?;
    Ok(match r.view() {
        ExceptView::Error { .. } => Except::error(RequestCancellation::mk_()),
        ExceptView::Ok { a0 } => Except::ok(a0.snd().items().clone()),
        _ => unreachable!(),
    })
}

/// `fieldIdCompletion uri pos completionInfoPos ctx lctx id structName` (`CancellableM`).
#[allow(clippy::too_many_arguments)]
pub fn field_id_completion(
    uri: LString,
    pos: Position,
    completion_info_pos: lean_obj::Nat,
    ctx: ContextInfo,
    lctx: lean_types::lean::local_context::LocalContext,
    id: Option<Name>,
    struct_name: Name,
    tk: &RequestCancellationToken,
) -> Result<Except<RequestCancellation, LArray<ResolvableCompletionItem>>, IoError> {
    run_m(uri, pos, completion_info_pos, ctx, lctx, tk, move |m| {
        let id_str = id
            .as_ref()
            .map(name_string)
            .unwrap_or_else(|| LString::new(""));
        let env = meta(m).env();
        let field_names =
            crate::env::structure::get_structure_fields_flattened(env, struct_name.clone(), false);
        for field_name in field_names.iter() {
            let NameView::Str { str: field, .. } = field_name.view() else {
                continue;
            };
            if !crate::server::server::completion::completion_utils::string_characters_in(
                &id_str, field,
            ) {
                continue;
            }
            let item = completion_item(
                field.clone(),
                Some("field"),
                CompletionItemKind::Field,
                None,
            );
            match add_item(m, &item, lean_types::Option::none())?.view() {
                ExceptView::Ok { .. } => {}
                ExceptView::Error { a0 } => return Ok(Except::error(a0.clone())),
                _ => unreachable!(),
            }
        }
        Ok(Except::ok(unit()))
    })
}

// ---------------------------------------------------------------------------------------------
// `forEligibleDeclsWithCancellationM` and `idCompletionCore`

use lean_types::lean::server::completion::eligible_header_decls::EligibleDecl;

/// Propagates an `ExceptT` error (`RequestCancellation`) out of the enclosing function.
macro_rules! tri {
    ($e:expr) => {
        match $e?.view() {
            ExceptView::Ok { a0 } => a0.clone(),
            ExceptView::Error { a0 } => return Ok(Except::error(a0.clone())),
            _ => unreachable!(),
        }
    };
}

/// `RequestCancellation.check` at `M`: `CancellableT.checkCancelled` with the token.
fn check_cancelled(m: &mut CompletionM<'_>) -> CR<Unit> {
    let tk = m.inner().ctx().clone();
    if crate::server::server::request_cancellation::request_cancellation_token_was_cancelled_by_cancel_request(&tk) {
        return Ok(Except::error(RequestCancellation::mk_()));
    }
    Ok(Except::ok(unit()))
}

/// Runs an `EligibleDecl`'s `kind` or `tags` (a `MetaM` action).
fn run_meta_action(
    m: &mut CompletionM<'_>,
    act: &lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    lean_obj::closure::Closure::from_obj(act.clone())
        .call(meta(m), vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `forEligibleDeclsWithCancellationM f` at `M`: the eligible header declarations (bucket order),
/// then the current module's (`env.constants.map₂`, its fold order) that `allowCompletion`
/// admits, checking for cancellation every 10000 declarations.
fn for_eligible_decls_with_cancellation(
    m: &mut CompletionM<'_>,
    mut f: impl FnMut(&mut CompletionM<'_>, &Name, &EligibleDecl) -> CR<Unit>,
) -> CR<Unit> {
    use lean_types::lean::data::persistent_hash_map::{
        PersistentHashMap, PersistentHashMapApi as _,
    };
    use lean_types::lean::data::s_map::SMapApi as _;
    use lean_types::lean::declaration::ConstantInfo;
    let env = meta(m).env();
    let mut count = 0u64;
    let mut step = |m: &mut CompletionM<'_>, name: &Name, decl: &EligibleDecl| -> CR<Unit> {
        count += 1;
        if count >= 10000 {
            tri!(check_cancelled(m));
            count = 0;
        }
        f(m, name, decl)
    };
    let header =
        crate::server::server::completion::eligible_header_decls::get_eligible_header_decls(
            meta(m),
            env.clone(),
        )?;
    let entries: Vec<(Name, EligibleDecl)> =
        slean_rt::containers::hash_map::raw::fold(header.as_obj(), Vec::new(), |mut v, k, d| {
            v.push((Name::from_obj(k.clone()), EligibleDecl::from_obj(d.clone())));
            v
        });
    for (n, d) in &entries {
        tri!(step(m, n, d));
    }
    let constants = crate::env::environment::constants(env.clone());
    let map2: PersistentHashMap<Name, ConstantInfo> =
        PersistentHashMap::from_obj(constants.map2().clone());
    let locals: Vec<(Name, ConstantInfo)> = slean_rt::containers::phash_map::raw::foldl(
        map2.root().as_obj(),
        Vec::new(),
        |mut v, k, c| {
            v.push((Name::from_obj(k.clone()), ConstantInfo::from_obj(c.clone())));
            v
        },
    );
    for (name, c) in locals {
        if !crate::meta::completion_name::exports::allow_completion(env.clone(), name.clone()) {
            continue;
        }
        // The declaration and its name are the lazy fields' captures (spec 003 FR13).
        let kind = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
            vec![c.clone().into_obj()],
            0,
            |mm, kaps, _| {
                crate::server::server::completion::eligible_header_decls::get_completion_kind_for_decl(
                    mm,
                    ConstantInfo::cast_ref(&kaps[0]),
                )
                .map(|k| lean_obj::Obj::boxed(k as usize))
                .map_err(Value::into_obj)
            },
        );
        let tags = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
            vec![name.clone().into_obj()],
            0,
            |mm, kaps, _| {
                crate::server::server::completion::eligible_header_decls::get_completion_tags_for_decl(
                    mm,
                    Name::cast_ref(&kaps[0]).clone(),
                )
                .map(Value::into_obj)
                .map_err(Value::into_obj)
            },
        );
        let d = EligibleDecl::mk(c, kind.into_obj(), tags.into_obj());
        tri!(step(m, &name, &d));
    }
    Ok(Except::ok(unit()))
}

/// `Trie.findPrefix t pre` (`Lean.Data.Trie.findPrefix`).
fn trie_find_prefix(
    t: &lean_types::lean::data::trie::Trie<LString>,
    pre: &LString,
) -> LArray<LString> {
    ::lean_obj::retype(crate::data::data::trie::find_prefix(
        ::lean_obj::retype_ref(t),
        pre,
    ))
}

/// `idCompletionCore ctx stx id hoverInfo danglingDot`.
pub fn id_completion_core(
    m: &mut CompletionM<'_>,
    ctx: &ContextInfo,
    stx: &lean_types::init::prelude::Syntax,
    id: &Name,
    hover_info: &lean_types::lean::server::completion::completion_utils::HoverInfo,
    dangling_dot: bool,
) -> CR<Unit> {
    use lean_types::lean::data::open_decl::OpenDeclView;
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfoApi as _, ContextInfoApi as _,
    };
    use lean_types::lean::server::completion::completion_utils::HoverInfoView;
    let mut id = id.clone();
    if slean_init::core_data::init::prelude::name_has_macro_scopes(&id) {
        if matches!(
            slean_init::core_data::init::prelude::syntax_get_head_info(stx).view(),
            lean_types::init::prelude::SourceInfoView::Original { .. }
        ) {
            id = slean_init::core_data::init::prelude::name_erase_macro_scopes(&id);
        } else {
            return Ok(Except::ok(unit()));
        }
    }
    let mut dangling_dot = dangling_dot;
    if let HoverInfoView::Inside { delta } = hover_info.view() {
        id = truncate(&id, delta.to_u64().map_or(usize::MAX, |d| d as usize));
        dangling_dot = false;
    }
    if crate::data::data::name::is_atomic(&id) {
        use lean_types::lean::local_context::LocalContextApi as _;
        use slean_rt::containers::PersistentArrayExt as _;
        let lctx = meta(m).ctx().lctx().clone();
        let decls: Vec<lean_types::lean::local_context::LocalDecl> =
            lctx.decls().foldl(Vec::new(), |mut v, d| {
                if let Some(d) = d.get() {
                    v.push(d.clone());
                }
                v
            });
        for d in decls {
            let user_name = crate::data::vocab::local_context::user_name(&d);
            if match_atomic(&id, &user_name, dangling_dot) {
                let fvar = crate::data::vocab::local_context::fvar_id(&d);
                tri!(add_unresolved_completion_item(
                    m,
                    &user_name,
                    CompletionIdentifier::fvar(fvar),
                    CompletionItemKind::Variable,
                    LArray::new()
                ));
            }
        }
    }
    let env = meta(m).env();
    tri!(for_eligible_decls_with_cancellation(
        m,
        |m, decl_name, decl| {
            let best = tri!(best_label_for_decl_q(m, ctx, decl_name, &id, dangling_dot));
            if let Some(label) = best.get().cloned() {
                let kind = run_meta_action(m, decl.kind())?;
                let tags = run_meta_action(m, decl.tags())?;
                let kind = completion_item_kind_of(
                    kind.unbox().expect("a CompletionItemKind is boxed") as u8,
                );
                tri!(add_unresolved_completion_item(
                    m,
                    &label,
                    CompletionIdentifier::r#const(decl_name.clone()),
                    kind,
                    LArray::from_obj(tags)
                ));
            }
            Ok(Except::ok(unit()))
        }
    ));
    tri!(check_cancelled(m));
    let match_alias = |ns: &Name, alias: &Name| -> bool {
        if crate::data::data::name::is_prefix_of(ns, alias) {
            let alias = slean_init::core_data::init::meta::defs::name_replace_prefix(
                alias.clone(),
                ns,
                &Name::anonymous(),
            );
            match_atomic(&id, &alias, dangling_dot)
        } else {
            false
        }
    };
    let eligible =
        crate::server::server::completion::eligible_header_decls::get_eligible_header_decls(
            meta(m),
            env.clone(),
        )?;
    let allow = |decl: &Name| {
        crate::server::server::completion::eligible_header_decls::allow_completion(
            &eligible,
            env.clone(),
            decl.clone(),
        )
    };
    let mk_simple = |n: &Name| {
        Name::str(
            Name::anonymous(),
            crate::data::data::name::get_string_bang(n),
        )
    };
    let add_alias =
        |m: &mut CompletionM<'_>, alias: &Name, decl_names: &lean_types::List<Name>| -> CR<Unit> {
            for decl_name in decl_names.iter() {
                if allow(decl_name) {
                    tri!(add_unresolved_completion_item_for_decl(
                        m,
                        &mk_simple(alias),
                        decl_name
                    ));
                }
            }
            Ok(Except::ok(unit()))
        };
    // `getAliasState env |>.forM`: `map₁` in bucket order, then `map₂` in its fold order.
    let aliases: Vec<(Name, lean_types::List<Name>)> = {
        use lean_types::lean::data::persistent_hash_map::{
            PersistentHashMap, PersistentHashMapApi as _,
        };
        use lean_types::lean::data::s_map::SMapApi as _;
        let st = crate::env::resolve_name::get_alias_state(env.clone());
        let mut v = slean_rt::containers::hash_map::raw::fold(
            st.map1().as_obj(),
            Vec::new(),
            |mut v, k, d| {
                v.push((Name::from_obj(k.clone()), Value::from_obj(d.clone())));
                v
            },
        );
        let map2: PersistentHashMap<Name, lean_types::List<Name>> =
            PersistentHashMap::from_obj(st.map2().clone());
        v = slean_rt::containers::phash_map::raw::foldl(map2.root().as_obj(), v, |mut v, k, d| {
            v.push((Name::from_obj(k.clone()), Value::from_obj(d.clone())));
            v
        });
        v
    };
    let cctx = ctx.to_command_context_info();
    for open_decl in cctx.open_decls().iter() {
        match open_decl.view() {
            OpenDeclView::Explicit {
                id: opened_id,
                decl_name: resolved_id,
            } => {
                if allow(resolved_id) && match_atomic(&id, opened_id, dangling_dot) {
                    tri!(add_unresolved_completion_item_for_decl(
                        m,
                        &mk_simple(opened_id),
                        resolved_id
                    ));
                }
            }
            OpenDeclView::Simple { ns, .. } => {
                for (alias, decl_names) in &aliases {
                    if match_alias(ns, alias) {
                        tri!(add_alias(m, alias, decl_names));
                    }
                }
            }
            _ => unreachable!(),
        }
    }
    for (alias, decl_names) in &aliases {
        // `searchAlias ctx.currNamespace`.
        let mut ns = cctx.curr_namespace().clone();
        loop {
            if match_alias(&ns, alias) {
                tri!(add_alias(m, alias, decl_names));
                break;
            }
            match ns.view() {
                NameView::Str { pre, .. } => {
                    let p = pre.clone();
                    ns = p;
                }
                _ => break,
            }
        }
    }
    if !dangling_dot
        && let NameView::Str { pre, str: s } = id.view()
        && matches!(pre.view(), NameView::Anonymous)
    {
        let keywords = crate::parser::safe::entries2::get_token_table(env.clone());
        for keyword in trie_find_prefix(&keywords, s).iter() {
            tri!(add_keyword_completion_item(m, keyword.clone()));
        }
    }
    complete_namespaces(m, ctx, &id, dangling_dot)
}

/// `.mkSimple c.name.getString!`.
fn simple_label(c: &ConstantInfo) -> Name {
    let n = crate::data::vocab::declaration::ci_name(c);
    Name::str(
        Name::anonymous(),
        crate::data::data::name::get_string_bang(&n),
    )
}

/// `dotCompletion uri pos completionInfoPos ctx info` (`CancellableM`).
#[allow(clippy::too_many_arguments)]
pub fn dot_completion(
    uri: LString,
    pos: Position,
    completion_info_pos: lean_obj::Nat,
    ctx: ContextInfo,
    info: lean_types::lean::elab::info_tree::types::TermInfo,
    tk: &RequestCancellationToken,
) -> Result<Except<RequestCancellation, LArray<ResolvableCompletionItem>>, IoError> {
    use lean_types::lean::elab::info_tree::types::TermInfoApi as _;
    use lean_types::lean::server::completion::eligible_header_decls::EligibleDeclApi as _;
    let lctx = info.lctx().clone();
    run_m(uri, pos, completion_info_pos, ctx, lctx, tk, move |m| {
        let e = info.expr().clone();
        // `try getDotCompletionTypeNameSet (← instantiateMVars (← inferType info.expr)) catch _ =>
        // pure ∅` (`Core.tryCatch`: interrupts and runtime exceptions propagate).
        let name_set = lean_obj::except::try_catch(
            meta(m),
            |mm| {
                let ty = crate::meta::imports::infer_type(mm, e)?;
                let ty = mm.instantiate_mvars(ty);
                get_dot_completion_type_name_set(mm, ty)
            },
            |_, _| Ok(TreeSet::<Name>::empty()),
        )?;
        if name_set.is_empty() {
            return Ok(Except::ok(unit()));
        }
        for_eligible_decls_with_cancellation(m, |m, decl_name, decl| {
            let unnormed_type_name = crate::data::data::name::get_prefix(decl_name);
            if !name_set.contains(cmp_mod_private, &unnormed_type_name) {
                return Ok(Except::ok(unit()));
            }
            let Some(decl_name) = norm_private_name_q(meta(m), decl_name)? else {
                return Ok(Except::ok(unit()));
            };
            let c = decl.info();
            let type_name = crate::data::data::name::get_prefix(&decl_name);
            if !is_dot_completion_method(meta(m), &type_name, c)? {
                return Ok(Except::ok(unit()));
            }
            let label = simple_label(c);
            let kind = run_meta_action(m, decl.kind())?;
            let tags = run_meta_action(m, decl.tags())?;
            let kind =
                completion_item_kind_of(kind.unbox().expect("a CompletionItemKind is boxed") as u8);
            let id = CompletionIdentifier::r#const(crate::data::vocab::declaration::ci_name(c));
            add_unresolved_completion_item(m, &label, id, kind, LArray::from_obj(tags))
        })
    })
}

/// `dotIdCompletion uri pos completionInfoPos ctx lctx id expectedType?` (`CancellableM`).
#[allow(clippy::too_many_arguments)]
pub fn dot_id_completion(
    uri: LString,
    pos: Position,
    completion_info_pos: lean_obj::Nat,
    ctx: ContextInfo,
    lctx: lean_types::lean::local_context::LocalContext,
    id: Name,
    expected_type_q: Option<Expr>,
    tk: &RequestCancellationToken,
) -> Result<Except<RequestCancellation, LArray<ResolvableCompletionItem>>, IoError> {
    use lean_types::lean::server::completion::eligible_header_decls::EligibleDeclApi as _;
    run_m(uri, pos, completion_info_pos, ctx, lctx, tk, move |m| {
        let Some(expected_type) = expected_type_q else {
            return Ok(Except::ok(unit()));
        };
        let type_names =
            crate::server::server::completion::completion_utils::get_dot_id_completion_type_names(
                meta(m),
                expected_type,
            )?;
        if type_names.is_empty() {
            return Ok(Except::ok(unit()));
        }
        let name_set = name_set_mod_private_of_array(&type_names);
        for_eligible_decls_with_cancellation(m, |m, decl_name, decl| {
            let unnormed_type_name = crate::data::data::name::get_prefix(decl_name);
            if !name_set.contains(cmp_mod_private, &unnormed_type_name) {
                return Ok(Except::ok(unit()));
            }
            let Some(decl_name) = norm_private_name_q(meta(m), decl_name)? else {
                return Ok(Except::ok(unit()));
            };
            let c = decl.info();
            if !is_dot_id_completion_method(meta(m), &name_set, c)? {
                return Ok(Except::ok(unit()));
            }
            let kind = run_meta_action(m, decl.kind())?;
            let tags = run_meta_action(m, decl.tags())?;
            let kind =
                completion_item_kind_of(kind.unbox().expect("a CompletionItemKind is boxed") as u8);
            let tags = LArray::<CompletionItemTag>::from_obj(tags);
            let cid = CompletionIdentifier::r#const(crate::data::vocab::declaration::ci_name(c));
            if matches!(id.view(), NameView::Anonymous) {
                return add_unresolved_completion_item(m, &simple_label(c), cid, kind, tags);
            }
            let Some(label) = match_decl_q(
                meta(m),
                &crate::data::data::name::get_prefix(&decl_name),
                &id,
                false,
                &decl_name,
            )?
            else {
                return Ok(Except::ok(unit()));
            };
            add_unresolved_completion_item(m, &label, cid, kind, tags)
        })
    })
}

// ---------------------------------------------------------------------------------------------
// `trailingDotCompletion` and its users

/// Whether the client supports `InsertReplaceEdit`s: `caps.textDocument?.any (·.completion?.any
/// (·.completionItem?.any (·.insertReplaceSupport?.any (·))))`.
fn insert_replace_support(
    caps: &lean_types::lean::data::lsp::capabilities::ClientCapabilities,
) -> bool {
    caps.text_document_q().get().is_some_and(|td| {
        td.completion_q().get().is_some_and(|c| {
            c.completion_item_q()
                .get()
                .is_some_and(|ci| ci.insert_replace_support_q().get().is_some_and(|b| b.get()))
        })
    })
}

/// `trailingDotCompletion entries stx caps ctx mkItem` over the entries in their order.
fn trailing_dot_completion<T>(
    entries: &[(Name, T)],
    stx: &lean_types::init::prelude::Syntax,
    caps: &lean_types::lean::data::lsp::capabilities::ClientCapabilities,
    ctx: &ContextInfo,
    mk_item: impl Fn(
        &Name,
        &T,
        Option<lean_types::lean::data::lsp::language_features::InsertReplaceEdit>,
    ) -> ResolvableCompletionItem,
) -> Vec<ResolvableCompletionItem> {
    use lean_types::lean::data::lsp::basic_aux::Range as LspRange;
    use lean_types::lean::data::lsp::language_features::InsertReplaceEdit;
    use lean_types::lean::elab::info_tree::types::CommandContextInfoApi as _;
    let (partial_name, trailing_dot) =
        match slean_init::core_data::init::meta::defs::syntax_get_substring_q(stx, false, false)
            .get()
        {
            None => (String::new(), false),
            Some(ss) => {
                let s = ss.str().as_str();
                let stop = ss.stop_pos().byte_idx().to_u64().unwrap_or(u64::MAX) as usize;
                let text = slean_rt::string::utf8_extract(
                    ss.str(),
                    ::lean_obj::retype_ref(ss.start_pos()),
                    ::lean_obj::retype_ref(ss.stop_pos()),
                );
                // `!ss.stopPos.atEnd ss.str && ss.stopPos.get ss.str == '.'` (`get` answers 'A' off a
                // character boundary).
                let next = if stop < s.len() && s.is_char_boundary(stop) {
                    s[stop..].chars().next()
                } else {
                    None
                };
                if stop < s.len() && next == Some('.') {
                    (format!("{}.", text.as_str()), true)
                } else {
                    (text.as_str().to_string(), false)
                }
            }
        };
    let partial_name = LString::new(&partial_name);
    let supports = insert_replace_support(caps);
    let file_map = ctx.to_command_context_info().file_map().clone();
    let mut items = Vec::new();
    for (name, value) in entries {
        let name_str = name_string(name);
        if !crate::server::server::completion::completion_utils::string_characters_in(
            &partial_name,
            &name_str,
        ) {
            continue;
        }
        let text_edit = if !supports {
            None
        } else if let Some(r) = crate::data::vocab::syntax::get_range_q(stx, false).get() {
            let stop = if trailing_dot {
                lean_types::init::prelude::PosRaw::mk(
                    r.stop().byte_idx().add(&lean_obj::Nat::small(1)),
                )
            } else {
                r.stop().clone()
            };
            let range = LspRange::mk(
                crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(file_map.clone(), r.start()),
                crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(file_map.clone(), &stop),
            );
            Some(InsertReplaceEdit::mk(
                name_str.clone(),
                range.clone(),
                range,
            ))
        } else {
            None
        };
        items.push(mk_item(name, value, text_edit));
    }
    items
}

/// The item data the option and error-name completions attach: no identifier.
fn plain_item_data(
    uri: &LString,
    pos: &Position,
    completion_info_pos: &lean_obj::Nat,
) -> ResolvableCompletionItemData {
    ResolvableCompletionItemData::mk(
        uri.clone(),
        pos.clone(),
        lean_types::Option::some(completion_info_pos.clone()),
        lean_types::Option::none(),
    )
}

/// `optionCompletion uri pos completionInfoPos ctx stx caps` (IO).
pub fn option_completion(
    uri: LString,
    pos: Position,
    completion_info_pos: lean_obj::Nat,
    ctx: ContextInfo,
    stx: lean_types::init::prelude::Syntax,
    caps: lean_types::lean::data::lsp::capabilities::ClientCapabilities,
) -> Result<LArray<ResolvableCompletionItem>, IoError> {
    use lean_types::lean::data::options::{OptionDecl, OptionDeclApi as _};
    // The context, syntax, capabilities and item data's parts are the closure's captures
    // (spec 003 FR13).
    let kaps = vec![
        ctx.clone().into_obj(),
        stx.into_obj(),
        caps.into_obj(),
        uri.into_obj(),
        pos.into_obj(),
        completion_info_pos.into_obj(),
    ];
    let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        kaps,
        0,
        |m, kaps, _| {
            use crate::meta::prelude::CoreOps as _;
            let ctx2 = ContextInfo::cast_ref(&kaps[0]);
            let stx = lean_types::init::prelude::Syntax::cast_ref(&kaps[1]);
            let caps =
                lean_types::lean::data::lsp::capabilities::ClientCapabilities::cast_ref(&kaps[2]);
            let uri = LString::cast_ref(&kaps[3]);
            let pos = Position::cast_ref(&kaps[4]);
            let completion_info_pos = lean_obj::Nat::cast_ref(&kaps[5]);
            // The options the completion's environment knows (spec 011 FR32).
            let env = m.inner().env();
            let decls = crate::data::data::options::option_decls(Some(&env)).map_err(|e| {
                // `liftM` from IO into MetaM: `Exception.error ref (toString e)`.
                let msg = crate::data::vocab::message::message_of_format(
                    lean_types::init::data::format::basic::Format::text(
                        slean_init::system::init::system::io_error::to_string(e),
                    ),
                );
                lean_types::lean::exception::Exception::error(m.inner().ref_(), msg).into_obj()
            })?;
            let opts = m.inner().options().clone();
            let decls: lean_types::lean_std::data::tree_map::basic::TreeMap<Name, OptionDecl> =
                Value::from_obj(decls);
            use slean_rt::containers::TreeMapExt as _;
            let entries: Vec<(Name, OptionDecl)> = decls.foldl(Vec::new(), |mut v, k, d| {
                v.push((k.clone(), d.clone()));
                v
            });
            let to_string = lean_obj::closure::Closure::from_obj(
                crate::lean_globals::lean::data::kv_map::INST_TO_STRING_DATA_VALUE
                    .get()
                    .clone()
                    .into_obj(),
            );
            let items = trailing_dot_completion(
                &entries,
                &slean_init::core_data::init::prelude::syntax_get_arg(
                    stx,
                    &lean_obj::Nat::small(1),
                ),
                caps,
                ctx2,
                |name, decl, text_edit| {
                    // `opts.get name decl.defValue`: the stored value, else the default.
                    let val = crate::data::data::options::find_q(&opts, name)
                        .get()
                        .cloned()
                        .unwrap_or_else(|| decl.def_value().clone());
                    let val = LString::from_obj(to_string.apply(vec![val.into_obj()]));
                    let detail = format!("({}), {}", val.as_str(), decl.descr().as_str());
                    ResolvableCompletionItem::mk(
                        name_string(name),
                        lean_types::Option::some(LString::new(&detail)),
                        lean_types::Option::none(),
                        lean_types::Option::some(lean_types::Boxed::new(
                            CompletionItemKind::Property,
                        )),
                        lean_types::Option::from_option(text_edit),
                        lean_types::Option::none(),
                        lean_types::Option::some(plain_item_data(uri, pos, completion_info_pos)),
                        lean_types::Option::none(),
                    )
                },
            );
            Ok(LArray::from_vec(items).into_obj())
        },
    );
    let lctx = crate::lean_globals::lean::local_context::EMPTY
        .get()
        .clone();
    ::lean_obj::retype_result(crate::elab::info_tree::main::context_info_run_meta_m(
        ctx,
        lctx,
        act.into_obj(),
    ))
}

/// `errorNameCompletion uri pos completionInfoPos ctx partialId caps` (IO).
pub fn error_name_completion(
    uri: LString,
    pos: Position,
    completion_info_pos: lean_obj::Nat,
    ctx: ContextInfo,
    partial_id: lean_types::init::prelude::Syntax,
    caps: lean_types::lean::data::lsp::capabilities::ClientCapabilities,
) -> Result<LArray<ResolvableCompletionItem>, IoError> {
    use lean_types::lean::data::lsp::basic::{MarkupContent, MarkupKind};
    use lean_types::lean::error_explanation::ErrorExplanation;
    // The context, syntax, capabilities and item data's parts are the closure's captures
    // (spec 003 FR13).
    let kaps = vec![
        ctx.clone().into_obj(),
        partial_id.into_obj(),
        caps.into_obj(),
        uri.into_obj(),
        pos.into_obj(),
        completion_info_pos.into_obj(),
    ];
    let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        kaps,
        0,
        |m, kaps, _| {
            let ctx2 = ContextInfo::cast_ref(&kaps[0]);
            let partial_id = lean_types::init::prelude::Syntax::cast_ref(&kaps[1]);
            let caps =
                lean_types::lean::data::lsp::capabilities::ClientCapabilities::cast_ref(&kaps[2]);
            let uri = LString::cast_ref(&kaps[3]);
            let pos = Position::cast_ref(&kaps[4]);
            let completion_info_pos = lean_obj::Nat::cast_ref(&kaps[5]);
            // `getErrorExplanations`: the extension's entries sorted by name string.
            let explanations =
                crate::env::error_explanation::get_error_explanations_raw(meta_env(m));
            let entries: Vec<(Name, ErrorExplanation)> = explanations
                .iter()
                .map(|p| (p.fst().clone(), p.snd().clone()))
                .collect();
            let items = trailing_dot_completion(
                &entries,
                partial_id,
                caps,
                ctx2,
                |name, explan, text_edit| {
                    let doc = MarkupContent::mk(
                        MarkupKind::Markdown,
                        crate::env::error_explanation::summary_with_severity(explan),
                    );
                    let tags = explan
                        .metadata()
                        .removed_version_q()
                        .get()
                        .map(|_| LArray::from_vec(vec![CompletionItemTag::deprecated()]));
                    ResolvableCompletionItem::mk(
                        name_string(name),
                        lean_types::Option::some(LString::new("error name")),
                        lean_types::Option::some(doc),
                        lean_types::Option::some(lean_types::Boxed::new(
                            CompletionItemKind::Property,
                        )),
                        lean_types::Option::from_option(text_edit),
                        lean_types::Option::none(),
                        lean_types::Option::some(plain_item_data(uri, pos, completion_info_pos)),
                        lean_types::Option::from_option(tags),
                    )
                },
            );
            Ok(LArray::from_vec(items).into_obj())
        },
    );
    let lctx = crate::lean_globals::lean::local_context::EMPTY
        .get()
        .clone();
    ::lean_obj::retype_result(crate::elab::info_tree::main::context_info_run_meta_m(
        ctx,
        lctx,
        act.into_obj(),
    ))
}

fn meta_env(m: &MetaM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use crate::meta::prelude::CoreOps as _;
    m.inner().env()
}

/// `idCompletion uri pos completionInfoPos ctx lctx stx id hoverInfo danglingDot` (`CancellableM`).
#[allow(clippy::too_many_arguments)]
pub fn id_completion(
    uri: LString,
    pos: Position,
    completion_info_pos: lean_obj::Nat,
    ctx: ContextInfo,
    lctx: lean_types::lean::local_context::LocalContext,
    stx: lean_types::init::prelude::Syntax,
    id: Name,
    hover_info: lean_types::lean::server::completion::completion_utils::HoverInfo,
    dangling_dot: bool,
    tk: &RequestCancellationToken,
) -> Result<Except<RequestCancellation, LArray<ResolvableCompletionItem>>, IoError> {
    let ctx2 = ctx.clone();
    run_m(uri, pos, completion_info_pos, ctx, lctx, tk, move |m| {
        id_completion_core(m, &ctx2, &stx, &id, &hover_info, dangling_dot)
    })
}

/// `completeNamespaces ctx id danglingDot`: `env.getNamespaces` (`namespacesExt`'s map, `map₁`
/// in bucket order then `map₂` in its traversal order, as `SMap.iter` yields them) that are not
/// internal and not declaration names.
pub fn complete_namespaces(
    m: &mut CompletionM<'_>,
    ctx: &ContextInfo,
    id: &Name,
    dangling_dot: bool,
) -> CR<Unit> {
    use lean_types::lean::data::persistent_hash_map::{
        PersistentHashMap, PersistentHashMapApi as _,
    };
    use lean_types::lean::data::s_map::{SMap, SMapApi as _};
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use slean_rt::containers::SMapExt as _;
    let env = meta(m).env();
    let ext = crate::lean_globals::lean::namespace::NAMESPACES_EXT.get();
    let mode = ext.to_env_extension().async_mode().clone();
    let inh = lean_types::init::prelude::Inhabited::mk(SMap::empty());
    let st = crate::core::rt::compat::persistent_ext_get_state(
        inh,
        ext,
        env.clone(),
        &mode,
        Name::anonymous(),
        false,
    );
    let mut names: Vec<Name> =
        slean_rt::containers::hash_map::raw::fold(st.map1().as_obj(), Vec::new(), |mut v, k, _| {
            v.push(Name::from_obj(k.clone()));
            v
        });
    let map2: PersistentHashMap<Name, lean_obj::Obj> =
        PersistentHashMap::from_obj(st.map2().clone());
    names =
        slean_rt::containers::phash_map::raw::foldl(map2.root().as_obj(), names, |mut v, k, _| {
            v.push(Name::from_obj(k.clone()));
            v
        });
    for ns in names {
        if crate::data::data::name::is_internal(&ns)
            || crate::env::environment::contains(env.clone(), ns.clone(), true)
        {
            continue;
        }
        let label = tri!(best_label_for_decl_q(m, ctx, &ns, id, dangling_dot));
        if let Some(label) = label.get() {
            tri!(add_namespace_completion_item(m, label));
        }
    }
    Ok(Except::ok(unit()))
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.completeNamespaces",
        boxed
    )]
    pub fn complete_namespaces(
        m: &mut CompletionM<'_>,
        ctx: ContextInfo,
        id: Name,
        dangling_dot: bool,
    ) -> CR<Unit> {
        super::complete_namespaces(m, &ctx, &id, dangling_dot)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Server.Completion.idCompletion", io, boxed)]
    pub fn id_completion(
        uri: LString,
        pos: Position,
        completion_info_pos: lean_obj::Nat,
        ctx: ContextInfo,
        lctx: lean_types::lean::local_context::LocalContext,
        stx: lean_types::init::prelude::Syntax,
        id: Name,
        hover_info: lean_types::lean::server::completion::completion_utils::HoverInfo,
        dangling_dot: bool,
        tk: &RequestCancellationToken,
    ) -> Result<Except<RequestCancellation, LArray<ResolvableCompletionItem>>, IoError> {
        super::id_completion(
            uri,
            pos,
            completion_info_pos,
            ctx,
            lctx,
            stx,
            id,
            hover_info,
            dangling_dot,
            tk,
        )
    }
    /// `truncate.go newLen id`.
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.truncate.go"
    )]
    pub fn truncate_go(new_len: lean_obj::Nat, id: Name) -> lean_types::Prod<Name, lean_obj::Nat> {
        let (n, len) = super::truncate_go(&id, new_len.to_u64().map_or(usize::MAX, |d| d as usize));
        lean_types::Prod::new(n, lean_obj::Nat::from_u64(len as u64))
    }

    #[lean_obj::lean_export("Lean.Server.Completion.errorNameCompletion", io, boxed)]
    pub fn error_name_completion(
        uri: LString,
        pos: Position,
        completion_info_pos: lean_obj::Nat,
        ctx: ContextInfo,
        partial_id: lean_types::init::prelude::Syntax,
        caps: lean_types::lean::data::lsp::capabilities::ClientCapabilities,
    ) -> Result<LArray<ResolvableCompletionItem>, IoError> {
        super::error_name_completion(uri, pos, completion_info_pos, ctx, partial_id, caps)
    }

    #[lean_obj::lean_export("Lean.Server.Completion.optionCompletion", io, boxed)]
    pub fn option_completion(
        uri: LString,
        pos: Position,
        completion_info_pos: lean_obj::Nat,
        ctx: ContextInfo,
        stx: lean_types::init::prelude::Syntax,
        caps: lean_types::lean::data::lsp::capabilities::ClientCapabilities,
    ) -> Result<LArray<ResolvableCompletionItem>, IoError> {
        super::option_completion(uri, pos, completion_info_pos, ctx, stx, caps)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Server.Completion.dotCompletion", io, boxed)]
    pub fn dot_completion(
        uri: LString,
        pos: Position,
        completion_info_pos: lean_obj::Nat,
        ctx: ContextInfo,
        info: lean_types::lean::elab::info_tree::types::TermInfo,
        tk: &RequestCancellationToken,
    ) -> Result<Except<RequestCancellation, LArray<ResolvableCompletionItem>>, IoError> {
        super::dot_completion(uri, pos, completion_info_pos, ctx, info, tk)
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Server.Completion.dotIdCompletion", io, boxed)]
    pub fn dot_id_completion(
        uri: LString,
        pos: Position,
        completion_info_pos: lean_obj::Nat,
        ctx: ContextInfo,
        lctx: lean_types::lean::local_context::LocalContext,
        id: Name,
        expected_type_q: lean_types::Option<Expr>,
        tk: &RequestCancellationToken,
    ) -> Result<Except<RequestCancellation, LArray<ResolvableCompletionItem>>, IoError> {
        super::dot_id_completion(
            uri,
            pos,
            completion_info_pos,
            ctx,
            lctx,
            id,
            expected_type_q.get().cloned(),
            tk,
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.idCompletionCore",
        boxed
    )]
    pub fn id_completion_core(
        m: &mut CompletionM<'_>,
        ctx: ContextInfo,
        stx: &lean_types::init::prelude::Syntax,
        id: Name,
        hover_info: lean_types::lean::server::completion::completion_utils::HoverInfo,
        dangling_dot: bool,
    ) -> CR<Unit> {
        super::id_completion_core(m, &ctx, stx, &id, &hover_info, dangling_dot)
    }
    /// `idCompletionCore.searchAlias matchAlias addAlias alias declNames ns`.
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.idCompletionCore.searchAlias",
        boxed
    )]
    pub fn search_alias(
        m: &mut CompletionM<'_>,
        match_alias: lean_obj::Obj,
        add_alias: lean_obj::Obj,
        alias: Name,
        decl_names: lean_types::List<Name>,
        ns: Name,
    ) -> CR<Unit> {
        let (ma, aa) = (
            lean_obj::closure::Closure::from_obj(match_alias),
            lean_obj::closure::Closure::from_obj(add_alias),
        );
        let mut ns = ns;
        loop {
            let hit = ma.apply(vec![ns.clone().into_obj(), alias.clone().into_obj()]);
            if hit.unbox().expect("a Bool is boxed") != 0 {
                let r = aa.call(
                    m,
                    vec![alias.clone().into_obj(), decl_names.clone().into_obj()],
                );
                return r
                    .map(Except::from_obj)
                    .map_err(lean_types::lean::exception::Exception::from_obj);
            }
            match ns.view() {
                NameView::Str { pre, .. } => {
                    let p = pre.clone();
                    ns = p;
                }
                _ => return Ok(Except::ok(unit())),
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.runM",
        io,
        boxed
    )]
    pub fn run_m(
        uri: LString,
        pos: Position,
        completion_info_pos: lean_obj::Nat,
        ctx: ContextInfo,
        lctx: lean_types::lean::local_context::LocalContext,
        x: lean_obj::Obj,
        tk: &RequestCancellationToken,
    ) -> Result<Except<RequestCancellation, LArray<ResolvableCompletionItem>>, IoError> {
        let x = lean_obj::closure::Closure::from_obj(x);
        super::run_m(uri, pos, completion_info_pos, ctx, lctx, tk, move |m| {
            let r = x
                .call(m, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            Ok(Except::from_obj(r))
        })
    }

    fn unit_except(r: CR<Unit>) -> CR<Unit> {
        r
    }
    #[lean_obj::lean_export("_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.addItem", boxed, red_arg(x0, x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn add_item(
        m: &mut CompletionM<'_>,
        item: CompletionItem,
        id: lean_types::Option<CompletionIdentifier>,
    ) -> Result<Except<RequestCancellation, lean_obj::Obj>, lean_types::lean::exception::Exception>
    {
        unit_except(super::add_item(m, &item, id))
    }
    #[lean_obj::lean_export("_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.addUnresolvedCompletionItem", boxed, red_arg(x0, x1, x2, x3, x4 borrowed, x5 borrowed, void), red_arg_boxed, repr(x2 = u8))]
    pub fn add_unresolved_completion_item(
        m: &mut CompletionM<'_>,
        label: Name,
        id: CompletionIdentifier,
        kind: CompletionItemKind,
        tags: LArray<CompletionItemTag>,
    ) -> Result<Except<RequestCancellation, lean_obj::Obj>, lean_types::lean::exception::Exception>
    {
        unit_except(super::add_unresolved_completion_item(
            m, &label, id, kind, tags,
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.addUnresolvedCompletionItemForDecl", boxed, red_arg(x0, x1, x2 borrowed, x3 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn add_unresolved_completion_item_for_decl(
        m: &mut CompletionM<'_>,
        label: Name,
        decl_name: Name,
    ) -> Result<Except<RequestCancellation, lean_obj::Obj>, lean_types::lean::exception::Exception>
    {
        unit_except(super::add_unresolved_completion_item_for_decl(
            m, &label, &decl_name,
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.addKeywordCompletionItem", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn add_keyword_completion_item(
        m: &mut CompletionM<'_>,
        keyword: LString,
    ) -> Result<Except<RequestCancellation, lean_obj::Obj>, lean_types::lean::exception::Exception>
    {
        unit_except(super::add_keyword_completion_item(m, keyword))
    }
    #[lean_obj::lean_export("_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.addNamespaceCompletionItem", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn add_namespace_completion_item(
        m: &mut CompletionM<'_>,
        ns: Name,
    ) -> Result<Except<RequestCancellation, lean_obj::Obj>, lean_types::lean::exception::Exception>
    {
        unit_except(super::add_namespace_completion_item(m, &ns))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.bestLabelForDecl?",
        boxed
    )]
    pub fn best_label_for_decl_q(
        m: &mut CompletionM<'_>,
        ctx: ContextInfo,
        decl_name: Name,
        id: Name,
        dangling_dot: bool,
    ) -> Result<
        Except<RequestCancellation, lean_types::Option<Name>>,
        lean_types::lean::exception::Exception,
    > {
        super::best_label_for_decl_q(m, &ctx, &decl_name, &id, dangling_dot)
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Server.Completion.fieldIdCompletion", io, boxed)]
    pub fn field_id_completion(
        uri: LString,
        pos: Position,
        completion_info_pos: lean_obj::Nat,
        ctx: ContextInfo,
        lctx: lean_types::lean::local_context::LocalContext,
        id: lean_types::Option<Name>,
        struct_name: Name,
        tk: &RequestCancellationToken,
    ) -> Result<Except<RequestCancellation, LArray<ResolvableCompletionItem>>, IoError> {
        super::field_id_completion(
            uri,
            pos,
            completion_info_pos,
            ctx,
            lctx,
            id.get().cloned(),
            struct_name,
            tk,
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.findEndSectionCompletionCandidates",
        boxed
    )]
    pub fn find_end_section_completion_candidates(
        id_components: &LArray<LString>,
        scope_names: LArray<LString>,
    ) -> LArray<LString> {
        let ids: Vec<String> = id_components
            .iter()
            .map(|s| s.as_str().to_string())
            .collect();
        let names: Vec<String> = scope_names.iter().map(|s| s.as_str().to_string()).collect();
        LArray::from_vec(
            super::find_end_section_completion_candidates(&ids, &names)
                .iter()
                .map(|s| LString::new(s))
                .collect(),
        )
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.findEndSectionCompletionCandidates.mkCandidate"
    )]
    pub fn mk_candidate(scope_names: LArray<LString>, idx: lean_obj::Nat) -> LString {
        let names: Vec<String> = scope_names.iter().map(|s| s.as_str().to_string()).collect();
        LString::new(&super::mk_candidate(
            &names,
            idx.to_u64().unwrap_or(u64::MAX) as usize,
        ))
    }
    #[lean_obj::lean_export("Lean.Server.Completion.endSectionCompletion", io, boxed)]
    pub fn end_section_completion(
        uri: LString,
        pos: Position,
        completion_info_pos: lean_obj::Nat,
        id: lean_types::Option<Name>,
        dangling_dot: bool,
        scope_names: lean_types::List<LString>,
    ) -> Result<LArray<ResolvableCompletionItem>, IoError> {
        let names: Vec<String> = scope_names.iter().map(|s| s.as_str().to_string()).collect();
        Ok(LArray::from_vec(super::end_section_completion(
            &uri,
            &pos,
            &completion_info_pos,
            id.get(),
            dangling_dot,
            &names,
        )))
    }
    #[lean_obj::lean_export("Lean.Server.Completion.tacticCompletion", io, boxed)]
    pub fn tactic_completion(
        uri: LString,
        pos: Position,
        completion_info_pos: lean_obj::Nat,
        ctx: ContextInfo,
    ) -> Result<LArray<ResolvableCompletionItem>, IoError> {
        super::tactic_completion(uri, pos, completion_info_pos, ctx)
    }
    use super::*;

    #[lean_obj::lean_export("_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.normPrivateName?", boxed, red_arg(x0, x4 borrowed, void), red_arg_boxed)]
    pub fn norm_private_name_q(m: &mut MetaM<'_>, decl_name: Name) -> R<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(super::norm_private_name_q(
            m, &decl_name,
        )?))
    }
    #[lean_obj::lean_export("_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.matchDecl?", boxed, red_arg(x0 borrowed, x1 borrowed, x2, x3, x7 borrowed, void), red_arg_boxed)]
    pub fn match_decl_q(
        m: &mut MetaM<'_>,
        ns: &Name,
        id: &Name,
        dangling_dot: bool,
        decl_name: Name,
    ) -> R<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(super::match_decl_q(
            m,
            ns,
            id,
            dangling_dot,
            &decl_name,
        )?))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.matchAtomic",
        boxed
    )]
    pub fn match_atomic(id: &Name, decl_name: &Name, dangling_dot: bool) -> bool {
        super::match_atomic(id, decl_name, dangling_dot)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.truncate"
    )]
    pub fn truncate(id: Name, new_len: lean_obj::Nat) -> Name {
        super::truncate(&id, new_len.to_u64().unwrap_or(u64::MAX) as usize)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.stripPrivatePrefix",
        boxed
    )]
    pub fn strip_private_prefix(n: &Name) -> Name {
        super::strip_private_prefix(n)
    }
    #[lean_obj::lean_export("_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.cmpModPrivate", boxed, ret_repr = u8)]
    pub fn cmp_mod_private(n1: Name, n2: Name) -> u8 {
        match super::cmp_mod_private(&n1, &n2) {
            Ordering::Less => 0,
            Ordering::Equal => 1,
            Ordering::Greater => 2,
        }
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.NameSetModPrivate.ofArray",
        boxed
    )]
    pub fn name_set_mod_private_of_array(names: &LArray<Name>) -> TreeSet<Name> {
        super::name_set_mod_private_of_array(names)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.getDotCompletionTypeNameSet",
        boxed
    )]
    pub fn get_dot_completion_type_name_set(m: &mut MetaM<'_>, ty: Expr) -> R<TreeSet<Name>> {
        super::get_dot_completion_type_name_set(m, ty)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.isDefEqToAppOf",
        boxed
    )]
    pub fn is_def_eq_to_app_of(m: &mut MetaM<'_>, e: Expr, decl_name: &Name) -> R<bool> {
        super::is_def_eq_to_app_of(m, e, decl_name)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.isDotCompletionMethod",
        boxed
    )]
    pub fn is_dot_completion_method(
        m: &mut MetaM<'_>,
        type_name: Name,
        info: &ConstantInfo,
    ) -> R<bool> {
        super::is_dot_completion_method(m, &type_name, info)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.isDotIdCompletionMethod.visit",
        boxed
    )]
    pub fn is_dot_id_completion_method_visit(
        m: &mut MetaM<'_>,
        type_name_set: TreeSet<Name>,
        ty: Expr,
    ) -> R<bool> {
        super::is_dot_id_completion_method_visit(m, &type_name_set, ty)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.isDotIdCompletionMethod",
        boxed
    )]
    pub fn is_dot_id_completion_method(
        m: &mut MetaM<'_>,
        type_name_set: TreeSet<Name>,
        info: &ConstantInfo,
    ) -> R<bool> {
        super::is_dot_id_completion_method(m, &type_name_set, info)
    }
}
