//! Port of Lean v4.36.0's `src/Lean/Elab/DocString.lean` (Copyright Lean FRO, LLC; Apache 2.0) on
//! the safe API: the docstring elaboration monad `DocM`, its lift from `TermElabM`, and the
//! elaborators of Verso inline and block elements, references and module-doc snippets.
//!
//! `DocM := ReaderT Context (StateRefT InternalState (StateRefT State TermElabM))` is lean-types'
//! `DocM` handle. Its `MonadLift TermElabM DocM` instance runs every lifted `TermElabM` action with
//! the docstring state's options and open declarations (Core context) and local context and
//! instances (Meta context): [`lift`]. Lean's generic helpers at `DocM` (logging, errors) are the
//! module's own compiled specializations, called through lean-calls, so they keep the instance
//! path the compiled code takes.

use lean_calls::lean::elab::doc_string as c;
use lean_obj::closure::Closure;
use lean_obj::except::try_catch;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax, TSyntax, TSyntaxApi};
use lean_types::lean::core_m::ContextApi as _;
use lean_types::lean::doc_string::deferred_check::{
    DeferredCheck, DeferredCheckApi, DeferredCheckSite, DeferredCheckSiteApi,
};
use lean_types::lean::doc_string::extension::{
    ElabBlock, ElabInline, ElabInlineApi, ElabInlineView, Snippet, SnippetApi,
};
use lean_types::lean::doc_string::types::{
    Block, BlockApi, BlockView, DescItem, DescItemApi, Inline, InlineApi, InlineView, ListItem,
    ListItemApi, Part, PartApi,
};
use lean_types::lean::doc_string::view::*;
use lean_types::lean::elab::doc_string::{
    InternalState, InternalStateApi, Ref, RefApi, State, StateApi, SuggestionMode,
};
use lean_types::lean::elab::info_tree::types::{
    DocElabInfo, DocElabInfoApi, DocElabKind, DocInfo, DocInfoApi, ElabInfo, ElabInfoApi, Info,
    InfoApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::hint::{DiffGranularity, Suggestion as HintSuggestion, SuggestionApi};
use lean_types::lean::meta::try_this::{
    Suggestion as TryThisSuggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi,
};
use lean_types::monad::{DocM, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};
use slean_core::m;
use slean_core::rt::message as msg;

type R<T> = Result<T, Exception>;
/// `Inline ElabInline`.
pub type Inl = Inline<ElabInline>;
/// `Block ElabInline ElabBlock`.
pub type Blk = Block<ElabInline, ElabBlock>;
/// `Part ElabInline ElabBlock Empty`.
pub type Prt = Part<ElabInline, ElabBlock, Obj>;
type Footnotes = lean_types::lean_std::data::hash_map::basic::HashMap<LString, Ref<Inl>>;
type Urls = lean_types::lean_std::data::hash_map::basic::HashMap<LString, Ref<LString>>;

/// The name with these string components, built once (spec 002 FR16: closed terms are shared).
macro_rules! names {
    ($($id:ident = $s:literal;)*) => {$(
        static $id: ::lean_obj::LeanLazy<::lean_types::init::prelude::Name> =
            ::lean_obj::LeanLazy::new(|| {
                use ::lean_types::init::prelude::NameApi as _;
                $s.split('.').fold(::lean_types::init::prelude::Name::anonymous(), |p, s| {
                    ::lean_types::init::prelude::Name::str(p, ::lean_obj::LString::new(s))
                })
            });
    )*};
}
pub(crate) use names;

names! {
    ELAB_INLINE = "Lean.Doc.elabInline";
    ELAB_BLOCK = "Lean.Doc.elabBlock";
    NO_ELAB = "no_elab";
    LEAN_DOC = "Lean.Doc";
    LEAN_DOC_LIT = "Lean.Doc.lit";
    HOLE = "Lean.Parser.Term.hole";
}

fn ls(s: &str) -> LString {
    LString::new(s)
}

// ---------------------------------------------------------------------------------------------
// The `DocM` handle's layers.

/// The `TermElabM` under the docstring layers, without the docstring state's contexts.
pub fn term<'b, 'a>(m: &'b mut DocM<'a>) -> &'b mut TermM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// The `CoreM` at the bottom of the handle (its context and state are the ones every lift sees
/// but for the options and open declarations).
pub fn core<'b, 'a>(m: &'b DocM<'a>) -> &'b lean_types::monad::CoreM<'a> {
    m.inner().inner().inner().inner().inner()
}

/// `read` (`Doc.Context`, a structure of one `SuggestionMode`).
pub fn suggestion_mode(m: &DocM<'_>) -> SuggestionMode {
    SuggestionMode::from_repr(m.val())
}

/// `getThe InternalState`.
pub fn get_internal(m: &DocM<'_>) -> InternalState {
    m.inner().get_state()
}

/// `modifyThe InternalState f`.
pub fn modify_internal(m: &mut DocM<'_>, f: impl FnOnce(InternalState) -> InternalState) {
    m.inner_mut().state().update(f)
}

/// `get` (the docstring `State`).
pub fn get_state(m: &DocM<'_>) -> State {
    m.inner().inner().get_state()
}

/// `modify f` (the docstring `State`).
pub fn modify_state(m: &mut DocM<'_>, f: impl FnOnce(State) -> State) {
    m.inner_mut().inner_mut().state().update(f)
}

/// `getEnv`.
pub fn get_env(m: &DocM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    core(m).with_state(|s| s.env().clone())
}

/// `getFileMap`.
pub fn get_file_map(m: &DocM<'_>) -> lean_types::lean::data::position::FileMap {
    core(m).ctx().to_cold().file_map().clone()
}

/// `getFileName`.
pub fn get_file_name(m: &DocM<'_>) -> LString {
    core(m).ctx().to_cold().file_name().clone()
}

/// `getRef`.
pub fn get_ref(m: &DocM<'_>) -> Syntax {
    core(m).ctx().r#ref().clone()
}

/// `getOptions` at `DocM`: through the lift, the docstring state's options (`checkedOptions` of the
/// lifted context, which panics while dependencies are recorded).
pub fn get_options(m: &DocM<'_>) -> lean_types::lean::data::options::Options {
    let opts = m.inner().inner().with_state(|s| s.options().clone());
    if core(m).ctx().is_recording_deps() {
        let ctx = lean_calls::lean::core_m::set_options(core(m).ctx().clone(), opts);
        return lean_calls::lean::core_m::checked_options(&ctx);
    }
    opts
}

/// `getOptions` at `TermElabM` (`checkedOptions` of the Core context).
pub fn term_get_options(t: &TermM<'_>) -> lean_types::lean::data::options::Options {
    lean_calls::lean::core_m::checked_options(t.inner().inner().ctx())
}

/// `withRef ref x` at `DocM`: the Core context's reference replaced (`replaceRef`).
pub fn with_ref<T>(m: &mut DocM<'_>, r: &Syntax, f: impl FnOnce(&mut DocM<'_>) -> T) -> T {
    let old = core(m).ctx();
    let r = lean_calls::init::prelude::replace_ref(r, old.r#ref());
    let ctx = old.clone().with_ref(r);
    let mut m2 = m.map_inner(|a| {
        a.map_inner(|b| {
            b.map_inner(|t| t.map_inner(|meta| meta.map_inner(|c| c.reborrow_with_ctx(&ctx))))
        })
    });
    f(&mut m2)
}

/// `instMonadLiftTermElabMDocM`'s `monadLift act`: `act` with the docstring state's options and
/// open declarations in the Core context, and its local context and instances in the Meta
/// context.
pub fn lift<T>(m: &mut DocM<'_>, act: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    use lean_types::lean::core_m::ColdApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    let st = get_state(m);
    let t = term(m);
    let core_ctx = t.inner().inner().ctx().clone();
    let core_ctx = lean_calls::lean::core_m::set_options(core_ctx, st.options().clone());
    let cold = core_ctx
        .to_cold()
        .clone()
        .with_open_decls(st.open_decls().clone());
    let core_ctx = core_ctx.with_to_cold(cold);
    let meta_ctx = t
        .inner()
        .ctx()
        .clone()
        .with_lctx(st.lctx().clone())
        .with_local_instances(st.local_instances().clone());
    t.with_inner(
        |meta| meta.map_inner(|core| core.reborrow_with_ctx(&core_ctx)),
        |t| t.with_inner(|meta| meta.reborrow_with_ctx(&meta_ctx), |t| act(t)),
    )
}

/// `instMonadLiftTermElabMDocM._private_1`: the lift's entry, `act` a `TermElabM` closure.
pub fn inst_monad_lift_term_elab_m_doc_m_private_1(m: &mut DocM<'_>, act: Obj) -> R<Obj> {
    lift(m, |t| {
        Closure::from_obj(act)
            .call(t, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `throwErrorAt ref msg` at `DocM`.
pub fn throw_error_at<T>(m: &mut DocM<'_>, r: &Syntax, msg: MessageData) -> R<T> {
    c::doc_throw_error_at(m, r, msg).map(|_| unreachable!("throwErrorAt returned"))
}

/// `throwError msg` at `DocM`.
pub fn throw_error<T>(m: &mut DocM<'_>, msg: MessageData) -> R<T> {
    c::doc_throw_error(m, msg).map(|_| unreachable!("throwError returned"))
}

/// `logErrorAt ref msg` at `DocM`.
pub fn log_error_at(m: &mut DocM<'_>, r: &Syntax, msg: MessageData) -> R<()> {
    c::doc_log_error_at(m, r, msg).map(drop)
}

/// `logWarningAt ref msg` at `DocM`.
pub fn log_warning_at(m: &mut DocM<'_>, r: &Syntax, msg: MessageData) -> R<()> {
    c::doc_log_at(m, r, msg, 1, false).map(drop)
}

/// `logError msg` at `DocM`.
pub fn log_error(m: &mut DocM<'_>, msg: MessageData) -> R<()> {
    c::doc_log_error(m, msg).map(drop)
}

/// `logWarning msg` at `DocM`.
pub fn log_warning(m: &mut DocM<'_>, msg: MessageData) -> R<()> {
    c::doc_log_warning(m, msg).map(drop)
}

/// `pushInfoLeaf t` at `DocM` (the info state lives in Core's state, which the lifts share).
pub fn push_info_leaf(m: &mut DocM<'_>, t: Info) {
    slean_elab::info_tree::main::push_info_leaf(term(m), t)
}

/// `withInfoContext x (mkInfo := pure info)` at `DocM`.
pub fn with_info_context<T>(
    m: &mut DocM<'_>,
    info: Info,
    x: impl FnOnce(&mut DocM<'_>) -> R<T>,
) -> R<T> {
    use slean_elab::info_tree::main::InfoTreeM;
    if !term(m).get_info_state().enabled() {
        return x(m);
    }
    let trees_saved = slean_elab::info_tree::main::get_reset_info_trees(term(m));
    let r = x(m);
    let trees = term(m).get_info_state().trees().clone();
    let tree = lean_types::lean::elab::info_tree::types::InfoTree::node(info, trees);
    term(m).modify_info_state(|s| {
        s.with_trees(lean_calls::lean::data::persistent_array::push(
            trees_saved,
            tree,
        ))
    });
    r
}

/// `withEnableInfoTree flag x` at `DocM`.
pub fn with_enable_info_tree<T>(
    m: &mut DocM<'_>,
    flag: bool,
    x: impl FnOnce(&mut DocM<'_>) -> R<T>,
) -> R<T> {
    use slean_elab::info_tree::main::InfoTreeM;
    let saved = term(m).get_info_state().enabled();
    term(m).modify_info_state(|s| s.with_enabled(flag));
    let r = x(m);
    term(m).modify_info_state(|s| s.with_enabled(saved));
    r
}

/// `Array.qsort as lt` (Init/Data/Array/QSort/Basic.lean), the same steps: the median of three
/// into `hi`, the Lomuto partition, then `sort lo mid` and `sort (mid+1) hi`. Not stable, so equal
/// elements end where Lean's puts them.
pub fn qsort<T>(v: &mut [T], lt: &mut impl FnMut(&T, &T) -> bool) {
    fn partition<T>(
        v: &mut [T],
        lt: &mut impl FnMut(&T, &T) -> bool,
        lo: usize,
        hi: usize,
    ) -> usize {
        let mid = (lo + hi) / 2;
        if lt(&v[mid], &v[lo]) {
            v.swap(lo, mid);
        }
        if lt(&v[hi], &v[lo]) {
            v.swap(lo, hi);
        }
        if lt(&v[mid], &v[hi]) {
            v.swap(mid, hi);
        }
        let mut i = lo;
        for k in lo..hi {
            if lt(&v[k], &v[hi]) {
                v.swap(i, k);
                i += 1;
            }
        }
        v.swap(i, hi);
        i
    }
    fn sort<T>(v: &mut [T], lt: &mut impl FnMut(&T, &T) -> bool, lo: usize, hi: usize) {
        if lo < hi {
            let mid = partition(v, lt, lo, hi);
            if mid < hi {
                sort(v, lt, lo, mid);
                sort(v, lt, mid + 1, hi);
            }
        }
    }
    if v.len() > 1 {
        let hi = v.len() - 1;
        sort(v, lt, 0, hi);
    }
}

/// `String.Pos.Raw.extract s b e`.
pub fn extract(s: &LString, b: &Nat, e: &Nat) -> LString {
    slean_rt_std::string::utf8_extract(s, b, e)
}

/// `stx.getRange?` (`canonicalOnly := false`): the start and end positions.
pub fn get_range(stx: &Syntax) -> Option<(Nat, Nat)> {
    use lean_types::lean::syntax::RangeApi;
    let r = lean_calls::lean::syntax::syntax_get_range_q(stx, false);
    r.get()
        .map(|r| (r.start().byte_idx().clone(), r.stop().byte_idx().clone()))
}

/// The keys of a string-keyed `Std.HashMap`: `String.hash` and string equality.
pub struct StrKey;

impl lean_containers::key::KeyOps for StrKey {
    fn hash(&self, k: &Obj) -> u64 {
        slean_rt_std::string::hash(LString::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        LString::cast_ref(a).as_str() == LString::cast_ref(b).as_str()
    }
}

fn map_get<'a, V: Value>(
    map: &'a lean_types::lean_std::data::hash_map::basic::HashMap<LString, V>,
    k: &LString,
) -> Option<&'a V> {
    lean_containers::hash_map::raw::find_entry(&StrKey, map.obj(), k.as_obj())
        .map(|(_, v)| V::cast_ref(v))
}

fn map_insert<V: Value>(
    map: lean_types::lean_std::data::hash_map::basic::HashMap<LString, V>,
    k: LString,
    v: V,
) -> lean_types::lean_std::data::hash_map::basic::HashMap<LString, V> {
    Value::from_obj(lean_containers::hash_map::raw::insert(
        &StrKey,
        map.into_obj(),
        k.into_obj(),
        v.into_obj(),
        true,
    ))
}

/// The entries of a string-keyed `Std.HashMap` in `for (k, v) in m` order.
fn map_entries<V: Value>(
    map: &lean_types::lean_std::data::hash_map::basic::HashMap<LString, V>,
) -> Vec<(LString, V)> {
    lean_containers::hash_map::raw::fold(map.obj(), Vec::new(), |mut acc, k, v| {
        acc.push((LString::cast_ref(k).clone(), V::cast_ref(v).clone()));
        acc
    })
}

// ---------------------------------------------------------------------------------------------
// The module's declarations, in order.

/// `delayLink name`: `.custom (.mk (ElabLink.mk name))`.
pub fn delay_link(name: TSyntax) -> ElabInline {
    use lean_types::lean::elab::doc_string::{ElabLink, ElabLinkApi};
    let inst = c::INST_TYPE_NAME_ELAB_LINK.get();
    ElabInline::custom(dynamic_mk(inst.data(), ElabLink::mk(name).into_obj()))
}

/// `delayImage alt name`.
pub fn delay_image(alt: LString, name: TSyntax) -> ElabInline {
    use lean_types::lean::elab::doc_string::{ElabImage, ElabImageApi};
    let inst = c::INST_TYPE_NAME_ELAB_IMAGE.get();
    ElabInline::custom(dynamic_mk(inst.data(), ElabImage::mk(alt, name).into_obj()))
}

/// `delayFootnote name`.
pub fn delay_footnote(name: TSyntax) -> ElabInline {
    use lean_types::lean::elab::doc_string::{ElabFootnote, ElabFootnoteApi};
    let inst = c::INST_TYPE_NAME_ELAB_FOOTNOTE.get();
    ElabInline::custom(dynamic_mk(inst.data(), ElabFootnote::mk(name).into_obj()))
}

/// `Dynamic.mk val` (Init/Dynamic.lean, `Dynamic.mkImpl`): the type's name, read from its
/// `TypeName` instance, paired with the value.
pub fn dynamic_mk(type_name: &Obj, val: Obj) -> Obj {
    Prod::<Obj, Obj>::new(type_name.clone(), val).into_obj()
}

/// `Dynamic.get? α d` (`Dynamic.get?Impl`): the value when its type's name is `α`'s.
pub fn dynamic_get<'a>(d: &'a Obj, type_name: &Obj) -> Option<&'a Obj> {
    let p = Prod::<Name, Obj>::cast_ref(d);
    (*p.fst() == *Name::cast_ref(type_name)).then(|| p.snd())
}

/// `Dynamic.typeName d`.
pub fn dynamic_type_name(d: &Obj) -> &Name {
    Prod::<Name, Obj>::cast_ref(d).fst()
}

/// `addDeferredCheck check imports ref`: records the check with the reference's source text and
/// the scope, returning its index among the docstring's deferred checks.
pub fn add_deferred_check(
    m: &mut DocM<'_>,
    check: Obj,
    imports: LArray<Name>,
    r: &Syntax,
) -> R<Nat> {
    use lean_types::lean::data::position::FileMapApi;
    let file_map = get_file_map(m);
    let source_string = match get_range(r) {
        Some((s, e)) => extract(file_map.source(), &s, &e),
        None => ls(""),
    };
    let index = Nat::small(get_internal(m).deferred().len());
    let st = get_state(m);
    let curr_namespace = core(m).ctx().to_cold().curr_namespace().clone();
    let entry = DeferredCheck::mk(
        DeferredCheckSite::decl(Name::anonymous()),
        index.clone(),
        source_string,
        imports,
        curr_namespace,
        st.open_decls().clone(),
        get_options(m),
        check,
    );
    modify_internal(m, |s| {
        let d = s.deferred().clone();
        s.with_deferred(d.push(entry))
    });
    Ok(index)
}

/// `Meta.withLCtx lctx localInsts x` at `TermElabM`: the Meta context's local context and
/// instances replaced.
pub fn with_lctx<T>(
    t: &mut TermM<'_>,
    lctx: lean_types::lean::local_context::LocalContext,
    local_insts: LArray<lean_types::lean::metavar_context::LocalInstance>,
    x: impl FnOnce(&mut TermM<'_>) -> T,
) -> T {
    use lean_types::lean::meta::basic::ContextApi as _;
    let ctx = t
        .inner()
        .ctx()
        .clone()
        .with_lctx(lctx)
        .with_local_instances(local_insts);
    t.with_inner(|meta| meta.reborrow_with_ctx(&ctx), x)
}

/// The type of a local declaration (`LocalDecl.type`).
pub fn decl_type(d: &lean_types::lean::local_context::LocalDecl) -> &lean_types::lean::expr::Expr {
    use lean_types::lean::local_context::LocalDeclView;
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type,
        LocalDeclView::_Phantom(..) => unreachable!(),
    }
}

/// The declarations of a local context in `for decl in lctx` order (the declaration array, holes
/// skipped).
pub fn lctx_decls(
    lctx: &lean_types::lean::local_context::LocalContext,
) -> Vec<lean_types::lean::local_context::LocalDecl> {
    use lean_types::lean::local_context::LocalContextApi as _;
    lean_calls::lean::data::persistent_array::to_array(lctx.decls())
        .iter()
        .filter_map(|d| d.get().cloned())
        .collect()
}

/// `Meta.getMVars e`.
fn get_mvars(
    t: &mut TermM<'_>,
    e: lean_types::lean::expr::Expr,
) -> R<Vec<lean_types::lean::expr::MVarId>> {
    Ok(
        lean_calls::lean::meta::collect_m_vars::get_m_vars(t.inner_mut(), e)?
            .iter()
            .cloned()
            .collect(),
    )
}

/// `checkUnsolvedDocMVars initialLctx docState`: the error infos of the metavariables left in the
/// types and values of the docstring's new local declarations.
pub fn check_unsolved_doc_m_vars(
    t: &mut TermM<'_>,
    initial_lctx: &lean_types::lean::local_context::LocalContext,
    doc_state: &State,
) -> R<()> {
    use lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars;
    use lean_types::lean::expr::{Expr, ExprApi};
    let mut pending: Vec<lean_types::lean::expr::MVarId> = Vec::new();
    for decl in lctx_decls(doc_state.lctx()) {
        let fvar = Expr::fvar(lean_calls::lean::local_context::fvar_id(&decl));
        if !lean_calls::lean::local_context::contains_f_var(initial_lctx, &fvar) {
            let ty = term_instantiate_mvars(t, decl_type(&decl).clone())?;
            pending.extend(get_mvars(t, ty)?);
            if let Some(v) = lean_calls::lean::local_context::value_q(&decl, false).get() {
                let v = term_instantiate_mvars(t, v.clone())?;
                pending.extend(get_mvars(t, v)?);
            }
        }
    }
    if !pending.is_empty() {
        lean_calls::lean::elab::term::term_elab_m::log_unassigned_using_error_infos(
            t,
            &LArray::from_vec(pending),
            LOption::none(),
        )?;
    }
    Ok(())
}

/// `withSaveRestoreTermState act`: `act` with the term state saved and restored around it and the
/// message log emptied, the messages `act` logs kept.
pub fn with_save_restore_term_state<T>(
    t: &mut TermM<'_>,
    act: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    use lean_calls::lean::core_m as core_calls;
    let term_st = lean_calls::lean::elab::term::term_elab_m::save_state(t)?;
    core_calls::reset_message_log(t.inner_mut().inner_mut())?;
    let r = act(t);
    let msgs = core_calls::get_message_log(t.inner_mut().inner_mut())?;
    lean_calls::lean::elab::term::term_elab_m::restore(t, term_st, false)?;
    let now = core_calls::get_message_log(t.inner_mut().inner_mut())?;
    core_calls::set_message_log(
        t.inner_mut().inner_mut(),
        lean_calls::lean::message::append(now, msgs),
    )?;
    r
}

/// `withSaveRestoreTermState act`'s entry, `act` a `TermElabM` closure.
pub fn with_save_restore_term_state_entry(t: &mut TermM<'_>, act: Obj) -> R<Obj> {
    with_save_restore_term_state(t, |t| {
        Closure::from_obj(act)
            .call(t, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `withoutModifyingEnv x` at `TermElabM`: `withEnv (← getEnv).unlockAsync x`.
pub fn without_modifying_env<T>(t: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    use slean_core::rt::CoreOps;
    let env = t.inner().inner().env();
    let saved = env.clone();
    let env = lean_calls::lean::environment::unlock_async(env);
    t.inner_mut().inner_mut().modify_env(|_| env);
    let r = x(t);
    t.inner_mut().inner_mut().modify_env(|_| saved);
    r
}

/// `[{header := "", isPublic := true}]`: the fresh top-level scope docstring commands run in.
static TOP_SCOPES: LeanLazy<List<lean_types::lean::elab::command::scope::Scope>> =
    LeanLazy::new(|| {
        use lean_types::lean::elab::command::scope::{Scope, ScopeApi};
        List::cons(
            Scope::mk(
                ls(""),
                lean_calls::lean::data::options::EMPTY.get().clone(),
                Name::anonymous(),
                List::nil(),
                List::nil(),
                LArray::new(),
                LArray::new(),
                List::nil(),
                List::nil(),
                false,
                true,
                false,
                List::nil(),
            ),
            List::nil(),
        )
    });

/// `{}`: the empty internal state.
fn empty_internal_state() -> InternalState {
    // `{}`: `emptyWithCapacity 8` for both maps.
    let empty =
        || lean_containers::hash_map::raw::empty(lean_containers::hash_map::DEFAULT_CAPACITY);
    InternalState::mk(
        Footnotes::from_obj(empty()),
        Urls::from_obj(empty()),
        LArray::new(),
    )
}

/// `act.run { suggestionMode } |>.run {} |>.run st`: `act` on fresh state cells over `t`, then its
/// result, its internal state and its state.
pub fn run_doc<T>(
    t: &mut TermM<'_>,
    mode: SuggestionMode,
    st: State,
    act: impl for<'x> FnOnce(&mut DocM<'x>) -> R<T>,
) -> (R<T>, InternalState, State) {
    use lean_obj::monad::{MonadHandle, ScalarReaderLayer, StateLayer};
    let ((r, internal), st) = StateLayer::run(st, t.reborrow(), |l| {
        StateLayer::run(empty_internal_state(), l.reborrow(), |l2| {
            let mut m = ScalarReaderLayer::new(mode as u8, l2.reborrow());
            act(&mut m)
        })
    });
    (r, internal, st)
}

/// `DocM.execForModule act suggestionMode`: `act` in the current scope's open declarations, local
/// context, instances and options, with Lean commands in a fresh top-level scope; changes to the
/// environment are discarded.
pub fn doc_m_exec_for_module<T: Value>(
    t: &mut TermM<'_>,
    mode: SuggestionMode,
    act: impl for<'x> FnOnce(&mut DocM<'x>) -> R<T>,
) -> R<Prod<T, LArray<DeferredCheck>>> {
    use lean_types::lean::core_m::ColdApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    without_modifying_env(t, |t| {
        with_save_restore_term_state(t, |t| {
            let open_decls = t.inner().inner().ctx().to_cold().open_decls().clone();
            let lctx = t.inner().ctx().lctx().clone();
            let local_instances = t.inner().ctx().local_instances().clone();
            let options = term_get_options(t);
            let st = State::mk(
                TOP_SCOPES.get().clone(),
                open_decls,
                lctx.clone(),
                local_instances,
                options,
            );
            let (r, internal, doc_state) = run_doc(t, mode, st, act);
            let v = r?;
            check_unsolved_doc_m_vars(t, &lctx, &doc_state)?;
            Ok(Prod::new(v, internal.deferred().clone()))
        })
    })
}

/// `DocM.execForModule`'s entry, `act` a `DocM` closure.
pub fn exec_for_module_entry(
    t: &mut TermM<'_>,
    act: Obj,
    mode: SuggestionMode,
) -> R<Prod<Obj, LArray<DeferredCheck>>> {
    doc_m_exec_for_module(t, mode, |m| {
        Closure::from_obj(act)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `DocM.exec declName binders act suggestionMode`: `act` in the declaration's context (its
/// parameters as local variables, named by `binders`); changes to the environment are discarded.
pub fn doc_m_exec<T: Value>(
    t: &mut TermM<'_>,
    decl_name: Name,
    binders: &Syntax,
    mode: SuggestionMode,
    act: impl for<'x> FnOnce(&mut DocM<'x>) -> R<T>,
) -> R<Prod<T, LArray<DeferredCheck>>> {
    use lean_types::lean::core_m::ColdApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    use slean_core::rt::CoreOps;
    without_modifying_env(t, |t| {
        let env = t.inner().inner().env();
        let consts = lean_calls::lean::environment::constants(env);
        let ci = c::smap_find_q_at_exec(consts.as_obj(), &decl_name);
        let Some(ci) = ci.get().cloned() else {
            let msg = m!(
                "Unknown constant ",
                msg::of_name(&decl_name),
                " when building docstring"
            );
            return lean_calls::lean::elab::term::term_elab_m::term_throw_error(t, msg)
                .map(|_| unreachable!());
        };
        with_save_restore_term_state(t, |t| {
            let ty = lean_calls::lean::declaration::r_type(&ci);
            let ctx = doc_m_exec_build_context(t, ty, binders)?;
            let (lctx, local_instances) = (ctx.fst().clone(), ctx.snd().clone());
            let open_decls = t.inner().inner().ctx().to_cold().open_decls().clone();
            let options = term_get_options(t);
            let st = State::mk(
                TOP_SCOPES.get().clone(),
                open_decls,
                lctx.clone(),
                local_instances.clone(),
                options,
            );
            let meta_ctx = t
                .inner()
                .ctx()
                .clone()
                .with_local_instances(local_instances);
            let (r, internal, doc_state) = t.with_inner(
                |meta| meta.reborrow_with_ctx(&meta_ctx),
                |t| run_doc(t, mode, st, act),
            );
            let v = r?;
            check_unsolved_doc_m_vars(t, &lctx, &doc_state)?;
            Ok(Prod::new(v, internal.deferred().clone()))
        })
    })
}

/// `DocM.exec`'s entry, `act` a `DocM` closure.
pub fn exec_entry(
    t: &mut TermM<'_>,
    decl_name: Name,
    binders: Syntax,
    act: Obj,
    mode: SuggestionMode,
) -> R<Prod<Obj, LArray<DeferredCheck>>> {
    doc_m_exec(t, decl_name, &binders, mode, |m| {
        Closure::from_obj(act)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `DocM.exec.buildContext type binders`: the local context reset to the section variables, then
/// extended by the declaration's parameters, named after `binders` where they match.
pub fn doc_m_exec_build_context(
    t: &mut TermM<'_>,
    r#type: lean_types::lean::expr::Expr,
    binders: &Syntax,
) -> R<
    Prod<
        lean_types::lean::local_context::LocalContext,
        LArray<lean_types::lean::metavar_context::LocalInstance>,
    >,
> {
    use lean_calls::lean::local_context as lc;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::expr::{Expr, ExprApi, ExprView};
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi};
    let mut ty = r#type;
    let mut local_instances: LArray<LocalInstance> = t.inner().ctx().local_instances().clone();
    let mut lctx = t.inner().ctx().lctx().clone();
    let section_fvars: Vec<lean_types::lean::expr::FVarId> = {
        // `(← read).sectionFVars.valuesArray`, in key order.
        let vals: Vec<Expr> = lean_containers::tree_map::raw::foldl(
            t.ctx().section_f_vars(),
            Vec::new(),
            |mut acc, _, v| {
                acc.push(Expr::cast_ref(v).clone());
                acc
            },
        );
        vals.iter()
            .filter_map(|e| match e.view() {
                ExprView::Fvar { fvar_id } => Some(fvar_id.clone()),
                _ => None,
            })
            .collect()
    };
    loop {
        if lc::size(&lctx) == Nat::small(0) {
            break;
        }
        match lc::last_decl(&lctx).get().cloned() {
            Some(decl) => {
                let fv = lc::fvar_id(&decl);
                if section_fvars.iter().any(|x| *x == fv) {
                    break;
                }
                lctx = lc::pop(lctx);
                let fve = Expr::fvar(fv);
                local_instances = LArray::from_vec(
                    local_instances
                        .iter()
                        .filter(|li| *li.fvar() != fve)
                        .cloned()
                        .collect(),
                );
            }
            None => break,
        }
    }
    let mut names: Vec<LOption<Syntax>> = Vec::new();
    for b in lean_calls::init::prelude::get_args(binders).iter() {
        names.extend(doc_m_exec_binder_names(t, b.clone())?.iter().cloned());
    }
    let mut i = 0usize;
    let mut x: Option<LOption<Syntax>> = None;
    loop {
        if x.is_none() {
            x = names.get(i).cloned();
            i += 1;
        }
        ty = with_lctx(t, lctx.clone(), local_instances.clone(), |t| {
            lean_calls::lean::meta::basic::whnf(t.inner_mut(), ty)
        })?;
        match ty.view() {
            ExprView::ForallE {
                binder_name: y,
                binder_type: bty,
                body,
                binder_info: bi,
            } => {
                let (y, bty, body) = (y.clone(), bty.clone(), body.clone());
                let fv = c::term_mk_fresh_fvar_id(t)?;
                let cls = with_lctx(t, lctx.clone(), local_instances.clone(), |t| {
                    lean_calls::lean::meta::basic::is_class_q(t.inner_mut(), bty.clone())
                })?;
                if let Some(c) = cls.get() {
                    local_instances =
                        local_instances.push(LocalInstance::mk(c.clone(), Expr::fvar(fv.clone())));
                }
                match &x {
                    Some(s) if s.get().is_some() => {
                        let x2 = s.get().unwrap().clone();
                        if lean_calls::init::prelude::get_kind(x2.clone()) == *HOLE.get() {
                            x = None;
                        } else if lean_calls::init::prelude::get_id(&x2) == y {
                            lctx =
                                lc::mk_local_decl(lctx, fv.clone(), y.clone(), bty.clone(), 0, 0);
                            let fve = Expr::fvar(fv.clone());
                            let lctx2 = lctx.clone();
                            with_lctx(t, lctx.clone(), local_instances.clone(), |t| {
                                lean_calls::lean::elab::term::term_elab_m::add_term_info_prime(
                                    t,
                                    x2,
                                    fve.clone(),
                                    LOption::some(bty.clone()),
                                    LOption::some(lctx2),
                                    Name::anonymous(),
                                    false,
                                    false,
                                )
                            })?;
                            ty = lean_calls::lean::expr::instantiate1(&body, &fve);
                            x = None;
                            continue;
                        }
                    }
                    Some(_) => {
                        if bi == lean_types::lean::expr::BinderInfo::InstImplicit {
                            lctx =
                                lc::mk_local_decl(lctx, fv.clone(), y.clone(), bty.clone(), 0, 0);
                            ty = lean_calls::lean::expr::instantiate1(&body, &Expr::fvar(fv));
                            x = None;
                            continue;
                        }
                    }
                    None => {}
                }
                lctx = lc::mk_local_decl(lctx, fv.clone(), y, bty, 0, 0);
                ty = lean_calls::lean::expr::instantiate1(&body, &Expr::fvar(fv));
            }
            ExprView::Mdata { expr: e, .. } => {
                ty = e.clone();
            }
            _ => break,
        }
    }
    Ok(Prod::new(lctx, local_instances))
}

/// `DocM.exec.binderNames binderStx`: the names a parameter binder introduces (`none` for an
/// anonymous instance binder).
pub fn doc_m_exec_binder_names(
    t: &mut TermM<'_>,
    binder_stx: Syntax,
) -> R<LArray<LOption<Syntax>>> {
    names! {
        EXPLICIT_BINDER = "Lean.Parser.Term.explicitBinder";
        IMPLICIT_BINDER = "Lean.Parser.Term.implicitBinder";
        STRICT_IMPLICIT_BINDER = "Lean.Parser.Term.strictImplicitBinder";
        INST_BINDER = "Lean.Parser.Term.instBinder";
        IDENT_KIND = "ident";
    }
    let binder_stx = &binder_stx;
    let k = lean_calls::init::prelude::get_kind(binder_stx.clone());
    if k == *EXPLICIT_BINDER.get()
        || k == *IMPLICIT_BINDER.get()
        || k == *STRICT_IMPLICIT_BINDER.get()
    {
        return doc_m_exec_get_names(t, &arg(binder_stx, 1));
    }
    if k == *INST_BINDER.get() {
        let x = arg(&arg(binder_stx, 1), 0);
        return Ok(LArray::from_vec(vec![
            if lean_calls::init::prelude::is_missing(&x) {
                LOption::none()
            } else {
                LOption::some(x)
            },
        ]));
    }
    if k == *IDENT_KIND.get() || k == *HOLE.get() {
        return Ok(LArray::from_vec(vec![LOption::some(binder_stx.clone())]));
    }
    let msg = m!("Couldn't interpret binder ", msg::of_syntax(binder_stx));
    c::term_throw_error_at(t, binder_stx, msg).map(|_| unreachable!())
}

/// `DocM.exec.getNames ids`: the binder's identifiers or holes.
pub fn doc_m_exec_get_names(t: &mut TermM<'_>, ids: &Syntax) -> R<LArray<LOption<Syntax>>> {
    names! {
        IDENT_KIND = "ident";
    }
    let mut out = Vec::new();
    for x in lean_calls::init::prelude::get_args(ids).iter() {
        let k = lean_calls::init::prelude::get_kind(x.clone());
        if k == *IDENT_KIND.get() || k == *HOLE.get() {
            out.push(LOption::some(x.clone()));
        } else {
            let msg = msg::of_str("identifier or `_` expected");
            return c::term_throw_error_at(t, x, msg).map(|_| unreachable!());
        }
    }
    Ok(LArray::from_vec(out))
}

/// `stx[i]`.
pub fn arg(stx: &Syntax, i: usize) -> Syntax {
    lean_calls::init::prelude::get_arg(stx, &Nat::small(i))
}

/// `DocArg.syntax`: the syntax an argument was drawn from.
pub fn doc_arg_syntax(a: &lean_types::lean::elab::doc_string::DocArg) -> Syntax {
    use lean_types::lean::elab::doc_string::DocArgView;
    match a.view() {
        DocArgView::Ident { val } | DocArgView::Num { val } | DocArgView::Str { val } => {
            val.raw().clone()
        }
        DocArgView::_Phantom(..) => unreachable!(),
    }
}

/// `DocArg.ofSyntax stx`: the argument value's view as a `DocArg`.
pub fn doc_arg_of_syntax(
    t: &mut TermM<'_>,
    stx: TSyntax,
) -> R<lean_types::lean::elab::doc_string::DocArg> {
    use lean_types::lean::elab::doc_string::{DocArg, DocArgApi};
    match slean_parser::safe::view::arg_val_view_of(stx.raw())
        .as_ref()
        .map(|v| v.view())
    {
        Some(ArgValViewView::Name { x }) => Ok(DocArg::ident(x.clone())),
        Some(ArgValViewView::Num { lit, .. }) => Ok(DocArg::num(lit.clone())),
        Some(ArgValViewView::Str { lit, .. }) => Ok(DocArg::str(lit.clone())),
        _ => c::term_throw_error_at(t, stx.raw(), msg::of_str("Failed to parse argument value"))
            .map(|_| unreachable!()),
    }
}

/// A `Meta.Hint.Suggestion` of the string `s` (the `String` coercion: every other field its
/// default).
pub fn hint_suggestion(s: LString) -> HintSuggestion {
    HintSuggestion::mk(
        TryThisSuggestion::mk(
            SuggestionText::string(s),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
            LOption::none(),
        ),
        LOption::none(),
        LOption::none(),
        DiffGranularity::Auto,
    )
}

/// `MessageData.hint hint suggestions (ref? := ref?)` from `TermElabM`.
pub fn message_hint(
    t: &mut TermM<'_>,
    hint: MessageData,
    suggestions: Vec<HintSuggestion>,
    ref_q: Option<Syntax>,
) -> R<MessageData> {
    lean_calls::lean::meta::hint::hint(
        t.inner_mut().inner_mut(),
        hint,
        &LArray::from_vec(suggestions),
        LOption::from_option(ref_q),
        LOption::none(),
        false,
    )
}

/// `Name.toString` (escaped).
pub fn name_to_string(n: &Name) -> LString {
    lean_calls::init::data::to_string::name::to_string(n.clone(), true)
}

/// `severityHint ref`: a hint to use one of the message severities.
pub fn severity_hint(t: &mut TermM<'_>, r: Syntax) -> R<MessageData> {
    names! {
        INFORMATION = "Lean.MessageSeverity.information";
        WARNING = "Lean.MessageSeverity.warning";
        ERROR = "Lean.MessageSeverity.error";
    }
    let mut suggestions = Vec::new();
    for n in [INFORMATION.get(), WARNING.get(), ERROR.get()] {
        let n = c::term_unresolve_name_global_avoiding_locals(t, n.clone(), false)?;
        suggestions.push(hint_suggestion(name_to_string(&n)));
    }
    message_hint(
        t,
        msg::of_str("Use a message severity:"),
        suggestions,
        Some(r),
    )
}

/// `asNamed stx`: a named argument's name and value.
pub fn as_named(stx: TSyntax) -> LOption<Prod<TSyntax, TSyntax>> {
    match slean_parser::safe::view::arg_view_of(stx.raw())
        .as_ref()
        .map(|v| v.view())
    {
        Some(ArgViewView::Named { name, val, .. }) => {
            LOption::some(Prod::new(name.clone(), val.clone()))
        }
        _ => LOption::none(),
    }
}

/// `takeFlag.asFlag stx`: a flag's name and whether it is on.
pub fn take_flag_as_flag(stx: TSyntax) -> LOption<Prod<TSyntax, lean_types::Boxed<bool>>> {
    use lean_types::containers::BoxedApi;
    match slean_parser::safe::view::arg_view_of(stx.raw())
        .as_ref()
        .map(|v| v.view())
    {
        Some(ArgViewView::Flag { name, is_on, .. }) => LOption::some(Prod::new(
            name.clone(),
            lean_types::Boxed::<bool>::new(is_on),
        )),
        _ => LOption::none(),
    }
}

static SYNTAX_NODE_KIND: LeanLazy<lean_types::lean::expr::Expr> = LeanLazy::new(|| {
    use lean_types::lean::expr::{Expr, ExprApi};
    names! {
        N = "Lean.SyntaxNodeKind";
    }
    Expr::r#const(N.get().clone(), List::nil())
});

/// `.const c [0]`.
fn const_level_zero(c: &Name) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::{Expr, ExprApi};
    use lean_types::lean::level::{Level, LevelApi};
    Expr::r#const(c.clone(), List::cons(Level::zero(), List::nil()))
}

/// `oneKind kind`: the singleton list of syntax node kinds `[kind]`.
pub fn one_kind(kind: Name) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::{Expr, ExprApi};
    names! {
        CONS = "List.cons";
        NIL = "List.nil";
    }
    let nil = Expr::app(const_level_zero(NIL.get()), SYNTAX_NODE_KIND.get().clone());
    let f = Expr::app(const_level_zero(CONS.get()), SYNTAX_NODE_KIND.get().clone());
    let f = Expr::app(f, lean_calls::lean::to_expr::name_to_expr_aux(kind));
    Expr::app(f, nil)
}

/// `tSyntaxOfCat kind`: `TSyntax [kind]`.
pub fn t_syntax_of_cat(kind: Name) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::{Expr, ExprApi};
    names! {
        TSYNTAX = "Lean.TSyntax";
    }
    Expr::app(
        Expr::r#const(TSYNTAX.get().clone(), List::nil()),
        one_kind(kind),
    )
}

/// `tSyntaxArrayOfCat kind`: `TSyntaxArray [kind]`.
pub fn t_syntax_array_of_cat(kind: Name) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::{Expr, ExprApi};
    names! {
        TSYNTAX_ARRAY = "Lean.TSyntaxArray";
    }
    Expr::app(
        Expr::r#const(TSYNTAX_ARRAY.get().clone(), List::nil()),
        one_kind(kind),
    )
}

/// The state of a `SimpleScopedEnvExtension` (`ext.getState env`).
pub fn scoped_state(ext: &Obj, env: lean_types::lean::environment::LeanEnvironment) -> Obj {
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};
    let ext = ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
    let async_mode = ext.ext().to_env_extension().async_mode();
    // The `Inhabited` instance of a `NameMap`/`NameSet` state: its default, the empty tree.
    let inh = lean_types::init::prelude::Inhabited::<Obj>::from_obj(
        lean_containers::tree_map::raw::empty(),
    );
    lean_calls::lean::scoped_env_extension::get_state(&inh, ext, env, async_mode, false)
}

/// A builtin `IO.Ref` global's value.
pub fn builtin_ref_get(r: &Obj) -> Obj {
    lean_obj::monad::LeanRef::<Obj>::new(r.clone())
        .expect("a builtin IO.Ref")
        .get()
}

/// `m.get? k` on a `NameMap`.
pub fn name_map_get<'a>(map: &'a Obj, k: &Name) -> Option<&'a Obj> {
    lean_containers::tree_map::raw::get_entry(
        &|a: &Obj, b: &Obj| lean_containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b)),
        map,
        k.as_obj(),
    )
    .map(|(_, v)| v)
}

/// `n₁ ++ n₂` on names (`Name.append`).
pub fn name_append(a: &Name, b: &Name) -> Name {
    lean_calls::init::prelude::name_append(a.clone(), b.clone())
}

/// `resolveBuiltinDocName builtins x`: `x` looked up in the builtins directly, under `Lean.Doc`,
/// through the open declarations and through the current namespace and its prefixes.
pub fn resolve_builtin_doc_name(t: &mut TermM<'_>, builtins: &Obj, x: Name) -> R<LOption<Obj>> {
    use lean_types::lean::core_m::ColdApi as _;
    use lean_types::lean::data::open_decl::OpenDeclView;
    if let Some(v) = name_map_get(builtins, &x) {
        return Ok(LOption::some(v.clone()));
    }
    if let Some(v) = name_map_get(builtins, &name_append(LEAN_DOC.get(), &x)) {
        return Ok(LOption::some(v.clone()));
    }
    let open_decls = t.inner().inner().ctx().to_cold().open_decls().clone();
    for decl in open_decls.iter() {
        match decl.view() {
            OpenDeclView::Simple { ns, except: exs } => {
                if !exs.iter().any(|e| *e == x) {
                    if let Some(v) = name_map_get(builtins, &name_append(ns, &x)) {
                        return Ok(LOption::some(v.clone()));
                    }
                }
            }
            OpenDeclView::Explicit {
                id: opened_id,
                decl_name,
            } => {
                if *opened_id == x {
                    if let Some(v) = name_map_get(builtins, decl_name) {
                        return Ok(LOption::some(v.clone()));
                    }
                } else if lean_calls::lean::data::name::is_prefix_of(opened_id, &x) {
                    let candidate = lean_calls::init::meta::defs::replace_prefix(
                        x.clone(),
                        opened_id,
                        decl_name,
                    );
                    if let Some(v) = name_map_get(builtins, &candidate) {
                        return Ok(LOption::some(v.clone()));
                    }
                }
            }
            OpenDeclView::_Phantom(..) => unreachable!(),
        }
    }
    let mut ns = t.inner().inner().ctx().to_cold().curr_namespace().clone();
    while !matches!(ns.view(), NameView::Anonymous) {
        if let Some(v) = name_map_get(builtins, &name_append(&ns, &x)) {
            return Ok(LOption::some(v.clone()));
        }
        ns = lean_calls::lean::data::name::get_prefix(&ns);
    }
    Ok(LOption::none())
}

/// `mkArgVal arg`: the argument value as a term.
pub fn mk_arg_val(m: &mut DocM<'_>, arg: TSyntax) -> R<TSyntax> {
    match slean_parser::safe::view::arg_val_view_of(arg.raw())
        .as_ref()
        .map(|v| v.view())
    {
        Some(ArgValViewView::Name { x }) => Ok(x.clone()),
        Some(ArgValViewView::Num { lit, .. }) => Ok(lit.clone()),
        Some(ArgValViewView::Str { lit, .. }) => Ok(lit.clone()),
        _ => throw_error_at(
            m,
            arg.raw(),
            msg::of_str("Didn't understand as argument value"),
        ),
    }
}

/// `mkAppStx name args`: `name args...` as a term application.
pub fn mk_app_stx(m: &mut DocM<'_>, name: TSyntax, args: Obj) -> R<TSyntax> {
    names! {
        APP = "Lean.Parser.Term.app";
    }
    let args = LArray::<TSyntax>::from_obj(args);
    let mut out = Vec::with_capacity(args.len());
    for a in args.iter() {
        out.push(c::mk_arg(m, a.clone())?.raw().clone());
    }
    let null = lean_calls::init::prelude::mk_null_node(LArray::from_vec(out));
    Ok(lean_calls::init::prelude::mk_node(
        APP.get().clone(),
        LArray::from_vec(vec![name.raw().clone(), null]),
    ))
}

/// `suggestionName name`: how to name an expander in a suggestion: builtins by their last
/// component unless it is shadowed, other names unresolved against the scope.
pub fn suggestion_name(t: &mut TermM<'_>, name: Name) -> R<Name> {
    let roles = builtin_ref_get(c::BUILTIN_DOC_ROLES.get());
    let code_blocks = builtin_ref_get(c::BUILTIN_DOC_CODE_BLOCKS.get());
    let builtin =
        name_map_get(&roles, &name).is_some() || name_map_get(&code_blocks, &name).is_some();
    if builtin {
        if let NameView::Str { str: s, .. } = name.view() {
            let simple_name = Name::str(Name::anonymous(), s.clone());
            let qualified_builtin = name_append(LEAN_DOC.get(), &simple_name);
            if c::term_resolve_local_name(t, simple_name.clone())?
                .get()
                .is_some()
            {
                return Ok(qualified_builtin);
            }
            let id = lean_calls::init::meta::defs::lean_mk_ident(simple_name.clone());
            let resolved = try_catch(
                t,
                |t| c::term_resolve_global_const_no_overload(t, id.raw().clone()).map(Some),
                |_, _| Ok(None),
            )?;
            return Ok(match resolved {
                Some(resolved) if resolved == qualified_builtin => simple_name,
                Some(_) => qualified_builtin,
                None => simple_name,
            });
        }
        return Ok(name);
    }
    use slean_core::rt::CoreOps;
    let env = t.inner().inner().env();
    if lean_calls::lean::environment::contains(env, name.clone(), false) {
        c::term_unresolve_name_global_avoiding_locals(t, name, false)
    } else {
        Ok(name)
    }
}

/// `findShadowedNames nonBuiltIns builtins x`: the registered expanders `x` is a suffix of, named
/// for a suggestion, except those named `x` itself.
pub fn find_shadowed_names(
    t: &mut TermM<'_>,
    non_built_ins: Obj,
    builtins: Obj,
    x: &Name,
) -> R<LArray<Name>> {
    if matches!(x.view(), NameView::Anonymous) {
        return Ok(LArray::new());
    }
    let cmp =
        |a: &Obj, b: &Obj| lean_containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b));
    let mut candidates = lean_containers::tree_map::raw::empty();
    for map in [&non_built_ins, &builtins] {
        let names = lean_containers::tree_map::raw::foldl(map, Vec::new(), |mut acc, k, _| {
            acc.push(Name::cast_ref(k).clone());
            acc
        });
        for full_name in names {
            if lean_calls::lean::data::name::is_suffix_of(x, &full_name) {
                // `NameSet.insert`: a `TreeSet`, the unit value.
                candidates = lean_containers::tree_map::raw::insert(
                    &cmp,
                    candidates,
                    full_name.into_obj(),
                    Obj::boxed(0),
                );
            }
        }
    }
    let candidates =
        lean_containers::tree_map::raw::foldl(&candidates, Vec::new(), |mut acc, k, _| {
            acc.push(Name::cast_ref(k).clone());
            acc
        });
    let mut result = Vec::new();
    for c_name in candidates {
        let display_name = suggestion_name(t, c_name)?;
        if display_name != *x {
            result.push(display_name);
        }
    }
    Ok(LArray::from_vec(result))
}

/// `shadowedHint envEntries builtins name kind`: when `name` shadows registered elements, a hint to
/// use their full names.
pub fn shadowed_hint(
    m: &mut DocM<'_>,
    env_entries: Obj,
    builtins: Obj,
    name: TSyntax,
    kind: LString,
) -> R<MessageData> {
    let id = lean_calls::init::prelude::get_id(name.raw());
    let candidates = lift(m, |t| find_shadowed_names(t, env_entries, builtins, &id))?;
    let (name, kind) = (&name, &kind);
    if candidates.is_empty() {
        return Ok(msg::of_str(""));
    }
    let ss: Vec<Prod<LString, Prod<LOption<LString>, LOption<LString>>>> = candidates
        .iter()
        .map(|n| {
            Prod::new(
                name_to_string(n),
                Prod::new(LOption::none(), LOption::none()),
            )
        })
        .collect();
    let title = m!(
        "`",
        msg::of_syntax(name.raw()),
        "` shadows a ",
        str_msg(kind.clone()),
        ". Use the full name of the shadowed ",
        str_msg(kind.clone()),
        ":"
    );
    c::mk_suggestion(m, name.raw().clone(), title, LArray::from_vec(ss))
}

/// `throwUnknownDocElem envEntries builtins name kind`: "is not registered" when `name` resolves to
/// a constant, "Unknown" otherwise, with the shadowing hint.
pub fn throw_unknown_doc_elem<T>(
    m: &mut DocM<'_>,
    env_entries: Obj,
    builtins: Obj,
    name: TSyntax,
    kind: LString,
) -> R<T> {
    let hint = shadowed_hint(m, env_entries, builtins, name.clone(), kind.clone())?;
    let resolved = try_catch(
        m,
        |m| {
            let id = name.raw().clone();
            lift(m, |t| {
                lean_calls::lean::reserved_name_action::realize_global_const_no_overload(
                    t.inner_mut().inner_mut(),
                    id,
                )
            })
            .map(Some)
        },
        |_, _| Ok(None),
    )?;
    match resolved {
        Some(resolved) => {
            let info = c::doc_get_const_info(m, resolved)?;
            let ty = lean_calls::lean::declaration::r_type(&info);
            let msg = m!(
                "`",
                msg::of_syntax(name.raw()),
                " : ",
                msg::of_expr(&ty),
                "` is not registered as a ",
                str_msg(kind),
                hint
            );
            throw_error_at(m, name.raw(), msg)
        }
        None => {
            let msg = m!(
                "Unknown ",
                str_msg(kind),
                " `",
                msg::of_syntax(name.raw()),
                "`",
                hint
            );
            throw_error_at(m, name.raw(), msg)
        }
    }
}

/// `toMessageData (s : String)` (`stringToMessageData`).
pub fn str_msg(s: LString) -> MessageData {
    lean_calls::lean::message::string_to_message_data(s)
}

/// `refName name`: the reference name, which must be non-empty and made of reference-name
/// characters.
pub fn ref_name(m: &mut DocM<'_>, name: &TSyntax) -> R<LString> {
    let s = slean_parser::safe::doc_syntax::entries::get_verso_ref_name(name);
    if s.as_str().is_empty() {
        return throw_error_at(
            m,
            name.raw(),
            msg::of_str("A reference name may not be empty"),
        );
    }
    if let Some(ch) = s
        .as_str()
        .chars()
        .find(|ch| !lean_calls::lean::doc_string::parser::is_ref_name_char(*ch as u32))
    {
        let quoted = lean_calls::init::data::repr::char_quote(ch as u32);
        let msg = m!(
            "A reference name may not contain ",
            msg::of_format(lean_types::init::data::format::basic::Format::text(quoted))
        );
        return throw_error_at(m, name.raw(), msg);
    }
    Ok(s)
}

/// The `TSyntax` elements of a `TSyntaxArray` object.
fn stx_array(o: &Obj) -> Vec<TSyntax> {
    LArray::<TSyntax>::cast_ref(o).iter().cloned().collect()
}

/// `xs.mapM elabInline`.
fn elab_inlines(m: &mut DocM<'_>, xs: &Obj) -> R<LArray<Inl>> {
    let mut out = Vec::new();
    for x in stx_array(xs) {
        out.push(elab_inline(m, x)?);
    }
    Ok(LArray::from_vec(out))
}

/// `xs.mapM elabBlock`.
fn elab_blocks_of(m: &mut DocM<'_>, xs: &Obj) -> R<LArray<Blk>> {
    let mut out = Vec::new();
    for x in stx_array(xs) {
        out.push(elab_block(m, x)?);
    }
    Ok(LArray::from_vec(out))
}

/// `Inline.empty`, the module's shared constant.
fn inline_empty() -> Inl {
    lean_calls::lean::doc_string::types::inline_empty::<ElabInline>()
}

/// `Block.empty`, the module's shared constant.
fn block_empty() -> Blk {
    lean_calls::lean::doc_string::types::block_empty::<ElabInline, ElabBlock>()
}

/// `doc.verso.suggestions.get opts`.
fn suggestions_enabled(opts: &lean_types::lean::data::options::Options) -> bool {
    c::option_get_bool_at_doc(opts, c::SUGGESTIONS.get())
}

/// Runs the expanders of an element in order: the first that does not throw the unsupported-syntax
/// exception gives the result, with its elaboration info pushed; `None` when every one declines.
fn run_expanders(
    m: &mut DocM<'_>,
    expanders: &LArray<Prod<Name, Obj>>,
    args: Vec<Obj>,
    name: &TSyntax,
    kind: DocElabKind,
) -> R<Option<Obj>> {
    let unsupported = lean_calls::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID.get();
    let unsupported_idx = {
        use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
        unsupported.idx().clone()
    };
    for e in expanders.iter() {
        let (ex_name, ex) = (e.fst().clone(), e.snd().clone());
        let args = args.clone();
        let r = try_catch(
            m,
            |m| {
                let res = Closure::from_obj(ex)
                    .call(m, args)
                    .map_err(Exception::from_obj)?;
                let res = Prod::<Obj, Obj>::from_obj(res).fst().clone();
                push_info_leaf(
                    m,
                    Info::of_doc_elab_info(DocElabInfo::mk(
                        ElabInfo::mk(ex_name.clone(), name.raw().clone()),
                        ex_name.clone(),
                        kind,
                    )),
                );
                Ok(Some(res))
            },
            |_, e: Exception| {
                use lean_types::lean::exception::ExceptionView;
                use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
                let declined = matches!(e.view(), ExceptionView::Internal { id, .. } if *id.idx() == unsupported_idx);
                if declined { Ok(None) } else { Err(e) }
            },
        )?;
        if let Some(res) = r {
            return Ok(Some(res));
        }
    }
    Ok(None)
}

/// `elabInline stx`: the syntax of an inline element elaborated to an inline element.
pub fn elab_inline(m: &mut DocM<'_>, stx: TSyntax) -> R<Inl> {
    let info = Info::of_doc_info(DocInfo::mk(ElabInfo::mk(
        ELAB_INLINE.get().clone(),
        stx.raw().clone(),
    )));
    let r = stx.raw().clone();
    with_ref(m, &r, |m| {
        with_info_context(m, info, |m| elab_inline_core(m, &stx))
    })
}

fn elab_inline_core(m: &mut DocM<'_>, stx: &TSyntax) -> R<Inl> {
    let Some(v) = slean_parser::safe::view::inline_view_of(stx.raw()) else {
        log_error_at(
            m,
            stx.raw(),
            m!("Unsupported syntax ", msg::of_syntax(stx.raw())),
        )?;
        return Ok(inline_empty());
    };
    use slean_parser::safe::doc_syntax::entries as dsyn;
    match v.view() {
        InlineViewView::Text { view_ } => Ok(Inl::text(dsyn::get_verso_text(view_.content()))),
        InlineViewView::Emph { view_ } => Ok(Inl::emph(elab_inlines(m, view_.content())?)),
        InlineViewView::Bold { view_ } => Ok(Inl::bold(elab_inlines(m, view_.content())?)),
        InlineViewView::Link { view_ } => match view_.target().view() {
            LinkTargetViewView::Url { url, .. } => {
                let content = elab_inlines(m, view_.content())?;
                Ok(Inl::link(content, dsyn::get_verso_link_url(url)))
            }
            LinkTargetViewView::Ref { name, .. } => {
                let content = elab_inlines(m, view_.content())?;
                Ok(Inl::other(delay_link(name.clone()), content))
            }
            LinkTargetViewView::_Phantom(..) => unreachable!(),
        },
        InlineViewView::Image { view_ } => match view_.target().view() {
            LinkTargetViewView::Url { url, .. } => Ok(Inl::image(
                dsyn::get_verso_image_alt(view_.alt()),
                dsyn::get_verso_link_url(url),
            )),
            LinkTargetViewView::Ref { name, .. } => Ok(Inl::other(
                delay_image(dsyn::get_verso_image_alt(view_.alt()), name.clone()),
                LArray::new(),
            )),
            LinkTargetViewView::_Phantom(..) => unreachable!(),
        },
        InlineViewView::Footnote { view_ } => Ok(Inl::other(
            delay_footnote(view_.name().clone()),
            LArray::new(),
        )),
        InlineViewView::Linebreak { view_ } => Ok(Inl::linebreak(
            lean_calls::lean::syntax::get_atom_val(view_.newline()),
        )),
        InlineViewView::Code { view_ } => {
            let content = view_.content().clone();
            let code = dsyn::get_verso_code(view_.content());
            if suggestions_enabled(&get_options(m)) {
                if let Some((b, e)) = get_range(stx.raw()) {
                    let suggesters = lift(m, |t| c::code_suggestions_unsafe(t))?;
                    let mut suggestions: Vec<Obj> = Vec::new();
                    for suggest in suggesters.iter() {
                        let suggest = suggest.clone();
                        let content = content.clone();
                        let found = try_catch(
                            m,
                            |m| {
                                with_enable_info_tree(m, false, |m| {
                                    Closure::from_obj(suggest)
                                        .call(m, vec![content.into_obj()])
                                        .map_err(Exception::from_obj)
                                })
                                .map(Some)
                            },
                            |_, _| Ok(None),
                        )?;
                        if let Some(found) = found {
                            suggestions.extend(LArray::<Obj>::from_obj(found).iter().cloned());
                        }
                    }
                    if !suggestions.is_empty() {
                        elab_inline_code_suggestions(m, stx, &b, &e, suggestions)?;
                    }
                }
            }
            Ok(Inl::code(code))
        }
        InlineViewView::Math { view_ } => Ok(Inl::math(
            view_.mode(),
            dsyn::get_verso_code(view_.code().content()),
        )),
        InlineViewView::Role { view_ } => {
            let name = view_.name().clone();
            let expanders = {
                let name = name.clone();
                lift(m, |t| c::role_expanders_for_unsafe(t, name))?
            };
            let args = vec![view_.content().clone(), view_.args().clone()];
            if let Some(res) = run_expanders(m, &expanders, args, &name, DocElabKind::Role)? {
                return Ok(Inl::from_obj(res));
            }
            let env_entries = scoped_state(c::DOC_ROLE_EXT.get(), get_env(m));
            let builtins = builtin_ref_get(c::BUILTIN_DOC_ROLES.get());
            throw_unknown_doc_elem(m, env_entries, builtins, name, ls("role"))
        }
        InlineViewView::_Phantom(..) => unreachable!(),
    }
}

/// The suggestions of the code element `stx` (spanning `b` to `e`): a warning offering to insert
/// a role.
fn elab_inline_code_suggestions(
    m: &mut DocM<'_>,
    stx: &TSyntax,
    b: &Nat,
    e: &Nat,
    suggestions: Vec<Obj>,
) -> R<()> {
    use lean_types::lean::data::position::FileMapApi;
    use lean_types::lean::elab::doc_string::{CodeSuggestion, CodeSuggestionApi};
    let text = get_file_map(m);
    let s = extract(text.source(), b, e);
    let mut ss: Vec<Prod<LString, Prod<LOption<LString>, LOption<LString>>>> = Vec::new();
    for sugg in suggestions {
        let sugg = CodeSuggestion::from_obj(sugg);
        let role = sugg.role().clone();
        let name = lift(m, |t| suggestion_name(t, role))?;
        let mut fst = String::from("{");
        fst.push_str(name_to_string(&name).as_str());
        if let Some(a) = sugg.args().get() {
            fst.push(' ');
            fst.push_str(a.as_str());
        }
        fst.push('}');
        fst.push_str(s.as_str());
        let more = LOption::from_option(sugg.more_info().get().map(|i| elab_inline_with_space(i)));
        ss.push(Prod::new(ls(&fst), Prod::new(LOption::none(), more)));
    }
    qsort(&mut ss, &mut |x, y| x.fst().as_str() < y.fst().as_str());
    let lit_name = lift(m, |t| suggestion_name(t, LEAN_DOC_LIT.get().clone()))?;
    let lit = format!("{{{}}}{}", name_to_string(&lit_name).as_str(), s.as_str());
    ss.push(Prod::new(
        ls(&lit),
        Prod::new(
            LOption::some(ls("Use the `lit` role:\n")),
            LOption::some(ls(
                "\nto mark the code as literal text and disable suggestions",
            )),
        ),
    ));
    let hint = c::mk_suggestion(
        m,
        stx.raw().clone(),
        msg::of_str("Insert a role to document it:"),
        LArray::from_vec(ss),
    )?;
    log_warning(m, m!("Code element could be more specific.", hint))
}

/// `elabInline.withSpace s`: `s` with a leading space.
pub fn elab_inline_with_space(s: &LString) -> LString {
    if s.as_str().starts_with(' ') {
        s.clone()
    } else {
        ls(&format!(" {}", s.as_str()))
    }
}

/// `elabBlock.withSpace s`: `s` with a trailing space.
pub fn elab_block_with_space(s: LString) -> LString {
    if s.as_str().ends_with(' ') {
        s
    } else {
        ls(&format!("{} ", s.as_str()))
    }
}

/// `MarkdownM.run' (ToMarkdown.toMarkdown (Inline.concat title))` at `DocM`: the title rendered
/// as Markdown.
fn markdown_title(m: &mut DocM<'_>, title: &LArray<Inl>) -> R<LString> {
    use lean_calls::lean::doc_string::markdown as md;
    let inst = md::inst_to_markdown_inline_of_markdown_inline(
        md::INST_MARKDOWN_INLINE_ELAB_INLINE.get().clone(),
    );
    let act = Closure::from_obj(inst.into_obj()).apply1(Inl::concat(title.clone()).into_obj());
    lift(m, |t| md::run_prime(t.inner_mut().inner_mut(), act))
}

/// `withInfoContext (mkInfo := pure <| .ofDocInfo {elaborator := `no_elab, stx}) <| xs.mapM
/// elabInline`.
fn elab_title(m: &mut DocM<'_>, stx: &Syntax, xs: &Obj) -> R<LArray<Inl>> {
    let info = Info::of_doc_info(DocInfo::mk(ElabInfo::mk(
        NO_ELAB.get().clone(),
        stx.clone(),
    )));
    with_info_context(m, info, |m| elab_inlines(m, xs))
}

/// `elabBlock stx`: the syntax of a block element elaborated to a block element.
pub fn elab_block(m: &mut DocM<'_>, stx: TSyntax) -> R<Blk> {
    let info = Info::of_doc_info(DocInfo::mk(ElabInfo::mk(
        ELAB_BLOCK.get().clone(),
        stx.raw().clone(),
    )));
    let r = stx.raw().clone();
    with_ref(m, &r, |m| {
        with_info_context(m, info, |m| elab_block_core(m, &stx))
    })
}

fn elab_block_core(m: &mut DocM<'_>, stx: &TSyntax) -> R<Blk> {
    use lean_types::lean::doc_string::view::{BlockViewView, DescItemViewApi as _};
    use slean_parser::safe::doc_syntax::entries as dsyn;
    let Some(v) = slean_parser::safe::view::block_view_of(stx.raw()) else {
        log_error_at(
            m,
            stx.raw(),
            m!("Unsupported syntax: ", msg::of_syntax(stx.raw())),
        )?;
        return Ok(block_empty());
    };
    match v.view() {
        BlockViewView::Para { view_ } => Ok(Blk::para(elab_inlines(m, view_.content())?)),
        BlockViewView::Blockquote { view_ } => {
            Ok(Blk::blockquote(elab_blocks_of(m, view_.content())?))
        }
        BlockViewView::Ul { view_ } => {
            let mut items = Vec::new();
            for item in view_.items().iter() {
                items.push(ListItem::mk(elab_blocks_of(m, item.contents())?));
            }
            Ok(Blk::ul(LArray::from_vec(items)))
        }
        BlockViewView::Ol { view_ } => {
            let mut items = Vec::new();
            for item in view_.items().iter() {
                items.push(ListItem::mk(elab_blocks_of(m, item.contents())?));
            }
            Ok(Blk::ol(
                lean_obj::Int::of_nat(view_.start()),
                LArray::from_vec(items),
            ))
        }
        BlockViewView::Dl { view_ } => {
            let mut items = Vec::new();
            for item in view_.items().iter() {
                let r = item.stx().raw().clone();
                items.push(with_ref(m, &r, |m| {
                    let term = elab_inlines(m, item.term())?;
                    let desc = elab_blocks_of(m, item.desc())?;
                    Ok(DescItem::mk(term, desc))
                })?);
            }
            Ok(Blk::dl(LArray::from_vec(items)))
        }
        BlockViewView::FootnoteRef { view_ } => {
            let ref_str = ref_name(m, view_.name())?;
            if map_get(get_internal(m).footnotes(), &ref_str).is_some() {
                return throw_error_at(
                    m,
                    view_.name().raw(),
                    str_msg(ls("Reference already found")),
                );
            }
            let content = elab_inlines(m, view_.content())?;
            let location = view_.name().raw().clone();
            modify_internal(m, |st| {
                let f = map_insert(
                    st.footnotes().clone(),
                    ref_str,
                    Ref::mk(Inl::concat(content), location, false),
                );
                st.with_footnotes(f)
            });
            Ok(block_empty())
        }
        BlockViewView::LinkRef { view_ } => {
            let ref_str = ref_name(m, view_.name())?;
            if map_get(get_internal(m).urls(), &ref_str).is_some() {
                return throw_error_at(
                    m,
                    view_.name().raw(),
                    str_msg(ls("Reference already found")),
                );
            }
            let url = dsyn::get_verso_link_ref_url(view_.url());
            let location = view_.name().raw().clone();
            modify_internal(m, |st| {
                let u = map_insert(st.urls().clone(), ref_str, Ref::mk(url, location, false));
                st.with_urls(u)
            });
            Ok(block_empty())
        }
        BlockViewView::Directive { view_ } => {
            let name = view_.name().clone();
            let expanders = {
                let name = name.clone();
                lift(m, |t| c::directive_expanders_for_unsafe(t, name))?
            };
            let args = vec![view_.content().clone(), view_.args().clone()];
            if let Some(res) = run_expanders(m, &expanders, args, &name, DocElabKind::Directive)? {
                return Ok(Blk::from_obj(res));
            }
            let env_entries = scoped_state(c::DOC_DIRECTIVE_EXT.get(), get_env(m));
            let builtins = builtin_ref_get(c::BUILTIN_DOC_DIRECTIVES.get());
            throw_unknown_doc_elem(m, env_entries, builtins, name, ls("directive"))
        }
        BlockViewView::Codeblock { view_ } => match view_.name_q().get() {
            None => {
                let opener = view_.open_fence().clone();
                let content = view_.content().clone();
                if suggestions_enabled(&get_options(m)) {
                    if let Some((b, e)) = get_range(opener.raw()) {
                        let suggesters = lift(m, |t| c::code_block_suggestions_unsafe(t))?;
                        let mut suggestions: Vec<Obj> = Vec::new();
                        for suggest in suggesters.iter() {
                            let suggest = suggest.clone();
                            let content = content.clone();
                            let found = try_catch(
                                m,
                                |m| {
                                    with_enable_info_tree(m, false, |m| {
                                        Closure::from_obj(suggest)
                                            .call(m, vec![content.into_obj()])
                                            .map_err(Exception::from_obj)
                                    })
                                    .map(Some)
                                },
                                |_, _| Ok(None),
                            )?;
                            if let Some(found) = found {
                                suggestions.extend(LArray::<Obj>::from_obj(found).iter().cloned());
                            }
                        }
                        if !suggestions.is_empty() {
                            elab_block_code_suggestions(m, &opener, &b, &e, suggestions)?;
                        }
                    }
                }
                Ok(Blk::code(dsyn::get_verso_code_block(&content)))
            }
            Some(name) => {
                let name = name.clone();
                let expanders = {
                    let name = name.clone();
                    lift(m, |t| c::code_block_expanders_for_unsafe(t, name))?
                };
                let args = vec![view_.content().clone().into_obj(), view_.args().clone()];
                if let Some(res) =
                    run_expanders(m, &expanders, args, &name, DocElabKind::CodeBlock)?
                {
                    return Ok(Blk::from_obj(res));
                }
                let env_entries = scoped_state(c::DOC_CODE_BLOCK_EXT.get(), get_env(m));
                let builtins = builtin_ref_get(c::BUILTIN_DOC_CODE_BLOCKS.get());
                throw_unknown_doc_elem(m, env_entries, builtins, name, ls("code block"))
            }
        },
        BlockViewView::Command { view_ } => {
            let name = view_.name().clone();
            let expanders = {
                let name = name.clone();
                lift(m, |t| c::command_expanders_for_unsafe(t, name))?
            };
            let args = vec![view_.args().clone()];
            if let Some(res) = run_expanders(m, &expanders, args, &name, DocElabKind::Command)? {
                return Ok(Blk::from_obj(res));
            }
            let env_entries = scoped_state(c::DOC_COMMAND_EXT.get(), get_env(m));
            let builtins = builtin_ref_get(c::BUILTIN_DOC_COMMANDS.get());
            throw_unknown_doc_elem(m, env_entries, builtins, name, ls("document command"))
        }
        BlockViewView::Metadata { .. } => {
            let h = if get_range(stx.raw()).is_some() {
                let r = stx.raw().clone();
                lift(m, |t| {
                    message_hint(
                        t,
                        str_msg(ls("Remove it")),
                        vec![hint_suggestion(ls(""))],
                        Some(r),
                    )
                })?
            } else {
                str_msg(ls(""))
            };
            log_error(m, m!("Part metadata is not supported in docstrings.", h))?;
            Ok(block_empty())
        }
        BlockViewView::Header { .. } => throw_error_at(
            m,
            stx.raw(),
            m!("Unsupported syntax: ", msg::of_syntax(stx.raw())),
        ),
        BlockViewView::_Phantom(..) => unreachable!(),
    }
}

/// The suggestions of the anonymous code block opened by `opener` (spanning `b` to `e`): a warning
/// offering to name its kind.
fn elab_block_code_suggestions(
    m: &mut DocM<'_>,
    opener: &TSyntax,
    b: &Nat,
    e: &Nat,
    suggestions: Vec<Obj>,
) -> R<()> {
    use lean_types::lean::data::position::FileMapApi;
    use lean_types::lean::elab::doc_string::{CodeBlockSuggestion, CodeBlockSuggestionApi};
    let text = get_file_map(m);
    let s = extract(text.source(), b, e);
    let mut ss: Vec<Prod<LString, Prod<LOption<LString>, LOption<LString>>>> = Vec::new();
    for sugg in suggestions {
        let sugg = CodeBlockSuggestion::from_obj(sugg);
        let name = sugg.name().clone();
        let name = lift(m, |t| suggestion_name(t, name))?;
        let mut fst = String::from(s.as_str());
        fst.push_str(name_to_string(&name).as_str());
        if let Some(a) = sugg.args().get() {
            fst.push(' ');
            fst.push_str(a.as_str());
        }
        let more = LOption::from_option(
            sugg.more_info()
                .get()
                .map(|i| elab_block_with_space(i.clone())),
        );
        ss.push(Prod::new(ls(&fst), Prod::new(more, LOption::none())));
    }
    qsort(&mut ss, &mut |x, y| x.fst().as_str() < y.fst().as_str());
    let hint = c::mk_suggestion(
        m,
        opener.raw().clone(),
        msg::of_str("Insert a specific kind of code block:"),
        LArray::from_vec(ss),
    )?;
    log_warning(m, m!("Code block could be more specific.", hint))
}

/// `takeFirst? xs`: the first element and the rest.
pub fn take_first_q(xs: &[TSyntax]) -> Option<(TSyntax, Vec<TSyntax>)> {
    xs.split_first().map(|(x, rest)| (x.clone(), rest.to_vec()))
}

/// `elabBlocks' level`: the blocks before the first header of `level` or shallower, then the
/// parts of the headers of exactly `level`, consuming the blocks they cover.
pub fn elab_blocks_prime(
    m: &mut DocM<'_>,
    level: usize,
    blocks: &mut Vec<TSyntax>,
) -> R<(Vec<Blk>, Vec<Prt>)> {
    use lean_types::lean::doc_string::view::BlockViewView;
    let mut pre = Vec::new();
    let mut sub = Vec::new();
    loop {
        let Some((x, xs)) = take_first_q(blocks) else {
            break;
        };
        let header =
            slean_parser::safe::view::block_view_of(x.raw()).and_then(|v| match v.view() {
                BlockViewView::Header { view_ } => {
                    Some((view_.level().clone(), view_.content().clone()))
                }
                _ => None,
            });
        if let Some((n, header_name)) = header {
            let lvl = Nat::small(level);
            if n < lvl {
                return Ok((pre, sub));
            } else if n == lvl {
                *blocks = xs;
                let (content, sub_parts) = elab_blocks_prime(m, level + 1, blocks)?;
                let title = elab_title(m, x.raw(), &header_name)?;
                let md_title = markdown_title(m, &title)?;
                sub.push(Prt::mk(
                    title,
                    md_title,
                    LOption::none(),
                    LArray::from_vec(content),
                    LArray::from_vec(sub_parts),
                ));
            } else {
                let hashes = "#".repeat(level + 1);
                log_error_at(
                    m,
                    x.raw(),
                    m!(
                        "Expected a header no deeper than `",
                        str_msg(ls(&hashes)),
                        "`"
                    ),
                )?;
                *blocks = xs;
            }
        } else {
            *blocks = xs;
            match try_catch(
                m,
                |m| elab_block(m, x.clone()).map(Some),
                |m, e| {
                    let r = lean_calls::lean::exception::get_ref(&e);
                    log_error_at(m, &r, lean_calls::lean::exception::to_message_data(e))?;
                    Ok(None)
                },
            )? {
                Some(b) => pre.push(b),
                None => {}
            }
        }
    }
    Ok((pre, sub))
}

/// `elabModSnippet' range level blocks`: the blocks of a module docstring as a snippet, its
/// headers opening parts no deeper than one below the deepest so far.
pub fn elab_mod_snippet_prime(
    m: &mut DocM<'_>,
    range: lean_types::lean::data::declaration_range::DeclarationRange,
    level: Nat,
    blocks: &Obj,
) -> R<Snippet> {
    let blocks = LArray::<TSyntax>::cast_ref(blocks);
    use lean_calls::lean::doc_string::extension as ext;
    use lean_types::lean::doc_string::view::BlockViewView;
    let mut snippet = Snippet::mk(LArray::new(), LArray::new(), range);
    let mut max_level = level;
    for b in blocks.iter() {
        let header =
            slean_parser::safe::view::block_view_of(b.raw()).and_then(|v| match v.view() {
                BlockViewView::Header { view_ } => {
                    Some((view_.level().clone(), view_.content().clone()))
                }
                _ => None,
            });
        if let Some((n, content)) = header {
            if n > max_level {
                let max = max_level.to_small().unwrap_or(usize::MAX);
                let got = n.to_small().unwrap_or(usize::MAX);
                let msg = m!(
                    "Incorrect header nesting: expected at most `",
                    str_msg(ls(&"#".repeat(max + 1))),
                    "` but got `",
                    str_msg(ls(&"#".repeat(got + 1))),
                    "`"
                );
                log_error_at(m, b.raw(), msg)?;
            } else {
                max_level = nat_succ(&n);
                let title = elab_title(m, b.raw(), &content)?;
                let Some(header_range) = c::doc_get_declaration_range_q(m, b.raw())?.get().cloned()
                else {
                    return throw_error_at(
                        m,
                        b.raw(),
                        str_msg(ls("Can't find header source position")),
                    );
                };
                let md_title = markdown_title(m, &title)?;
                snippet = ext::snippet_add_part(
                    snippet,
                    n,
                    header_range,
                    Prt::mk(
                        title,
                        md_title,
                        LOption::none(),
                        LArray::new(),
                        LArray::new(),
                    ),
                );
            }
        } else {
            let blk = elab_block(m, b.clone())?;
            snippet = ext::add_block(snippet, blk);
        }
    }
    Ok(snippet)
}

/// `fixupInline inl`: delayed links, images and footnotes resolved against the docstring's
/// references, which are marked seen.
pub fn fixup_inline(m: &mut DocM<'_>, inl: Inl) -> R<Inl> {
    use lean_types::lean::elab::doc_string::{ElabFootnote, ElabImage, ElabLink};
    use lean_types::lean::elab::doc_string::{ElabFootnoteApi, ElabImageApi, ElabLinkApi};
    match inl.view() {
        InlineView::Concat { content } => Ok(Inl::concat(fixup_inlines(m, content)?)),
        InlineView::Emph { content } => Ok(Inl::emph(fixup_inlines(m, content)?)),
        InlineView::Bold { content } => Ok(Inl::bold(fixup_inlines(m, content)?)),
        InlineView::Link { content, url } => {
            let url = url.clone();
            Ok(Inl::link(fixup_inlines(m, content)?, url))
        }
        InlineView::Footnote { name, content } => {
            let name = name.clone();
            Ok(Inl::footnote(name, fixup_inlines(m, content)?))
        }
        InlineView::Other {
            container: i,
            content: xs,
        } => {
            let (i, xs) = (i.clone(), xs.clone());
            let Some(val) = fixup_inline_get_custom(&i) else {
                return Ok(Inl::other(i, fixup_inlines(m, &xs)?));
            };
            let link_t = c::INST_TYPE_NAME_ELAB_LINK.get().data().clone();
            let image_t = c::INST_TYPE_NAME_ELAB_IMAGE.get().data().clone();
            let foot_t = c::INST_TYPE_NAME_ELAB_FOOTNOTE.get().data().clone();
            if let Some(v) = dynamic_get(&val, &link_t) {
                let name = ElabLink::cast_ref(v).name().clone();
                let name_str = ref_name(m, &name)?;
                if let Some(r) = map_get(get_internal(m).urls(), &name_str).cloned() {
                    let url = r.content().clone();
                    if !r.seen() {
                        modify_internal(m, |st| {
                            let u = map_insert(st.urls().clone(), name_str, r.with_seen(true));
                            st.with_urls(u)
                        });
                    }
                    return Ok(Inl::link(fixup_inlines(m, &xs)?, url));
                }
                log_error_at(
                    m,
                    name.raw(),
                    msg::of_text_string(ls("Reference not found")),
                )?;
                return Ok(Inl::concat(fixup_inlines(m, &xs)?));
            }
            if let Some(v) = dynamic_get(&val, &image_t) {
                let (alt, name) = {
                    let im = ElabImage::cast_ref(v);
                    (im.alt().clone(), im.name().clone())
                };
                let name_str = ref_name(m, &name)?;
                if let Some(r) = map_get(get_internal(m).urls(), &name_str).cloned() {
                    let url = r.content().clone();
                    if !r.seen() {
                        modify_internal(m, |st| {
                            let u = map_insert(st.urls().clone(), name_str, r.with_seen(true));
                            st.with_urls(u)
                        });
                    }
                    return Ok(Inl::image(alt, url));
                }
                log_error_at(
                    m,
                    name.raw(),
                    msg::of_text_string(ls("Reference not found")),
                )?;
                return Ok(inline_empty());
            }
            if let Some(v) = dynamic_get(&val, &foot_t) {
                let name = ElabFootnote::cast_ref(v).name().clone();
                let name_str = ref_name(m, &name)?;
                if let Some(r) = map_get(get_internal(m).footnotes(), &name_str).cloned() {
                    let content = r.content().clone();
                    if !r.seen() {
                        let key = name_str.clone();
                        modify_internal(m, |st| {
                            let f = map_insert(st.footnotes().clone(), key, r.with_seen(true));
                            st.with_footnotes(f)
                        });
                    }
                    let content = fixup_inline(m, content)?;
                    return Ok(Inl::footnote(name_str, LArray::from_vec(vec![content])));
                }
                log_error_at(m, name.raw(), msg::of_text_string(ls("Footnote not found")))?;
                return Ok(inline_empty());
            }
            Ok(Inl::other(i, fixup_inlines(m, &xs)?))
        }
        _ => Ok(inl),
    }
}

/// `fixupInline.getCustom i`: a custom element's value.
pub fn fixup_inline_get_custom(i: &ElabInline) -> Option<Obj> {
    match i.view() {
        ElabInlineView::Custom { val } => Some(val.clone()),
        _ => None,
    }
}

fn fixup_inlines(m: &mut DocM<'_>, xs: &LArray<Inl>) -> R<LArray<Inl>> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs.iter() {
        out.push(fixup_inline(m, x.clone())?);
    }
    Ok(LArray::from_vec(out))
}

fn fixup_blocks_of(m: &mut DocM<'_>, xs: &LArray<Blk>) -> R<LArray<Blk>> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs.iter() {
        out.push(fixup_block(m, x.clone())?);
    }
    Ok(LArray::from_vec(out))
}

/// `fixupBlock b`: `fixupInline` throughout the block.
pub fn fixup_block(m: &mut DocM<'_>, b: Blk) -> R<Blk> {
    match b.view() {
        BlockView::Para { contents } => Ok(Blk::para(fixup_inlines(m, contents)?)),
        BlockView::Concat { content } => Ok(Blk::concat(fixup_blocks_of(m, content)?)),
        BlockView::Blockquote { items } => Ok(Blk::blockquote(fixup_blocks_of(m, items)?)),
        BlockView::Dl { items } => {
            let mut out = Vec::new();
            for item in items.iter() {
                let term = fixup_inlines(m, item.term())?;
                let desc = fixup_blocks_of(m, item.desc())?;
                out.push(DescItem::mk(term, desc));
            }
            Ok(Blk::dl(LArray::from_vec(out)))
        }
        BlockView::Ul { items } => {
            let mut out = Vec::new();
            for item in items.iter() {
                out.push(ListItem::mk(fixup_blocks_of(m, item.contents())?));
            }
            Ok(Blk::ul(LArray::from_vec(out)))
        }
        BlockView::Ol { start, items } => {
            let start = start.clone();
            let mut out = Vec::new();
            for item in items.iter() {
                out.push(ListItem::mk(fixup_blocks_of(m, item.contents())?));
            }
            Ok(Blk::ol(start, LArray::from_vec(out)))
        }
        BlockView::Other { container, content } => {
            let container = container.clone();
            Ok(Blk::other(container, fixup_blocks_of(m, content)?))
        }
        _ => Ok(b),
    }
}

/// `fixupPart p`: `fixupInline`/`fixupBlock` throughout the part.
pub fn fixup_part(m: &mut DocM<'_>, p: Prt) -> R<Prt> {
    let title = fixup_inlines(m, p.title())?;
    let content = fixup_blocks_of(m, p.content())?;
    let mut sub_parts = Vec::new();
    for s in p.sub_parts().iter() {
        sub_parts.push(fixup_part(m, s.clone())?);
    }
    Ok(p.with_title(title)
        .with_content(content)
        .with_sub_parts(LArray::from_vec(sub_parts)))
}

/// `fixupBlocks (bs, ps)`.
pub fn fixup_blocks(
    m: &mut DocM<'_>,
    bs: Vec<Blk>,
    ps: Vec<Prt>,
) -> R<Prod<LArray<Blk>, LArray<Prt>>> {
    let mut bs2 = Vec::with_capacity(bs.len());
    for b in bs {
        bs2.push(fixup_block(m, b)?);
    }
    let mut ps2 = Vec::with_capacity(ps.len());
    for p in ps {
        ps2.push(fixup_part(m, p)?);
    }
    Ok(Prod::new(LArray::from_vec(bs2), LArray::from_vec(ps2)))
}

/// `fixupSnippet snippet`.
pub fn fixup_snippet(m: &mut DocM<'_>, snippet: Snippet) -> R<Snippet> {
    let text = fixup_blocks_of(m, snippet.text())?;
    let mut sections = Vec::with_capacity(snippet.sections().len());
    for s in snippet.sections().iter() {
        let p = fixup_part(m, s.snd().snd().clone())?;
        sections.push(Prod::new(
            s.fst().clone(),
            Prod::new(s.snd().fst().clone(), p),
        ));
    }
    Ok(snippet
        .with_text(text)
        .with_sections(LArray::from_vec(sections)))
}

/// `warnUnusedRefs`: a warning at each URL and footnote reference no element used.
pub fn warn_unused_refs(m: &mut DocM<'_>) -> R<()> {
    for (_, r) in map_entries(get_internal(m).urls()) {
        if !r.seen() {
            log_warning_at(m, r.location(), msg::of_text_string(ls("Unused URL")))?;
        }
    }
    for (_, r) in map_entries(get_internal(m).footnotes()) {
        if !r.seen() {
            log_warning_at(m, r.location(), msg::of_text_string(ls("Unused footnote")))?;
        }
    }
    Ok(())
}

/// `withoutExporting x` at `DocM`: `x` with the environment's exporting flag off (module files
/// only), restored after.
pub fn without_exporting<T>(m: &mut DocM<'_>, x: impl FnOnce(&mut DocM<'_>) -> R<T>) -> R<T> {
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    use slean_core::rt::CoreOps;
    let env = get_env(m);
    let old = env.is_exporting();
    if !lean_calls::lean::environment::header(&env).is_module() || !old {
        return x(m);
    }
    let core = term(m).inner_mut().inner_mut();
    core.modify_env(|e| lean_calls::lean::environment::set_exporting(e, false));
    let r = x(m);
    let core = term(m).inner_mut().inner_mut();
    core.modify_env(|e| lean_calls::lean::environment::set_exporting(e, old));
    r
}

/// `elabBlocks blocks`: the docstring's blocks elaborated, references resolved, unused references
/// warned about.
pub fn elab_blocks(m: &mut DocM<'_>, blocks: Obj) -> R<Prod<LArray<Blk>, LArray<Prt>>> {
    without_exporting(m, |m| {
        let mut st: Vec<TSyntax> = stx_array(&blocks);
        let (bs, ps) = elab_blocks_prime(m, 0, &mut st)?;
        let res = fixup_blocks(m, bs, ps)?;
        warn_unused_refs(m)?;
        Ok(res)
    })
}

/// `elabModSnippet range blocks nestingLevel`.
pub fn elab_mod_snippet(
    m: &mut DocM<'_>,
    range: lean_types::lean::data::declaration_range::DeclarationRange,
    blocks: &Obj,
    nesting_level: Nat,
) -> R<Snippet> {
    let s = elab_mod_snippet_prime(m, range, nesting_level, blocks)?;
    let s = fixup_snippet(m, s)?;
    warn_unused_refs(m)?;
    Ok(s)
}

/// `docElementMessage.isBuiltin extension`.
pub fn doc_element_message_is_builtin(extension: &Name) -> bool {
    let refs = [
        c::BUILTIN_DOC_ROLES.get(),
        c::BUILTIN_DOC_CODE_BLOCKS.get(),
        c::BUILTIN_DOC_DIRECTIVES.get(),
        c::BUILTIN_DOC_COMMANDS.get(),
    ];
    let maps: Vec<Obj> = refs.iter().map(|r| builtin_ref_get(r)).collect();
    maps.iter().any(|mp| name_map_get(mp, extension).is_some())
}

/// `docElementMessage extension`: a builtin element by its last component, others by name.
pub fn doc_element_message(extension: Name) -> MessageData {
    if doc_element_message_is_builtin(&extension) {
        if let NameView::Str { str: s, .. } = extension.view() {
            return msg::of_text_string(s.clone());
        }
    }
    lean_calls::lean::message::of_const_name(extension, false)
}

/// `registerDocMVar extension e ref location`: an error-info anchor for the metavariables of `e`,
/// naming the docstring element and the location.
pub fn register_doc_m_var(
    t: &mut TermM<'_>,
    extension: Name,
    e: lean_types::lean::expr::Expr,
    r: Syntax,
    location: MessageData,
) -> R<()> {
    use lean_types::lean::expr::ExprView;
    if get_mvars(t, e.clone())?.is_empty() {
        return Ok(());
    }
    let element_msg = doc_element_message(extension);
    let anchor = lean_calls::lean::meta::basic::mk_fresh_expr_m_var(
        t.inner_mut(),
        LOption::none(),
        0,
        Name::anonymous(),
    )?;
    let ExprView::Mvar { mvar_id } = anchor.view() else {
        unreachable!("mkFreshExprMVar makes a metavariable");
    };
    let mvar_id = mvar_id.clone();
    c::term_mvar_id_assign(t, mvar_id.clone(), e.clone())?;
    let msg = m!(
        "unresolved metavariable in `",
        element_msg,
        "` (",
        location,
        "):",
        msg::indent_expr(&e)
    );
    lean_calls::lean::elab::term::term_elab_m::register_m_var_error_custom_info(t, mvar_id, r, msg)
        .map(drop)
}

/// `n + 1`.
pub fn nat_succ(n: &Nat) -> Nat {
    match n.to_small() {
        Some(k) if k < usize::MAX => Nat::small(k + 1),
        _ => slean_rt_std::nat::big_succ(n),
    }
}

/// `fixupBlocks`'s entry: the pair of blocks and parts.
pub fn fixup_blocks_entry(
    m: &mut DocM<'_>,
    bs: Prod<LArray<Blk>, LArray<Prt>>,
) -> R<Prod<LArray<Blk>, LArray<Prt>>> {
    let blocks = bs.fst().iter().cloned().collect();
    let parts = bs.snd().iter().cloned().collect();
    fixup_blocks(m, blocks, parts)
}

/// `throwUnknownDocElem`'s entry (its result type erased).
pub fn throw_unknown_doc_elem_entry(
    m: &mut DocM<'_>,
    env_entries: Obj,
    builtins: Obj,
    name: TSyntax,
    kind: LString,
) -> R<Obj> {
    throw_unknown_doc_elem(m, env_entries, builtins, name, kind)
}
