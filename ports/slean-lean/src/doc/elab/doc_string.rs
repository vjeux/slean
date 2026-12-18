//! Port of Lean v4.36.0's `src/Lean/Elab/DocString.lean` (Copyright Lean FRO, LLC; Apache 2.0) on
//! the safe API: the docstring elaboration monad `DocM`, its lift from `TermElabM`, and the
//! elaborators of Verso inline and block elements, references and module-doc snippets.
//!
//! `DocM := ReaderT Context (StateRefT InternalState (StateRefT State TermElabM))` is lean-types'
//! `DocM` handle. Its `MonadLift TermElabM DocM` instance runs every lifted `TermElabM` action with
//! the docstring state's options and open declarations (Core context) and local context and
//! instances (Meta context): [`lift`]. Lean's generic helpers at `DocM` (logging, errors) are the
//! module's own specializations' ports, so they keep the instance
//! path the compiled code takes.

use crate::core::rt::message as msg;
use crate::m;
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

/// The `IO` layer at the bottom of the handle (for running another monad from `DocM`).
pub fn io<'b, 'a>(m: &'b mut DocM<'a>) -> lean_obj::monad::Io<'b> {
    use lean_obj::monad::MonadHandle;
    term(m).inner_mut().inner_mut().inner_mut().reborrow()
}

/// `setEnv env` (`MetaM`'s `modifyEnv`, lifted: the Core and Meta caches reset).
pub fn set_env(m: &mut DocM<'_>, env: lean_types::lean::environment::LeanEnvironment) {
    crate::meta::imports::meta_modify_env(term(m).inner_mut(), |_| env);
}

/// `pushInfoTree t` (the info state lives in Core's state, which the lifts share).
pub fn push_info_tree(m: &mut DocM<'_>, t: lean_types::lean::elab::info_tree::types::InfoTree) {
    crate::elab::info_tree::main::push_info_tree(term(m), t)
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
    if lean_types::compat::core_ctx_is_recording_deps(core(m).ctx()) {
        let ctx = crate::core::rt::compat::core_ctx_set_options(core(m).ctx().clone(), opts);
        return crate::core::rt::compat::core_ctx_checked_options(&ctx);
    }
    opts
}

/// `getOptions` at `TermElabM` (`checkedOptions` of the Core context).
pub fn term_get_options(t: &TermM<'_>) -> lean_types::lean::data::options::Options {
    crate::core::rt::compat::core_ctx_checked_options(t.inner().inner().ctx())
}

/// `withRef ref x` at `DocM`: the Core context's reference replaced (`replaceRef`).
pub fn with_ref<T>(m: &mut DocM<'_>, r: &Syntax, f: impl FnOnce(&mut DocM<'_>) -> T) -> T {
    let old = core(m).ctx();
    let r = slean_init::core_data::init::prelude::replace_ref(r, old.r#ref());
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
    let core_ctx = crate::core::rt::compat::core_ctx_set_options(core_ctx, st.options().clone());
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

/// The Core part of `instMonadLiftTermElabMDocM`: a `CoreM` action with the docstring state's options
/// and open declarations in the Core context. It reads no Term or Meta slot, as the compiled
/// `_redArg` callers of a port that only needs Core drop them.
pub fn lift_core<T>(
    m: &mut DocM<'_>,
    act: impl FnOnce(&mut lean_types::monad::CoreM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::core_m::ColdApi as _;
    let st = get_state(m);
    let core_ctx = core(m).ctx().clone();
    let core_ctx = crate::core::rt::compat::core_ctx_set_options(core_ctx, st.options().clone());
    let cold = core_ctx
        .to_cold()
        .clone()
        .with_open_decls(st.open_decls().clone());
    let core_ctx = core_ctx.with_to_cold(cold);
    let mut m2 = m.map_inner(|a| {
        a.map_inner(|b| {
            b.map_inner(|t| t.map_inner(|meta| meta.map_inner(|c| c.reborrow_with_ctx(&core_ctx))))
        })
    });
    act(m2
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .inner_mut())
}

/// `MessageData.hint hint suggestions (ref? := ref?)` at `CoreM`.
pub fn core_message_hint(
    c: &mut lean_types::monad::CoreM<'_>,
    hint: MessageData,
    suggestions: Vec<HintSuggestion>,
    ref_q: Option<Syntax>,
) -> R<MessageData> {
    crate::meta::hint::exports::message_data_hint(
        c,
        hint,
        &LArray::from_vec(suggestions),
        LOption::from_option(ref_q),
        LOption::none(),
        false,
    )
}

/// `instMonadLiftTermElabMDocM._private_1`: the lift's entry, `act` a `TermElabM` closure.
#[lean_obj::lean_export("Lean.Doc.instMonadLiftTermElabMDocM._private_1", erased = [0], boxed, red_arg(x1, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn inst_monad_lift_term_elab_m_doc_m_private_1(m: &mut DocM<'_>, act: Obj) -> R<Obj> {
    lift(m, |t| {
        Closure::from_obj(act)
            .call(t, Vec::new())
            .map_err(Exception::from_obj)
    })
}

// `throwError(At)` (each monad's `AddErrorMessageContext`, slean-doc's `log`) and `logAt`'s forms
// (runtime's one Rust implementation, `crate::core::rt::log`), used at `DocM` here.
pub use crate::doc::log::{
    log_error, log_error_at, log_warning, log_warning_at, throw_error, throw_error_at,
};

/// `pushInfoLeaf t` at `DocM` (the info state lives in Core's state, which the lifts share).
pub fn push_info_leaf(m: &mut DocM<'_>, t: Info) {
    crate::elab::info_tree::main::push_info_leaf(term(m), t)
}

/// `withInfoContext x (mkInfo := pure info)` at `DocM`.
pub fn with_info_context<T>(
    m: &mut DocM<'_>,
    info: Info,
    x: impl FnOnce(&mut DocM<'_>) -> R<T>,
) -> R<T> {
    use crate::elab::info_tree::main::InfoTreeM;
    if !term(m).get_info_state().enabled() {
        return x(m);
    }
    let trees_saved = crate::elab::info_tree::main::get_reset_info_trees(term(m));
    let r = x(m);
    let trees = term(m).get_info_state().trees().clone();
    let tree = lean_types::lean::elab::info_tree::types::InfoTree::node(info, trees);
    term(m).modify_info_state(|s| {
        s.with_trees(crate::data::data::persistent_array::push(trees_saved, tree))
    });
    r
}

/// `withEnableInfoTree flag x` at `DocM`.
pub fn with_enable_info_tree<T>(
    m: &mut DocM<'_>,
    flag: bool,
    x: impl FnOnce(&mut DocM<'_>) -> R<T>,
) -> R<T> {
    use crate::elab::info_tree::main::InfoTreeM;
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
    slean_rt::string::utf8_extract(s, b, e)
}

/// `stx.getRange?` (`canonicalOnly := false`): the start and end positions.
pub fn get_range(stx: &Syntax) -> Option<(Nat, Nat)> {
    use lean_types::lean::syntax::RangeApi;
    let r = crate::data::vocab::syntax::get_range_q(stx, false);
    r.get()
        .map(|r| (r.start().byte_idx().clone(), r.stop().byte_idx().clone()))
}

/// The keys of a string-keyed `Std.HashMap`: `String.hash` and string equality.
pub struct StrKey;

impl slean_rt::containers::key::KeyOps for StrKey {
    fn hash(&self, k: &Obj) -> u64 {
        slean_rt::string::hash(LString::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        LString::cast_ref(a).as_str() == LString::cast_ref(b).as_str()
    }
}

fn map_get<'a, V: Value>(
    map: &'a lean_types::lean_std::data::hash_map::basic::HashMap<LString, V>,
    k: &LString,
) -> Option<&'a V> {
    slean_rt::containers::hash_map::raw::find_entry(&StrKey, map.obj(), k.as_obj())
        .map(|(_, v)| V::cast_ref(v))
}

fn map_insert<V: Value>(
    map: lean_types::lean_std::data::hash_map::basic::HashMap<LString, V>,
    k: LString,
    v: V,
) -> lean_types::lean_std::data::hash_map::basic::HashMap<LString, V> {
    Value::from_obj(slean_rt::containers::hash_map::raw::insert(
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
    slean_rt::containers::hash_map::raw::fold(map.obj(), Vec::new(), |mut acc, k, v| {
        acc.push((LString::cast_ref(k).clone(), V::cast_ref(v).clone()));
        acc
    })
}

// ---------------------------------------------------------------------------------------------
// The module's declarations, in order.

/// `delayLink name`: `.custom (.mk (ElabLink.mk name))`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.delayLink")]
pub fn delay_link(name: TSyntax) -> ElabInline {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    use lean_types::lean::elab::doc_string::{ElabLink, ElabLinkApi};
    let inst = crate::lean_globals::lean::elab::doc_string::INST_TYPE_NAME_ELAB_LINK.get();
    ElabInline::custom(dynamic_mk(inst.data(), ElabLink::mk(name).into_obj()))
}

/// `delayImage alt name`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.delayImage")]
pub fn delay_image(alt: LString, name: TSyntax) -> ElabInline {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    use lean_types::lean::elab::doc_string::{ElabImage, ElabImageApi};
    let inst = crate::lean_globals::lean::elab::doc_string::INST_TYPE_NAME_ELAB_IMAGE.get();
    ElabInline::custom(dynamic_mk(inst.data(), ElabImage::mk(alt, name).into_obj()))
}

/// `delayFootnote name`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.delayFootnote")]
pub fn delay_footnote(name: TSyntax) -> ElabInline {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    use lean_types::lean::elab::doc_string::{ElabFootnote, ElabFootnoteApi};
    let inst = crate::lean_globals::lean::elab::doc_string::INST_TYPE_NAME_ELAB_FOOTNOTE.get();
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
#[lean_obj::lean_export("Lean.Doc.addDeferredCheck", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, x5 borrowed, x10 borrowed, void), red_arg_boxed)]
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
    crate::data::data::persistent_array::to_array(lctx.decls())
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
        crate::meta::collect_mvars::exports::get_mvars(t.inner_mut(), e)?
            .iter()
            .cloned()
            .collect(),
    )
}

/// `checkUnsolvedDocMVars initialLctx docState`: the error infos of the metavariables left in the
/// types and values of the docstring's new local declarations.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.checkUnsolvedDocMVars", boxed)]
pub fn check_unsolved_doc_m_vars(
    t: &mut TermM<'_>,
    initial_lctx: &lean_types::lean::local_context::LocalContext,
    doc_state: &State,
) -> R<()> {
    use lean_types::lean::expr::{Expr, ExprApi};
    let mut pending: Vec<lean_types::lean::expr::MVarId> = Vec::new();
    for decl in lctx_decls(doc_state.lctx()) {
        let fvar = Expr::fvar(crate::data::vocab::local_context::fvar_id(&decl));
        if !crate::data::vocab::local_context::contains_fvar(initial_lctx, &fvar) {
            let ty = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
                t,
                decl_type(&decl).clone(),
            )?);
            pending.extend(get_mvars(t, ty)?);
            if let Some(v) = crate::data::vocab::local_context::value_q(&decl, false).get() {
                let v = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
                    t,
                    v.clone(),
                )?);
                pending.extend(get_mvars(t, v)?);
            }
        }
    }
    if !pending.is_empty() {
        crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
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
    let term_st = crate::elab::term::term_elab_m::save_state(t)?;
    crate::env::core_m_ops::reset_message_log(t.inner_mut().inner_mut())?;
    let r = act(t);
    let msgs = crate::env::core_m_ops::get_message_log(t.inner_mut().inner_mut())?;
    crate::elab::term::term_elab_m::saved_state_restore(t, term_st, false)?;
    let now = crate::env::core_m_ops::get_message_log(t.inner_mut().inner_mut())?;
    crate::env::core_m_ops::set_message_log(
        t.inner_mut().inner_mut(),
        crate::data::vocab::message::message_log_append(now, msgs),
    )?;
    r
}

/// `withSaveRestoreTermState act`'s entry, `act` a `TermElabM` closure.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.withSaveRestoreTermState", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn with_save_restore_term_state_entry(t: &mut TermM<'_>, act: Obj) -> R<Obj> {
    with_save_restore_term_state(t, |t| {
        Closure::from_obj(act)
            .call(t, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `withoutModifyingEnv x` at `TermElabM`: `withEnv (← getEnv).unlockAsync x` (`setEnv` is
/// `MetaM`'s, so both sets reset the Core and Meta caches).
pub fn without_modifying_env<T>(t: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    use crate::core::rt::CoreOps;
    let env = t.inner().inner().env();
    let saved = env.clone();
    let env = crate::env::environment::unlock_async(env);
    crate::meta::imports::meta_modify_env(t.inner_mut(), |_| env);
    let r = x(t);
    crate::meta::imports::meta_modify_env(t.inner_mut(), |_| saved);
    r
}

/// `[{header := "", isPublic := true}]`: the fresh top-level scope docstring commands run in.
static TOP_SCOPES: LeanLazy<List<lean_types::lean::elab::command::scope::Scope>> =
    LeanLazy::new(|| {
        use lean_types::lean::elab::command::scope::{Scope, ScopeApi};
        List::cons(
            Scope::mk(
                ls(""),
                crate::lean_globals::lean::data::options::EMPTY
                    .get()
                    .clone(),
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
    let empty = || {
        slean_rt::containers::hash_map::raw::empty(slean_rt::containers::hash_map::DEFAULT_CAPACITY)
    };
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
#[lean_obj::lean_export("Lean.Doc.DocM.execForModule", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed, repr(x2 = u8))]
pub fn exec_for_module_entry(
    t: &mut TermM<'_>,
    act: Obj,
    mode: SuggestionMode,
) -> R<Prod<Obj, LArray<DeferredCheck>>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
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
    use crate::core::rt::CoreOps;
    use lean_types::lean::core_m::ColdApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    without_modifying_env(t, |t| {
        let env = t.inner().inner().env();
        let consts = crate::env::environment::constants(env);
        let ci = smap_find_const(consts.as_obj(), &decl_name);
        let Some(ci) = ci.get().cloned() else {
            let msg = m!(
                "Unknown constant ",
                msg::of_name(&decl_name),
                " when building docstring"
            );
            return crate::doc::log::throw_error(t, msg);
        };
        with_save_restore_term_state(t, |t| {
            let ty = crate::data::vocab::declaration::ci_type(&ci);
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
#[lean_obj::lean_export("Lean.Doc.DocM.exec", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed, repr(x4 = u8))]
pub fn exec_entry(
    t: &mut TermM<'_>,
    decl_name: Name,
    binders: Syntax,
    act: Obj,
    mode: SuggestionMode,
) -> R<Prod<Obj, LArray<DeferredCheck>>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    doc_m_exec(t, decl_name, &binders, mode, |m| {
        Closure::from_obj(act)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}

/// `DocM.exec.buildContext type binders`: the local context reset to the section variables, then
/// extended by the declaration's parameters, named after `binders` where they match.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.DocM.exec.buildContext",
    boxed
)]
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
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::expr::{Expr, ExprApi, ExprView};
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::{LocalInstance, LocalInstanceApi};
    let mut ty = r#type;
    let mut local_instances: LArray<LocalInstance> = t.inner().ctx().local_instances().clone();
    let mut lctx = t.inner().ctx().lctx().clone();
    let section_fvars: Vec<lean_types::lean::expr::FVarId> = {
        // `(← read).sectionFVars.valuesArray`, in key order.
        let vals: Vec<Expr> = slean_rt::containers::tree_map::raw::foldl(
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
        if crate::data::vocab::local_context::lctx_size(&lctx) == Nat::small(0) {
            break;
        }
        match crate::data::vocab::local_context::last_decl(&lctx)
            .get()
            .cloned()
        {
            Some(decl) => {
                let fv = crate::data::vocab::local_context::fvar_id(&decl);
                if section_fvars.iter().any(|x| *x == fv) {
                    break;
                }
                lctx = crate::data::vocab::local_context::pop(lctx);
                // `localInstances.erase decl.fvarId`: the first instance of the variable
                // (`LocalInstances.erase`, `eraseP`).
                let fve = Expr::fvar(fv);
                let mut v: Vec<LocalInstance> = local_instances.iter().cloned().collect();
                if let Some(i) = v.iter().position(|li| *li.fvar() == fve) {
                    v.remove(i);
                }
                local_instances = LArray::from_vec(v);
            }
            None => break,
        }
    }
    let mut names: Vec<LOption<Syntax>> = Vec::new();
    for b in slean_init::core_data::init::prelude::syntax_get_args(binders).iter() {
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
            crate::meta::whnf::exports::whnf_imp(t.inner_mut(), ty)
        })?;
        match ty.view() {
            ExprView::ForallE {
                binder_name: y,
                binder_type: bty,
                body,
                binder_info: bi,
            } => {
                let (y, bty, body) = (y.clone(), bty.clone(), body.clone());
                let fv = mk_fresh_fvar_id_term(t)?;
                let cls = with_lctx(t, lctx.clone(), local_instances.clone(), |t| {
                    crate::meta::basic_misc::exports::is_class_q(t.inner_mut(), bty.clone())
                })?;
                if let Some(c) = cls.get() {
                    local_instances =
                        local_instances.push(LocalInstance::mk(c.clone(), Expr::fvar(fv.clone())));
                }
                match &x {
                    Some(s) if s.get().is_some() => {
                        let x2 = s.get().unwrap().clone();
                        if slean_init::core_data::init::prelude::syntax_get_kind(x2.clone())
                            == *HOLE.get()
                        {
                            x = None;
                        } else if slean_init::core_data::init::prelude::syntax_get_id(&x2) == y {
                            lctx = crate::data::vocab::local_context::mk_local_decl(
                                lctx,
                                fv.clone(),
                                y.clone(),
                                bty.clone(),
                                lean_types::lean::expr::BinderInfo::from_repr(0),
                                lean_types::lean::local_context::LocalDeclKind::from_repr(0),
                            );
                            let fve = Expr::fvar(fv.clone());
                            let lctx2 = lctx.clone();
                            with_lctx(t, lctx.clone(), local_instances.clone(), |t| {
                                crate::elab::term::term_elab_m::add_term_info_prime(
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
                            ty = slean_leanobj::instantiate::instantiate1(&body, &fve);
                            x = None;
                            continue;
                        }
                    }
                    Some(_) => {
                        if bi == lean_types::lean::expr::BinderInfo::InstImplicit {
                            lctx = crate::data::vocab::local_context::mk_local_decl(
                                lctx,
                                fv.clone(),
                                y.clone(),
                                bty.clone(),
                                lean_types::lean::expr::BinderInfo::from_repr(0),
                                lean_types::lean::local_context::LocalDeclKind::from_repr(0),
                            );
                            ty = slean_leanobj::instantiate::instantiate1(&body, &Expr::fvar(fv));
                            x = None;
                            continue;
                        }
                    }
                    None => {}
                }
                lctx = crate::data::vocab::local_context::mk_local_decl(
                    lctx,
                    fv.clone(),
                    y,
                    bty,
                    lean_types::lean::expr::BinderInfo::from_repr(0),
                    lean_types::lean::local_context::LocalDeclKind::from_repr(0),
                );
                ty = slean_leanobj::instantiate::instantiate1(&body, &Expr::fvar(fv));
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.DocM.exec.binderNames", boxed)]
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
    let k = slean_init::core_data::init::prelude::syntax_get_kind(binder_stx.clone());
    if k == *EXPLICIT_BINDER.get()
        || k == *IMPLICIT_BINDER.get()
        || k == *STRICT_IMPLICIT_BINDER.get()
    {
        return doc_m_exec_get_names(t, &arg(binder_stx, 1));
    }
    if k == *INST_BINDER.get() {
        let x = arg(&arg(binder_stx, 1), 0);
        return Ok(LArray::from_vec(vec![
            if slean_init::core_data::init::prelude::syntax_is_missing(&x) {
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
    crate::doc::log::throw_error_at(t, binder_stx, msg)
}

/// `DocM.exec.getNames ids`: the binder's identifiers or holes.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.DocM.exec.getNames", boxed)]
pub fn doc_m_exec_get_names(t: &mut TermM<'_>, ids: &Syntax) -> R<LArray<LOption<Syntax>>> {
    names! {
        IDENT_KIND = "ident";
    }
    let mut out = Vec::new();
    for x in slean_init::core_data::init::prelude::syntax_get_args(ids).iter() {
        let k = slean_init::core_data::init::prelude::syntax_get_kind(x.clone());
        if k == *IDENT_KIND.get() || k == *HOLE.get() {
            out.push(LOption::some(x.clone()));
        } else {
            let msg = msg::of_str("identifier or `_` expected");
            return crate::doc::log::throw_error_at(t, x, msg);
        }
    }
    Ok(LArray::from_vec(out))
}

/// `stx[i]`.
pub fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i))
}

/// `DocArg.syntax`: the syntax an argument was drawn from.
#[lean_obj::lean_export("Lean.Doc.DocArg.syntax", boxed)]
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
#[lean_obj::lean_export("Lean.Doc.DocArg.ofSyntax", boxed)]
pub fn doc_arg_of_syntax(
    t: &mut TermM<'_>,
    stx: TSyntax,
) -> R<lean_types::lean::elab::doc_string::DocArg> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    use lean_types::lean::elab::doc_string::{DocArg, DocArgApi};
    match crate::parser::safe::view::arg_val_view_of(stx.raw())
        .as_ref()
        .map(|v| v.view())
    {
        Some(ArgValViewView::Name { x }) => Ok(DocArg::ident(x.clone())),
        Some(ArgValViewView::Num { lit, .. }) => Ok(DocArg::num(lit.clone())),
        Some(ArgValViewView::Str { lit, .. }) => Ok(DocArg::str(lit.clone())),
        _ => crate::doc::log::throw_error_at(
            t,
            stx.raw(),
            msg::of_str("Failed to parse argument value"),
        ),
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
    crate::meta::hint::exports::message_data_hint(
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
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
}

/// `severityHint ref`: a hint to use one of the message severities.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.severityHint", boxed)]
pub fn severity_hint(t: &mut TermM<'_>, r: Syntax) -> R<MessageData> {
    names! {
        INFORMATION = "Lean.MessageSeverity.information";
        WARNING = "Lean.MessageSeverity.warning";
        ERROR = "Lean.MessageSeverity.error";
    }
    let mut suggestions = Vec::new();
    for n in [INFORMATION.get(), WARNING.get(), ERROR.get()] {
        let n =
            crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(t, &n, false)?;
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.asNamed")]
pub fn as_named(stx: TSyntax) -> LOption<Prod<TSyntax, TSyntax>> {
    match crate::parser::safe::view::arg_view_of(stx.raw())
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.takeFlag.asFlag")]
pub fn take_flag_as_flag(stx: TSyntax) -> LOption<Prod<TSyntax, lean_types::Boxed<bool>>> {
    use lean_types::containers::BoxedApi;
    match crate::parser::safe::view::arg_view_of(stx.raw())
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.oneKind")]
pub fn one_kind(kind: Name) -> lean_types::lean::expr::Expr {
    use lean_types::lean::expr::{Expr, ExprApi};
    names! {
        CONS = "List.cons";
        NIL = "List.nil";
    }
    let nil = Expr::app(const_level_zero(NIL.get()), SYNTAX_NODE_KIND.get().clone());
    let f = Expr::app(const_level_zero(CONS.get()), SYNTAX_NODE_KIND.get().clone());
    let f = Expr::app(f, crate::data::vocab::to_expr::name_to_expr_aux(kind));
    Expr::app(f, nil)
}

/// `tSyntaxOfCat kind`: `TSyntax [kind]`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.tSyntaxOfCat")]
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.tSyntaxArrayOfCat")]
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
        slean_rt::containers::tree_map::raw::empty(),
    );
    crate::core::rt::compat::scoped_ext_get_state(&inh, ext, env, async_mode, false)
}

/// A builtin `IO.Ref` global's value.
pub fn builtin_ref_get(r: &Obj) -> Obj {
    lean_obj::monad::LeanRef::<Obj>::new(r.clone())
        .expect("a builtin IO.Ref")
        .get()
}

/// `m.get? k` on a `NameMap`.
pub fn name_map_get<'a>(map: &'a Obj, k: &Name) -> Option<&'a Obj> {
    slean_rt::containers::tree_map::raw::get_entry(
        &|a: &Obj, b: &Obj| {
            slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
        },
        map,
        k.as_obj(),
    )
    .map(|(_, v)| v)
}

/// `n₁ ++ n₂` on names (`Name.append`).
pub fn name_append(a: &Name, b: &Name) -> Name {
    slean_init::core_data::init::prelude::name_append(a.clone(), b.clone())
}

/// `nameOrBuiltinName x`: `x` when the environment has it, else `Lean.Doc ++ x` (monad-generic in
/// Lean, at `CoreM` here; nothing calls it).
pub fn name_or_builtin_name(c: &lean_types::monad::CoreM<'_>, x: &Name) -> Name {
    use crate::core::rt::core_m::CoreOps;
    if crate::env::environment::contains(c.env(), x.clone(), true) {
        x.clone()
    } else {
        slean_init::core_data::init::prelude::name_append(LEAN_DOC.get().clone(), x.clone())
    }
}

/// `resolveBuiltinDocName builtins x`: `x` looked up in the builtins directly, under `Lean.Doc`,
/// through the open declarations and through the current namespace and its prefixes.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.resolveBuiltinDocName", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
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
                } else if crate::data::data::name::is_prefix_of(opened_id, &x) {
                    let candidate = slean_init::core_data::init::meta::defs::name_replace_prefix(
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
        ns = crate::data::data::name::get_prefix(&ns);
    }
    Ok(LOption::none())
}

/// `mkArgVal arg`: the argument value as a term.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.mkArgVal", boxed)]
pub fn mk_arg_val(m: &mut DocM<'_>, arg: TSyntax) -> R<TSyntax> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    match crate::parser::safe::view::arg_val_view_of(arg.raw())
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

/// `mkArg arg`: the document argument as an argument of a term application: a positional value,
/// or `(x := v)` for a named argument or a flag (`true` and `false` quoted with the current macro
/// scope, resolved to `Bool.true` and `Bool.false`).
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.mkArg", boxed)]
pub fn mk_arg(m: &mut DocM<'_>, arg: TSyntax) -> R<TSyntax> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    use lean_types::init::prelude::{Preresolved, PreresolvedApi, SyntaxApi};
    use lean_types::lean::core_m::ColdApi;
    use lean_types::lean::doc_string::view::ArgViewView;
    names! {
        NAMED_ARGUMENT = "Lean.Parser.Term.namedArgument";
        TRUE_ID = "true";
        FALSE_ID = "false";
        BOOL_TRUE = "Bool.true";
        BOOL_FALSE = "Bool.false";
    }
    // `(Parser.Term.argument| ($x := $v))`, every token at `SourceInfo.fromRef ref`.
    let named = |m: &mut DocM<'_>, x: &TSyntax, v: Syntax| -> TSyntax {
        let r = get_ref(m);
        let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
        let atom = |s: &str| Syntax::atom(info.clone(), ls(s));
        let args = vec![atom("("), x.raw().clone(), atom(":="), v, atom(")")];
        TSyntax::mk(Syntax::node(
            info.clone(),
            NAMED_ARGUMENT.get().clone(),
            LArray::from_vec(args),
        ))
    };
    let Some(view) = crate::parser::safe::view::arg_view_of(arg.raw()) else {
        return throw_error_at(m, arg.raw(), msg::of_str("Didn't understand as argument"));
    };
    match view.view() {
        ArgViewView::Anon { val, .. } => mk_arg_val(m, val.clone()),
        ArgViewView::Flag { name, is_on, .. } => {
            let (text, id, decl) = if is_on {
                ("true", TRUE_ID.get(), BOOL_TRUE.get())
            } else {
                ("false", FALSE_ID.get(), BOOL_FALSE.get())
            };
            let core = term(m).inner().inner();
            let cold = core.ctx().to_cold();
            let (main_module, scope) =
                (cold.quot_context().clone(), cold.curr_macro_scope().clone());
            let r = get_ref(m);
            let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
            let value = Syntax::ident(
                info,
                slean_init::core_data::init::prelude::string_to_raw_substring_prime(ls(text)),
                slean_init::core_data::init::prelude::add_macro_scope(
                    main_module,
                    id.clone(),
                    scope,
                ),
                List::from_vec(vec![Preresolved::decl(decl.clone(), List::nil())]),
            );
            Ok(named(m, name, value))
        }
        ArgViewView::Named {
            parens, name, val, ..
        } => {
            if parens.get().is_none() {
                log_warning_at(m, arg.raw(), msg::of_text_string(ls("Obsolete syntax")))?;
            }
            let v = mk_arg_val(m, val.clone())?;
            Ok(named(m, name, v.raw().clone()))
        }
        ArgViewView::_Phantom(..) => unreachable!(),
    }
}

/// `mkAppStx name args`: `name args...` as a term application.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.mkAppStx", boxed)]
pub fn mk_app_stx(m: &mut DocM<'_>, name: TSyntax, args: Obj) -> R<TSyntax> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    names! {
        APP = "Lean.Parser.Term.app";
    }
    let args = LArray::<TSyntax>::from_obj(args);
    let mut out = Vec::with_capacity(args.len());
    for a in args.iter() {
        out.push(mk_arg(m, a.clone())?.raw().clone());
    }
    let null = slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(out));
    Ok(slean_init::core_data::init::prelude::mk_node(
        APP.get().clone(),
        LArray::from_vec(vec![name.raw().clone(), null]),
    ))
}

/// `suggestionName name`: how to name an expander in a suggestion: builtins by their last
/// component unless it is shadowed, other names unresolved against the scope.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.suggestionName", boxed)]
pub fn suggestion_name(t: &mut TermM<'_>, name: Name) -> R<Name> {
    let roles =
        builtin_ref_get(crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_ROLES.get());
    let code_blocks =
        builtin_ref_get(crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_CODE_BLOCKS.get());
    let builtin =
        name_map_get(&roles, &name).is_some() || name_map_get(&code_blocks, &name).is_some();
    if builtin {
        if let NameView::Str { str: s, .. } = name.view() {
            let simple_name = Name::str(Name::anonymous(), s.clone());
            let qualified_builtin = name_append(LEAN_DOC.get(), &simple_name);
            if crate::elab::term::term_elab_m::resolve_local_name(t, simple_name.clone())?
                .get()
                .is_some()
            {
                return Ok(qualified_builtin);
            }
            let id = slean_init::core_data::init::meta::defs::mk_ident(simple_name.clone());
            let resolved = try_catch(
                t,
                |t| {
                    crate::env::resolve_name::direct::resolve_global_const_no_overload(
                        t,
                        id.raw(),
                        &mut crate::elab::log::term_add_error_message_context,
                    )
                    .map(Some)
                },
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
    use crate::core::rt::CoreOps;
    let env = t.inner().inner().env();
    if crate::env::environment::contains(env, name.clone(), false) {
        crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(t, &name, false)
    } else {
        Ok(name)
    }
}

/// `findShadowedNames nonBuiltIns builtins x`: the registered expanders `x` is a suffix of, named
/// for a suggestion, except those named `x` itself.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.findShadowedNames", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn find_shadowed_names(
    t: &mut TermM<'_>,
    non_built_ins: Obj,
    builtins: Obj,
    x: &Name,
) -> R<LArray<Name>> {
    if matches!(x.view(), NameView::Anonymous) {
        return Ok(LArray::new());
    }
    let cmp = |a: &Obj, b: &Obj| {
        slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
    };
    let mut candidates = slean_rt::containers::tree_map::raw::empty();
    for map in [&non_built_ins, &builtins] {
        let names = slean_rt::containers::tree_map::raw::foldl(map, Vec::new(), |mut acc, k, _| {
            acc.push(Name::cast_ref(k).clone());
            acc
        });
        for full_name in names {
            if crate::data::data::name::is_suffix_of(x, &full_name) {
                // `NameSet.insert`: a `TreeSet`, the unit value.
                candidates = slean_rt::containers::tree_map::raw::insert(
                    &cmp,
                    candidates,
                    full_name.into_obj(),
                    Obj::boxed(0),
                );
            }
        }
    }
    let candidates =
        slean_rt::containers::tree_map::raw::foldl(&candidates, Vec::new(), |mut acc, k, _| {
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.shadowedHint", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn shadowed_hint(
    m: &mut DocM<'_>,
    env_entries: Obj,
    builtins: Obj,
    name: TSyntax,
    kind: LString,
) -> R<MessageData> {
    let id = slean_init::core_data::init::prelude::syntax_get_id(name.raw());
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
    mk_suggestion(m, name.raw().clone(), title, LArray::from_vec(ss))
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
                crate::meta::reserved_name_action::realize_global_const_no_overload(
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
            let info = crate::doc::log::get_const_info(m, &resolved)?;
            let ty = crate::data::vocab::declaration::ci_type(&info);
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
    crate::data::vocab::message_format::string_to_message_data_port(s)
}

/// `refName name`: the reference name, which must be non-empty and made of reference-name
/// characters.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.refName", boxed)]
pub fn ref_name(m: &mut DocM<'_>, name: &TSyntax) -> R<LString> {
    let s = crate::parser::safe::doc_syntax::entries::get_verso_ref_name(name);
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
        .find(|ch| !crate::parser::safe::doc::is_ref_name_char(*ch as u32))
    {
        let quoted = slean_init::core_data::init::data::repr::char_quote(ch);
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
    ::lean_obj::retype(crate::data::doc_string_types::inline_empty())
}

/// `Block.empty`, the module's shared constant.
fn block_empty() -> Blk {
    ::lean_obj::retype(crate::data::doc_string_types::block_empty())
}

/// `doc.verso.suggestions.get opts`.
fn suggestions_enabled(opts: &lean_types::lean::data::options::Options) -> bool {
    use lean_types::lean::data::options::OptionApi as _;
    let o = crate::lean_globals::lean::elab::doc_string::SUGGESTIONS.get();
    crate::data::data::options::option_get_bool(opts.clone(), o.name().clone(), o.def_value().get())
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
    let unsupported =
        crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID.get();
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
#[lean_obj::lean_export("Lean.Doc.elabInline", boxed)]
pub fn elab_inline(m: &mut DocM<'_>, stx: TSyntax) -> R<Inl> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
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
    let Some(v) = crate::parser::safe::view::inline_view_of(stx.raw()) else {
        log_error_at(
            m,
            stx.raw(),
            m!("Unsupported syntax ", msg::of_syntax(stx.raw())),
        )?;
        return Ok(inline_empty());
    };
    use crate::parser::safe::doc_syntax::entries as dsyn;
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
            crate::data::vocab::syntax::get_atom_val(view_.newline()),
        )),
        InlineViewView::Code { view_ } => {
            let content = view_.content().clone();
            let code = dsyn::get_verso_code(view_.content());
            if suggestions_enabled(&get_options(m)) {
                if let Some((b, e)) = get_range(stx.raw()) {
                    let suggesters = lift(m, |t| code_suggestions_unsafe(t))?;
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
                lift(m, |t| role_expanders_for_unsafe(t, name))?
            };
            let args = vec![view_.content().clone(), view_.args().clone()];
            if let Some(res) = run_expanders(m, &expanders, args, &name, DocElabKind::Role)? {
                return Ok(Inl::from_obj(res));
            }
            let env_entries = scoped_state(
                crate::lean_globals::lean::elab::doc_string::DOC_ROLE_EXT.get(),
                get_env(m),
            );
            let builtins = builtin_ref_get(
                crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_ROLES.get(),
            );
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
    let hint = mk_suggestion(
        m,
        stx.raw().clone(),
        msg::of_str("Insert a role to document it:"),
        LArray::from_vec(ss),
    )?;
    log_warning(m, m!("Code element could be more specific.", hint))
}

/// `elabInline.withSpace s`: `s` with a leading space.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.elabInline.withSpace", boxed)]
pub fn elab_inline_with_space(s: &LString) -> LString {
    if s.as_str().starts_with(' ') {
        s.clone()
    } else {
        ls(&format!(" {}", s.as_str()))
    }
}

/// `elabBlock.withSpace s`: `s` with a trailing space.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.elabBlock.withSpace")]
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
    let inst = crate::parser::safe::markdown::render::inst_to_markdown_inline(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::doc_string::markdown::INST_MARKDOWN_INLINE_ELAB_INLINE
                .get()
                .clone(),
        )),
    );
    let act = Closure::from_obj(inst.into_obj()).apply1(Inl::concat(title.clone()).into_obj());
    lift(m, |t| {
        crate::parser::safe::markdown::render::run_prime(t.inner_mut().inner_mut(), act)
    })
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
#[lean_obj::lean_export("Lean.Doc.elabBlock", boxed)]
pub fn elab_block(m: &mut DocM<'_>, stx: TSyntax) -> R<Blk> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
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
    use crate::parser::safe::doc_syntax::entries as dsyn;
    use lean_types::lean::doc_string::view::{BlockViewView, DescItemViewApi as _};
    let Some(v) = crate::parser::safe::view::block_view_of(stx.raw()) else {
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
                lift(m, |t| directive_expanders_for_unsafe(t, name))?
            };
            let args = vec![view_.content().clone(), view_.args().clone()];
            if let Some(res) = run_expanders(m, &expanders, args, &name, DocElabKind::Directive)? {
                return Ok(Blk::from_obj(res));
            }
            let env_entries = scoped_state(
                crate::lean_globals::lean::elab::doc_string::DOC_DIRECTIVE_EXT.get(),
                get_env(m),
            );
            let builtins = builtin_ref_get(
                crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_DIRECTIVES.get(),
            );
            throw_unknown_doc_elem(m, env_entries, builtins, name, ls("directive"))
        }
        BlockViewView::Codeblock { view_ } => match view_.name_q().get() {
            None => {
                let opener = view_.open_fence().clone();
                let content = view_.content().clone();
                if suggestions_enabled(&get_options(m)) {
                    if let Some((b, e)) = get_range(opener.raw()) {
                        let suggesters = lift(m, |t| code_block_suggestions_unsafe(t))?;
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
                    lift(m, |t| code_block_expanders_for_unsafe(t, name))?
                };
                let args = vec![view_.content().clone().into_obj(), view_.args().clone()];
                if let Some(res) =
                    run_expanders(m, &expanders, args, &name, DocElabKind::CodeBlock)?
                {
                    return Ok(Blk::from_obj(res));
                }
                let env_entries = scoped_state(
                    crate::lean_globals::lean::elab::doc_string::DOC_CODE_BLOCK_EXT.get(),
                    get_env(m),
                );
                let builtins = builtin_ref_get(
                    crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_CODE_BLOCKS.get(),
                );
                throw_unknown_doc_elem(m, env_entries, builtins, name, ls("code block"))
            }
        },
        BlockViewView::Command { view_ } => {
            let name = view_.name().clone();
            let expanders = {
                let name = name.clone();
                lift(m, |t| command_expanders_for_unsafe(t, name))?
            };
            let args = vec![view_.args().clone()];
            if let Some(res) = run_expanders(m, &expanders, args, &name, DocElabKind::Command)? {
                return Ok(Blk::from_obj(res));
            }
            let env_entries = scoped_state(
                crate::lean_globals::lean::elab::doc_string::DOC_COMMAND_EXT.get(),
                get_env(m),
            );
            let builtins = builtin_ref_get(
                crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_COMMANDS.get(),
            );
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
    let hint = mk_suggestion(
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
            crate::parser::safe::view::block_view_of(x.raw()).and_then(|v| match v.view() {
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
                    let r = crate::env::exception::get_ref(&e);
                    log_error_at(m, &r, crate::env::exception::to_message_data(e))?;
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.elabModSnippet'", boxed)]
pub fn elab_mod_snippet_prime(
    m: &mut DocM<'_>,
    range: lean_types::lean::data::declaration_range::DeclarationRange,
    level: Nat,
    blocks: &Obj,
) -> R<Snippet> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    let blocks = LArray::<TSyntax>::cast_ref(blocks);
    use lean_types::lean::doc_string::view::BlockViewView;
    let mut snippet = Snippet::mk(LArray::new(), LArray::new(), range);
    let mut max_level = level;
    for b in blocks.iter() {
        let header =
            crate::parser::safe::view::block_view_of(b.raw()).and_then(|v| match v.view() {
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
                let Some(header_range) = get_declaration_range_q(m, b.raw())?.get().cloned() else {
                    return throw_error_at(
                        m,
                        b.raw(),
                        str_msg(ls("Can't find header source position")),
                    );
                };
                let md_title = markdown_title(m, &title)?;
                snippet = crate::parser::safe::doc_extension::rest::snippet_add_part(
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
            snippet = crate::parser::safe::doc_extension::rest::snippet_add_block(snippet, blk);
        }
    }
    Ok(snippet)
}

/// `fixupInline inl`: delayed links, images and footnotes resolved against the docstring's
/// references, which are marked seen.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.fixupInline", boxed)]
pub fn fixup_inline(m: &mut DocM<'_>, inl: Inl) -> R<Inl> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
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
            let link_t = crate::lean_globals::lean::elab::doc_string::INST_TYPE_NAME_ELAB_LINK
                .get()
                .data()
                .clone();
            let image_t = crate::lean_globals::lean::elab::doc_string::INST_TYPE_NAME_ELAB_IMAGE
                .get()
                .data()
                .clone();
            let foot_t = crate::lean_globals::lean::elab::doc_string::INST_TYPE_NAME_ELAB_FOOTNOTE
                .get()
                .data()
                .clone();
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.fixupBlock", boxed)]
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.fixupPart", boxed)]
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.fixupSnippet", boxed)]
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
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.warnUnusedRefs", boxed)]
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
    let env = get_env(m);
    let old = env.is_exporting();
    if !crate::env::environment::header(&env).is_module() || !old {
        return x(m);
    }
    // `modifyEnv` is `MetaM`'s (lifted): the Core and Meta caches reset.
    crate::meta::imports::meta_modify_env(term(m).inner_mut(), |e| {
        crate::env::environment::set_exporting(e, false)
    });
    let r = x(m);
    crate::meta::imports::meta_modify_env(term(m).inner_mut(), |e| {
        crate::env::environment::set_exporting(e, old)
    });
    r
}

/// `elabBlocks blocks`: the docstring's blocks elaborated, references resolved, unused references
/// warned about.
#[lean_obj::lean_export("Lean.Doc.elabBlocks", boxed)]
pub fn elab_blocks(m: &mut DocM<'_>, blocks: Obj) -> R<Prod<LArray<Blk>, LArray<Prt>>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    without_exporting(m, |m| {
        let mut st: Vec<TSyntax> = stx_array(&blocks);
        let (bs, ps) = elab_blocks_prime(m, 0, &mut st)?;
        let res = fixup_blocks(m, bs, ps)?;
        warn_unused_refs(m)?;
        Ok(res)
    })
}

/// `elabModSnippet range blocks nestingLevel`.
#[lean_obj::lean_export("Lean.Doc.elabModSnippet", boxed)]
pub fn elab_mod_snippet(
    m: &mut DocM<'_>,
    range: lean_types::lean::data::declaration_range::DeclarationRange,
    blocks: &Obj,
    nesting_level: Nat,
) -> R<Snippet> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    let s = elab_mod_snippet_prime(m, range, nesting_level, blocks)?;
    let s = fixup_snippet(m, s)?;
    warn_unused_refs(m)?;
    Ok(s)
}

/// `docElementMessage.isBuiltin extension`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.docElementMessage.isBuiltin",
    world,
    boxed
)]
pub fn doc_element_message_is_builtin(extension: &Name) -> bool {
    let refs = [
        crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_ROLES.get(),
        crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_CODE_BLOCKS.get(),
        crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_DIRECTIVES.get(),
        crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_COMMANDS.get(),
    ];
    let maps: Vec<Obj> = refs.iter().map(|r| builtin_ref_get(r)).collect();
    maps.iter().any(|mp| name_map_get(mp, extension).is_some())
}

/// `docElementMessage extension`: a builtin element by its last component, others by name.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.docElementMessage",
    world,
    boxed
)]
pub fn doc_element_message(extension: Name) -> MessageData {
    if doc_element_message_is_builtin(&extension) {
        if let NameView::Str { str: s, .. } = extension.view() {
            return msg::of_text_string(s.clone());
        }
    }
    crate::data::vocab::message_format::of_const_name_port(extension, false)
}

/// `registerDocMVar extension e ref location`: an error-info anchor for the metavariables of `e`,
/// naming the docstring element and the location.
#[lean_obj::lean_export("Lean.Doc.registerDocMVar", boxed)]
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
    let anchor = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        t.inner_mut(),
        LOption::none(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        Name::anonymous(),
    )?;
    let ExprView::Mvar { mvar_id } = anchor.view() else {
        unreachable!("mkFreshExprMVar makes a metavariable");
    };
    let mvar_id = mvar_id.clone();
    mvar_id_assign_term(t, mvar_id.clone(), e.clone())?;
    let msg = m!(
        "unresolved metavariable in `",
        element_msg,
        "` (",
        location,
        "):",
        msg::indent_expr(&e)
    );
    crate::elab::term::term_elab_m::register_mvar_error_custom_info(t, mvar_id, r, msg).map(drop)
}

/// `n + 1`.
pub fn nat_succ(n: &Nat) -> Nat {
    match n.to_small() {
        Some(k) if k < usize::MAX => Nat::small(k + 1),
        _ => slean_rt::nat::big_succ(n),
    }
}

/// `fixupBlocks`'s entry: the pair of blocks and parts.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.fixupBlocks", boxed)]
pub fn fixup_blocks_entry(
    m: &mut DocM<'_>,
    bs: Prod<LArray<Blk>, LArray<Prt>>,
) -> R<Prod<LArray<Blk>, LArray<Prt>>> {
    let blocks = bs.fst().iter().cloned().collect();
    let parts = bs.snd().iter().cloned().collect();
    fixup_blocks(m, blocks, parts)
}

/// `throwUnknownDocElem`'s entry (its result type erased).
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.throwUnknownDocElem", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, void), red_arg_boxed)]
pub fn throw_unknown_doc_elem_entry(
    m: &mut DocM<'_>,
    env_entries: Obj,
    builtins: Obj,
    name: TSyntax,
    kind: LString,
) -> R<Obj> {
    throw_unknown_doc_elem(m, env_entries, builtins, name, kind)
}

pub mod builtin;

// ---------------------------------------------------------------------------------------------
// The checks of documentation extensions and the generator of their wrappers (batch 3).

names! {
    ROLE_VIEW_NAME = "Lean.Doc.RoleView";
    DIRECTIVE_VIEW_NAME = "Lean.Doc.DirectiveView";
    CODE_BLOCK_VIEW_NAME = "Lean.Doc.CodeBlockView";
    COMMAND_VIEW_NAME = "Lean.Doc.CommandView";
    OPT_PARAM = "optParam";
    MANY_NAME = "Lean.Doc.many";
    FLAG_NAME = "Lean.Doc.flag";
    DOC_M_NAME = "Lean.Doc.DocM";
    ARRAY_NAME = "Array";
    BOOL_NAME = "Bool";
    UNIT_NAME = "Unit";
    BOOL_TRUE_NAME = "Bool.true";
    BOOL_FALSE_NAME = "Bool.false";
    BIND_BIND = "Bind.bind";
    STATE_T = "StateT";
    LIFT_M = "liftM";
    PARSER_ARG = "Lean.Doc.Parser.arg";
    TAKE_POSITIONAL = "Lean.Doc.takePositional";
    TAKE_NAMED = "Lean.Doc.takeNamed";
    TAKE_MANY = "Lean.Doc.takeMany";
    TAKE_FLAG = "Lean.Doc.takeFlag";
    NO_MORE_ARGS = "Lean.Doc.noMoreArgs";
    GET_ARGS = "getArgs";
}

/// `checkDocExtMeta decl kind`: in a module, the extension must be marked `meta`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.checkDocExtMeta", boxed)]
pub fn check_doc_ext_meta(
    core: &mut lean_types::monad::CoreM<'_>,
    decl: Name,
    kind: LString,
) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::environment::EnvironmentHeaderApi;
    let env = core.env();
    let header = crate::env::environment::header(&env);
    if header.is_module()
        && !crate::compiler_ir::compiler::meta_attr::is_marked_meta(env, decl.clone())
    {
        let msg = m!(
            "`",
            crate::data::vocab::message_format::of_const_name_port(decl, false),
            "` must be marked `meta` to be used as a docstring ",
            msg::of_str(kind.as_str())
        );
        return crate::doc::log::throw_error(core, msg);
    }
    Ok(())
}

/// `throwError msg` at `MetaM`.
fn meta_throw<T>(m: &mut lean_types::monad::MetaM<'_>, msg: MessageData) -> R<T> {
    crate::doc::log::throw_error(m, msg)
}

/// The constant `declName` of the environment's constant map, if any.
fn find_const(
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> Option<lean_types::lean::declaration::ConstantInfo> {
    let consts = crate::env::environment::constants(env);
    smap_find_const(consts.as_obj(), decl_name).get().cloned()
}

/// `checkContentParamType declName expected`: the declaration's last parameter has type
/// `expected`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.checkContentParamType", boxed)]
pub fn check_content_param_type(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    expected: lean_types::lean::expr::Expr,
) -> R<()> {
    use crate::core::rt::CoreOps;
    use crate::meta::basic::MetaOps;
    let env = m.inner().env();
    let Some(ci) = find_const(env, &decl_name) else {
        let msg = m!(
            "`",
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
            "` not found"
        );
        return meta_throw(m, msg);
    };
    let ty = crate::data::vocab::declaration::ci_type(&ci);
    m.forall_telescope(ty, false, |m, args, _| {
        let Some(fin) = args.len().checked_sub(1).and_then(|i| args.get(i)).cloned() else {
            let msg = m!(
                "Expected a content parameter on `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "`"
            );
            return meta_throw(m, msg);
        };
        let fvar_id = crate::data::vocab::expr::fvar_id_bang(&fin);
        let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(m, fvar_id)?;
        let ty = crate::data::vocab::local_context::ty(&decl);
        if !crate::meta::meta_basic::exports::is_expr_def_eq(m, ty.clone(), expected.clone())? {
            let msg = m!(
                "Expected type of last parameter to `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` to be `",
                msg::of_expr(&expected),
                "` but got `",
                msg::of_expr(&ty),
                "`"
            );
            return meta_throw(m, msg);
        }
        Ok(())
    })
}

/// `checkSuggester declName contentType suggestionType`: the declaration takes one parameter of
/// type `contentType` and returns `DocM (Array suggestionType)`; its name.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.checkSuggester", boxed)]
pub fn check_suggester(
    t: &mut TermM<'_>,
    decl_name: Name,
    content_type: lean_types::lean::expr::Expr,
    suggestion_type: lean_types::lean::expr::Expr,
) -> R<Name> {
    use crate::core::rt::CoreOps;
    let arr = crate::meta::app_builder::exports::mk_app_m(
        t.inner_mut(),
        ARRAY_NAME.get().clone(),
        LArray::from_vec(vec![suggestion_type]),
    )?;
    let ret_type = crate::meta::app_builder::exports::mk_app_m(
        t.inner_mut(),
        DOC_M_NAME.get().clone(),
        LArray::from_vec(vec![arr]),
    )?;
    let env = t.inner().inner().env();
    let Some(ci) = find_const(env, &decl_name) else {
        let msg = m!(
            "`",
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
            "` not found"
        );
        return term_throw(t, msg);
    };
    let ty = crate::data::vocab::declaration::ci_type(&ci);
    let (dn, rt) = (
        lean_obj::Shared::new(decl_name.clone()),
        lean_obj::Shared::new(ret_type.clone()),
    );
    term_forall_telescope(t, ty, move |t, args, ret| {
        let ret_type = rt.get();
        let decl_name = dn.get().clone();
        if args.len() != 1 {
            let msg = m!(
                "Expected exactly one parameter to `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "`"
            );
            return term_throw(t, msg);
        }
        if !crate::meta::meta_basic::exports::is_expr_def_eq(
            t.inner_mut(),
            ret.clone(),
            ret_type.clone(),
        )? {
            let msg = m!(
                "Expected return type of `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "` to be `",
                msg::of_expr(&ret_type),
                "` but got `",
                msg::of_expr(&ret),
                "`"
            );
            return term_throw(t, msg);
        }
        Ok(Obj::boxed(0))
    })?;
    check_content_param_type(t.inner_mut(), decl_name.clone(), content_type)?;
    Ok(decl_name)
}

/// `throwError msg` at `TermElabM`.
fn term_throw<T>(t: &mut TermM<'_>, msg: MessageData) -> R<T> {
    crate::doc::log::throw_error(t, msg)
}

/// `forallTelescope type k` at `TermElabM` (`map2MetaM`): the binders opened by `MetaM`'s
/// telescope (no annotation cleanup), `k` run inside it on the same term context and state cell.
fn term_forall_telescope(
    t: &mut TermM<'_>,
    ty: lean_types::lean::expr::Expr,
    k: impl FnOnce(
        &mut TermM<'_>,
        LArray<lean_types::lean::expr::Expr>,
        lean_types::lean::expr::Expr,
    ) -> R<Obj>,
) -> R<Obj> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::monad::MonadHandle as _;
    let ctx = t.ctx().clone();
    let r = t.state_ref();
    t.inner_mut().forall_telescope(ty, false, |mm, xs, b| {
        let xs = LArray::from_vec(xs.to_vec());
        lean_obj::monad::Layer::with_state_ref(&ctx, &r, mm.reborrow(), |t| k(t, xs, b))
    })
}

/// `elementViews`: the view of each kind of document element, with a description of the element.
fn element_views() -> Vec<(Name, &'static str)> {
    vec![
        (ROLE_VIEW_NAME.get().clone(), "role"),
        (DIRECTIVE_VIEW_NAME.get().clone(), "directive"),
        (CODE_BLOCK_VIEW_NAME.get().clone(), "code block"),
        (COMMAND_VIEW_NAME.get().clone(), "block-level command"),
    ]
}

/// `mkLambdaFVars xs e` with the default options.
fn lambda_fvars(
    m: &mut lean_types::monad::MetaM<'_>,
    xs: Vec<lean_types::lean::expr::Expr>,
    e: lean_types::lean::expr::Expr,
) -> R<lean_types::lean::expr::Expr> {
    crate::meta::imports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs),
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `genWrapper declName argType retType view?`: the `declName ++ getArgs` wrapper that reads the
/// declaration's arguments (positional, named, `many`, `flag` and the element's view) from a
/// document's argument syntax and then calls it; an existing wrapper is checked and reused.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.genWrapper", boxed)]
pub fn gen_wrapper(
    t: &mut TermM<'_>,
    decl_name: Name,
    arg_type: LOption<lean_types::lean::expr::Expr>,
    ret_type: lean_types::lean::expr::Expr,
    view_q: LOption<Prod<lean_types::lean::expr::Expr, Name>>,
) -> R<Name> {
    use crate::core::rt::CoreOps;
    use crate::meta::basic::MetaOps;
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, DefinitionSafety, DefinitionVal,
        DefinitionValApi, ReducibilityHints, ReducibilityHintsApi,
    };
    use lean_types::lean::elab::doc_string::{ArgSpec, ArgSpecApi, ArgSpecView};
    use lean_types::lean::expr::{Expr, ExprApi};
    let env = t.inner().inner().env();
    let Some(ci) = find_const(env, &decl_name) else {
        let msg = m!(
            "`",
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
            "` not found"
        );
        return term_throw(t, msg);
    };
    let arg_spec = {
        let (decl_name, arg_type, ret_type, view_q) = (
            lean_obj::Shared::new(decl_name.clone()),
            lean_obj::Shared::new(arg_type.clone()),
            lean_obj::Shared::new(ret_type.clone()),
            lean_obj::Shared::new(view_q.clone()),
        );
        let ty = crate::data::vocab::declaration::ci_type(&ci);
        term_forall_telescope(t, ty, move |t, args, ret| {
            let (decl_name, arg_type, ret_type, view_q) = (
                decl_name.get(),
                arg_type.get(),
                ret_type.get(),
                view_q.get(),
            );
            let ofc =
                |n: &Name| crate::data::vocab::message_format::of_const_name_port(n.clone(), false);
            let mut arg_spec: Vec<ArgSpec> = Vec::new();
            let params: Vec<Expr> = if arg_type.get().is_some() {
                let n = args.len().saturating_sub(1);
                args.iter().take(n).cloned().collect()
            } else {
                args.iter().cloned().collect()
            };
            for arg in params {
                let fvar_id = crate::data::vocab::expr::fvar_id_bang(&arg);
                let local_decl =
                    crate::meta::meta_basic::exports::fvar_id_get_decl(t.inner_mut(), fvar_id)?;
                let name = crate::data::vocab::local_context::user_name(&local_decl);
                let arg_ty = crate::data::vocab::local_context::ty(&local_decl);
                let as_view = match view_q.get() {
                    Some(p) => {
                        let (view_ty, get) = (p.fst().clone(), p.snd().clone());
                        let eq = crate::meta::meta_basic::exports::is_expr_def_eq(
                            t.inner_mut(),
                            arg_ty.clone(),
                            view_ty.clone(),
                        )?;
                        if eq { Some((view_ty, get)) } else { None }
                    }
                    None => None,
                };
                let prev_view = arg_spec.iter().find_map(|s| {
                    let _ = s;

                    match s.view() {
                        ArgSpecView::View { name, .. } => Some(name.clone()),
                        _ => None,
                    }
                });
                if let Some(prev) = prev_view {
                    let msg = if as_view.is_some() {
                        m!(
                            "`",
                            ofc(&decl_name),
                            "` takes the view of the element twice, as `",
                            msg::of_name(&prev),
                            "` and as `",
                            msg::of_name(&name),
                            "`, but there can be at most one view."
                        )
                    } else {
                        m!(
                            "`",
                            ofc(&decl_name),
                            "` takes the argument `",
                            msg::of_name(&name),
                            "` after the view `",
                            msg::of_name(&prev),
                            "`. Arguments must precede a view."
                        )
                    };
                    return term_throw(t, msg);
                }
                let mut other_view: Option<(Name, &str)> = None;
                if as_view.is_none() {
                    for (view_name, kind) in element_views() {
                        let c0 = Expr::r#const(view_name.clone(), List::nil());
                        if crate::meta::meta_basic::exports::is_expr_def_eq(
                            t.inner_mut(),
                            arg_ty.clone(),
                            c0,
                        )? {
                            other_view = Some((view_name, kind));
                        }
                    }
                }
                if let Some((view_name, kind)) = other_view {
                    let msg = match view_q.get() {
                        Some(p) => m!(
                            "`",
                            ofc(&decl_name),
                            "` takes `",
                            msg::of_name(&name),
                            " : ",
                            ofc(&view_name),
                            "`, which is the view of a ",
                            msg::of_str(kind),
                            ". Use `",
                            msg::of_expr(p.fst()),
                            "` instead."
                        ),
                        None => m!(
                            "`",
                            ofc(&decl_name),
                            "` takes `",
                            msg::of_name(&name),
                            " : ",
                            ofc(&view_name),
                            "`, which is the view of a ",
                            msg::of_str(kind),
                            ". This extension has no view."
                        ),
                    };
                    return term_throw(t, msg);
                }
                let arity = |n: &Name, k: usize| {
                    crate::data::vocab::expr::is_app_of_arity_prime(&arg_ty, n, Nat::small(k))
                };
                if let Some((view_ty, get)) = as_view {
                    let _ = (&view_ty, &get);

                    arg_spec.push(ArgSpec::view_(name, view_ty, get));
                } else if arity(OPT_PARAM.get(), 2) {
                    let n2 = Nat::small(2);
                    let ty0 = crate::data::vocab::expr_odb::more_entries::get_arg_bang(
                        &arg_ty,
                        &Nat::small(0),
                        &n2,
                    );
                    let def0 = crate::data::vocab::expr_odb::more_entries::get_arg_bang(
                        &arg_ty,
                        &Nat::small(1),
                        &n2,
                    );
                    arg_spec.push(ArgSpec::named(name, ty0, def0));
                } else if arity(MANY_NAME.get(), 1) {
                    let ty0 = crate::data::vocab::expr::get_arg_bang_prime(
                        &arg_ty,
                        &Nat::small(0),
                        &Nat::small(1),
                    );
                    arg_spec.push(ArgSpec::many(name, ty0));
                } else if arity(FLAG_NAME.get(), 1) {
                    let d = crate::data::vocab::expr::get_arg_bang_prime(
                        &arg_ty,
                        &Nat::small(0),
                        &Nat::small(1),
                    );
                    let e = crate::meta::whnf::exports::whnf_imp(t.inner_mut(), d)?;
                    // `match_expr e with | true | false`.
                    let e2 = crate::meta::scoped::exports::instantiate_mvars_if_mvar_app(
                        t.inner_mut(),
                        e.clone(),
                    )?;
                    let e2 = crate::data::vocab::expr2::cleanup_annotations(e2);
                    if crate::data::vocab::expr::is_const_of(&e2, BOOL_TRUE_NAME.get()) {
                        arg_spec.push(ArgSpec::flag(name, true));
                    } else if crate::data::vocab::expr::is_const_of(&e2, BOOL_FALSE_NAME.get()) {
                        arg_spec.push(ArgSpec::flag(name, false));
                    } else {
                        let msg = m!(
                            "Couldn't determine default flag value from ",
                            msg::of_expr(&e)
                        );
                        return term_throw(t, msg);
                    }
                } else {
                    arg_spec.push(ArgSpec::positional(name, arg_ty));
                }
            }
            let expected = crate::meta::app_builder::exports::mk_app_m(
                t.inner_mut(),
                DOC_M_NAME.get().clone(),
                LArray::from_vec(vec![ret_type.clone()]),
            )?;
            if !crate::meta::meta_basic::exports::is_expr_def_eq(
                t.inner_mut(),
                ret.clone(),
                expected.clone(),
            )? {
                let msg = m!(
                    "Expected return type of `",
                    ofc(&decl_name),
                    "` to be `",
                    msg::of_expr(&expected),
                    "` but got `",
                    msg::of_expr(&ret),
                    "`"
                );
                return term_throw(t, msg);
            }
            Ok(LArray::from_vec(arg_spec).into_obj())
        })?
    };
    let arg_spec: Vec<ArgSpec> = LArray::<ArgSpec>::from_obj(arg_spec)
        .iter()
        .cloned()
        .collect();
    let parser = match arg_type.get() {
        Some(at) => {
            check_content_param_type(t.inner_mut(), decl_name.clone(), at.clone())?;
            let bn = crate::doc::log::mk_fresh_binder_name(t);
            let dn = decl_name.clone();
            t.inner_mut().with_local_decl(
                bn,
                lean_types::lean::expr::BinderInfo::Default,
                at.clone(),
                |m, i| {
                    let body =
                        gen_wrapper_build(m, &dn, 0, &arg_spec, Vec::new(), Some(i.clone()))?;
                    lambda_fvars(m, vec![i], body)
                },
            )?
        }
        None => gen_wrapper_build(t.inner_mut(), &decl_name, 0, &arg_spec, Vec::new(), None)?,
    };
    let parser_ty =
        crate::meta::infer_type::exports::infer_type_imp(t.inner_mut(), parser.clone())?;
    let name = name_append(&decl_name, GET_ARGS.get());
    let env = t.inner().inner().env();
    match crate::env::environment::find_q(env, name.clone(), false)
        .get()
        .cloned()
    {
        Some(existing) => {
            let ty_eq = crate::meta::meta_basic::exports::is_expr_def_eq(
                t.inner_mut(),
                crate::data::vocab::declaration::ci_type(&existing),
                parser_ty,
            )?;
            let val_eq = match crate::data::vocab::declaration::value_q(existing, false)
                .get()
                .cloned()
            {
                Some(v) => {
                    crate::meta::meta_basic::exports::is_expr_def_eq(t.inner_mut(), v, parser)?
                }
                None => false,
            };
            if !(ty_eq && val_eq) {
                let msg = m!(
                    "`",
                    crate::data::vocab::message_format::of_const_name_port(name.clone(), false),
                    "` is not the wrapper for `",
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false
                    ),
                    "`"
                );
                return term_throw(t, msg);
            }
        }
        None => {
            let env = t.inner().inner().env();
            let is_meta =
                crate::compiler_ir::compiler::meta_attr::is_marked_meta(env, decl_name.clone());
            let val = DefinitionVal::mk(
                ConstantVal::mk(name.clone(), List::nil(), parser_ty),
                parser,
                ReducibilityHints::regular(0),
                DefinitionSafety::Safe,
                List::from_vec(vec![name.clone()]),
            );
            crate::env::add_decl::add_and_compile(
                t.inner_mut().inner_mut(),
                Declaration::defn_decl(val),
                true,
                is_meta,
            )?;
            let env = t.inner().inner().env();
            let doc = crate::parser::safe::doc_extension::rest::find_internal_doc_string_q(
                env,
                decl_name.clone(),
                true,
            );
            let doc = match doc {
                Ok(d) => d,
                Err(e) => {
                    use lean_types::lean::exception::ExceptionApi;
                    let r = t.inner().inner().ctx().r#ref().clone();
                    let s = slean_init::system::init::system::io_error::to_string(e);
                    return Err(Exception::error(r, msg::of_text_string(s)));
                }
            };
            if doc.get().is_some() {
                crate::doc::doc_string::add::add_inherited_doc_string_term(
                    t,
                    name.clone(),
                    decl_name.clone(),
                )?;
            }
        }
    }
    Ok(name)
}

/// `genWrapper.build i argSpec args body`: the wrapper's body from the `i`th argument on.
pub fn gen_wrapper_build(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: &Name,
    i: usize,
    arg_spec: &[lean_types::lean::elab::doc_string::ArgSpec],
    args: Vec<lean_types::lean::expr::Expr>,
    body: Option<lean_types::lean::expr::Expr>,
) -> R<lean_types::lean::expr::Expr> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::elab::doc_string::ArgSpecView;
    use lean_types::lean::expr::{BinderInfo, Expr, ExprApi};
    let app_m = |m: &mut lean_types::monad::MetaM<'_>, n: &Name, xs: Vec<Expr>| {
        crate::meta::app_builder::exports::mk_app_m(m, n.clone(), LArray::from_vec(xs))
    };
    let app_opt_m = |m: &mut lean_types::monad::MetaM<'_>, n: &Name, xs: Vec<Option<Expr>>| {
        let xs = xs.into_iter().map(LOption::from_option).collect();
        crate::meta::app_builder::exports::mk_app_opt_m(m, n.clone(), LArray::from_vec(xs))
    };
    let to_expr_name = |n: &Name| crate::data::vocab::to_expr::name_to_expr_aux(n.clone());
    if i < arg_spec.len() {
        let (arg, name, ty) = match arg_spec[i].view() {
            ArgSpecView::Positional { name, r#type } => {
                let a = app_opt_m(
                    m,
                    TAKE_POSITIONAL.get(),
                    vec![Some(r#type.clone()), None, Some(to_expr_name(name))],
                )?;
                (a, name.clone(), r#type.clone())
            }
            ArgSpecView::Named {
                name,
                r#type,
                default,
            } => {
                let xs = vec![
                    Some(r#type.clone()),
                    None,
                    Some(to_expr_name(name)),
                    Some(default.clone()),
                ];
                let a = app_opt_m(m, TAKE_NAMED.get(), xs)?;
                (a, name.clone(), r#type.clone())
            }
            ArgSpecView::Many { name, r#type } => {
                let a = app_opt_m(
                    m,
                    TAKE_MANY.get(),
                    vec![Some(r#type.clone()), None, Some(to_expr_name(name))],
                )?;
                let arr = app_m(m, ARRAY_NAME.get(), vec![r#type.clone()])?;
                (a, name.clone(), arr)
            }
            ArgSpecView::Flag { name, default } => {
                let d = Expr::r#const(
                    if default {
                        BOOL_TRUE_NAME.get()
                    } else {
                        BOOL_FALSE_NAME.get()
                    }
                    .clone(),
                    List::nil(),
                );
                let a = app_m(m, TAKE_FLAG.get(), vec![to_expr_name(name), d])?;
                (
                    a,
                    name.clone(),
                    Expr::r#const(BOOL_NAME.get().clone(), List::nil()),
                )
            }
            _ => match arg_spec[i].view() {
                ArgSpecView::View { name, r#type, get } => (
                    Expr::r#const(get.clone(), List::nil()),
                    name.clone(),
                    r#type.clone(),
                ),
                _ => unreachable!(),
            },
        };
        let k = m.with_local_decl(name, BinderInfo::Default, ty, |m, v| {
            let mut args2 = args.clone();
            args2.push(v.clone());
            let inner = gen_wrapper_build(m, decl_name, i + 1, arg_spec, args2, body.clone())?;
            lambda_fvars(m, vec![v], inner)
        })?;
        app_m(m, BIND_BIND.get(), vec![arg, k])
    } else {
        let last = app_m(m, NO_MORE_ARGS.get(), Vec::new())?;
        let arr = app_m(
            m,
            ARRAY_NAME.get(),
            vec![t_syntax_of_cat(PARSER_ARG.get().clone())],
        )?;
        let doc_m = app_m(m, DOC_M_NAME.get(), Vec::new())?;
        let st = app_m(m, STATE_T.get(), vec![arr, doc_m])?;
        let bn = crate::doc::log::mk_fresh_binder_name(m);
        let unit = Expr::r#const(UNIT_NAME.get().clone(), List::nil());
        let k = m.with_local_decl(bn, BinderInfo::Default, unit, |m, u| {
            let mut all = args.clone();
            if let Some(b) = &body {
                all.push(b.clone());
            }
            let call = app_m(m, decl_name, all)?;
            let lifted = app_opt_m(
                m,
                LIFT_M.get(),
                vec![None, Some(st.clone()), None, None, Some(call)],
            )?;
            lambda_fvars(m, vec![u], lifted)
        })?;
        app_m(m, BIND_BIND.get(), vec![last, k])
    }
}

/// `genWrapper.build declName i argSpec args body`, with abi-gen's signature.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.genWrapper.build", boxed)]
pub fn gen_wrapper_build_entry(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    i: Nat,
    arg_spec: LArray<lean_types::lean::elab::doc_string::ArgSpec>,
    args: LArray<lean_types::lean::expr::Expr>,
    body: LOption<lean_types::lean::expr::Expr>,
) -> R<lean_types::lean::expr::Expr> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    let specs: Vec<_> = arg_spec.iter().cloned().collect();
    let i = i.to_small().map(|n| n as usize).unwrap_or(usize::MAX);
    gen_wrapper_build(
        m,
        &decl_name,
        i,
        &specs,
        args.iter().cloned().collect(),
        body.get().cloned(),
    )
}

// ---------------------------------------------------------------------------------------------
// The `FromDocArg` instances' `fromDocArg` bodies (batch 3).

/// `throwErrorAt ref msg` at `TermElabM`.
fn term_throw_at<T>(t: &mut TermM<'_>, r: &Syntax, msg: MessageData) -> R<T> {
    crate::doc::log::throw_error_at(t, r, msg)
}

/// `instFromDocArgIdent`'s `fromDocArg`.
#[lean_obj::lean_export("Lean.Doc.instFromDocArgIdent._private_1", boxed)]
pub fn from_doc_arg_ident(
    t: &mut TermM<'_>,
    v: lean_types::lean::elab::doc_string::DocArg,
) -> R<TSyntax> {
    use lean_types::lean::elab::doc_string::DocArgView;
    match v.view() {
        DocArgView::Ident { val } => Ok(val.clone()),
        _ => term_throw_at(t, &doc_arg_syntax(&v), msg::of_str("Expected a string")),
    }
}

/// `instFromDocArgString`'s `fromDocArg`.
#[lean_obj::lean_export("Lean.Doc.instFromDocArgString._private_1", boxed)]
pub fn from_doc_arg_string(
    t: &mut TermM<'_>,
    v: lean_types::lean::elab::doc_string::DocArg,
) -> R<LString> {
    use lean_types::lean::elab::doc_string::DocArgView;
    match v.view() {
        DocArgView::Str { val } => Ok(slean_init::core_data::init::meta::defs::tsyntax_get_string(
            val,
        )),
        _ => term_throw_at(t, &doc_arg_syntax(&v), msg::of_str("Expected a string")),
    }
}

/// `instFromDocArgStrLit`'s `fromDocArg`.
#[lean_obj::lean_export("Lean.Doc.instFromDocArgStrLit._private_1", boxed)]
pub fn from_doc_arg_str_lit(
    t: &mut TermM<'_>,
    v: lean_types::lean::elab::doc_string::DocArg,
) -> R<TSyntax> {
    use lean_types::lean::elab::doc_string::DocArgView;
    match v.view() {
        DocArgView::Str { val } => Ok(val.clone()),
        _ => term_throw_at(t, &doc_arg_syntax(&v), msg::of_str("Expected a string")),
    }
}

/// `instFromDocArgNat`'s `fromDocArg`.
#[lean_obj::lean_export("Lean.Doc.instFromDocArgNat._private_1", boxed)]
pub fn from_doc_arg_nat(
    t: &mut TermM<'_>,
    v: lean_types::lean::elab::doc_string::DocArg,
) -> R<Nat> {
    use lean_types::lean::elab::doc_string::DocArgView;
    match v.view() {
        DocArgView::Num { val } => Ok(slean_init::core_data::init::meta::defs::tsyntax_get_nat(
            val,
        )),
        _ => term_throw_at(t, &doc_arg_syntax(&v), msg::of_str("Expected a number")),
    }
}

/// `instFromDocArgNumLit`'s `fromDocArg`.
#[lean_obj::lean_export("Lean.Doc.instFromDocArgNumLit._private_1", boxed)]
pub fn from_doc_arg_num_lit(
    t: &mut TermM<'_>,
    v: lean_types::lean::elab::doc_string::DocArg,
) -> R<TSyntax> {
    use lean_types::lean::elab::doc_string::DocArgView;
    match v.view() {
        DocArgView::Num { val } => Ok(val.clone()),
        _ => term_throw_at(t, &doc_arg_syntax(&v), msg::of_str("Expected a number")),
    }
}

names! {
    TRUE_CONST = "Bool.true";
    FALSE_CONST = "Bool.false";
    SEV_INFORMATION_CONST = "Lean.MessageSeverity.information";
    SEV_WARNING_CONST = "Lean.MessageSeverity.warning";
    SEV_ERROR_CONST = "Lean.MessageSeverity.error";
}

/// `realizeGlobalConstNoOverloadWithInfo x` at `TermElabM`.
fn realize_with_info(t: &mut TermM<'_>, x: &TSyntax) -> R<Name> {
    crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
        t.inner_mut().inner_mut(),
        x.raw().clone(),
        LOption::none(),
    )
}

/// `instFromDocArgDataValue`'s `fromDocArg`: a number, a string, or `true`/`false`.
#[lean_obj::lean_export("Lean.Doc.instFromDocArgDataValue._private_1", boxed)]
pub fn from_doc_arg_data_value(
    t: &mut TermM<'_>,
    v: lean_types::lean::elab::doc_string::DocArg,
) -> R<lean_types::lean::data::kv_map::DataValue> {
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
    use lean_types::lean::elab::doc_string::DocArgView;
    match v.view() {
        DocArgView::Num { val } => Ok(DataValue::of_nat(
            slean_init::core_data::init::meta::defs::tsyntax_get_nat(val),
        )),
        DocArgView::Ident { val: x } => {
            let y = realize_with_info(t, x)?;
            if y == *TRUE_CONST.get() {
                Ok(DataValue::of_bool(true))
            } else if y == *FALSE_CONST.get() {
                Ok(DataValue::of_bool(false))
            } else {
                let mut bools = Vec::new();
                for n in [TRUE_CONST.get(), FALSE_CONST.get()] {
                    bools.push(
                        crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(
                            t, &n, false,
                        )?,
                    );
                }
                let suggs = bools
                    .iter()
                    .map(|b| hint_suggestion(name_to_string(b)))
                    .collect();
                let h = message_hint(
                    t,
                    msg::of_str("Use a Boolean:"),
                    suggs,
                    Some(x.raw().clone()),
                )?;
                term_throw_at(t, x.raw(), m!("Expected a string, number, or Boolean.", h))
            }
        }
        DocArgView::Str { val } => Ok(DataValue::of_string(
            slean_init::core_data::init::meta::defs::tsyntax_get_string(val),
        )),
        DocArgView::_Phantom(..) => unreachable!(),
    }
}

/// `instFromDocArgBool`'s `fromDocArg`: `true` or `false`.
#[lean_obj::lean_export("Lean.Doc.instFromDocArgBool._private_1", boxed)]
pub fn from_doc_arg_bool(
    t: &mut TermM<'_>,
    v: lean_types::lean::elab::doc_string::DocArg,
) -> R<bool> {
    use lean_types::lean::elab::doc_string::DocArgView;
    match v.view() {
        DocArgView::Ident { val: x } => {
            let x2 = realize_with_info(t, x)?;
            if x2 == *TRUE_CONST.get() {
                Ok(true)
            } else if x2 == *FALSE_CONST.get() {
                Ok(false)
            } else {
                let ofc = |n: &Name| {
                    crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
                };
                let msg = m!(
                    "Expected ",
                    ofc(TRUE_CONST.get()),
                    " or ",
                    ofc(FALSE_CONST.get()),
                    " but got ",
                    ofc(&x2)
                );
                term_throw_at(t, x.raw(), msg)
            }
        }
        _ => term_throw_at(t, &doc_arg_syntax(&v), msg::of_str("Expected a Boolean")),
    }
}

/// `instFromDocArgMessageSeverity`'s `fromDocArg`: `information`, `warning` or `error`.
#[lean_obj::lean_export("Lean.Doc.instFromDocArgMessageSeverity._private_1", boxed, ret_repr = u8)]
pub fn from_doc_arg_message_severity(
    t: &mut TermM<'_>,
    v: lean_types::lean::elab::doc_string::DocArg,
) -> R<u8> {
    use lean_types::lean::elab::doc_string::DocArgView;
    match v.view() {
        DocArgView::Ident { val: x } => {
            let x = x.clone();
            let x2 = lean_obj::except::try_catch(
                t,
                |t| realize_with_info(t, &x),
                |t, e: Exception| {
                    let h = severity_hint(t, x.raw().clone())?;
                    let msg = m!(crate::env::exception::to_message_data(e), h);
                    term_throw_at(t, x.raw(), msg)
                },
            )?;
            if x2 == *SEV_ERROR_CONST.get() {
                Ok(2)
            } else if x2 == *SEV_WARNING_CONST.get() {
                Ok(1)
            } else if x2 == *SEV_INFORMATION_CONST.get() {
                Ok(0)
            } else {
                let expected = [
                    SEV_INFORMATION_CONST.get(),
                    SEV_WARNING_CONST.get(),
                    SEV_ERROR_CONST.get(),
                ]
                .iter()
                .map(|n| {
                    crate::data::vocab::message_format::of_const_name_port((*n).clone(), false)
                })
                .collect();
                let list = crate::data::vocab::message::message_or_list(List::from_vec(expected));
                let got = crate::data::vocab::message_format::of_const_name_port(x2, false);
                let h = severity_hint(t, x.raw().clone())?;
                term_throw_at(t, x.raw(), m!("Expected ", list, " but got ", got, h))
            }
        }
        _ => {
            let s = doc_arg_syntax(&v);
            let h = severity_hint(t, s.clone())?;
            term_throw_at(t, &s, m!("Expected a message severity", h))
        }
    }
}

/// `instFromDocArgOption`'s `fromDocArg`: `some` of the inner instance's value.
#[lean_obj::lean_export("Lean.Doc.instFromDocArgOption._private_1", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn from_doc_arg_option(
    t: &mut TermM<'_>,
    inst: lean_types::lean::elab::doc_string::FromDocArg<Obj>,
    v: lean_types::lean::elab::doc_string::DocArg,
) -> R<LOption<Obj>> {
    let a = {
        use lean_types::lean::elab::doc_string::FromDocArgApi;
        lean_obj::closure::Closure::cast_ref(inst.from_doc_arg())
    }
    .call(t, vec![v.into_obj()])
    .map_err(Exception::from_obj)?;
    Ok(LOption::some(a))
}

/// `instFromDocArgWithSyntax`'s `fromDocArg`: the inner instance's value with the argument's
/// syntax.
#[lean_obj::lean_export("Lean.Doc.instFromDocArgWithSyntax._private_1", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn from_doc_arg_with_syntax(
    t: &mut TermM<'_>,
    inst: lean_types::lean::elab::doc_string::FromDocArg<Obj>,
    v: lean_types::lean::elab::doc_string::DocArg,
) -> R<lean_types::lean::elab::doc_string::WithSyntax<Obj>> {
    use lean_types::lean::elab::doc_string::{WithSyntax, WithSyntaxApi};
    let stx = doc_arg_syntax(&v);
    let a = {
        use lean_types::lean::elab::doc_string::FromDocArgApi;
        lean_obj::closure::Closure::cast_ref(inst.from_doc_arg())
    }
    .call(t, vec![v.into_obj()])
    .map_err(Exception::from_obj)?;
    Ok(WithSyntax::mk(a, stx))
}

// ---------------------------------------------------------------------------------------------
// Reading a documentation extension's arguments (`StateT (Array arg) DocM`, the state an explicit
// argument and the result paired with the new state).

type Args = LArray<TSyntax>;

/// `args[:i] ++ args[i+1:]`.
fn remove_arg(args: &Args, i: usize) -> Args {
    LArray::from_vec(
        args.iter()
            .enumerate()
            .filter(|(j, _)| *j != i)
            .map(|(_, a)| a.clone())
            .collect(),
    )
}

/// `FromDocArg.fromDocArg v` lifted into `DocM`.
fn from_doc_arg(
    m: &mut DocM<'_>,
    inst: &lean_types::lean::elab::doc_string::FromDocArg<Obj>,
    v: Obj,
) -> R<Obj> {
    use lean_types::lean::elab::doc_string::FromDocArgApi;
    let f = inst.from_doc_arg().clone();
    lift(m, |t| {
        lean_obj::closure::Closure::cast_ref(&f)
            .call(t, vec![v])
            .map_err(Exception::from_obj)
    })
}

/// `takePositional name`: the first positional argument, removed from the arguments.
#[lean_obj::lean_export("Lean.Doc.takePositional", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn take_positional(
    m: &mut DocM<'_>,
    inst: lean_types::lean::elab::doc_string::FromDocArg<Obj>,
    name: Name,
    args: Args,
) -> R<Prod<Obj, Args>> {
    use lean_types::lean::doc_string::view::ArgViewView;
    for i in 0..args.len() {
        let a = args.get(i).unwrap();
        let Some(view) = crate::parser::safe::view::arg_view_of(a.raw()) else {
            continue;
        };
        if let ArgViewView::Anon { val, .. } = view.view() {
            let rest = remove_arg(&args, i);
            let v = {
                let val = val.clone();
                lift(m, |t| doc_arg_of_syntax(t, val))?
            };
            let r = from_doc_arg(m, &inst, v.into_obj())?;
            return Ok(Prod::new(r, rest));
        }
    }
    throw_error(
        m,
        m!("Missing positional argument `", msg::of_name(&name), "`"),
    )
}

/// `takeNamed name default`: the named argument `name`, removed from the arguments, or `default`.
#[lean_obj::lean_export("Lean.Doc.takeNamed", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn take_named(
    m: &mut DocM<'_>,
    inst: lean_types::lean::elab::doc_string::FromDocArg<Obj>,
    name: &Name,
    default: Obj,
    args: Args,
) -> R<Prod<Obj, Args>> {
    let name = slean_init::core_data::init::prelude::name_erase_macro_scopes(name);
    for i in 0..args.len() {
        let a = args.get(i).unwrap().clone();
        if let Some(p) = as_named(a).get() {
            let (x, v) = (p.fst().clone(), p.snd().clone());
            let xid = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &slean_init::core_data::init::prelude::syntax_get_id(x.raw()),
            );
            if xid == name {
                let rest = remove_arg(&args, i);
                let d = lift(m, |t| doc_arg_of_syntax(t, v))?;
                let r = from_doc_arg(m, &inst, d.into_obj())?;
                return Ok(Prod::new(r, rest));
            }
        }
    }
    Ok(Prod::new(default, args))
}

/// `takeMany name`: every named argument `name`, removed from the arguments.
#[lean_obj::lean_export("Lean.Doc.takeMany", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn take_many(
    m: &mut DocM<'_>,
    inst: lean_types::lean::elab::doc_string::FromDocArg<Obj>,
    name: &Name,
    args: Args,
) -> R<Prod<LArray<Obj>, Args>> {
    let name = slean_init::core_data::init::prelude::name_erase_macro_scopes(name);
    let mut this_arg = Vec::new();
    let mut others = Vec::new();
    for a in args.iter() {
        if let Some(p) = as_named(a.clone()).get() {
            let (x, v) = (p.fst().clone(), p.snd().clone());
            let xid = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &slean_init::core_data::init::prelude::syntax_get_id(x.raw()),
            );
            if xid == name {
                let d = lift(m, |t| doc_arg_of_syntax(t, v))?;
                this_arg.push(d);
                continue;
            }
        }
        others.push(a.clone());
    }
    let mut out = Vec::with_capacity(this_arg.len());
    for d in this_arg {
        out.push(from_doc_arg(m, &inst, d.into_obj())?);
    }
    Ok(Prod::new(LArray::from_vec(out), LArray::from_vec(others)))
}

/// `takeFlag name default`: the flag `name`, removed from the arguments, or `default`.
#[lean_obj::lean_export("Lean.Doc.takeFlag", boxed)]
pub fn take_flag(
    _m: &mut DocM<'_>,
    name: &Name,
    default: bool,
    args: Args,
) -> R<Prod<lean_types::Boxed<bool>, Args>> {
    use lean_types::containers::BoxedApi;
    let name = slean_init::core_data::init::prelude::name_erase_macro_scopes(name);
    for i in 0..args.len() {
        let a = args.get(i).unwrap().clone();
        if let Some(p) = take_flag_as_flag(a).get() {
            let (x, v) = (p.fst().clone(), p.snd().get());
            let xid = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &slean_init::core_data::init::prelude::syntax_get_id(x.raw()),
            );
            if xid == name {
                return Ok(Prod::new(lean_types::Boxed::new(v), remove_arg(&args, i)));
            }
        }
    }
    Ok(Prod::new(lean_types::Boxed::new(default), args))
}

/// `noMoreArgs`: an error at each remaining argument.
#[lean_obj::lean_export("Lean.Doc.noMoreArgs", boxed)]
pub fn no_more_args(m: &mut DocM<'_>, args: Args) -> R<Prod<Obj, Args>> {
    use lean_types::lean::doc_string::view::ArgViewView;
    for a in args.iter() {
        let view = crate::parser::safe::view::arg_view_of(a.raw());
        let msg = match view.as_ref().map(|v| v.view()) {
            Some(ArgViewView::Flag { name, .. }) => m!(
                "Unexpected flag `",
                msg::of_name(&slean_init::core_data::init::prelude::syntax_get_id(
                    name.raw()
                )),
                "`"
            ),
            Some(ArgViewView::Named { name, .. }) => m!(
                "Unexpected named argument `",
                msg::of_name(&slean_init::core_data::init::prelude::syntax_get_id(
                    name.raw()
                )),
                "`"
            ),
            Some(ArgViewView::Anon { .. }) => msg::of_str("Unexpected positional argument"),
            _ => msg::of_str("Unexpected argument"),
        };
        log_error_at(m, a.raw(), msg)?;
    }
    Ok(Prod::new(Obj::boxed(0), args))
}

/// `roleView`: the view of the role being elaborated (the reference).
#[lean_obj::lean_export("Lean.Doc.roleView", boxed)]
pub fn role_view(
    m: &mut DocM<'_>,
    args: Args,
) -> R<Prod<lean_types::lean::doc_string::view::RoleView, Args>> {
    let r = get_ref(m);
    match crate::parser::safe::view::role_view_of(&r) {
        Some(v) => Ok(Prod::new(v, args)),
        None => throw_error(m, msg::of_str("Expected a role")),
    }
}

/// `directiveView`: the view of the directive being elaborated (the reference).
#[lean_obj::lean_export("Lean.Doc.directiveView", boxed, red_arg(x0, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn directive_view(
    m: &mut DocM<'_>,
    args: Args,
) -> R<Prod<lean_types::lean::doc_string::view::DirectiveView, Args>> {
    let r = get_ref(m);
    match crate::parser::safe::view::directive_view_of(&r) {
        Some(v) => Ok(Prod::new(v, args)),
        None => throw_error(m, msg::of_str("Expected a directive")),
    }
}

/// `codeBlockView`: the view of the code block being elaborated (the reference).
#[lean_obj::lean_export("Lean.Doc.codeBlockView", boxed, red_arg(x0, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn code_block_view(
    m: &mut DocM<'_>,
    args: Args,
) -> R<Prod<lean_types::lean::doc_string::view::CodeBlockView, Args>> {
    let r = get_ref(m);
    match crate::parser::safe::view::code_block_view_of(&r) {
        Some(v) => Ok(Prod::new(v, args)),
        None => throw_error(m, msg::of_str("Expected a code block")),
    }
}

/// `commandView`: the view of the block-level command being elaborated (the reference).
#[lean_obj::lean_export("Lean.Doc.commandView", boxed, red_arg(x0, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn command_view(
    m: &mut DocM<'_>,
    args: Args,
) -> R<Prod<lean_types::lean::doc_string::view::CommandView, Args>> {
    let r = get_ref(m);
    match crate::parser::safe::view::command_view_of(&r) {
        Some(v) => Ok(Prod::new(v, args)),
        None => throw_error(m, msg::of_str("Expected a block-level command")),
    }
}

// ---------------------------------------------------------------------------------------------
// The builtin documentation extensions' registries (`IO.Ref`s written by builtin initializers).

/// `r.modify (·.push (decl, val))` on a builtin `IO.Ref (Array (Name × α))`.
fn builtin_push(r: &Obj, decl: Name, val: Obj) {
    let rf = lean_obj::monad::LeanRef::<Obj>::new(r.clone()).expect("a builtin IO.Ref");
    rf.modify(|a| {
        let a = LArray::<Prod<Name, Obj>>::from_obj(a);
        a.push(Prod::new(decl, val)).into_obj()
    });
}

/// `r.modify (·.alter k fun x? => x?.getD #[] |>.push (wrapper, impl))` on a builtin
/// `IO.Ref (NameMap (Array (Name × α)))`.
fn builtin_alter_push(r: &Obj, k: Name, wrapper: Name, imp: Obj) {
    let cmp = |a: &Obj, b: &Obj| {
        slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
    };
    let rf = lean_obj::monad::LeanRef::<Obj>::new(r.clone()).expect("a builtin IO.Ref");
    rf.modify(|m| {
        let old = slean_rt::containers::tree_map::raw::get_entry(&cmp, &m, k.as_obj())
            .map(|(_, v)| LArray::<Prod<Name, Obj>>::cast_ref(v).clone())
            .unwrap_or_else(LArray::new);
        let new = old.push(Prod::new(wrapper, imp));
        slean_rt::containers::tree_map::raw::insert(&cmp, m, k.into_obj(), new.into_obj())
    });
}

/// `addBuiltinCodeSuggester decl val`.
#[lean_obj::lean_export("Lean.Doc.addBuiltinCodeSuggester", io, boxed)]
pub fn add_builtin_code_suggester(
    decl: Name,
    val: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    builtin_push(
        crate::lean_globals::lean::elab::doc_string::BUILTIN_CODE_SUGGESTIONS.get(),
        decl,
        val,
    );
    Ok(())
}

/// `addBuiltinCodeBlockSuggester decl val`.
#[lean_obj::lean_export("Lean.Doc.addBuiltinCodeBlockSuggester", io, boxed)]
pub fn add_builtin_code_block_suggester(
    decl: Name,
    val: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    builtin_push(
        crate::lean_globals::lean::elab::doc_string::BUILTIN_CODE_BLOCK_SUGGESTIONS.get(),
        decl,
        val,
    );
    Ok(())
}

/// `addBuiltinRoleExpander roleName wrapperName impl`.
#[lean_obj::lean_export("Lean.Doc.addBuiltinRoleExpander", io, boxed)]
pub fn add_builtin_role_expander(
    role_name: Name,
    wrapper_name: Name,
    imp: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    builtin_alter_push(
        crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_ROLES.get(),
        role_name,
        wrapper_name,
        imp,
    );
    Ok(())
}

/// `addBuiltinCodeBlockExpander blockName wrapper impl`.
#[lean_obj::lean_export("Lean.Doc.addBuiltinCodeBlockExpander", io, boxed)]
pub fn add_builtin_code_block_expander(
    block_name: Name,
    wrapper: Name,
    imp: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    builtin_alter_push(
        crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_CODE_BLOCKS.get(),
        block_name,
        wrapper,
        imp,
    );
    Ok(())
}

/// `addBuiltinDirectiveExpander directiveName wrapper impl`.
#[lean_obj::lean_export("Lean.Doc.addBuiltinDirectiveExpander", io, boxed)]
pub fn add_builtin_directive_expander(
    directive_name: Name,
    wrapper: Name,
    imp: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    builtin_alter_push(
        crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_DIRECTIVES.get(),
        directive_name,
        wrapper,
        imp,
    );
    Ok(())
}

/// `addBuiltinCommandExpander commandName wrapper impl`.
#[lean_obj::lean_export("Lean.Doc.addBuiltinCommandExpander", io, boxed)]
pub fn add_builtin_command_expander(
    command_name: Name,
    wrapper: Name,
    imp: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    builtin_alter_push(
        crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_COMMANDS.get(),
        command_name,
        wrapper,
        imp,
    );
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// The registered extensions, looked up by name (`*Unsafe`, the implementations of the opaque
// `codeSuggestions`, `roleExpandersFor`, ...: `evalConst` stays in their compiled `mapM`).

/// The environment of a `TermElabM` handle.
fn term_env(t: &TermM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use crate::core::rt::CoreOps;
    t.inner().inner().env()
}

/// `s.toArray` for a `NameSet`: its names in order.
fn name_set_to_array(s: &Obj) -> LArray<Name> {
    slean_rt::containers::tree_map::raw::foldl(s, LArray::new(), |acc: LArray<Name>, k, _| {
        acc.push(Name::cast_ref(k).clone())
    })
}

/// `(← r.get).map (·.2)` for a builtin `IO.Ref (Array (Name × α))`.
fn builtin_values(r: &Obj) -> LArray<Obj> {
    let a = LArray::<Prod<Name, Obj>>::from_obj(builtin_ref_get(r));
    LArray::from_vec(a.iter().map(|p| p.snd().clone()).collect())
}

/// `codeSuggestionsUnsafe`: the suggesters registered in the environment, evaluated, then the
/// builtin ones.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.codeSuggestionsUnsafe", boxed)]
pub fn code_suggestions_unsafe(t: &mut TermM<'_>) -> R<LArray<Obj>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    let names = name_set_to_array(&scoped_state(
        crate::lean_globals::lean::elab::doc_string::CODE_SUGGESTION_EXT.get(),
        term_env(t),
    ));

    let evaluated = term_eval_consts(t, &names)?;
    let builtins =
        builtin_values(crate::lean_globals::lean::elab::doc_string::BUILTIN_CODE_SUGGESTIONS.get());
    Ok(slean_init::core_data::init::data::array::basic::array_append(evaluated, &builtins))
}

/// `codeBlockSuggestionsUnsafe`: the code block suggesters registered in the environment,
/// evaluated, then the builtin ones.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.codeBlockSuggestionsUnsafe",
    boxed
)]
pub fn code_block_suggestions_unsafe(t: &mut TermM<'_>) -> R<LArray<Obj>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    let names = name_set_to_array(&scoped_state(
        crate::lean_globals::lean::elab::doc_string::CODE_BLOCK_SUGGESTION_EXT.get(),
        term_env(t),
    ));

    let evaluated = term_eval_consts(t, &names)?;
    let builtins = builtin_values(
        crate::lean_globals::lean::elab::doc_string::BUILTIN_CODE_BLOCK_SUGGESTIONS.get(),
    );
    Ok(slean_init::core_data::init::data::array::basic::array_append(evaluated, &builtins))
}

/// `try some <$> realizeGlobalConstNoOverload x catch | _ => pure none`.
fn try_realize(t: &mut TermM<'_>, x: &TSyntax) -> R<Option<Name>> {
    let id = x.raw().clone();
    try_catch(
        t,
        |t| {
            crate::meta::reserved_name_action::realize_global_const_no_overload(
                t.inner_mut().inner_mut(),
                id,
            )
            .map(Some)
        },
        |_, _| Ok(None),
    )
}

/// The `x?.getD #[]` of a `NameMap (Array β)` lookup.
fn name_map_get_or_empty<V: Value>(m: &Obj, k: &Name) -> LArray<V> {
    name_map_get(m, k)
        .map(|v| LArray::<V>::cast_ref(v).clone())
        .unwrap_or_else(LArray::new)
}

/// `roleExpandersForUnsafe` and the code block and directive ones: the expanders registered for
/// the resolved name (evaluated by `eval`), then the builtin ones; a name that does not resolve is
/// looked up among the builtins by its plain name (`resolveBuiltinDocName`).
fn expanders_for(
    t: &mut TermM<'_>,
    name: &TSyntax,
    ext: &Obj,
    builtins: &Obj,
    eval: impl FnOnce(&mut TermM<'_>, usize, LArray<Name>) -> R<LArray<Prod<Name, Obj>>>,
) -> R<LArray<Prod<Name, Obj>>> {
    if let Some(x) = try_realize(t, name)? {
        check_deprecated_expander(t, name, &x)?;
        let names: LArray<Name> = name_map_get_or_empty(&scoped_state(ext, term_env(t)), &x);
        let builtins: LArray<Prod<Name, Obj>> =
            name_map_get_or_empty(&builtin_ref_get(builtins), &x);
        let sz = names.len();
        let evaluated = eval(t, sz, names)?;
        Ok(::lean_obj::retype(
            slean_init::core_data::init::data::array::basic::array_append(
                ::lean_obj::retype(evaluated),
                ::lean_obj::retype_ref(&builtins),
            ),
        ))
    } else {
        let x = slean_init::core_data::init::prelude::name_erase_macro_scopes(
            &slean_init::core_data::init::meta::defs::tsyntax_get_id(name),
        );
        let found = resolve_builtin_doc_name(t, &builtin_ref_get(builtins), x)?;
        Ok(match found.get() {
            Some(a) => LArray::<Prod<Name, Obj>>::cast_ref(a).clone(),
            None => LArray::new(),
        })
    }
}

/// `Linter.checkDeprecatedAt name x` once `name` resolves to the constant `x`, with the identifier
/// hint (`.ident`, the default): in the `*ExpandersForUnsafe` lookups (a deprecated role, code
/// block, directive or command) and in the `name` role (Builtin.lean).
pub(crate) fn check_deprecated_expander(t: &mut TermM<'_>, name: &TSyntax, x: &Name) -> R<()> {
    use lean_types::lean::linter::deprecated::{DeprecationHint, DeprecationHintApi as _};
    crate::elab::linter::deprecated::check_deprecated_at(
        t.inner_mut(),
        name.raw(),
        x,
        DeprecationHint::ident(),
    )
}

/// `roleExpandersForUnsafe roleName`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.roleExpandersForUnsafe",
    boxed
)]
pub fn role_expanders_for_unsafe(
    t: &mut TermM<'_>,
    role_name: TSyntax,
) -> R<LArray<Prod<Name, Obj>>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    expanders_for(
        t,
        &role_name,
        crate::lean_globals::lean::elab::doc_string::DOC_ROLE_EXT.get(),
        crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_ROLES.get(),
        |t, _sz, names| term_eval_const_pairs(t, &names),
    )
}

/// `codeBlockExpandersForUnsafe codeBlockName`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.codeBlockExpandersForUnsafe",
    boxed
)]
pub fn code_block_expanders_for_unsafe(
    t: &mut TermM<'_>,
    code_block_name: TSyntax,
) -> R<LArray<Prod<Name, Obj>>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    expanders_for(
        t,
        &code_block_name,
        crate::lean_globals::lean::elab::doc_string::DOC_CODE_BLOCK_EXT.get(),
        crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_CODE_BLOCKS.get(),
        |t, _sz, names| term_eval_const_pairs(t, &names),
    )
}

/// `directiveExpandersForUnsafe directiveName`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.directiveExpandersForUnsafe",
    boxed
)]
pub fn directive_expanders_for_unsafe(
    t: &mut TermM<'_>,
    directive_name: TSyntax,
) -> R<LArray<Prod<Name, Obj>>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    expanders_for(
        t,
        &directive_name,
        crate::lean_globals::lean::elab::doc_string::DOC_DIRECTIVE_EXT.get(),
        crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_DIRECTIVES.get(),
        |t, _sz, names| term_eval_const_pairs(t, &names),
    )
}

/// `commandExpandersForUnsafe commandName`: as the others, except that a name that does not
/// resolve is looked up among the builtins as itself or under `Lean.Doc` only.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.0.Lean.Doc.commandExpandersForUnsafe",
    boxed
)]
pub fn command_expanders_for_unsafe(
    t: &mut TermM<'_>,
    command_name: TSyntax,
) -> R<LArray<Prod<Name, Obj>>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    if let Some(x) = try_realize(t, &command_name)? {
        check_deprecated_expander(t, &command_name, &x)?;
        let names: LArray<Name> = name_map_get_or_empty(
            &scoped_state(
                crate::lean_globals::lean::elab::doc_string::DOC_COMMAND_EXT.get(),
                term_env(t),
            ),
            &x,
        );
        let builtins: LArray<Prod<Name, Obj>> = name_map_get_or_empty(
            &builtin_ref_get(
                crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_COMMANDS.get(),
            ),
            &x,
        );

        let evaluated = term_eval_const_pairs(t, &names)?;
        Ok(::lean_obj::retype(
            slean_init::core_data::init::data::array::basic::array_append(
                ::lean_obj::retype(evaluated),
                ::lean_obj::retype_ref(&builtins),
            ),
        ))
    } else {
        let x = slean_init::core_data::init::prelude::name_erase_macro_scopes(
            &slean_init::core_data::init::meta::defs::tsyntax_get_id(&command_name),
        );
        let b1 = builtin_ref_get(
            crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_COMMANDS.get(),
        );
        let found = match name_map_get(&b1, &x) {
            Some(v) => Some(v.clone()),
            None => {
                let b2 = builtin_ref_get(
                    crate::lean_globals::lean::elab::doc_string::BUILTIN_DOC_COMMANDS.get(),
                );
                name_map_get(&b2, &name_append(LEAN_DOC.get(), &x)).cloned()
            }
        };
        Ok(match found {
            Some(a) => LArray::<Prod<Name, Obj>>::from_obj(a),
            None => LArray::new(),
        })
    }
}

/// `elabBlocks' level`'s entry (`StateT (TSyntaxArray ``Parser.block) DocM`): the blocks as the
/// state, in and out.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.elabBlocks'", boxed)]
pub fn elab_blocks_prime_entry(
    m: &mut DocM<'_>,
    level: &Nat,
    blocks: Obj,
) -> R<Prod<Prod<LArray<Blk>, LArray<Prt>>, LArray<TSyntax>>> {
    // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
    // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
    // through the ports-compat trampolines (DIFFERENCES.md).
    let blocks = LArray::<TSyntax>::from_obj(blocks);
    let mut st: Vec<TSyntax> = blocks.iter().cloned().collect();
    // A header's level is a small number; a level past `usize` is deeper than any header.
    let level = level.to_small().unwrap_or(usize::MAX);
    let (bs, ps) = elab_blocks_prime(m, level, &mut st)?;
    Ok(Prod::new(
        Prod::new(LArray::from_vec(bs), LArray::from_vec(ps)),
        LArray::from_vec(st),
    ))
}

/// `takeFirst? xs`'s entry.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.takeFirst?", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn take_first_q_entry(xs: &LArray<Obj>) -> LOption<Prod<Obj, LArray<Obj>>> {
    match xs.iter().next() {
        Some(x) => LOption::some(Prod::new(
            x.clone(),
            LArray::from_vec(xs.iter().skip(1).cloned().collect()),
        )),
        None => LOption::none(),
    }
}

/// `fixupInline.getCustom i`'s entry.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.fixupInline.getCustom")]
pub fn fixup_inline_get_custom_entry(i: ElabInline) -> LOption<Obj> {
    match fixup_inline_get_custom(&i) {
        Some(v) => LOption::some(v),
        None => LOption::none(),
    }
}

/// `toString stx` (`instToStringSyntax`: `formatStx stx`, pretty-printed at the default width).
fn syntax_to_string(stx: &lean_types::init::prelude::Syntax) -> LString {
    let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
        stx.clone(),
        LOption::none(),
        false,
    );
    slean_init::core_data::init::data::format::basic::pretty(
        f,
        &Nat::small(120),
        Nat::small(0),
        Nat::small(0),
    )
}

/// `sortSuggestions ss`: by their texts, the strings first and in order, then syntax by its
/// printed form (`Array.qsort`, not stable).
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.sortSuggestions")]
pub fn sort_suggestions(
    ss: LArray<lean_types::lean::meta::hint::Suggestion>,
) -> LArray<lean_types::lean::meta::hint::Suggestion> {
    use lean_types::lean::meta::hint::SuggestionApi as _;
    use lean_types::lean::meta::try_this::{
        SuggestionApi as _, SuggestionText, SuggestionTextView as V,
    };
    let lt = |x: &SuggestionText, y: &SuggestionText| match (x.view(), y.view()) {
        (V::String { a0: s1 }, V::String { a0: s2 }) => s1.as_str() < s2.as_str(),
        (V::String { .. }, _) => true,
        (V::Tsyntax { .. }, V::String { .. }) => false,
        (V::Tsyntax { a1: s1, .. }, V::Tsyntax { a1: s2, .. }) => {
            syntax_to_string(s1.raw()).as_str() < syntax_to_string(s2.raw()).as_str()
        }
        _ => unreachable!("a suggestion text is a string or syntax"),
    };
    let mut v: Vec<lean_types::lean::meta::hint::Suggestion> = ss.iter().cloned().collect();
    qsort(&mut v, &mut |x, y| {
        lt(
            x.to_try_this_suggestion().suggestion(),
            y.to_try_this_suggestion().suggestion(),
        )
    });
    LArray::from_vec(v)
}

/// `mkSuggestion ref hintTitle newStrings`: in interactive mode a hint whose suggestions replace
/// `ref`; in batch mode the hint's title, then each suggestion as the diff of the source's lines
/// it makes.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.mkSuggestion", boxed, red_arg(x0, x1, x2, x3, x5 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn mk_suggestion(
    m: &mut DocM<'_>,
    r#ref: Syntax,
    hint_title: MessageData,
    new_strings: LArray<Prod<LString, Prod<LOption<LString>, LOption<LString>>>>,
) -> R<MessageData> {
    use lean_types::lean::data::position::FileMapApi as _;
    match suggestion_mode(m) {
        SuggestionMode::Interactive => {
            let ss = mk_suggestion_suggestions(&new_strings);
            lift_core(m, |core| {
                crate::meta::hint::exports::message_data_hint(
                    core,
                    hint_title,
                    &ss,
                    LOption::some(r#ref),
                    LOption::none(),
                    false,
                )
            })
        }
        SuggestionMode::Batch => {
            let range = crate::data::vocab::syntax::get_range_q(&r#ref, false);
            let Some(range) = range.get() else {
                return Ok(m!(""));
            };
            let source = get_file_map(m).source().clone();
            let (b, e) = (range.start().clone(), range.stop().clone());
            let zero = lean_types::init::prelude::PosRaw::mk(Nat::small(0));
            let pre = slean_rt::string::utf8_extract(
                &source,
                ::lean_obj::retype_ref(&zero),
                ::lean_obj::retype_ref(&b),
            );
            let end = lean_types::init::prelude::PosRaw::mk(Nat::small(source.as_str().len()));
            let post = slean_rt::string::utf8_extract(
                &source,
                ::lean_obj::retype_ref(&e),
                ::lean_obj::retype_ref(&end),
            );
            let edits = mk_suggestion_edits(&source, &pre, &post, &new_strings);
            let lines =
                ::lean_obj::retype(slean_rt::array::array_to_list(::lean_obj::retype(edits)));
            let joined = crate::data::vocab::message::message_join_sep(lines, m!("\n"));
            Ok(m!(
                "\n\nHint: ",
                hint_title,
                "\n",
                crate::data::vocab::message::indent_d(joined)
            ))
        }
    }
}

names! {
    INLINE_MD_RENDERER_OF = "Lean.Doc.InlineMdRendererOf";
    BLOCK_MD_RENDERER_OF = "Lean.Doc.BlockMdRendererOf";
    MK_INLINE_MD_RENDERER = "Lean.Doc.mkInlineMdRenderer";
    MK_BLOCK_MD_RENDERER = "Lean.Doc.mkBlockMdRenderer";
    INLINE_MD_RENDERER = "Lean.Doc.InlineMdRenderer";
    BLOCK_MD_RENDERER = "Lean.Doc.BlockMdRenderer";
    TYPE_NAME = "TypeName";
    MD_RENDERER = "mdRenderer";
}

/// `mkMdRendererWrapper decl isInline`: for a custom element's renderer `decl : InlineMdRendererOf
/// X` (`BlockMdRendererOf X`), the type name of `X` and the new definition `decl.mdRenderer`, the
/// renderer wrapped by `mkInlineMdRenderer` (`mkBlockMdRenderer`).
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.mkMdRendererWrapper", boxed)]
pub fn mk_md_renderer_wrapper(
    m: &mut lean_types::monad::MetaM<'_>,
    decl: Name,
    is_inline: bool,
) -> R<Prod<Name, Name>> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, DefinitionSafety, DefinitionVal,
        DefinitionValApi, ReducibilityHints, ReducibilityHintsApi,
    };
    let of_name = if is_inline {
        INLINE_MD_RENDERER_OF.get()
    } else {
        BLOCK_MD_RENDERER_OF.get()
    }
    .clone();
    let mk_name = if is_inline {
        MK_INLINE_MD_RENDERER.get()
    } else {
        MK_BLOCK_MD_RENDERER.get()
    }
    .clone();
    let wrapper_ty = crate::data::vocab::expr::mk_const(
        if is_inline {
            INLINE_MD_RENDERER.get()
        } else {
            BLOCK_MD_RENDERER.get()
        }
        .clone(),
        List::nil(),
    );
    let info = crate::doc::log::get_const_info(m, &decl)?;
    let t = crate::data::vocab::declaration::ci_type(&info);
    if !crate::data::vocab::expr::is_app_of_arity(&t, &of_name, Nat::small(1)) {
        let msg = m!(
            "`",
            crate::data::vocab::message_format::of_const_name_port(decl.clone(), false),
            "` must have type `",
            crate::data::vocab::message_format::of_const_name_port(of_name, false),
            " X` for custom elements of type `X`"
        );
        return meta_throw(m, msg);
    }
    let elem_ty = crate::data::vocab::expr::app_arg_bang(&t);
    let whnf = crate::meta::imports::whnf_r(m, elem_ty.clone())?;
    let Some(key) =
        crate::data::vocab::expr::const_name_q(&crate::data::vocab::expr::get_app_fn(&whnf))
            .get()
            .cloned()
    else {
        let msg = m!(
            "the custom element type",
            crate::data::vocab::message_format::indent_expr_port(elem_ty.clone()),
            "\nof `",
            crate::data::vocab::message_format::of_const_name_port(decl.clone(), false),
            "` must be a named type"
        );
        return meta_throw(m, msg);
    };
    try_catch(
        m,
        |m| {
            let ty = crate::meta::app_builder::mk_app_m(m, TYPE_NAME.get(), &[elem_ty.clone()])?;
            crate::meta::synth_instance::synth_instance(m, ty, None).map(drop)
        },
        |m, _| {
            use lean_types::lean::message::MessageDataApi as _;
            let msg = MessageData::compose(
                m!(
                    "the custom element type",
                    crate::data::vocab::message_format::indent_expr_port(elem_ty.clone()),
                    "\nof `",
                    crate::data::vocab::message_format::of_const_name_port(decl.clone(), false),
                    "` needs a `TypeName` instance."
                ),
                crate::data::vocab::message::message_hint_prime(m!("Add `deriving TypeName`")),
            );
            meta_throw(m, msg)
        },
    )?;
    let wrapper_val = crate::meta::app_builder::mk_app_m(
        m,
        &mk_name,
        &[
            elem_ty,
            crate::data::vocab::expr::mk_const(decl.clone(), List::nil()),
        ],
    )?;
    let wrapper_name = name_append(&decl, MD_RENDERER.get());
    let mark_meta = crate::compiler_ir::compiler::meta_attr::is_marked_meta(m.inner().env(), decl);
    let val = DefinitionVal::mk(
        ConstantVal::mk(wrapper_name.clone(), List::nil(), wrapper_ty),
        wrapper_val,
        ReducibilityHints::regular(0),
        DefinitionSafety::Safe,
        List::cons(wrapper_name.clone(), List::nil()),
    );
    crate::env::add_decl::add_and_compile(
        m.inner_mut(),
        Declaration::defn_decl(val),
        true,
        mark_meta,
    )?;
    Ok(Prod::new(key, wrapper_name))
}

/// The constants of `Lean.Elab.DocString` (spec 002 FR16): built once, by the generated
/// globals.
pub mod constants {
    use lean_obj::LString;
    use lean_types::init::prelude::Name;
    use lean_types::lean::expr::{Expr, ExprApi};
    use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};

    use crate::core::rt::names::name_fresh;

    fn view_spec(ty: &[&str], f: &[&str]) -> LOption<Prod<Expr, Name>> {
        LOption::some(Prod::new(
            Expr::r#const(name_fresh(ty), List::nil()),
            name_fresh(f),
        ))
    }

    /// `roleViewSpec`: `some (.const ``RoleView [], ``Lean.Doc.roleView)`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.roleViewSpec",
        module = "Lean.Elab.DocString"
    )]
    pub fn role_view_spec() -> LOption<Prod<Expr, Name>> {
        view_spec(&["Lean", "Doc", "RoleView"], &["Lean", "Doc", "roleView"])
    }

    /// `directiveViewSpec`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.directiveViewSpec",
        module = "Lean.Elab.DocString"
    )]
    pub fn directive_view_spec() -> LOption<Prod<Expr, Name>> {
        view_spec(
            &["Lean", "Doc", "DirectiveView"],
            &["Lean", "Doc", "directiveView"],
        )
    }

    /// `codeBlockViewSpec`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.codeBlockViewSpec",
        module = "Lean.Elab.DocString"
    )]
    pub fn code_block_view_spec() -> LOption<Prod<Expr, Name>> {
        view_spec(
            &["Lean", "Doc", "CodeBlockView"],
            &["Lean", "Doc", "codeBlockView"],
        )
    }

    /// `commandViewSpec`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.DocString.0.Lean.Doc.commandViewSpec",
        module = "Lean.Elab.DocString"
    )]
    pub fn command_view_spec() -> LOption<Prod<Expr, Name>> {
        view_spec(
            &["Lean", "Doc", "CommandView"],
            &["Lean", "Doc", "commandView"],
        )
    }

    mod paps {
        lean_obj::import! {
            /// The method of `instToMessageDataDocArg`.
            pub pap fn to_message_data_doc_arg() -> lean_obj::closure::Closure = "l_Lean_Doc_instToMessageDataDocArg___lam__0" / 1;
        }
    }

    /// `instToMessageDataDocArg`'s method (`toMessageData`): the argument's syntax.
    #[lean_obj::lean_export("Lean.Doc.instToMessageDataDocArg._lam_0")]
    pub fn inst_to_message_data_doc_arg_lam_0(a: lean_obj::Obj) -> lean_obj::Obj {
        use lean_types::init::prelude::TSyntaxApi as _;
        use lean_types::lean::elab::doc_string::{DocArg, DocArgView};
        let a = DocArg::from_obj(a);
        let stx = match a.view() {
            DocArgView::Ident { val } | DocArgView::Num { val } | DocArgView::Str { val } => {
                val.raw().clone()
            }
            DocArgView::_Phantom(..) => unreachable!(),
        };
        crate::data::vocab::message_format::of_syntax(stx).into_obj()
    }

    /// `instToMessageDataDocArg`.
    #[lean_obj::lean_export("Lean.Doc.instToMessageDataDocArg", module = "Lean.Elab.DocString")]
    pub fn inst_to_message_data_doc_arg()
    -> lean_types::lean::message::ToMessageData<lean_types::lean::elab::doc_string::DocArg> {
        use lean_obj::Value as _;
        lean_types::lean::message::ToMessageData::from_obj(
            paps::to_message_data_doc_arg().into_obj(),
        )
    }

    mod from_doc_arg_paps {
        lean_obj::import! {
            pub pap fn ident() -> lean_obj::closure::Closure = "l_Lean_Doc_instFromDocArgIdent___private__1___boxed" / 8;
            pub pap fn string() -> lean_obj::closure::Closure = "l_Lean_Doc_instFromDocArgString___private__1___boxed" / 8;
            pub pap fn str_lit() -> lean_obj::closure::Closure = "l_Lean_Doc_instFromDocArgStrLit___private__1___boxed" / 8;
            pub pap fn nat() -> lean_obj::closure::Closure = "l_Lean_Doc_instFromDocArgNat___private__1___boxed" / 8;
            pub pap fn num_lit() -> lean_obj::closure::Closure = "l_Lean_Doc_instFromDocArgNumLit___private__1___boxed" / 8;
            pub pap fn data_value() -> lean_obj::closure::Closure = "l_Lean_Doc_instFromDocArgDataValue___private__1___boxed" / 8;
            pub pap fn bool() -> lean_obj::closure::Closure = "l_Lean_Doc_instFromDocArgBool___private__1___boxed" / 8;
            pub pap fn message_severity() -> lean_obj::closure::Closure = "l_Lean_Doc_instFromDocArgMessageSeverity___private__1___boxed" / 8;
        }
    }

    /// A `FromDocArg` instance: its method (the ported `fromDocArg`) as a closure.
    fn from_doc_arg_inst<T: lean_obj::Value>(
        c: lean_obj::closure::Closure,
    ) -> lean_types::lean::elab::doc_string::FromDocArg<T> {
        use lean_obj::Value as _;
        lean_types::lean::elab::doc_string::FromDocArg::from_obj(c.into_obj())
    }

    /// `instFromDocArgIdent`.
    #[lean_obj::lean_export("Lean.Doc.instFromDocArgIdent", module = "Lean.Elab.DocString")]
    pub fn inst_from_doc_arg_ident()
    -> lean_types::lean::elab::doc_string::FromDocArg<lean_types::init::prelude::TSyntax> {
        from_doc_arg_inst(from_doc_arg_paps::ident())
    }
    /// `instFromDocArgString`.
    #[lean_obj::lean_export("Lean.Doc.instFromDocArgString", module = "Lean.Elab.DocString")]
    pub fn inst_from_doc_arg_string() -> lean_types::lean::elab::doc_string::FromDocArg<LString> {
        from_doc_arg_inst(from_doc_arg_paps::string())
    }
    /// `instFromDocArgStrLit`.
    #[lean_obj::lean_export("Lean.Doc.instFromDocArgStrLit", module = "Lean.Elab.DocString")]
    pub fn inst_from_doc_arg_str_lit()
    -> lean_types::lean::elab::doc_string::FromDocArg<lean_types::init::prelude::TSyntax> {
        from_doc_arg_inst(from_doc_arg_paps::str_lit())
    }
    /// `instFromDocArgNat`.
    #[lean_obj::lean_export("Lean.Doc.instFromDocArgNat", module = "Lean.Elab.DocString")]
    pub fn inst_from_doc_arg_nat() -> lean_types::lean::elab::doc_string::FromDocArg<lean_obj::Nat>
    {
        from_doc_arg_inst(from_doc_arg_paps::nat())
    }
    /// `instFromDocArgNumLit`.
    #[lean_obj::lean_export("Lean.Doc.instFromDocArgNumLit", module = "Lean.Elab.DocString")]
    pub fn inst_from_doc_arg_num_lit()
    -> lean_types::lean::elab::doc_string::FromDocArg<lean_types::init::prelude::TSyntax> {
        from_doc_arg_inst(from_doc_arg_paps::num_lit())
    }
    /// `instFromDocArgDataValue`.
    #[lean_obj::lean_export("Lean.Doc.instFromDocArgDataValue", module = "Lean.Elab.DocString")]
    pub fn inst_from_doc_arg_data_value()
    -> lean_types::lean::elab::doc_string::FromDocArg<lean_types::lean::data::kv_map::DataValue>
    {
        from_doc_arg_inst(from_doc_arg_paps::data_value())
    }
    /// `instFromDocArgBool`.
    #[lean_obj::lean_export("Lean.Doc.instFromDocArgBool", module = "Lean.Elab.DocString")]
    pub fn inst_from_doc_arg_bool()
    -> lean_types::lean::elab::doc_string::FromDocArg<lean_types::Boxed<bool>> {
        from_doc_arg_inst(from_doc_arg_paps::bool())
    }
    /// `instFromDocArgMessageSeverity`.
    #[lean_obj::lean_export(
        "Lean.Doc.instFromDocArgMessageSeverity",
        module = "Lean.Elab.DocString"
    )]
    pub fn inst_from_doc_arg_message_severity() -> lean_types::lean::elab::doc_string::FromDocArg<
        lean_types::Boxed<lean_types::lean::message::MessageSeverity>,
    > {
        from_doc_arg_inst(from_doc_arg_paps::message_severity())
    }

    mod monad_lift_paps {
        lean_obj::import! {
            pub pap fn monad_lift() -> lean_obj::closure::Closure = "l_Lean_Doc_instMonadLiftTermElabMDocM___private__1___boxed" / 12;
        }
    }

    /// `instMonadLiftTermElabMDocM`: its `monadLift` (the ported method) as a closure.
    #[lean_obj::lean_export("Lean.Doc.instMonadLiftTermElabMDocM", module = "Lean.Elab.DocString")]
    pub fn inst_monad_lift_term_elab_m_doc_m() -> lean_obj::Obj {
        // version-diff 4.35..4.36 (V4_36): v4.36 rewrites Verso doc-string elaboration over its new
        // Verso parser; opt-in Verso doc strings (`doc.verso`) on v4.35 and older run this v4.36 code
        // through the ports-compat trampolines (DIFFERENCES.md).
        use lean_obj::Value as _;
        monad_lift_paps::monad_lift().into_obj()
    }

    // `instMonadStateOfInternalStateDocM` and `instMonadStateOfStateDocM` are StateRefT's
    // instance (`inferInstanceAs`): get, set and modifyGet on DocM's two state references (the
    // first after the unboxed Context holds InternalState, the second State).

    type R = lean_types::init::system::st::Ref<lean_obj::Obj, lean_obj::Obj>;

    fn st_ref(r: &lean_obj::Obj) -> &R {
        use lean_obj::Value as _;
        R::cast_ref(r)
    }

    /// `EST.Out.ok v`.
    fn est_ok(v: lean_obj::Obj) -> lean_obj::Obj {
        lean_obj::Obj::new_ctor(0, [v], 0).finish()
    }

    fn ref_get(r: &lean_obj::Obj) -> lean_obj::Obj {
        est_ok(lean_types::externs::init::system::st::r_ref_get_(st_ref(r)))
    }

    fn ref_set(r: &lean_obj::Obj, v: lean_obj::Obj) -> lean_obj::Obj {
        drop(lean_types::externs::init::system::st::r_ref_swap(
            st_ref(r),
            v,
        ));
        est_ok(lean_obj::Obj::boxed(0))
    }

    fn ref_modify_get(r: &lean_obj::Obj, f: lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        let old: lean_obj::Obj = lean_types::externs::init::system::st::r_ref_take(st_ref(r));
        let p = lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(
            lean_obj::closure::Closure::cast_ref(&f).apply1(old),
        );
        use lean_types::ProdApi as _;
        let (a, s) = (p.fst().clone(), p.snd().clone());
        drop(lean_types::externs::init::system::st::r_ref_put_(
            st_ref(r),
            s,
        ));
        est_ok(a)
    }

    /// `instMonadStateOfInternalStateDocM`'s `get`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Doc.instMonadStateOfInternalStateDocM._lam_0", world, boxed)]
    pub fn internal_state_get(
        _ctx: u8,
        r1: &lean_obj::Obj,
        _r2: &lean_obj::Obj,
        _a: &lean_obj::Obj,
        _b: &lean_obj::Obj,
        _c: &lean_obj::Obj,
        _d: &lean_obj::Obj,
        _e: &lean_obj::Obj,
        _f: &lean_obj::Obj,
    ) -> lean_obj::Obj {
        ref_get(r1)
    }

    /// `instMonadStateOfInternalStateDocM`'s `set`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Doc.instMonadStateOfInternalStateDocM._lam_1", world, boxed)]
    pub fn internal_state_set(
        v: lean_obj::Obj,
        _ctx: u8,
        r1: &lean_obj::Obj,
        _r2: &lean_obj::Obj,
        _a: &lean_obj::Obj,
        _b: &lean_obj::Obj,
        _c: &lean_obj::Obj,
        _d: &lean_obj::Obj,
        _e: &lean_obj::Obj,
        _f: &lean_obj::Obj,
    ) -> lean_obj::Obj {
        ref_set(r1, v)
    }

    /// `instMonadStateOfInternalStateDocM`'s `modifyGet`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Doc.instMonadStateOfInternalStateDocM._lam_2", erased = [0], world, boxed)]
    pub fn internal_state_modify_get(
        f: lean_obj::Obj,
        _ctx: u8,
        r1: &lean_obj::Obj,
        _r2: &lean_obj::Obj,
        _a: &lean_obj::Obj,
        _b: &lean_obj::Obj,
        _c: &lean_obj::Obj,
        _d: &lean_obj::Obj,
        _e: &lean_obj::Obj,
        _g: &lean_obj::Obj,
    ) -> lean_obj::Obj {
        ref_modify_get(r1, f)
    }

    /// `instMonadStateOfStateDocM`'s `get`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Doc.instMonadStateOfStateDocM._lam_0", world, boxed)]
    pub fn state_get(
        _ctx: u8,
        _r1: &lean_obj::Obj,
        r2: &lean_obj::Obj,
        _a: &lean_obj::Obj,
        _b: &lean_obj::Obj,
        _c: &lean_obj::Obj,
        _d: &lean_obj::Obj,
        _e: &lean_obj::Obj,
        _f: &lean_obj::Obj,
    ) -> lean_obj::Obj {
        ref_get(r2)
    }

    /// `instMonadStateOfStateDocM`'s `set`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Doc.instMonadStateOfStateDocM._lam_1", world, boxed)]
    pub fn state_set(
        v: lean_obj::Obj,
        _ctx: u8,
        _r1: &lean_obj::Obj,
        r2: &lean_obj::Obj,
        _a: &lean_obj::Obj,
        _b: &lean_obj::Obj,
        _c: &lean_obj::Obj,
        _d: &lean_obj::Obj,
        _e: &lean_obj::Obj,
        _f: &lean_obj::Obj,
    ) -> lean_obj::Obj {
        ref_set(r2, v)
    }

    /// `instMonadStateOfStateDocM`'s `modifyGet`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Doc.instMonadStateOfStateDocM._lam_2", erased = [0], world, boxed)]
    pub fn state_modify_get(
        f: lean_obj::Obj,
        _ctx: u8,
        _r1: &lean_obj::Obj,
        r2: &lean_obj::Obj,
        _a: &lean_obj::Obj,
        _b: &lean_obj::Obj,
        _c: &lean_obj::Obj,
        _d: &lean_obj::Obj,
        _e: &lean_obj::Obj,
        _g: &lean_obj::Obj,
    ) -> lean_obj::Obj {
        ref_modify_get(r2, f)
    }

    mod state_paps {
        lean_obj::import! {
            pub pap fn internal_get() -> lean_obj::closure::Closure = "l_Lean_Doc_instMonadStateOfInternalStateDocM___lam__0___boxed" / 10;
            pub pap fn internal_set() -> lean_obj::closure::Closure = "l_Lean_Doc_instMonadStateOfInternalStateDocM___lam__1___boxed" / 11;
            pub pap fn internal_modify_get() -> lean_obj::closure::Closure = "l_Lean_Doc_instMonadStateOfInternalStateDocM___lam__2___boxed" / 12;
            pub pap fn get() -> lean_obj::closure::Closure = "l_Lean_Doc_instMonadStateOfStateDocM___lam__0___boxed" / 10;
            pub pap fn set() -> lean_obj::closure::Closure = "l_Lean_Doc_instMonadStateOfStateDocM___lam__1___boxed" / 11;
            pub pap fn modify_get() -> lean_obj::closure::Closure = "l_Lean_Doc_instMonadStateOfStateDocM___lam__2___boxed" / 12;
        }
    }

    /// `MonadStateOf.mk get set modifyGet`.
    fn monad_state_of(
        get: lean_obj::closure::Closure,
        set: lean_obj::closure::Closure,
        modify_get: lean_obj::closure::Closure,
    ) -> lean_obj::Obj {
        use lean_obj::Value as _;
        lean_obj::Obj::new_ctor(
            0,
            [get.into_obj(), set.into_obj(), modify_get.into_obj()],
            0,
        )
        .finish()
    }

    /// `instMonadStateOfInternalStateDocM`.
    #[lean_obj::lean_export(
        "Lean.Doc.instMonadStateOfInternalStateDocM",
        module = "Lean.Elab.DocString"
    )]
    pub fn inst_monad_state_of_internal_state_doc_m() -> lean_obj::Obj {
        monad_state_of(
            state_paps::internal_get(),
            state_paps::internal_set(),
            state_paps::internal_modify_get(),
        )
    }

    /// `instMonadStateOfStateDocM`.
    #[lean_obj::lean_export("Lean.Doc.instMonadStateOfStateDocM", module = "Lean.Elab.DocString")]
    pub fn inst_monad_state_of_state_doc_m() -> lean_obj::Obj {
        monad_state_of(
            state_paps::get(),
            state_paps::set(),
            state_paps::modify_get(),
        )
    }

    mod param_paps {
        lean_obj::import! {
            pub pap fn option(erased: lean_obj::Obj, inst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instFromDocArgOption___private__1___boxed" / 10;
            pub pap fn with_syntax(erased: lean_obj::Obj, inst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instFromDocArgWithSyntax___private__1___boxed" / 10;
        }
    }

    /// `instFromDocArgOption [FromDocArg α]`: its ported method over the given instance.
    #[lean_obj::lean_export("Lean.Doc.instFromDocArgOption", erased = [0], red_arg(x1))]
    pub fn inst_from_doc_arg_option(
        inst: lean_types::lean::elab::doc_string::FromDocArg<lean_obj::Obj>,
    ) -> lean_types::lean::elab::doc_string::FromDocArg<LOption<lean_obj::Obj>> {
        from_doc_arg_inst(param_paps::option(lean_obj::Obj::boxed(0), inst.into_obj()))
    }

    /// `instFromDocArgWithSyntax [FromDocArg α]`: its ported method over the given instance.
    #[lean_obj::lean_export("Lean.Doc.instFromDocArgWithSyntax", erased = [0], red_arg(x1))]
    pub fn inst_from_doc_arg_with_syntax(
        inst: lean_types::lean::elab::doc_string::FromDocArg<lean_obj::Obj>,
    ) -> lean_types::lean::elab::doc_string::FromDocArg<
        lean_types::lean::elab::doc_string::WithSyntax<lean_obj::Obj>,
    > {
        from_doc_arg_inst(param_paps::with_syntax(
            lean_obj::Obj::boxed(0),
            inst.into_obj(),
        ))
    }
}

/// `nameOrBuiltinName x` (private): `x` when the environment has it, else `` `Lean.Doc ++ x ``.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.nameOrBuiltinName", erased = [0], red_arg(x1, x2, x3))]
pub fn name_or_builtin_name_generic(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<Obj>,
    x: Name,
) -> Obj {
    use lean_types::lean::environment::MonadEnvApi as _;
    let pure = inst_monad.to_applicative().to_pure().pure().clone();
    let k = Closure::from_fn_with(vec![x.into_obj(), pure], 1, |c, mut args| {
        let env = lean_types::lean::environment::LeanEnvironment::from_obj(
            args.pop().expect("the environment"),
        );
        let x = Name::from_obj(c[0].clone());
        let n = if crate::env::environment::contains(env, x.clone(), true) {
            x
        } else {
            slean_init::core_data::init::prelude::name_append(LEAN_DOC.get().clone(), x)
        };
        Closure::cast_ref(&c[1]).apply2(Obj::boxed(0), n.into_obj())
    });
    Closure::cast_ref(inst_monad.to_bind().bind()).apply4(
        Obj::boxed(0),
        Obj::boxed(0),
        inst_env.get_env().clone(),
        k.into_obj(),
    )
}

/// `mkFreshFVarId` in `TermElabM` (Core's name generator, lifted).
pub(crate) fn mk_fresh_fvar_id_term(t: &mut TermM<'_>) -> R<lean_types::lean::expr::FVarId> {
    use crate::meta::basic::MetaOps as _;
    Ok(t.inner_mut().mk_fresh_fvar_id())
}

/// `mvarId.assign val` in `TermElabM` (`MetaM`'s, lifted).
pub(crate) fn mvar_id_assign_term(
    t: &mut TermM<'_>,
    mvar_id: lean_types::lean::expr::MVarId,
    val: lean_types::lean::expr::Expr,
) -> R<()> {
    crate::meta::imports::mvar_id_assign(t.inner_mut(), mvar_id, val)
}

/// `consts.find? n` of the environment's constant map (`map₂` first: v4.36's `SMap.find?` in stage 2,
/// v4.37's `ConstMap.find?`).
pub(crate) fn smap_find_const(
    consts: &Obj,
    n: &Name,
) -> LOption<lean_types::lean::declaration::ConstantInfo> {
    use slean_rt::containers::const_map::ConstMapExt as _;
    let m = lean_types::compat::KernelConstants::cast_ref(consts);
    LOption::from_option(m.find(n).cloned())
}

/// `consts.toList` of the environment's constant map (its `fold`, each entry consed onto the list:
/// v4.36's `SMap.toList`, v4.37's `ConstMap.toList`, imported constants first in their tries' order).
pub(crate) fn smap_const_list(
    consts: &Obj,
) -> lean_types::List<lean_types::Prod<Name, lean_types::lean::declaration::ConstantInfo>> {
    use slean_rt::containers::const_map::ConstMapExt as _;
    let m = lean_types::compat::KernelConstants::cast_ref(consts);
    m.fold(lean_types::List::nil(), |l, k, v| {
        lean_types::List::cons(lean_types::Prod::new(k.clone(), v.clone()), l)
    })
}

/// `addCompletionInfo info` at `DocM`: `pushInfoLeaf (.ofCompletionInfo info)`.
pub(crate) fn add_completion_info(
    m: &mut DocM<'_>,
    info: lean_types::lean::elab::info_tree::types::CompletionInfo,
) -> R<()> {
    use lean_types::lean::elab::info_tree::types::InfoApi as _;
    push_info_leaf(m, Info::of_completion_info(info));
    Ok(())
}

/// `addConstInfo stx n expectedType?` at a `TermElabM`-based monad: a term info leaf for the
/// constant (`mkConstWithLevelParams n`, the empty local context, no elaborator).
pub(crate) fn add_const_info<'a, H: crate::doc::log::ErrorContext<'a>>(
    h: &mut H,
    term: impl FnOnce(&mut H) -> &mut TermM<'a>,
    stx: Syntax,
    n: Name,
    expected_type: LOption<lean_types::lean::expr::Expr>,
) -> R<()> {
    use lean_types::lean::elab::info_tree::types::{
        ElabInfo, ElabInfoApi as _, InfoApi as _, TermInfo, TermInfoApi as _,
    };
    // `mkConstWithLevelParams n`: `getConstVal n` (`findConstVal?`, else `throwUnknownConstant`),
    // then `mkConst n (info.levelParams.map mkLevelParam)`.
    let env = {
        use crate::core::rt::core_m::CoreOps as _;
        h.trace_core().env().clone()
    };
    let val = crate::env::environment::find_const_val_q(env, n.clone(), false);
    let Some(val) = val.get().cloned() else {
        return crate::doc::log::throw_unknown_constant(h, &n);
    };
    let levels: Vec<lean_types::lean::level::Level> = val
        .level_params()
        .iter()
        .map(|p| lean_types::lean::level::Level::param(p.clone()))
        .collect();
    let e = lean_types::lean::expr::Expr::r#const(n, lean_types::List::from_vec(levels));
    let ti = TermInfo::mk(
        ElabInfo::mk(Name::anonymous(), stx),
        crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        expected_type,
        e,
        false,
        false,
    );
    crate::elab::info_tree::main::push_info_leaf(term(h), Info::of_term_info(ti));
    Ok(())
}

/// `getDeclarationRange? stx` (Lean/Elab/DeclarationRange.lean) at `DocM`: the syntax's range in
/// the file (`DeclarationRange.ofStringPositions`), if it has one.
pub(crate) fn get_declaration_range_q(
    m: &mut DocM<'_>,
    stx: &Syntax,
) -> R<LOption<lean_types::lean::data::declaration_range::DeclarationRange>> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::syntax::RangeApi as _;
    let Some(range) = crate::data::vocab::syntax::get_range_q(stx, false)
        .get()
        .cloned()
    else {
        return Ok(LOption::none());
    };
    let file_map = term(m).inner().inner().ctx().to_cold().file_map().clone();
    Ok(LOption::some(
        crate::data::data::lsp_utf16::of_string_positions(file_map, range.start(), range.stop()),
    ))
}

/// `evalConst _ n` (Lean/MonadEnv.lean) at `TermElabM`: an abort when the constant failed to
/// compile, else the environment's `evalConst` (meta checked), its error thrown (`ofExcept`).
fn term_eval_const(t: &mut TermM<'_>, n: &Name) -> R<Obj> {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::exception::ExceptionApi as _;
    let env = term_env(t);
    if crate::compiler_ir::compiler::ir::compiler_m::has_compile_error(env.clone(), n.clone()) {
        // `Elab.throwAbortCommand`.
        return Err(Exception::internal(
            crate::lean_globals::lean::elab::exception::ABORT_COMMAND_EXCEPTION_ID
                .get()
                .clone(),
            lean_types::lean::data::kv_map::KVMap::from_obj(Obj::boxed(0)),
        ));
    }
    // `getOptions` (CoreM's: checked inside a computation recording its dependencies).
    let opts = crate::core::rt::compat::core_ctx_checked_options(t.inner().inner().ctx());
    match crate::env::environment::eval_const(&env, &opts, n, true).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => crate::doc::log::throw_error(
            t,
            crate::data::vocab::message_format::string_to_message_data_port(a0.clone()),
        ),
        _ => unreachable!("an Except is an error or a value"),
    }
}

/// `names.mapM (evalConst _)` at `TermElabM`.
fn term_eval_consts(t: &mut TermM<'_>, names: &LArray<Name>) -> R<LArray<Obj>> {
    let mut out = Vec::with_capacity(names.len());
    for n in names.iter() {
        out.push(term_eval_const(t, n)?);
    }
    Ok(LArray::from_vec(out))
}

/// `names.mapM fun x => do return (x, ← evalConst _ x)` at `TermElabM`.
fn term_eval_const_pairs(t: &mut TermM<'_>, names: &LArray<Name>) -> R<LArray<Prod<Name, Obj>>> {
    let mut out = Vec::with_capacity(names.len());
    for n in names.iter() {
        let v = term_eval_const(t, n)?;
        out.push(Prod::new(n.clone(), v));
    }
    Ok(LArray::from_vec(out))
}

/// `mkSuggestion`'s interactive suggestions: `newStrings.map fun (s, preInfo?, postInfo?) =>
/// { suggestion := s, preInfo?, postInfo? }` (a `Hint.Suggestion` over its `TryThis.Suggestion`,
/// every other field its default).
fn mk_suggestion_suggestions(
    new_strings: &LArray<Prod<LString, Prod<LOption<LString>, LOption<LString>>>>,
) -> LArray<lean_types::lean::meta::hint::Suggestion> {
    let none = || Obj::boxed(0);
    LArray::from_vec(
        new_strings
            .iter()
            .map(|p| {
                // `SuggestionText.string s`.
                let text = Obj::new_ctor(1, [p.fst().clone().into_obj()], 0).finish();
                let try_this = Obj::new_ctor(
                    0,
                    [
                        text,
                        p.snd().fst().clone().into_obj(),
                        p.snd().snd().clone().into_obj(),
                        none(),
                        none(),
                        none(),
                    ],
                    0,
                )
                .finish();
                lean_types::lean::meta::hint::Suggestion::from_obj(
                    Obj::new_ctor(0, [try_this, none(), none()], 1)
                        .u8(0, 0)
                        .finish(),
                )
            })
            .collect(),
    )
}

/// `mkSuggestion`'s batch edits: for each new string `s`, the source's lines diffed against the
/// source with the reference's range replaced by `s` (`diff`, the skips dropped,
/// `Diff.linesToString`).
fn mk_suggestion_edits(
    source: &LString,
    pre: &LString,
    post: &LString,
    new_strings: &LArray<Prod<LString, Prod<LOption<LString>, LOption<LString>>>>,
) -> LArray<MessageData> {
    use lean_types::lean::util::diff::Action;
    use lean_types::{Boxed, BoxedApi as _};
    let split = |t: &str| LArray::from_vec(t.split('\n').map(LString::new).collect::<Vec<_>>());
    // `BEq String` (`decEq`), `Inhabited String` (`""`) and `ToString String` (the identity).
    let beq = || {
        lean_types::init::prelude::BEq::<LString>::from_obj(
            lean_obj::closure::Closure::from_fn_with(vec![], 2, |_, a| {
                Obj::boxed(
                    (LString::cast_ref(&a[0]).as_str() == LString::cast_ref(&a[1]).as_str())
                        as usize,
                )
            })
            .into_obj(),
        )
    };
    let inhabited =
        || lean_types::init::prelude::Inhabited::<LString>::from_obj(LString::new("").into_obj());
    let to_string = || {
        lean_types::init::data::to_string::basic::ToString::<LString>::from_obj(
            lean_obj::closure::Closure::from_fn_with(vec![], 1, |_, mut a| a.remove(0)).into_obj(),
        )
    };
    let lines = split(source.as_str());
    LArray::from_vec(
        new_strings
            .iter()
            .map(|p| {
                let s2 = format!("{}{}{}", pre.as_str(), p.fst().as_str(), post.as_str());
                let d: LArray<Prod<Boxed<Action>, LString>> =
                    lean_obj::retype(crate::data::util::diff::diff(
                        lean_obj::retype(beq()),
                        lean_obj::retype(
                            slean_init::lean_globals::init::prelude::INST_HASHABLE_STRING
                                .get()
                                .clone(),
                        ),
                        lean_obj::retype(inhabited()),
                        lean_obj::retype(lines.clone()),
                        lean_obj::retype(split(&s2)),
                    ));
                let kept: Vec<Prod<Boxed<Action>, LString>> = d
                    .iter()
                    .filter(|e| e.fst().get() != Action::Skip)
                    .cloned()
                    .collect();
                let text = crate::data::util::diff::lines_to_string(
                    lean_obj::retype(to_string()),
                    lean_obj::retype(LArray::from_vec(kept)),
                );
                crate::data::vocab::message_format::string_to_message_data_port(text)
            })
            .collect(),
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.2947527990._hygCtx._hyg.8", module = "Lean.Elab.DocString")] pub c_private_lean_elab_docstring_0_lean_doc_instimpl_lean_elab_docstring_2947527990_hygctx_hyg_8 "_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.2947527990._hygCtx._hyg.8" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.DocString.0.Lean.Doc.ElabFootnote")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.instTypeNameElabFootnote", module = "Lean.Elab.DocString")] pub c_private_lean_elab_docstring_0_lean_doc_insttypenameelabfootnote "_private.Lean.Elab.DocString.0.Lean.Doc.instTypeNameElabFootnote" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.DocString.0.Lean.Doc.ElabFootnote")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.3059754301._hygCtx._hyg.10", module = "Lean.Elab.DocString")] pub c_private_lean_elab_docstring_0_lean_doc_instimpl_lean_elab_docstring_3059754301_hygctx_hyg_10 "_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.3059754301._hygCtx._hyg.10" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.DocString.0.Lean.Doc.ElabImage")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.instTypeNameElabImage", module = "Lean.Elab.DocString")] pub c_private_lean_elab_docstring_0_lean_doc_insttypenameelabimage "_private.Lean.Elab.DocString.0.Lean.Doc.instTypeNameElabImage" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.DocString.0.Lean.Doc.ElabImage")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.316072650._hygCtx._hyg.8", module = "Lean.Elab.DocString")] pub c_private_lean_elab_docstring_0_lean_doc_instimpl_lean_elab_docstring_316072650_hygctx_hyg_8 "_private.Lean.Elab.DocString.0.Lean.Doc.instImpl._@.Lean.Elab.DocString.316072650._hygCtx._hyg.8" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.DocString.0.Lean.Doc.ElabLink")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.instTypeNameElabLink", module = "Lean.Elab.DocString")] pub c_private_lean_elab_docstring_0_lean_doc_insttypenameelablink "_private.Lean.Elab.DocString.0.Lean.Doc.instTypeNameElabLink" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Elab.DocString.0.Lean.Doc.ElabLink")) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "doc_string/derived.rs"]
pub mod derived;
