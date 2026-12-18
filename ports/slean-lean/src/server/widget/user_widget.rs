//! Port of Lean v4.36.0's `src/Lean/Widget/UserWidget.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API, first part: the widget module registry and panel widgets
//! (`addBuiltinModule`, `evalPanelWidgets`, `WidgetInstance.ofHash`, `savePanelWidgetInfo`,
//! `widgetInfosAt?`) and the RPC procedures `getWidgetSource` and `getWidgets` (with
//! `evalUserWidgetDefinition` in `MetaM`). The attributes, the RPC instances, the derived JSON
//! instances (lean-derive's, never hand ports) and the monad-generic panel widget
//! helpers stay compiled.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::lsp::basic_aux::PositionApi as _;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::types::{
    Info, InfoTree, InfoView, UserWidgetInfo, UserWidgetInfoApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::widget::types::{
    Module, ModuleApi as _, WidgetInstance, WidgetInstanceApi as _,
};
use lean_types::lean::widget::user_widget::{PanelWidgetsExtEntry, PanelWidgetsExtEntryView};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::{CoreM, MetaM};
use lean_types::prelude::*;
use lean_types::{Boxed, List, Prod};
use slean_rt::containers::TreeMapExt as _;
use std::cmp::Ordering;

pub(crate) type Hash = Boxed<u64>;

pub(crate) fn cmp_hash(a: &Hash, b: &Hash) -> Ordering {
    a.get().cmp(&b.get())
}

pub(crate) fn builtin_modules_ref() -> LeanRef<TreeMap<Hash, Prod<Name, Module>>> {
    LeanRef::new(
        crate::lean_globals::lean::widget::user_widget::BUILTIN_MODULES_REF
            .get()
            .clone(),
    )
    .expect("builtinModulesRef is an IO.Ref")
}

/// `addBuiltinModule id m`.
pub fn add_builtin_module(id: Name, m: Module) -> Result<(), IoError> {
    builtin_modules_ref()
        .modify(|t| t.insert(cmp_hash, Boxed::new(m.javascript_hash()), Prod::new(id, m)));
    Ok(())
}

fn env_of_core(m: &CoreM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    m.with_state(|s| lean_types::lean::core_m::StateApi::env(s).clone())
}

/// `panelWidgetsExt.getState env`.
fn panel_widgets_state(
    env: lean_types::lean::environment::LeanEnvironment,
) -> TreeMap<Hash, List<PanelWidgetsExtEntry>> {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
    let ext: ScopedEnvExtension<Obj, Obj, TreeMap<Hash, List<PanelWidgetsExtEntry>>> =
        ScopedEnvExtension::from_obj(
            crate::lean_globals::lean::widget::user_widget::PANEL_WIDGETS_EXT
                .get()
                .clone(),
        );
    let inh = lean_types::init::prelude::Inhabited::mk(TreeMap::empty());
    let mode = ext.ext().to_env_extension().async_mode().clone();
    crate::core::rt::compat::scoped_ext_get_state(&inh, &ext, env, &mode)
}

/// `evalPanelWidgets`.
pub fn eval_panel_widgets(m: &mut MetaM<'_>) -> Result<Vec<WidgetInstance>, Exception> {
    let state = panel_widgets_state(env_of_core(m.inner()));
    let lists: Vec<List<PanelWidgetsExtEntry>> = state.foldl(Vec::new(), |mut v, _, l| {
        v.push(l.clone());
        v
    });
    let mut ret = Vec::new();
    for l in lists {
        for e in l.iter() {
            match e.view() {
                PanelWidgetsExtEntryView::Global { n } => {
                    let c = Expr::r#const(n.clone(), List::nil());
                    ret.push(eval_widget_instance_unsafe_ported(m, c)?);
                }
                PanelWidgetsExtEntryView::Local { wi } => ret.push(wi.clone()),
                _ => unreachable!(),
            }
        }
    }
    Ok(ret)
}

/// `moduleRegistry.getState env`.
pub(crate) fn module_registry_state(
    env: lean_types::lean::environment::LeanEnvironment,
) -> TreeMap<Hash, Prod<Name, Expr>> {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext_obj = crate::lean_globals::lean::widget::user_widget::MODULE_REGISTRY
        .get()
        .clone();
    let ext: PersistentEnvExtension<Obj, Obj, Obj> =
        PersistentEnvExtension::from_obj(ext_obj.clone());
    let mode = ext.to_env_extension().async_mode().clone();
    let inh = lean_types::init::prelude::Inhabited::mk(TreeMap::<Hash, Prod<Name, Expr>>::empty());
    ::lean_obj::retype(crate::env::env_extension::simple_get_state(
        ::lean_obj::retype(inh),
        &ext_obj,
        env,
        &mode,
        Name::anonymous(),
    ))
}

/// `WidgetInstance.ofHash hash props`.
pub fn of_hash(m: &mut CoreM<'_>, hash: u64, props: Obj) -> Result<WidgetInstance, Exception> {
    let env = env_of_core(m);
    let builtins = builtin_modules_ref().get();
    let key = Boxed::new(hash);
    let id = builtins
        .get(cmp_hash, &key)
        .map(|p| p.fst().clone())
        .or_else(|| {
            module_registry_state(env)
                .get(cmp_hash, &key)
                .map(|p| p.fst().clone())
        });
    let Some(id) = id else {
        let msg = format!("No widget module with hash {hash} registered");
        // `throwError s!"…"`: the string as `MessageData.ofFormat (text s)`, with its context.
        let md = crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(LString::new(&msg)),
        );
        let r = slean_meta_ref(m);
        let md = crate::meta::prelude::TraceM::add_message_context(m, md)?;
        return Err(Exception::error(r, md));
    };
    Ok(WidgetInstance::mk(id, hash, props))
}

/// The current reference (`getRef`) of `CoreM`.
fn slean_meta_ref(m: &CoreM<'_>) -> Syntax {
    use lean_types::lean::core_m::ContextApi as _;
    m.ctx().r#ref().clone()
}

/// `savePanelWidgetInfo hash props stx`.
pub fn save_panel_widget_info(
    m: &mut CoreM<'_>,
    hash: u64,
    props: Obj,
    stx: Syntax,
) -> Result<(), Exception> {
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    use slean_rt::containers::PersistentArrayExt as _;
    let wi = of_hash(m, hash, props)?;
    let info = Info::of_user_widget_info(UserWidgetInfo::mk(wi, stx));
    // `pushInfoLeaf`: a leaf node when the info state is enabled.
    m.state().update(|s| {
        let st = lean_types::lean::core_m::StateApi::info_state(&s).clone();
        if !st.enabled() {
            return s;
        }
        let trees = st.trees().clone().push(InfoTree::node(
            info.clone(),
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ));
        lean_types::lean::core_m::StateApi::with_info_state(s, st.with_trees(trees))
    });
    Ok(())
}

/// `widgetInfosAt? text t hoverLine`.
pub fn widget_infos_at_q(text: FileMap, t: InfoTree, hover_line: Nat) -> List<UserWidgetInfo> {
    // The file map and line are the closure's captures (spec 003 FR13).
    let kaps = vec![text.into_obj(), hover_line.into_obj()];
    let p = Closure::from_fn_with(kaps, 3, |kaps, mut args| {
        let text2 = FileMap::cast_ref(&kaps[0]);
        let hover_line = Nat::cast_ref(&kaps[1]);
        let i = Info::from_obj(args.remove(1));
        let r: Option<UserWidgetInfo> = (|| {
            let InfoView::OfUserWidgetInfo { i: wi } = i.view() else {
                return None;
            };
            let pos = crate::elab::info_tree::util::pos_q(&i).get().cloned()?;
            let tail_pos = crate::elab::info_tree::util::tail_pos_q(&i)
                .get()
                .cloned()?;
            let l1 = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text2.clone(), &pos);
            let l2 = crate::data::data::lsp_utf16::utf8_pos_to_lsp_pos(text2.clone(), &tail_pos);
            if l1.line() <= hover_line && hover_line <= l2.line() {
                Some(wi.clone())
            } else {
                None
            }
        })();
        lean_types::Option::from_option(r).into_obj()
    });
    ::lean_obj::retype(crate::elab::info_tree::util::deepest_nodes(p.into_obj(), t))
}

/// `getWidgetSource args` (`RequestM`, the context last).
pub fn get_widget_source(
    args: lean_types::lean::widget::user_widget::GetWidgetSourceParams,
    rc: &lean_types::lean::server::requests::RequestContext,
) -> Result<Obj, lean_types::lean::server::requests::RequestError> {
    use crate::server::server::requests;
    use lean_obj::Shared;
    use lean_obj::closure::est_out;
    use lean_types::lean::server::requests::{RequestContext, RequestContextApi as _};
    use lean_types::lean::server::snapshots::Snapshot;
    use lean_types::lean::widget::user_widget::{
        GetWidgetSourceParamsApi as _, WidgetSource, WidgetSourceApi as _,
    };
    let hash = args.hash();
    let key = Boxed::new(hash);
    if let Some(p) = builtin_modules_ref().get().get(cmp_hash, &key) {
        let src = WidgetSource::mk(p.snd().javascript().clone());
        return Ok(requests::request_task_pure(src.into_obj()));
    }
    use lean_types::lean::server::file_worker::utils::EditableDocumentCoreApi as _;
    use lean_types::lean::server::utils::DocumentMetaApi as _;
    let doc = rc.doc().clone();
    let text = doc.to_editable_document_core().meta().text().clone();
    let pos = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&text, args.pos().clone());
    let not_found_err = move || {
        requests::request_error_invalid_params(LString::new(&format!(
            "No widget module with hash {hash} registered"
        )))
    };
    let nf = Shared::new(not_found_err().into_obj());
    let not_found =
        crate::server::support::closure_fn(2, move |_| est_out(Err(nf.get().clone()))).into_obj();
    let pos = Shared::new(pos);
    let p = crate::server::support::closure_fn(1, move |mut a| {
        let s = Snapshot::from_obj(a.remove(0));
        let r = crate::server::server::snapshots::snapshot_end_pos(&s).byte_idx()
            >= pos.get().byte_idx()
            || module_registry_state(crate::server::server::snapshots::snapshot_env(&s))
                .contains(cmp_hash, &Boxed::new(hash));
        Obj::boxed(r as usize)
    })
    .into_obj();
    let x = crate::server::support::closure_fn(3, move |mut a| {
        let _w = a.pop();
        let rc = RequestContext::from_obj(a.pop().expect("the request context"));
        let snap = Snapshot::from_obj(a.pop().expect("the snapshot"));
        let r = (|| {
            let reg = module_registry_state(crate::server::server::snapshots::snapshot_env(&snap));
            let Some(entry) = reg.get(cmp_hash, &Boxed::new(hash)).cloned() else {
                return Err(not_found_err());
            };
            use lean_types::monad::TermFamily;
            // `runTermElabM snap do return { sourcetext := (← evalModule e).javascript }`: a
            // `RequestT TermElabM` action, the request context first; the module is the
            // closure's capture (spec 003 FR13).
            let c = lean_obj::closure::Closure::from_monadic_fn_with::<TermFamily>(
                vec![entry.snd().clone().into_obj()],
                1,
                |t, caps, _| {
                    let e = Value::cast_ref(&caps[0]);
                    let m = eval_module_unsafe_ported(t.inner_mut(), Clone::clone(e))
                        .map_err(Value::into_obj)?;
                    let src = WidgetSource::mk(m.javascript().clone());
                    Ok(lean_types::init::prelude::Except::<
                        lean_types::lean::server::requests::RequestError,
                        WidgetSource,
                    >::ok(src)
                    .into_obj())
                },
            );
            requests::request_m_run_term_elab_m(snap, c.into_obj(), &rc)
        })();
        est_out(r.map_err(Value::into_obj))
    })
    .into_obj();
    requests::request_m_with_wait_find_snap(doc, p, not_found, x, rc)
}

use lean_types::lean::widget::user_widget::UserWidgetDefinition;

/// `evalUserWidgetDefinition id` in `MetaM`: `evalConstCheck UserWidgetDefinition
/// ``UserWidgetDefinition id`, its error string thrown as the message.
pub fn eval_user_widget_definition(
    m: &mut MetaM<'_>,
    id: &Name,
) -> Result<UserWidgetDefinition, Exception> {
    use crate::meta::prelude::{CoreOps as _, TraceM as _};
    let env = m.inner().env();
    let opts = m.inner().options().clone();
    let type_name = Name::str(
        Name::str(
            Name::str(Name::anonymous(), LString::new("Lean")),
            LString::new("Widget"),
        ),
        LString::new("UserWidgetDefinition"),
    );
    let r: lean_types::init::prelude::Except<LString, UserWidgetDefinition> = Value::from_obj(
        crate::env::environment::eval_const_check(env, &opts, type_name, id.clone()),
    );
    match r.view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => Ok(a0.clone()),
        lean_types::init::prelude::ExceptView::Error { a0 } => {
            // `throwError` in `MetaM`: `addMessageContextFull`.
            let msg = crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(a0.clone()),
            );
            let r = m.inner().ref_();
            let msg = m.add_message_context(msg)?;
            Err(Exception::error(r, msg))
        }
        _ => unreachable!(),
    }
}

/// `env.find? id |>.filter (·.type.isConstOf ``UserWidgetDefinition) |>.mapM fun _ => return
/// (← evalUserWidgetDefinition id).name`.
fn user_widget_name_q(
    m: &mut MetaM<'_>,
    env: &lean_types::lean::environment::LeanEnvironment,
    id: &Name,
) -> Result<Option<LString>, Exception> {
    let Some(c) = crate::meta::imports::environment_find_q(env, id) else {
        return Ok(None);
    };
    let uwd = Name::str(
        Name::str(
            Name::str(Name::anonymous(), LString::new("Lean")),
            LString::new("Widget"),
        ),
        LString::new("UserWidgetDefinition"),
    );
    if !crate::data::vocab::expr::is_const_of(&crate::data::vocab::declaration::ci_type(&c), &uwd) {
        return Ok(None);
    }
    use lean_types::lean::widget::user_widget::UserWidgetDefinitionApi as _;
    Ok(Some(eval_user_widget_definition(m, id)?.name().clone()))
}

/// `getWidgets pos` (`RequestM`, the context last).
pub fn get_widgets(
    pos: lean_types::lean::data::lsp::basic_aux::Position,
    rc: &lean_types::lean::server::requests::RequestContext,
) -> Result<Obj, lean_types::lean::server::requests::RequestError> {
    use crate::server::server::requests;
    use lean_obj::Shared;
    use lean_obj::closure::est_out;
    use lean_types::lean::data::lsp::basic_aux::PositionApi as _;
    use lean_types::lean::elab::info_tree::types::{
        ContextInfo, InfoTreeView, PartialContextInfoView,
    };
    use lean_types::lean::server::file_worker::utils::EditableDocumentCoreApi as _;
    use lean_types::lean::server::requests::{RequestContext, RequestContextApi as _};
    use lean_types::lean::server::utils::DocumentMetaApi as _;
    use lean_types::lean::widget::user_widget::{GetWidgetsResponse, PanelWidgetInstance};
    let doc = rc.doc().clone();
    let filemap = doc.to_editable_document_core().meta().text().clone();
    let utf8 = crate::data::data::lsp_utf16::lsp_pos_to_utf8_pos(&filemap, pos.clone());
    let task = crate::server::server::requests::find::find_info_tree_at_pos_task(
        doc.to_editable_document_core().init_snap().clone(),
        filemap.clone(),
        utf8,
        true,
    );
    let task = crate::server::server::server_task::as_server_task(
        &lean_types::Task::<Obj>::from_obj(task.into_obj()),
    );
    let (filemap, line) = (Shared::new(filemap), Shared::new(pos.line().clone()));
    let f =
        crate::server::support::closure_fn(3, move |mut a| {
            let _w = a.pop();
            let _rc = RequestContext::from_obj(a.pop().expect("the request context"));
            let t: lean_types::Option<InfoTree> = Value::from_obj(a.pop().expect("the info tree"));
            let empty = || GetWidgetsResponse::mk(LArray::new()).into_obj();
            let Some(info_tree) = t.get().cloned() else {
                return est_out(Ok(empty()));
            };
            let cc = match info_tree.view() {
                InfoTreeView::Context { i, .. } => match i.view() {
                    PartialContextInfoView::CommandCtx { info } => info.clone(),
                    _ => return est_out(Ok(empty())),
                },
                _ => return est_out(Ok(empty())),
            };
            // The file map, line and info tree are the closure's captures (spec 003 FR13).
            let kaps = vec![
                filemap.get().clone().into_obj(),
                line.get().clone().into_obj(),
                info_tree.into_obj(),
            ];
            let act = lean_obj::closure::Closure::from_monadic_fn_with::<
                lean_types::monad::MetaFamily,
            >(kaps, 0, |m, kaps, _| {
                let filemap = FileMap::cast_ref(&kaps[0]);
                let line = Nat::cast_ref(&kaps[1]);
                let info_tree = InfoTree::cast_ref(&kaps[2]);
                let r: Result<GetWidgetsResponse, Exception> = (|| {
                    use crate::meta::prelude::CoreOps as _;
                    let env = m.inner().env();
                    let mut out = Vec::new();
                    for wi in eval_panel_widgets(m)? {
                        let name = user_widget_name_q(m, &env, wi.id())?;
                        out.push(PanelWidgetInstance::mk(
                            wi,
                            lean_types::Option::none(),
                            lean_types::Option::from_option(name),
                        ));
                    }
                    for wi in
                        widget_infos_at_q(filemap.clone(), info_tree.clone(), line.clone()).iter()
                    {
                        let name = user_widget_name_q(m, &env, wi.to_widget_instance().id())?;
                        let range = crate::data::vocab::syntax::get_range_q(wi.stx(), false)
                            .get()
                            .cloned()
                            .map(|r| {
                                crate::server::server::utils::syntax_range_to_lsp_range(
                                    filemap.clone(),
                                    r,
                                )
                            });
                        out.push(PanelWidgetInstance::mk(
                            wi.to_widget_instance().clone(),
                            lean_types::Option::from_option(range),
                            lean_types::Option::from_option(name),
                        ));
                    }
                    Ok(GetWidgetsResponse::mk(LArray::from_vec(out)))
                })();
                r.map(Value::into_obj).map_err(Value::into_obj)
            });
            let ctx = ContextInfo::mk(cc, lean_types::Option::none(), LArray::new());
            let lctx = crate::lean_globals::lean::local_context::EMPTY
                .get()
                .clone();
            // `ContextInfo.runMetaM … : IO _` lifted into `RequestM`: an IO error becomes a request
            // error.
            let r: Result<Obj, IoError> =
                crate::elab::info_tree::main::context_info_run_meta_m(ctx, lctx, act.into_obj());
            est_out(r.map_err(|e| requests::request_error_of_io_error(e).into_obj()))
        });
    requests::request_m_map_task_costly(task, f.into_obj(), rc)
}

crate::static_name! {
    N_WIDGET_MODULE = "Lean.Widget.Module";
    N_WIDGET_INSTANCE = "Lean.Widget.WidgetInstance";
}

/// `evalModuleUnsafe e` (private): `evalExpr' Module ``Module e` (safe definitions, the
/// `meta` check on).
pub fn eval_module_unsafe_ported(
    m: &mut MetaM<'_>,
    e: Expr,
) -> Result<lean_types::lean::widget::types::Module, Exception> {
    ::lean_obj::retype_result(crate::meta::eval::exports::eval_expr_prime(
        m,
        N_WIDGET_MODULE.get().clone(),
        e,
        lean_types::lean::declaration::DefinitionSafety::from_repr(1),
        true,
    ))
}

/// `evalWidgetInstanceUnsafe e` (private): `evalExpr' WidgetInstance ``WidgetInstance e`.
pub fn eval_widget_instance_unsafe_ported(
    m: &mut MetaM<'_>,
    e: Expr,
) -> Result<WidgetInstance, Exception> {
    ::lean_obj::retype_result(crate::meta::eval::exports::eval_expr_prime(
        m,
        N_WIDGET_INSTANCE.get().clone(),
        e,
        lean_types::lean::declaration::DefinitionSafety::from_repr(1),
        true,
    ))
}
/// The compiled entries.
pub mod exports {

    /// `evalModuleUnsafe e` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Widget.UserWidget.0.Lean.Widget.evalModuleUnsafe",
        boxed
    )]
    pub fn eval_module_unsafe(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> Result<lean_types::lean::widget::types::Module, Exception> {
        super::eval_module_unsafe_ported(m, e)
    }
    /// `evalWidgetInstanceUnsafe e` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Widget.UserWidget.0.Lean.Widget.evalWidgetInstanceUnsafe",
        boxed
    )]
    pub fn eval_widget_instance_unsafe(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> Result<WidgetInstance, Exception> {
        super::eval_widget_instance_unsafe_ported(m, e)
    }

    #[lean_obj::lean_export("Lean.Widget.getWidgets", io, boxed)]
    pub fn get_widgets(
        pos: lean_types::lean::data::lsp::basic_aux::Position,
        rc: &lean_types::lean::server::requests::RequestContext,
    ) -> Result<Obj, lean_types::lean::server::requests::RequestError> {
        super::get_widgets(pos, rc)
    }

    #[lean_obj::lean_export("Lean.Widget.getWidgetSource", io, boxed)]
    pub fn get_widget_source(
        args: lean_types::lean::widget::user_widget::GetWidgetSourceParams,
        rc: &lean_types::lean::server::requests::RequestContext,
    ) -> Result<Obj, lean_types::lean::server::requests::RequestError> {
        super::get_widget_source(args, rc)
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Widget.addBuiltinModule", io, boxed)]
    pub fn add_builtin_module(id: Name, m: Module) -> Result<(), IoError> {
        super::add_builtin_module(id, m)
    }
    #[lean_obj::lean_export("Lean.Widget.evalPanelWidgets", boxed)]
    pub fn eval_panel_widgets(m: &mut MetaM<'_>) -> Result<LArray<WidgetInstance>, Exception> {
        Ok(LArray::from_vec(super::eval_panel_widgets(m)?))
    }
    #[lean_obj::lean_export("Lean.Widget.WidgetInstance.ofHash", boxed)]
    pub fn of_hash(m: &mut CoreM<'_>, hash: u64, props: Obj) -> Result<WidgetInstance, Exception> {
        super::of_hash(m, hash, props)
    }
    #[lean_obj::lean_export("Lean.Widget.savePanelWidgetInfo", boxed)]
    pub fn save_panel_widget_info(
        m: &mut CoreM<'_>,
        hash: u64,
        props: Obj,
        stx: Syntax,
    ) -> Result<(), Exception> {
        super::save_panel_widget_info(m, hash, props, stx)
    }
    #[lean_obj::lean_export("Lean.Widget.widgetInfosAt?")]
    pub fn widget_infos_at_q(text: FileMap, t: InfoTree, hover_line: Nat) -> List<UserWidgetInfo> {
        super::widget_infos_at_q(text, t, hover_line)
    }
}

// The module's instances and monad-generic definitions (Lean.Widget.* from elaborator core,
// coordinator 16:46).

lean_obj::import! {
    pap fn string_to_message_data_pap() -> Closure = "l_Lean_stringToMessageData" / 1;
}

/// `instToModuleModule`: `⟨id⟩`.
#[lean_obj::lean_export("Lean.Widget.instToModuleModule", module = "Lean.Widget.UserWidget")]
pub fn inst_to_module_module() -> Obj {
    Closure::from_fn_with(vec![], 1, |_, mut a| a.remove(0)).into_obj()
}

/// `instToModuleUserWidgetDefinition`: `toModule uwd := { uwd with }`, the module of its
/// JavaScript and the JavaScript's hash.
#[lean_obj::lean_export(
    "Lean.Widget.instToModuleUserWidgetDefinition",
    module = "Lean.Widget.UserWidget"
)]
pub fn inst_to_module_user_widget_definition() -> Obj {
    use lean_types::lean::widget::types::ModuleApi as _;
    use lean_types::lean::widget::user_widget::UserWidgetDefinitionApi as _;
    crate::server::support::closure_fn(1, |mut a| {
        let uwd = UserWidgetDefinition::from_obj(a.pop().expect("the definition"));
        let js = uwd.javascript().clone();
        let hash = slean_rt::string::hash(&js);
        Module::mk(js, hash).into_obj()
    })
    .into_obj()
}

/// `panelWidgetsExt` with its types.
fn panel_widgets_ext() -> lean_types::lean::scoped_env_extension::ScopedEnvExtension<
    Obj,
    Obj,
    TreeMap<Hash, List<PanelWidgetsExtEntry>>,
> {
    lean_types::lean::scoped_env_extension::ScopedEnvExtension::from_obj(
        crate::lean_globals::lean::widget::user_widget::PANEL_WIDGETS_EXT
            .get()
            .clone(),
    )
}

/// `panelWidgetsExt.add (h, n) kind`.
fn add_panel_widget(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_menv: lean_types::lean::environment::MonadEnv<Obj>,
    inst_resolve: lean_types::lean::resolve_name::MonadResolveName<Obj>,
    h: u64,
    n: Name,
    kind: u8,
) -> Obj {
    let entry: Prod<Hash, Name> = Prod::new(Boxed::new(h), n);
    crate::env::scoped_env_extension::add(
        inst_monad,
        inst_resolve,
        inst_menv,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(panel_widgets_ext())),
        entry.into_obj(),
        lean_types::lean::attributes::AttributeKind::from_repr(kind),
    )
}

/// `panelWidgetsExt.add (h, n) kind` on an environment (`ScopedEnvExtension.add`'s three cases;
/// a scoped entry under `ns`, the current namespace).
pub(crate) fn add_panel_widget_env(
    env: lean_types::lean::environment::LeanEnvironment,
    h: u64,
    n: Name,
    kind: u8,
    ns: Name,
) -> lean_types::lean::environment::LeanEnvironment {
    let entry: Prod<Hash, Name> = Prod::new(Boxed::new(h), n);
    match kind {
        0 => {
            crate::env::scoped_env_extension::add_entry(panel_widgets_ext(), env, entry.into_obj())
        }
        1 => crate::env::scoped_env_extension::add_local_entry(
            panel_widgets_ext(),
            env,
            entry.into_obj(),
        ),
        _ => crate::env::scoped_env_extension::add_scoped_entry(
            panel_widgets_ext(),
            env,
            ns,
            entry.into_obj(),
        ),
    }
}

/// `Lean.Widget.addPanelWidgetGlobal h n`: `panelWidgetsExt.add (h, n)`.
#[lean_obj::lean_export("Lean.Widget.addPanelWidgetGlobal", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed)]
pub fn add_panel_widget_global(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_menv: lean_types::lean::environment::MonadEnv<Obj>,
    inst_resolve: lean_types::lean::resolve_name::MonadResolveName<Obj>,
    h: u64,
    n: Name,
) -> Obj {
    // `AttributeKind.global`.
    add_panel_widget(inst_monad, inst_menv, inst_resolve, h, n, 0)
}

/// `Lean.Widget.addPanelWidgetScoped h n`: `panelWidgetsExt.add (h, n) .scoped`.
#[lean_obj::lean_export("Lean.Widget.addPanelWidgetScoped", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed)]
pub fn add_panel_widget_scoped(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_menv: lean_types::lean::environment::MonadEnv<Obj>,
    inst_resolve: lean_types::lean::resolve_name::MonadResolveName<Obj>,
    h: u64,
    n: Name,
) -> Obj {
    // `AttributeKind.scoped`.
    add_panel_widget(inst_monad, inst_menv, inst_resolve, h, n, 2)
}

/// `panelWidgetsExt.modifyState env f`: `f` a Lean closure on the state.
pub(crate) fn modify_panel_widgets_state(
    env: lean_types::lean::environment::LeanEnvironment,
    f: Obj,
) -> lean_types::lean::environment::LeanEnvironment {
    crate::env::scoped_env_extension::modify_state(
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(panel_widgets_ext())),
        env,
        f,
    )
}

/// `modifyEnv fun env => panelWidgetsExt.modifyState env f`: `f` a Lean closure on the state.
fn modify_panel_widgets(
    inst_menv: &lean_types::lean::environment::MonadEnv<Obj>,
    f: Closure,
) -> Obj {
    use lean_types::lean::environment::MonadEnvApi as _;
    let g = Closure::from_fn_with(vec![f.into_obj()], 1, |c, mut args| {
        let env = lean_types::lean::environment::LeanEnvironment::from_obj(
            args.pop().expect("the environment"),
        );
        modify_panel_widgets_state(env, c[0].clone()).into_obj()
    });
    Closure::cast_ref(inst_menv.modify_env()).apply1(g.into_obj())
}

/// `fun s => s.insert wi.javascriptHash (.local wi :: s.getD wi.javascriptHash [])`.
pub(crate) fn add_local_fn(wi: WidgetInstance) -> Closure {
    use lean_types::lean::widget::user_widget::PanelWidgetsExtEntryApi as _;
    Closure::from_fn_with(vec![wi.into_obj()], 1, |c, mut args| {
        let s =
            TreeMap::<Hash, List<PanelWidgetsExtEntry>>::from_obj(args.pop().expect("the state"));
        let wi = WidgetInstance::from_obj(c[0].clone());
        let h = Boxed::new(wi.javascript_hash());
        let old = s.get(cmp_hash, &h).cloned().unwrap_or_else(List::nil);
        s.insert(
            cmp_hash,
            h,
            List::cons(PanelWidgetsExtEntry::local(wi), old),
        )
        .into_obj()
    })
}

/// `fun st => st.erase h`.
pub(crate) fn erase_fn(h: u64) -> Closure {
    Closure::from_fn_with(vec![Boxed::new(h).into_obj()], 1, |c, mut args| {
        let s =
            TreeMap::<Hash, List<PanelWidgetsExtEntry>>::from_obj(args.pop().expect("the state"));
        s.erase(cmp_hash, Hash::cast_ref(&c[0])).into_obj()
    })
}

/// `Lean.Widget.addPanelWidgetLocal wi`: `wi` first among the local entries of its hash.
#[lean_obj::lean_export("Lean.Widget.addPanelWidgetLocal", erased = [0], boxed, red_arg(x2, x3))]
pub fn add_panel_widget_local(
    _inst_monad: &lean_types::init::prelude::Monad<Obj>,
    inst_menv: lean_types::lean::environment::MonadEnv<Obj>,
    wi: WidgetInstance,
) -> Obj {
    modify_panel_widgets(&inst_menv, add_local_fn(wi))
}

/// `Lean.Widget.erasePanelWidget h`: the entries of `h` removed.
#[lean_obj::lean_export("Lean.Widget.erasePanelWidget", erased = [0], boxed, red_arg(x2, x3), red_arg_boxed)]
pub fn erase_panel_widget(
    _inst_monad: &lean_types::init::prelude::Monad<Obj>,
    inst_menv: lean_types::lean::environment::MonadEnv<Obj>,
    h: u64,
) -> Obj {
    modify_panel_widgets(&inst_menv, erase_fn(h))
}

/// `evalUserWidgetDefinitionUnsafe id`: `ofExcept <| (← getEnv).evalConstCheck UserWidgetDefinition
/// (← getOptions) ``UserWidgetDefinition id`.
#[lean_obj::lean_export("_private.Lean.Widget.UserWidget.0.Lean.Widget.evalUserWidgetDefinitionUnsafe", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn eval_user_widget_definition_unsafe(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_menv: lean_types::lean::environment::MonadEnv<Obj>,
    inst_options: lean_types::lean::data::options::MonadOptions<Obj>,
    inst_error: lean_types::lean::exception::MonadError<Obj>,
    id: Name,
) -> Obj {
    use crate::data::monad::Dict;
    use lean_types::lean::environment::MonadEnvApi as _;
    let d = Dict::new(&inst_monad);
    let get_env = inst_menv.get_env().clone();
    let caps = vec![
        d.inst(),
        inst_options.into_obj(),
        inst_error.into_obj(),
        id.into_obj(),
    ];
    d.bind_with(get_env, caps, |c, env| {
        use lean_types::lean::data::options::{MonadOptions, MonadOptionsApi as _};
        let d = Dict::of(&c[0]);
        let get_options = MonadOptions::<Obj>::cast_ref(&c[1]).get_options().clone();
        let caps = vec![c[0].clone(), c[2].clone(), c[3].clone(), env];
        d.bind_with(get_options, caps, |c, opts| {
            let ty = ["Lean", "Widget", "UserWidgetDefinition"]
                .iter()
                .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)));
            let env = lean_types::lean::environment::LeanEnvironment::from_obj(c[3].clone());
            let opts = lean_types::lean::data::options::Options::from_obj(opts);
            let r = crate::env::environment::eval_const_check(
                env,
                &opts,
                ty,
                Name::from_obj(c[2].clone()),
            );
            crate::env::exception::of_except(
                Value::from_obj(c[0].clone()),
                Value::from_obj(c[1].clone()),
                Value::from_obj(string_to_message_data_pap().into_obj()),
                Value::from_obj(r),
            )
        })
    })
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "user_widget/derived.rs"]
pub mod derived;
