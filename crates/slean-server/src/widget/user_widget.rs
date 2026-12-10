//! Port of Lean v4.36.0's `src/Lean/Widget/UserWidget.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API, first part: the widget module registry and panel widgets
//! (`addBuiltinModule`, `evalPanelWidgets`, `WidgetInstance.ofHash`, `savePanelWidgetInfo`,
//! `widgetInfosAt?`), the RPC procedures `getWidgetSource` and `getWidgets` (with
//! `evalUserWidgetDefinition` in `MetaM`) and the derived JSON instances of `WidgetSource`,
//! `GetWidgetSourceParams` and `UserWidgetDefinition`. The attributes, the RPC instances and the
//! monad-generic panel widget helpers stay compiled.

#![forbid(unsafe_code)]

use lean_calls::lean::widget::user_widget as uw_calls;
use lean_containers::TreeMapExt as _;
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
use std::cmp::Ordering;

type Hash = Boxed<u64>;

fn cmp_hash(a: &Hash, b: &Hash) -> Ordering {
    a.get().cmp(&b.get())
}

fn builtin_modules_ref() -> LeanRef<TreeMap<Hash, Prod<Name, Module>>> {
    LeanRef::new(uw_calls::BUILTIN_MODULES_REF.get().clone())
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
        ScopedEnvExtension::from_obj(uw_calls::PANEL_WIDGETS_EXT.get().clone());
    let inh = lean_types::init::prelude::Inhabited::mk(TreeMap::empty());
    let mode = ext.ext().to_env_extension().async_mode().clone();
    lean_calls::lean::scoped_env_extension::get_state(&inh, &ext, env, &mode, false)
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
                    ret.push(uw_calls::eval_widget_instance_unsafe(m, c)?);
                }
                PanelWidgetsExtEntryView::Local { wi } => ret.push(wi.clone()),
                _ => unreachable!(),
            }
        }
    }
    Ok(ret)
}

/// `moduleRegistry.getState env`.
fn module_registry_state(
    env: lean_types::lean::environment::LeanEnvironment,
) -> TreeMap<Hash, Prod<Name, Expr>> {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext_obj = uw_calls::MODULE_REGISTRY.get().clone();
    let ext: PersistentEnvExtension<Obj, Obj, Obj> =
        PersistentEnvExtension::from_obj(ext_obj.clone());
    let mode = ext.to_env_extension().async_mode().clone();
    let inh = lean_types::init::prelude::Inhabited::mk(TreeMap::<Hash, Prod<Name, Expr>>::empty());
    lean_calls::lean::env_extension::get_state(inh, &ext_obj, env, &mode, Name::anonymous())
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
        let md = lean_calls::lean::message::of_format(
            lean_types::init::data::format::basic::Format::text(LString::new(&msg)),
        );
        let r = slean_meta_ref(m);
        let md = slean_meta::prelude::TraceM::add_message_context(m, md)?;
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
    use lean_containers::PersistentArrayExt as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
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
    let text2 = text.clone();
    let p = Closure::from_fn(3, move |mut args| {
        let i = Info::from_obj(args.remove(1));
        let r: Option<UserWidgetInfo> = (|| {
            let InfoView::OfUserWidgetInfo { i: wi } = i.view() else {
                return None;
            };
            let pos = lean_calls::lean::elab::info_tree::util::pos_q(&i)
                .get()
                .cloned()?;
            let tail_pos = lean_calls::lean::elab::info_tree::util::tail_pos_q(&i)
                .get()
                .cloned()?;
            let l1 = lean_calls::lean::data::lsp::utf16::utf8_pos_to_lsp_pos(text2.clone(), &pos);
            let l2 =
                lean_calls::lean::data::lsp::utf16::utf8_pos_to_lsp_pos(text2.clone(), &tail_pos);
            if *l1.line() <= hover_line && hover_line <= *l2.line() {
                Some(wi.clone())
            } else {
                None
            }
        })();
        lean_types::Option::from_option(r).into_obj()
    });
    lean_calls::lean::elab::info_tree::util::deepest_nodes(p.into_obj(), t)
}

/// `getWidgetSource args` (`RequestM`, the context last).
pub fn get_widget_source(
    args: lean_types::lean::widget::user_widget::GetWidgetSourceParams,
    rc: &lean_types::lean::server::requests::RequestContext,
) -> Result<Obj, lean_types::lean::server::requests::RequestError> {
    use crate::server::requests;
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
    let pos = lean_calls::lean::data::lsp::utf16::lsp_pos_to_utf8_pos(&text, args.pos().clone());
    let not_found_err = move || {
        requests::request_error_invalid_params(LString::new(&format!(
            "No widget module with hash {hash} registered"
        )))
    };
    let nf = Shared::new(not_found_err().into_obj());
    let not_found =
        lean_obj::closure::Closure::from_fn(2, move |_| est_out(Err(nf.get().clone()))).into_obj();
    let pos = Shared::new(pos);
    let p = lean_obj::closure::Closure::from_fn(1, move |mut a| {
        let s = Snapshot::from_obj(a.remove(0));
        let r = crate::server::snapshots::snapshot_end_pos(&s).byte_idx() >= pos.get().byte_idx()
            || module_registry_state(lean_calls::lean::server::snapshots::env(&s))
                .contains(cmp_hash, &Boxed::new(hash));
        Obj::boxed(r as usize)
    })
    .into_obj();
    let x = lean_obj::closure::Closure::from_fn(3, move |mut a| {
        let _w = a.pop();
        let rc = RequestContext::from_obj(a.pop().expect("the request context"));
        let snap = Snapshot::from_obj(a.pop().expect("the snapshot"));
        let r = (|| {
            let reg = module_registry_state(lean_calls::lean::server::snapshots::env(&snap));
            let Some(entry) = reg.get(cmp_hash, &Boxed::new(hash)).cloned() else {
                return Err(not_found_err());
            };
            let e = entry.snd().clone();
            use lean_types::monad::TermFamily;
            // `runTermElabM snap do return { sourcetext := (← evalModule e).javascript }`: a
            // `RequestT TermElabM` action, the request context first.
            let c = lean_obj::closure::Closure::from_monadic_fn::<TermFamily>(1, move |t, _| {
                let m = uw_calls::eval_module_unsafe(t.inner_mut(), e.clone())
                    .map_err(Value::into_obj)?;
                let src = WidgetSource::mk(m.javascript().clone());
                Ok(lean_types::init::prelude::Except::<
                    lean_types::lean::server::requests::RequestError,
                    WidgetSource,
                >::ok(src)
                .into_obj())
            });
            requests::request_m_run_term_elab_m(snap, c.into_obj(), &rc)
        })();
        est_out(r.map_err(Value::into_obj))
    })
    .into_obj();
    requests::request_m_with_wait_find_snap(doc, p, not_found, x, rc)
}

// ---------------------------------------------------------------------------------------------
// `deriving ToJson, FromJson` (Lean/Elab/Deriving/FromToJson.lean's structure bodies)

use crate::server::code_actions::handlers::derived_field;
use lean_calls::lean::data::json::from_to_json::basic as fj;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::widget::user_widget::{
    GetWidgetSourceParams, UserWidgetDefinition, WidgetSource,
};

fn mk_obj(fields: Vec<(&str, Json)>) -> Json {
    let l = List::from_vec(
        fields
            .into_iter()
            .map(|(k, v)| Prod::new(LString::new(k), v))
            .collect(),
    );
    lean_calls::lean::data::json::basic::mk_obj(&l)
}

/// `instToJsonWidgetSource.toJson`.
pub fn widget_source_to_json(x: &WidgetSource) -> Json {
    mk_obj(vec![("sourcetext", Json::str(x.sourcetext().clone()))])
}

/// `instFromJsonWidgetSource.fromJson`.
pub fn widget_source_from_json(json: &Json) -> Result<WidgetSource, LString> {
    let s = derived_field(
        json,
        fj::INST_FROM_JSON_STRING.get().clone(),
        "Lean.Widget.WidgetSource",
        "sourcetext",
        "sourcetext",
    )?;
    Ok(WidgetSource::mk(s))
}

/// `instToJsonGetWidgetSourceParams.toJson`: the hash as `bignumToJson`.
pub fn get_widget_source_params_to_json(x: &GetWidgetSourceParams) -> Json {
    mk_obj(vec![
        ("hash", fj::bignum_to_json(Nat::from_u64(x.hash()))),
        (
            "pos",
            lean_calls::lean::data::lsp::basic_aux::inst_to_json_position_to_json(x.pos().clone()),
        ),
    ])
}

/// `instFromJsonGetWidgetSourceParams.fromJson`.
pub fn get_widget_source_params_from_json(json: &Json) -> Result<GetWidgetSourceParams, LString> {
    const IND: &str = "Lean.Widget.GetWidgetSourceParams";
    let hash = derived_field(
        json,
        fj::INST_FROM_JSON_U_INT64.get().clone(),
        IND,
        "hash",
        "hash",
    )?;
    let pos = derived_field(
        json,
        lean_calls::lean::data::lsp::basic_aux::INST_FROM_JSON_POSITION
            .get()
            .clone(),
        IND,
        "pos",
        "pos",
    )?;
    Ok(GetWidgetSourceParams::mk(hash.get(), pos))
}

/// `instToJsonUserWidgetDefinition.toJson`.
pub fn user_widget_definition_to_json(x: &UserWidgetDefinition) -> Json {
    mk_obj(vec![
        ("name", Json::str(x.name().clone())),
        ("javascript", Json::str(x.javascript().clone())),
    ])
}

/// `instFromJsonUserWidgetDefinition.fromJson`.
pub fn user_widget_definition_from_json(json: &Json) -> Result<UserWidgetDefinition, LString> {
    const IND: &str = "Lean.Widget.UserWidgetDefinition";
    let name = derived_field(
        json,
        fj::INST_FROM_JSON_STRING.get().clone(),
        IND,
        "name",
        "name",
    )?;
    let javascript = derived_field(
        json,
        fj::INST_FROM_JSON_STRING.get().clone(),
        IND,
        "javascript",
        "javascript",
    )?;
    Ok(UserWidgetDefinition::mk(name, javascript))
}

fn except<T: Value>(r: Result<T, LString>) -> lean_types::init::prelude::Except<LString, T> {
    match r {
        Ok(v) => lean_types::init::prelude::Except::ok(v),
        Err(e) => lean_types::init::prelude::Except::error(e),
    }
}

/// `evalUserWidgetDefinition id` in `MetaM`: `evalConstCheck UserWidgetDefinition
/// ``UserWidgetDefinition id`, its error string thrown as the message.
pub fn eval_user_widget_definition(
    m: &mut MetaM<'_>,
    id: &Name,
) -> Result<UserWidgetDefinition, Exception> {
    use slean_meta::prelude::{CoreOps as _, TraceM as _};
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
        lean_calls::lean::environment::eval_const_check(env, &opts, type_name, id.clone()),
    );
    match r.view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => Ok(a0.clone()),
        lean_types::init::prelude::ExceptView::Error { a0 } => {
            // `throwError` in `MetaM`: `addMessageContextFull`.
            let msg = lean_calls::lean::message::of_format(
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
    let Some(c) = slean_meta::imports::environment_find_q(env, id) else {
        return Ok(None);
    };
    let uwd = Name::str(
        Name::str(
            Name::str(Name::anonymous(), LString::new("Lean")),
            LString::new("Widget"),
        ),
        LString::new("UserWidgetDefinition"),
    );
    if !lean_calls::lean::expr::is_const_of(&lean_calls::lean::declaration::r_type(&c), &uwd) {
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
    use crate::server::requests;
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
    let utf8 = lean_calls::lean::data::lsp::utf16::lsp_pos_to_utf8_pos(&filemap, pos.clone());
    let task = lean_calls::lean::language::lean::util::lean_find_info_tree_at_pos(
        doc.to_editable_document_core().init_snap().clone(),
        filemap.clone(),
        utf8,
        true,
    );
    let task = crate::server::server_task::as_server_task(&lean_types::Task::<Obj>::from_obj(
        task.into_obj(),
    ));
    let (filemap, line) = (Shared::new(filemap), Shared::new(pos.line().clone()));
    let f = lean_obj::closure::Closure::from_fn(3, move |mut a| {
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
        let (filemap, line) = (filemap.get().clone(), line.get().clone());
        let act = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
            0,
            move |m, _| {
                let r: Result<GetWidgetsResponse, Exception> = (|| {
                    use slean_meta::prelude::CoreOps as _;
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
                        let range = lean_calls::lean::syntax::syntax_get_range_q(wi.stx(), false)
                            .get()
                            .cloned()
                            .map(|r| {
                                lean_calls::lean::server::utils::to_lsp_range(filemap.clone(), r)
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
            },
        );
        let ctx = ContextInfo::mk(cc, lean_types::Option::none(), LArray::new());
        let lctx = lean_calls::lean::local_context::EMPTY.get().clone();
        // `ContextInfo.runMetaM … : IO _` lifted into `RequestM`: an IO error becomes a request
        // error.
        let r: Result<Obj, IoError> =
            lean_calls::lean::elab::info_tree::main::context_info_run_meta_m(
                ctx,
                lctx,
                act.into_obj(),
            );
        est_out(r.map_err(|e| requests::request_error_of_io_error(e).into_obj()))
    });
    requests::request_m_map_task_costly(task, f.into_obj(), rc)
}

/// The compiled entries.
pub mod exports {

    pub fn get_widgets(
        pos: lean_types::lean::data::lsp::basic_aux::Position,
        rc: &lean_types::lean::server::requests::RequestContext,
    ) -> Result<Obj, lean_types::lean::server::requests::RequestError> {
        super::get_widgets(pos, rc)
    }

    pub fn widget_source_to_json(x: WidgetSource) -> Json {
        super::widget_source_to_json(&x)
    }
    pub fn widget_source_from_json(
        json: Json,
    ) -> lean_types::init::prelude::Except<LString, WidgetSource> {
        except(super::widget_source_from_json(&json))
    }
    pub fn get_widget_source_params_to_json(x: GetWidgetSourceParams) -> Json {
        super::get_widget_source_params_to_json(&x)
    }
    pub fn get_widget_source_params_from_json(
        json: Json,
    ) -> lean_types::init::prelude::Except<LString, GetWidgetSourceParams> {
        except(super::get_widget_source_params_from_json(&json))
    }
    pub fn user_widget_definition_to_json(x: UserWidgetDefinition) -> Json {
        super::user_widget_definition_to_json(&x)
    }
    pub fn user_widget_definition_from_json(
        json: Json,
    ) -> lean_types::init::prelude::Except<LString, UserWidgetDefinition> {
        except(super::user_widget_definition_from_json(&json))
    }

    pub fn get_widget_source(
        args: lean_types::lean::widget::user_widget::GetWidgetSourceParams,
        rc: &lean_types::lean::server::requests::RequestContext,
    ) -> Result<Obj, lean_types::lean::server::requests::RequestError> {
        super::get_widget_source(args, rc)
    }
    use super::*;

    pub fn add_builtin_module(id: Name, m: Module) -> Result<(), IoError> {
        super::add_builtin_module(id, m)
    }
    pub fn eval_panel_widgets(m: &mut MetaM<'_>) -> Result<LArray<WidgetInstance>, Exception> {
        Ok(LArray::from_vec(super::eval_panel_widgets(m)?))
    }
    pub fn of_hash(m: &mut CoreM<'_>, hash: u64, props: Obj) -> Result<WidgetInstance, Exception> {
        super::of_hash(m, hash, props)
    }
    pub fn save_panel_widget_info(
        m: &mut CoreM<'_>,
        hash: u64,
        props: Obj,
        stx: Syntax,
    ) -> Result<(), Exception> {
        super::save_panel_widget_info(m, hash, props, stx)
    }
    pub fn widget_infos_at_q(text: FileMap, t: InfoTree, hover_line: Nat) -> List<UserWidgetInfo> {
        super::widget_infos_at_q(text, t, hover_line)
    }
}
