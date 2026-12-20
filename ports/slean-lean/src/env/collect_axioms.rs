//! Port of `Lean.Util.CollectAxioms` (`src/Lean/Util/CollectAxioms.lean`): Tarjan-SCC
//! `CollectAxioms.collect`, `collectAndGet`, `collectAxiomsCore`, `CollectAxioms.handleRequest`,
//! `CollectAxioms.resolveImported`, and `collectAxioms` (`OnUnresolved.{error,interactive,ignore}`).

use crate::data::vocab::declaration as decl;
use crate::env::environment::get_module_idx_for_q;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView, InductiveValApi};
use lean_types::lean::environment::{
    ConstantKind, EnvironmentHeaderApi as _, KernelEnvironment, LeanEnvironment,
    LeanEnvironmentApi, OLeanLevel,
};
use lean_types::lean::setup::Import;
use lean_types::lean::util::collect_axioms::{
    CollectedAxioms, CollectedAxiomsApi as _, OnUnresolved, Request, RequestApi as _, State,
    StateApi as _,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{TreeMapExt, TreeSetExt};

type LOption<T> = lean_types::Option<T>;
type Seen = TreeMap<Name, CollectedAxioms>;
type NameSet = TreeSet<Name>;
type IndexMap = TreeMap<Name, Nat>;

lean_obj::global! {
    /// `_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.resolvedRef`
    pub static RESOLVED_REF: Obj = "l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolvedRef";
}

/// `builtin_initialize resolvedRef : IO.Ref (Array Import × NameMap (Array Name)) ← IO.mkRef (#[], {})`.
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.initFn._@.Lean.Util.CollectAxioms.3650197059._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_resolved_ref() -> Result<Obj, IoError> {
    let init = Prod::new(
        LArray::<Import>::new(),
        TreeMap::<Name, LArray<Name>>::empty(),
    );
    Ok(LeanRef::<Obj>::alloc(init.into_obj()).as_obj().clone())
}

/// `CollectAxioms.insertArray s axs`.
fn insert_array(s: NameSet, axs: &LArray<Name>) -> NameSet {
    axs.iter()
        .fold(s, |acc, ax| acc.insert(quick_cmp, ax.clone()))
}

fn sorted_name_set(set: &NameSet) -> LArray<Name> {
    let mut v: Vec<Name> = set.foldl(Vec::new(), |mut acc, n| {
        acc.push(n.clone());
        acc
    });
    v.sort_by(|a, b| {
        if crate::data::data::name::lt(a, b) {
            std::cmp::Ordering::Less
        } else if crate::data::data::name::lt(b, a) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    LArray::from_vec(v)
}

struct M<'a> {
    env: &'a LeanEnvironment,
    kenv: &'a KernelEnvironment,
    local_only: bool,
    seen: Seen,
    axioms: NameSet,
    unresolved: NameSet,
    index: IndexMap,
    stack: Vec<Name>,
    lowlink: usize,
}

impl M<'_> {
    fn collect_expr(&mut self, e: &lean_types::lean::expr::Expr) {
        for c in crate::data::util::fold_consts::get_used_constants(e.clone()).iter() {
            self.collect(c);
        }
    }

    /// `CollectAxioms.collect c` (Tarjan SCC for dependency cycles).
    fn collect(&mut self, c: &Name) {
        if let Some(r) = self.seen.get(quick_cmp, c).cloned() {
            self.axioms = insert_array(
                std::mem::replace(&mut self.axioms, NameSet::empty()),
                r.axioms(),
            );
            self.unresolved = insert_array(
                std::mem::replace(&mut self.unresolved, NameSet::empty()),
                r.unresolved(),
            );
            return;
        }
        if let Some(i) = self.index.get(quick_cmp, c) {
            let idx = i.to_u64().unwrap_or(usize::MAX as u64) as usize;
            if idx < self.lowlink {
                self.lowlink = idx;
            }
            return;
        }
        let saved_axioms = std::mem::replace(&mut self.axioms, NameSet::empty());
        let saved_unresolved = std::mem::replace(&mut self.unresolved, NameSet::empty());
        let saved_lowlink = self.lowlink;
        let idx = self.stack.len();
        self.lowlink = idx;
        self.index = std::mem::replace(&mut self.index, IndexMap::empty()).insert(
            quick_cmp,
            c.clone(),
            Nat::from_u64(idx as u64),
        );
        self.stack.push(c.clone());

        let is_imported = get_module_idx_for_q(self.env, c).get().is_some();
        let raw_info: Option<ConstantInfo> =
            crate::env::environment::kernel_find_q(self.kenv.clone(), c.clone())
                .get()
                .cloned();
        let info = match raw_info {
            Some(ref ci)
                if self.local_only
                    && is_imported
                    && !matches!(ci.view(), ConstantInfoView::AxiomInfo { .. }) =>
            {
                None
            }
            other => other,
        };

        if let Some(info) = info {
            match info.view() {
                ConstantInfoView::AxiomInfo { .. } => {
                    let orig_is_axiom = matches!(
                        crate::core::original_const_kind::get_original_const_kind_q(
                            self.env.clone(),
                            c.clone(),
                        )
                        .get()
                        .map(|b| b.get()),
                        Some(ConstantKind::Axiom)
                    );
                    if is_imported && !orig_is_axiom {
                        self.unresolved = std::mem::replace(&mut self.unresolved, NameSet::empty())
                            .insert(quick_cmp, c.clone());
                    } else {
                        self.axioms = std::mem::replace(&mut self.axioms, NameSet::empty())
                            .insert(quick_cmp, c.clone());
                        self.collect_expr(&decl::ci_type(&info));
                    }
                }
                ConstantInfoView::DefnInfo { .. }
                | ConstantInfoView::ThmInfo { .. }
                | ConstantInfoView::OpaqueInfo { .. } => {
                    self.collect_expr(&decl::ci_type(&info));
                    if let Some(v) = decl::value_q(info.clone(), true).get() {
                        self.collect_expr(v);
                    }
                }
                ConstantInfoView::QuotInfo { .. } => {}
                ConstantInfoView::CtorInfo { .. } | ConstantInfoView::RecInfo { .. } => {
                    self.collect_expr(&decl::ci_type(&info));
                }
                ConstantInfoView::InductInfo { val } => {
                    self.collect_expr(&decl::ci_type(&info));
                    for ctor in val.ctors().iter() {
                        self.collect(ctor);
                    }
                }
                _ => {}
            }
        }

        let result = CollectedAxioms::mk(
            sorted_name_set(&self.axioms),
            sorted_name_set(&self.unresolved),
        );
        let cur_lowlink = self.lowlink;
        if cur_lowlink == idx {
            let members: Vec<Name> = self.stack.split_off(idx);
            let mut seen = std::mem::replace(&mut self.seen, Seen::empty());
            let mut index = std::mem::replace(&mut self.index, IndexMap::empty());
            for mem in members {
                seen = seen.insert(quick_cmp, mem.clone(), result.clone());
                index = index.erase(quick_cmp, &mem);
            }
            self.seen = seen;
            self.index = index;
        }
        self.axioms = insert_array(saved_axioms, result.axioms());
        self.unresolved = insert_array(saved_unresolved, result.unresolved());
        self.lowlink = saved_lowlink.min(cur_lowlink);
    }
}

fn run<R>(
    env: &LeanEnvironment,
    local_only: bool,
    s: State,
    f: impl FnOnce(&mut M<'_>) -> R,
) -> (R, State) {
    let kenv = env.checked().get().clone();
    let stack: Vec<Name> = s.stack().iter().cloned().collect();
    let lowlink = s.lowlink().to_u64().unwrap_or(0) as usize;
    let mut m = M {
        env,
        kenv: &kenv,
        local_only,
        seen: Seen::from_obj(s.seen().clone()),
        axioms: s.axioms().clone(),
        unresolved: s.unresolved().clone(),
        index: IndexMap::from_obj(s.index().clone()),
        stack,
        lowlink,
    };
    drop(s);
    let r = f(&mut m);
    (
        r,
        State::mk(
            m.seen.into_obj(),
            m.axioms,
            m.unresolved,
            m.index.into_obj(),
            LArray::from_vec(m.stack),
            Nat::from_u64(m.lowlink as u64),
        ),
    )
}

fn empty_state() -> State {
    State::mk(
        Seen::empty().into_obj(),
        NameSet::empty(),
        NameSet::empty(),
        IndexMap::empty().into_obj(),
        LArray::new(),
        Nat::small(0),
    )
}

fn ctx_parts(ctx: &Obj) -> (&LeanEnvironment, bool) {
    let c = ctx.ctor().expect("CollectAxioms.Context");
    let env = LeanEnvironment::cast_ref(c.field(0));
    let local_only = c.u8(0) != 0;
    (env, local_only)
}

/// `collectAxiomsCore constName localOnly` in an explicit environment.
pub fn collect_axioms_core_in_env(
    env: &LeanEnvironment,
    c: &Name,
    local_only: bool,
) -> CollectedAxioms {
    let env2 = crate::env::environment::set_exporting(env.clone(), false);
    let (res, _) = run(&env2, local_only, empty_state(), |m| {
        m.collect(c);
        m.seen.get(quick_cmp, c).cloned()
    });
    res.unwrap_or_else(|| CollectedAxioms::mk(LArray::new(), LArray::new()))
}

/// Legacy helper returning the local/loaded axioms array for `c` in `env`.
pub fn collect_axioms_in_env(env: &LeanEnvironment, c: &Name) -> LArray<Name> {
    collect_axioms_core_in_env(env, c, false).axioms().clone()
}

/// `CollectAxioms.collect c`.
#[lean_obj::lean_export("_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.collect", boxed)]
pub fn collect(c: Name, ctx: &Obj, s: State) -> Obj {
    let (env, local_only) = ctx_parts(ctx);
    let ((), s) = run(env, local_only, s, |m| m.collect(&c));
    Prod::new(Obj::boxed(0), s).into_obj()
}

/// `CollectAxioms.collectAndGet c`.
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.collectAndGet",
    boxed
)]
pub fn collect_and_get(c: Name, ctx: &Obj, s: State) -> Obj {
    let (env, local_only) = ctx_parts(ctx);
    let (res, s) = run(env, local_only, s, |m| {
        m.collect(&c);
        m.seen.get(quick_cmp, &c).cloned()
    });
    let res = res.unwrap_or_else(|| {
        crate::data::panic::panic_with_pos(
            CollectedAxioms::mk(LArray::new(), LArray::new()),
            "Lean.Util.CollectAxioms",
            "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.collectAndGet",
            141,
            41,
            &format!(
                "collectAndGet: '{}' not in seen after collect",
                crate::data::panic::name_str(&c)
            ),
        )
    });
    Prod::new(res, s).into_obj()
}

/// `runM env x localOnly` (private).
#[lean_obj::lean_export("_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.runM", erased = [0], boxed, red_arg(x1, x2, x3), red_arg_boxed)]
pub fn run_m(env: LeanEnvironment, x: Obj, local_only: bool) -> Obj {
    let mut ctx = Obj::new_ctor(0, [env.into_obj()], 1).finish();
    ctx.make_mut()
        .expect("new ctor")
        .set_u8(0, u8::from(local_only));
    let r = Closure::cast_ref(&x).apply2(ctx, empty_state().into_obj());
    Prod::<Obj, Obj>::from_obj(r).fst().clone()
}

/// `Lean.CollectAxioms.handleRequest req importArts` (used by `lake collect-axioms`).
#[lean_obj::lean_export("Lean.CollectAxioms.handleRequest", io, boxed)]
pub fn handle_request(req: Request, import_arts: Obj) -> Result<LArray<LArray<Name>>, IoError> {
    let sp_vec: Vec<FilePath> = req.search_path().iter().cloned().collect();
    let sp_list: List<FilePath> = sp_vec
        .into_iter()
        .rev()
        .fold(List::nil(), |acc, fp| List::cons(fp, acc));
    let sp_ref = LeanRef::<Obj>::new(
        crate::lean_globals::lean::util::path::SEARCH_PATH_REF
            .get()
            .clone(),
    )
    .expect("searchPathRef");
    sp_ref.set(sp_list.into_obj());

    let empty_opts = crate::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    let env = crate::env::module_data::import_modules(
        req.imports().clone(),
        empty_opts,
        0,
        LArray::new(),
        false,
        false,
        OLeanLevel::Private,
        import_arts,
    )?;
    let (results, _) = run(&env, false, empty_state(), |m| {
        let mut out = Vec::with_capacity(req.consts().len());
        for c in req.consts().iter() {
            m.collect(c);
            let axs = m
                .seen
                .get(quick_cmp, c)
                .map(|r| r.axioms().clone())
                .unwrap_or_else(LArray::new);
            out.push(axs);
        }
        LArray::from_vec(out)
    });
    Ok(results)
}

/// `CollectAxioms.resolveImported env fileName inServer consts`.
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.resolveImported",
    io,
    boxed
)]
pub fn resolve_imported(
    env: &LeanEnvironment,
    file_name: LString,
    in_server: bool,
    consts: &LArray<Name>,
) -> Result<LArray<Name>, IoError> {
    type CacheMap = TreeMap<Name, LArray<Name>>;
    let imports = crate::env::environment::header(env).imports().clone();
    let r = LeanRef::<Prod<LArray<Import>, CacheMap>>::new(RESOLVED_REF.get().clone())
        .expect("resolvedRef");
    let pair = r.get();
    let same_imports = pair.fst().len() == imports.len()
        && pair.fst().iter().zip(imports.iter()).all(|(a, b)| {
            lean_types::lean::setup::lean_inst_beq_import_beq::<crate::data::derive_rt::Rt>(a, b)
        });
    let mut cached: CacheMap = if same_imports {
        pair.snd().clone()
    } else {
        CacheMap::empty()
    };

    let missing: Vec<Name> = consts
        .iter()
        .filter(|c| cached.get(quick_cmp, c).is_none())
        .cloned()
        .collect();
    if !missing.is_empty() {
        let sp_ref = LeanRef::<List<FilePath>>::new(
            crate::lean_globals::lean::util::path::SEARCH_PATH_REF
                .get()
                .clone(),
        )
        .expect("searchPathRef");
        let search_path: LArray<FilePath> = LArray::from_iter(sp_ref.get().iter().cloned());
        let missing_arr = LArray::from_vec(missing.clone());
        let req = Request::mk(imports.clone(), search_path, missing_arr);
        let req_json = lean_types::lean::util::collect_axioms::lean_collect_axioms_inst_to_json_request_to_json::<
            crate::data::derive_rt::Rt,
        >(req);
        let mut req_str = crate::data::data::json::compress(req_json)
            .as_str()
            .to_string();
        req_str.push('\n');

        let lake_path = crate::data::util::misc::determine_lake_path()?;
        let output = std::process::Command::new(lake_path.to_string().as_str())
            .args([
                "collect-axioms",
                file_name.as_str(),
                "--no-build",
                "--no-cache",
            ])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .and_then(|mut child| {
                use std::io::Write as _;
                if let Some(mut stdin) = child.stdin.take() {
                    let _ = stdin.write_all(req_str.as_bytes());
                }
                child.wait_with_output()
            })
            .map_err(|e| IoError::user_error(LString::new(&e.to_string())))?;

        let code = output.status.code().unwrap_or(-1);
        match code {
            0 => {}
            3 => {
                let suffix = if in_server {
                    "; use the \"Restart File\" command in your editor."
                } else {
                    ""
                };
                return Err(IoError::user_error(LString::new(&format!(
                    "imports are out of date and must be rebuilt{suffix}"
                ))));
            }
            _ => {
                let stderr = String::from_utf8_lossy(&output.stderr);
                return Err(IoError::user_error(LString::new(&format!(
                    "`lake collect-axioms` failed:\n{stderr}\nUse `lake check` to check the axioms used by the project instead."
                ))));
            }
        }
        let stdout = String::from_utf8_lossy(&output.stdout);
        let parsed = crate::data::data::json_parse::parse(LString::new(&stdout));
        let results: LArray<LArray<Name>> = match parsed.view() {
            lean_types::init::prelude::ExceptView::Ok { a0: a } => {
                let arr_json = match a.view() {
                    lean_types::lean::data::json::basic::JsonView::Arr { elems } => elems.clone(),
                    _ => {
                        return Err(IoError::user_error(LString::new(
                            "`lake collect-axioms` returned non-array JSON",
                        )));
                    }
                };
                let mut rows = Vec::with_capacity(arr_json.len());
                for row_j in arr_json.iter() {
                    let row_elems = match row_j.view() {
                        lean_types::lean::data::json::basic::JsonView::Arr { elems } => elems,
                        _ => {
                            return Err(IoError::user_error(LString::new(
                                "`lake collect-axioms` returned non-array row",
                            )));
                        }
                    };
                    let mut names = Vec::with_capacity(row_elems.len());
                    for nj in row_elems.iter() {
                        let nm_res = lean_types::init::prelude::Except::<LString, Name>::from_obj(
                            Closure::cast_ref(
                                crate::data::data::json_from_to::inst_from_json_name().as_obj(),
                            )
                            .apply1(nj.clone().into_obj()),
                        );
                        match nm_res.view() {
                            lean_types::init::prelude::ExceptView::Ok { a0: a } => {
                                names.push(a.clone())
                            }
                            lean_types::init::prelude::ExceptView::Error { a0: a } => {
                                return Err(IoError::user_error(a.clone()));
                            }
                            _ => unreachable!(),
                        }
                    }
                    rows.push(LArray::from_vec(names));
                }
                LArray::from_vec(rows)
            }
            lean_types::init::prelude::ExceptView::Error { a0: a } => {
                return Err(IoError::user_error(a.clone()));
            }
            _ => unreachable!(),
        };
        if results.len() != missing.len() {
            return Err(IoError::user_error(LString::new(
                "`lake collect-axioms` returned an unexpected number of results",
            )));
        }
        for (c, axs) in missing.into_iter().zip(results.iter()) {
            cached = cached.insert(quick_cmp, c, axs.clone());
        }
        r.set(Prod::new(imports, cached.clone()));
    }

    let mut out = Vec::new();
    for c in consts.iter() {
        if let Some(axs) = cached.get(quick_cmp, c) {
            out.extend(axs.iter().cloned());
        }
    }
    Ok(LArray::from_vec(out))
}

/// Complete `collectAxioms` resolution in Rust for `CommandElabM` / `IO` callers.
pub fn collect_axioms_io(
    env: &LeanEnvironment,
    file_name: LString,
    in_server: bool,
    const_name: &Name,
    on_unresolved: OnUnresolved,
) -> Result<LArray<Name>, IoError> {
    let collected = collect_axioms_core_in_env(env, const_name, false);
    let axioms = collected.axioms();
    let unresolved = collected.unresolved();
    if unresolved.is_empty() {
        return Ok(axioms.clone());
    }
    match on_unresolved {
        OnUnresolved::Ignore => Ok(axioms.clone()),
        OnUnresolved::Error => {
            let shown_items: Vec<String> = unresolved
                .iter()
                .take(5)
                .map(|n| crate::data::panic::name_str(n))
                .collect();
            let shown = format!("[{}]", shown_items.join(", "));
            let more = if unresolved.len() > 5 {
                format!(" and {} more", unresolved.len() - 5)
            } else {
                String::new()
            };
            let cname = crate::data::panic::name_str(const_name);
            Err(IoError::user_error(LString::new(&format!(
                "cannot collect the axioms of '{cname}': it depends on imported declarations whose bodies are not loaded, {shown}{more}. Pass `onUnresolved := .interactive` to collect their axioms via `lake collect-axioms` for display, or `onUnresolved := .ignore` to leave them out."
            ))))
        }
        OnUnresolved::Interactive => {
            let resolved =
                resolve_imported(env, file_name, in_server, unresolved).map_err(|e| {
                    let es = slean_init::system::init::system::io_error::to_string(e);
                    IoError::user_error(LString::new(&format!(
                        "failed to collect the axioms of imported declarations: {}",
                        es.as_str()
                    )))
                })?;
            let set = insert_array(insert_array(NameSet::empty(), axioms), &resolved);
            Ok(sorted_name_set(&set))
        }
    }
}

/// Generic monadic `collectAxiomsCore` and `collectAxioms`.
pub mod generic {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::data::options::MonadOptionsApi as _;
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};
    use lean_types::lean::log::MonadLogApi as _;

    /// `Lean.collectAxiomsCore constName localOnly`.
    #[lean_obj::lean_export("Lean.collectAxiomsCore", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed)]
    pub fn collect_axioms_core(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        c: Name,
        local_only: bool,
    ) -> Obj {
        let pure = inst_monad.to_applicative().to_pure().pure().clone();
        let k = Closure::from_fn_local(1, move |mut args| {
            let env = LeanEnvironment::from_obj(args.pop().expect("env"));
            let res = collect_axioms_core_in_env(&env, &c, local_only);
            Closure::cast_ref(&pure).apply2(Obj::boxed(0), res.into_obj())
        });
        Closure::cast_ref(inst_monad.to_bind().bind()).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_env.get_env().clone(),
            k.into_obj(),
        )
    }

    /// `Lean.collectAxioms constName onUnresolved`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.collectAxioms", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7), red_arg_boxed, repr(x7 = u8))]
    pub fn collect_axioms(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        inst_log: lean_types::lean::log::MonadLog<Obj>,
        inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
        inst_lift: Obj,
        c: Name,
        on_unresolved: OnUnresolved,
    ) -> Obj {
        let bind = inst_monad.to_bind().bind().clone();
        let pure = inst_monad.to_applicative().to_pure().pure().clone();
        let get_file_name = inst_log.get_file_name().clone();
        let get_options = inst_opts.get_options().clone();
        let bind2 = bind.clone();
        let k_env = Closure::from_fn_local(1, move |mut args| {
            let env = LeanEnvironment::from_obj(args.pop().expect("env"));
            let collected = collect_axioms_core_in_env(&env, &c, false);
            if collected.unresolved().is_empty() || on_unresolved == OnUnresolved::Ignore {
                return Closure::cast_ref(&pure)
                    .apply2(Obj::boxed(0), collected.axioms().clone().into_obj());
            }
            let bind3 = bind2.clone();
            let c2 = c.clone();
            let inst_lift2 = inst_lift.clone();
            let get_options2 = get_options.clone();
            let k_file = Closure::from_fn_local(1, move |mut args| {
                let file_name = LString::from_obj(args.pop().expect("fileName"));
                let env2 = env.clone();
                let c3 = c2.clone();
                let inst_lift3 = inst_lift2.clone();
                let k_opts = Closure::from_fn_local(1, move |mut args| {
                    let opts = lean_types::lean::data::options::Options::from_obj(
                        args.pop().expect("opts"),
                    );
                    let in_server = crate::data::data::options::get_bool(
                        &opts,
                        &crate::core::rt::names::name(&["Elab", "inServer"]),
                        false,
                    );
                    let env3 = env2.clone();
                    let file3 = file_name.clone();
                    let c4 = c3.clone();
                    let io_act = Closure::from_fn_local(1, move |_| {
                        lean_obj::closure::est_out(
                            collect_axioms_io(&env3, file3.clone(), in_server, &c4, on_unresolved)
                                .map(Value::into_obj)
                                .map_err(Value::into_obj),
                        )
                    });
                    Closure::cast_ref(&inst_lift3).apply2(Obj::boxed(0), io_act.into_obj())
                });
                Closure::cast_ref(&bind3).apply4(
                    Obj::boxed(0),
                    Obj::boxed(0),
                    get_options2.clone(),
                    k_opts.into_obj(),
                )
            });
            Closure::cast_ref(&bind2).apply4(
                Obj::boxed(0),
                Obj::boxed(0),
                get_file_name.clone(),
                k_file.into_obj(),
            )
        });
        Closure::cast_ref(&bind).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_env.get_env().clone(),
            k_env.into_obj(),
        )
    }
}

/// `CollectAxioms.insertArray s axs` (private): the compiled entry.
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.insertArray",
    boxed
)]
pub fn insert_array_e(s: NameSet, axs: &LArray<Name>) -> NameSet {
    insert_array(s, axs)
}

/// This module's closed constants (spec 016).
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedCollectedAxioms", module = "Lean.Util.CollectAxioms")] pub c_l_lean_instinhabitedcollectedaxioms "Lean.instInhabitedCollectedAxioms" = {
        let x_1 = c_l_lean_instinhabitedcollectedaxioms_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedCollectedAxioms.default", module = "Lean.Util.CollectAxioms")] pub c_l_lean_instinhabitedcollectedaxioms_default "Lean.instInhabitedCollectedAxioms.default" = {
        let x_1 = c_l_lean_instinhabitedcollectedaxioms_default_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_instinhabitedcollectedaxioms_default_closed_0 "Lean.instInhabitedCollectedAxioms.default._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_instinhabitedcollectedaxioms_default_closed_1 "Lean.instInhabitedCollectedAxioms.default._closed_1" = {
        let x_1 = c_l_lean_instinhabitedcollectedaxioms_default_closed_0();
        let x_2 = ctor(0, [x_1.clone(), x_1.clone()], 0).finish();
        x_2
    } }
}
