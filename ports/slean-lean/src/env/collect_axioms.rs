//! Lean/Util/CollectAxioms.lean: the axioms a constant depends on (`CollectAxioms.collect`,
//! `collectAndGet`), with the pre-computed entries of imported declarations
//! (`ExportedAxiomsState.find?`). The state (`seen`, `axioms`) is Lean's maps, updated as Lean's
//! code updates them; `collectAxioms` itself (generic over the monad) and the extension's export
//! function stay Lean's and call these.

use crate::data::vocab::declaration as decl;
use crate::env::environment::get_module_idx_for_q;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView, InductiveValApi};
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::lean::environment::{KernelEnvironment, LeanEnvironment, LeanEnvironmentApi};
use lean_types::lean::util::collect_axioms::{
    ExportedAxiomsState, ExportedAxiomsStateApi, State, StateApi,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use slean_kernel_lean::environment::TakenIn;
use slean_olean::equiv::EXPORTED_AXIOMS;
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{TreeMapExt, TreeSetExt};

type LOption<T> = lean_types::Option<T>;
type Seen = TreeMap<Name, LArray<Name>>;
type NameSet = TreeSet<Name>;

/// `CollectAxioms.insertArray s axs`.
fn insert_array(s: NameSet, axs: &LArray<Name>) -> NameSet {
    axs.iter()
        .fold(s, |acc, ax| acc.insert(quick_cmp, ax.clone()))
}

/// Who asks what a constant rests on.
enum By {
    /// Lean's functions, which go by their definitions: `extFind?`, as they are given it.
    Definition(Closure),
    /// Whoever tells it, or writes it into a module (spec 014 FR99).
    Report(Report),
}

/// What a report goes by: what the kernel took in, and what the data of the modules that the environment imports says of the axioms of
/// their constants. (Never the state of `exportedAxiomsExt`, which the file's own code can replace.)
struct Report {
    taken: TakenIn,
    /// The environment with these modules in its header.
    env: LeanEnvironment,
    /// What the modules say that were asked, by their numbers.
    said: std::collections::HashMap<usize, Option<Entries>>,
    /// Whether a module means another axiom by a name than Lean's own that the file has under it ([`TakenIn::passes_for_lean_s`]).
    others: std::collections::HashMap<(usize, Name), bool>,
}

/// `exportedAxiomsExt`'s entries of a module, in the order of `Name.quickLt`.
type Entries = LArray<Prod<Name, LArray<Name>>>;

impl Report {
    /// What the module says that the imported constant `n` is from. `None` where it says nothing (then what `n` is made of tells), or
    /// where `n` isn't imported.
    fn axioms(&mut self, n: &Name) -> Option<LArray<Name>> {
        let (from, at) = self.taken.module_of(n)?;
        if self.taken.is_two(n) {
            // (spec 014 FR102: the list would be the first module's, and the constant can be the other's)
            return Some(LArray::from_vec(vec![n.clone()]));
        }
        let modules = crate::env::environment::header_ref(&self.env).module_data();
        let Some(data) = modules.get(from).filter(|d| d.as_obj().addr() == at) else {
            // (the list of the modules' data was written over a moment ago: nothing is known of any)
            return Some(LArray::from_vec(vec![n.clone()]));
        };
        let said = self.said.entry(from).or_insert_with(|| {
            let is_it = |n: &Name| lean_types::names::is(n, EXPORTED_AXIOMS);
            let last = data.entries().iter().filter(|e| is_it(e.fst())).last()?;
            Some(LArray::cast_ref(last.snd().as_obj()).clone())
        });
        let axs = crate::compiler_ir::bin_search_named(said.as_ref()?, n)?.snd();
        // (spec 014 FR102: the module means another one by a name that the file has of Lean's own. Then `n` stands for it.)
        let (taken, others) = (&self.taken, &mut self.others);
        let mut is_other = |ax: &Name| {
            let known = others.entry((from, ax.clone()));
            *known.or_insert_with(|| taken.passes_for_lean_s(from, ax))
        };
        if !axs.iter().any(&mut is_other) {
            return Some(axs.clone());
        }
        let mut axs: Vec<Name> = axs.iter().filter(|ax| !is_other(ax)).cloned().collect();
        if !axs.contains(n) {
            axs.push(n.clone());
        }
        axs.sort_by(in_order);
        Some(LArray::from_vec(axs))
    }
}

/// `Name.lt`, as the lists are sorted.
fn in_order(a: &Name, b: &Name) -> std::cmp::Ordering {
    let lt = crate::data::data::name::lt;
    match () {
        () if lt(a, b) => std::cmp::Ordering::Less,
        () if lt(b, a) => std::cmp::Ordering::Greater,
        () => std::cmp::Ordering::Equal,
    }
}

struct M<'a> {
    by: By,
    env: &'a LeanEnvironment,
    kenv: &'a KernelEnvironment,
    seen: Seen,
    axioms: NameSet,
}

impl M<'_> {
    /// What is said of the axioms of `c`, without a look at what it's made of.
    fn said(&mut self, c: &Name) -> Option<LArray<Name>> {
        match &mut self.by {
            By::Definition(ext_find) => {
                let found = ext_find.apply2(self.env.clone().into_obj(), c.clone().into_obj());
                LOption::from_obj(found).get().cloned()
            }
            // spec 014 FR105: of a constant in an environment that isn't the kernel's nothing is known
            By::Report(r) if !r.taken.is_known() => Some(LArray::from_vec(vec![c.clone()])),
            By::Report(r) => r.axioms(c),
        }
    }
    fn collect_expr(&mut self, e: &lean_types::lean::expr::Expr) {
        for c in crate::data::util::fold_consts::constants_now(e) {
            self.collect(&c);
        }
    }
    /// `CollectAxioms.collect extFind? c`.
    fn collect(&mut self, c: &Name) {
        if let Some(axs) = &self.said(c) {
            self.axioms = insert_array(std::mem::replace(&mut self.axioms, NameSet::empty()), axs);
            self.seen = std::mem::replace(&mut self.seen, Seen::empty()).insert(
                quick_cmp,
                c.clone(),
                axs.clone(),
            );
            return;
        }
        if let Some(axs) = self.seen.get(quick_cmp, c).cloned() {
            self.axioms = insert_array(std::mem::replace(&mut self.axioms, NameSet::empty()), &axs);
            return;
        }
        let saved = std::mem::replace(&mut self.axioms, NameSet::empty());
        self.seen = std::mem::replace(&mut self.seen, Seen::empty()).insert(
            quick_cmp,
            c.clone(),
            LArray::from_vec(Vec::new()),
        );
        // A read of the constant's proof or value (spec 043 FR5).
        let info: Option<ConstantInfo> =
            crate::env::environment::kernel_find(self.kenv, c, slean_record::ConstPart::Body)
                .cloned();
        // spec 014 FR99, FR102: in a report, one that isn't what the kernel took in is an axiom of its own, and so is an import's that
        // names something else than what the file has by that name
        if matches!(&self.by, By::Report(r) if !r.taken.has(c, info.as_ref())) {
            self.axioms =
                std::mem::replace(&mut self.axioms, NameSet::empty()).insert(quick_cmp, c.clone());
        }
        if let Some(info) = info {
            match info.view() {
                ConstantInfoView::AxiomInfo { .. } => {
                    self.axioms = std::mem::replace(&mut self.axioms, NameSet::empty())
                        .insert(quick_cmp, c.clone());
                    self.collect_expr(&decl::ci_type(&info));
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
        let mut result: Vec<Name> = self.axioms.foldl(Vec::new(), |mut v, n| {
            v.push(n.clone());
            v
        });
        result.sort_by(in_order);
        let result = LArray::from_vec(result);
        self.seen = std::mem::replace(&mut self.seen, Seen::empty()).insert(
            quick_cmp,
            c.clone(),
            result.clone(),
        );
        self.axioms = insert_array(saved, &result);
    }
}

fn run<R>(by: By, env: &LeanEnvironment, s: State, f: impl FnOnce(&mut M<'_>) -> R) -> (R, State) {
    let kenv = env.checked().get().clone();
    let mut m = M {
        by,
        env,
        kenv: &kenv,
        seen: Seen::from_obj(s.seen().clone()),
        axioms: s.axioms().clone(),
    };
    drop(s);
    let r = f(&mut m);
    (r, State::mk(m.seen.into_obj(), m.axioms))
}

/// A report on `env`, whose own constants were declared over its imports'.
fn report(env: &LeanEnvironment, taken: TakenIn) -> By {
    By::Report(Report {
        taken,
        env: crate::env::environment::set_exporting(env.clone(), false),
        said: Default::default(),
        others: Default::default(),
    })
}

/// spec 033 FR12: the axioms `roots` rest on in the kernel's environment `kenv`, one made from
/// `imported`: an imported constant's as the modules say that `imported` has, before any code of the file ran.
pub fn axioms_of(
    imported: &LeanEnvironment,
    kenv: &KernelEnvironment,
    roots: &[Name],
) -> Vec<Name> {
    let mut m = M {
        by: report(imported, TakenIn::over(kenv, imported.checked().get())),
        env: imported,
        kenv,
        seen: Seen::empty(),
        axioms: NameSet::empty(),
    };
    for c in roots {
        m.collect(c);
    }
    m.axioms.foldl(Vec::new(), |mut v, n| {
        v.push(n.clone());
        v
    })
}

/// What `c` rests on in `env`, for whoever tells it: `collectAxioms`, with what the kernel didn't take in, or nobody checked, among
/// the axioms (spec 014 FR99, FR103). `collectAxioms` itself is a pure function of an environment, which anyone can put together:
/// it has to say what its definition does.
pub fn reported(env: &LeanEnvironment, c: &Name) -> LArray<Name> {
    let by = report(env, crate::env::module_data::taken_in(env));
    let init = State::mk(Seen::empty().into_obj(), NameSet::empty());
    let (axs, _) = run(by, env, init, |m| {
        m.collect(c);
        m.seen.get(quick_cmp, c).cloned()
    });
    axs.unwrap_or_default()
}

/// `CollectAxioms.collect extFind? c` (in `ReaderT Environment (StateM State)`).
pub fn collect(ext_find: Obj, c: Name, env: &LeanEnvironment, s: State) -> Obj {
    let by = By::Definition(Closure::from_obj(ext_find));
    let ((), s) = run(by, env, s, |m| m.collect(&c));
    Prod::new(Obj::boxed(0), s).into_obj()
}
/// `CollectAxioms.collectAndGet extFind? c`; a name missing from `seen` afterwards is the source's
/// `panic!` (Lean/Util/CollectAxioms.lean:81), whose `default` at `M (Array Name)` is `pure #[]`.
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.collectAndGet",
    boxed
)]
pub fn collect_and_get(ext_find: Obj, c: Name, env: &LeanEnvironment, s: State) -> Obj {
    let by = By::Definition(Closure::from_obj(ext_find));
    let (axs, s) = run(by, env, s, |m| {
        m.collect(&c);
        m.seen.get(quick_cmp, &c).cloned()
    });
    match axs {
        Some(axs) => Prod::new(axs, s).into_obj(),
        None => {
            let axs = crate::data::panic::panic_with_pos(
                LArray::<Name>::new(),
                "Lean.Util.CollectAxioms",
                "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.collectAndGet",
                81,
                41,
                &format!("collectAndGet: '{}' not in seen after collect", c),
            );
            Prod::new(axs, s).into_obj()
        }
    }
}
/// `ExportedAxiomsState.find? s env c`: a binary search in the module's sorted entries.
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.ExportedAxiomsState.find?",
    boxed
)]
pub fn exported_find_q(
    s: &ExportedAxiomsState,
    env: &LeanEnvironment,
    c: Name,
) -> LOption<LArray<Name>> {
    let c = &c;
    let Some(idx) = get_module_idx_for_q(env, c)
        .get()
        .and_then(|i| i.to_u64())
        .map(|i| i as usize)
    else {
        return LOption::none();
    };
    let Some(entries) = s.imported_module_entries().get(idx) else {
        return LOption::none();
    };
    let entries: &LArray<Prod<Name, LArray<Name>>> = LArray::cast_ref(entries.as_obj());
    let entry = crate::compiler_ir::bin_search_named(entries, c);
    LOption::from_option(entry.map(|e| e.snd().clone()))
}

/// `runM env x` (private): `x` run with the environment and an empty state, its value.
#[lean_obj::lean_export("_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.runM", erased = [0], red_arg(x1, x2))]
pub fn run_m(env: LeanEnvironment, x: Obj) -> Obj {
    use lean_types::lean::util::collect_axioms::{State as CState, StateApi as CStateApi};
    use lean_types::{Prod, ProdApi};
    let init = CState::mk(
        TreeMap::<Name, Obj>::empty().into_obj(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::empty(),
    );
    let r = Closure::from_obj(x).into_apply2(env.into_obj(), init.into_obj());
    Prod::<Obj, Obj>::from_obj(r).fst().clone()
}

/// `collectAxioms constName` (over the caller's `Monad`/`MonadEnv`), as the compiled code builds
/// it: `getEnv >>= fun env => pure (runM (env.setExporting false) (collectAndGet find? c))` with
/// `find?` the imported entries of `exportedAxiomsExt`.
pub mod generic {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Inhabited, Monad, MonadApi, PureApi};
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi, MonadEnv, MonadEnvApi};

    lean_obj::global! {
        /// `exportedAxiomsExt` (private).
        pub static EXPORTED_AXIOMS_EXT: Obj = "l___private_Lean_Util_CollectAxioms_0__Lean_exportedAxiomsExt";
        /// `instInhabitedExportedAxiomsState` (private).
        pub static INST_INHABITED_STATE: Obj = "l___private_Lean_Util_CollectAxioms_0__Lean_instInhabitedExportedAxiomsState";
    }
    lean_obj::import! {
        pap fn find_q_pap(s: Obj) -> Closure = "l___private_Lean_Util_CollectAxioms_0__Lean_ExportedAxiomsState_find_x3f___boxed" / 3;
        pap fn collect_and_get_pap(find: Obj, c: Obj) -> Closure = "l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed" / 4;
        pap fn collect_lam_0_pap(inh: Obj, c: Obj, pure: Obj) -> Closure = "l_Lean_collectAxioms___redArg___lam__0" / 4;
    }

    /// `collectAxioms constName`.
    #[lean_obj::lean_export("Lean.collectAxioms", erased = [0], red_arg(x1, x2, x3))]
    pub fn collect_axioms(inst_monad: Monad<Obj>, inst_env: MonadEnv<Obj>, c: Name) -> Obj {
        let pure = inst_monad.to_applicative().to_pure().pure().clone();
        let k = collect_lam_0_pap(INST_INHABITED_STATE.get().clone(), c.into_obj(), pure);
        Closure::cast_ref(inst_monad.to_bind().bind()).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_env.get_env().clone(),
            k.into_obj(),
        )
    }

    /// `collectAxioms`' continuation over the environment.
    #[lean_obj::lean_export("Lean.collectAxioms._redArg._lam_0")]
    pub fn collect_lam_0(inh: Obj, c: Obj, pure: Obj, env: Obj) -> Obj {
        let env = LeanEnvironment::from_obj(env);
        let env2 = crate::env::environment::set_exporting(env.clone(), false);
        let find = find_in(inh, env);
        let act = collect_and_get_pap(find.into_obj(), c);
        let r = run_m(env2, act.into_obj());
        Closure::from_obj(pure).into_apply2(Obj::boxed(0), r)
    }

    /// `find?` on `env`'s state of `exportedAxiomsExt`.
    fn find_in(inh: Obj, env: LeanEnvironment) -> Closure {
        let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
            EXPORTED_AXIOMS_EXT.get(),
        );
        find_q_pap(crate::env::environment::persistent_get_state(
            Inhabited::<Obj>::from_obj(inh),
            ext,
            env,
            &AsyncMode::main_only(),
            Name::anonymous(),
            false,
        ))
    }
}

// ----- `builtin_initialize exportedAxiomsExt …` (its `initFn` and lambdas) -----

lean_obj::import! {
    pap fn eae_mk_initial_pap(default: Obj) -> Closure = "l___private_Lean_Util_CollectAxioms_0__Lean_initFn___lam__6_00___x40_Lean_Util_CollectAxioms_53144371____hygCtx___hyg_2____boxed" / 2;
    pap fn eae_add_imported_pap() -> Closure = "l___private_Lean_Util_CollectAxioms_0__Lean_initFn___lam__3_00___x40_Lean_Util_CollectAxioms_53144371____hygCtx___hyg_2____boxed" / 3;
    pap fn eae_add_entry_pap() -> Closure = "l___private_Lean_Util_CollectAxioms_0__Lean_initFn___lam__2_00___x40_Lean_Util_CollectAxioms_53144371____hygCtx___hyg_2____boxed" / 2;
    pap fn eae_export_entries_ex_pap(capacity: Obj) -> Closure = "l___private_Lean_Util_CollectAxioms_0__Lean_initFn___lam__5_00___x40_Lean_Util_CollectAxioms_53144371____hygCtx___hyg_2_" / 3;
    pap fn eae_stats_pap() -> Closure = "l___private_Lean_Util_CollectAxioms_0__Lean_initFn___lam__1_00___x40_Lean_Util_CollectAxioms_53144371____hygCtx___hyg_2____boxed" / 1;

    pap fn eae_export_entries_pap() -> Closure = "l___private_Lean_Util_CollectAxioms_0__Lean_initFn___lam__0_00___x40_Lean_Util_CollectAxioms_53144371____hygCtx___hyg_2____boxed" / 1;
}

/// `builtin_initialize exportedAxiomsExt : PersistentEnvExtension (Name × Array Name) (Name ×
/// Array Name) ExportedAxiomsState ← registerPersistentEnvExtension { mkInitial := pure {},
/// addImportedFn := fun importedEntries => pure { importedModuleEntries := importedEntries },
/// addEntryFn := fun s _ => s, exportEntriesFnEx := …, asyncMode := .mainOnly }`: its `initFn`,
/// the descriptor's defaults spelled out (`name := decl_name%`, `statsFn := fun _ => .nil`, no
/// `replay?`, `exportEntriesFn := fun _ => #[]`).
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.initFn._@.Lean.Util.CollectAxioms.53144371._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_exported_axioms_ext() -> Result<
    lean_types::lean::environment::PersistentEnvExtension<
        Prod<Name, LArray<Name>>,
        Prod<Name, LArray<Name>>,
        ExportedAxiomsState,
    >,
    lean_types::init::system::io_error::Error,
> {
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    let default = generic::INST_INHABITED_STATE.get().clone();
    // `decl_name%`: the extension is private
    let name = lean_obj::Shared::new(crate::core::rt::names::name(&[
        "_private",
        "Lean",
        "Util",
        "CollectAxioms",
    ]))
    .into_inner();
    let name = Name::str(
        Name::str(
            Name::num(name, lean_obj::Nat::small(0)),
            lean_obj::LString::new("Lean"),
        ),
        lean_obj::LString::new("exportedAxiomsExt"),
    );
    let name = lean_obj::Shared::new(name).into_inner();
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        name,
        eae_mk_initial_pap(default.clone()).into_obj(),
        eae_add_imported_pap().into_obj(),
        eae_add_entry_pap().into_obj(),
        eae_export_entries_ex_pap(Obj::boxed(0)).into_obj(),
        eae_stats_pap().into_obj(),
        AsyncMode::main_only(),
        LOption::none(),
        false,
        false,
    );
    let descr =
        PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, eae_export_entries_pap().into_obj());
    crate::env::environment::register_persistent_env_extension_unsafe(
        &lean_types::init::prelude::Inhabited::from_obj(default),
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(|e| lean_types::lean::environment::PersistentEnvExtension::from_obj(e.into_obj()))
}

/// `exportEntriesFn`'s default given `exportEntriesFnEx` (`_lam_0`): `fun _ => #[]`.
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.initFn._lam_0._@.Lean.Util.CollectAxioms.53144371._hygCtx._hyg.2",
    boxed
)]
pub fn eae_export_entries_l(_s: &Obj) -> Obj {
    LArray::<Obj>::new().into_obj()
}

/// `statsFn`'s default (`_lam_1`): `fun _ => Format.nil`.
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.initFn._lam_1._@.Lean.Util.CollectAxioms.53144371._hygCtx._hyg.2",
    boxed
)]
pub fn eae_stats_l(_s: &Obj) -> Obj {
    Obj::boxed(0)
}

/// `addEntryFn := fun s _ => s` (`_lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.initFn._lam_2._@.Lean.Util.CollectAxioms.53144371._hygCtx._hyg.2",
    boxed
)]
pub fn eae_add_entry_l(s: &Obj, _e: &Obj) -> Obj {
    s.clone()
}

/// `addImportedFn := fun importedEntries => pure { importedModuleEntries := importedEntries }`
/// (`_lam_3`; a one-field structure is its field).
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.initFn._lam_3._@.Lean.Util.CollectAxioms.53144371._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn eae_add_imported_l(imported: Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(imported))
}

/// `mkInitial := pure {}` (`_lam_6`, given the default).
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.initFn._lam_6._@.Lean.Util.CollectAxioms.53144371._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn eae_mk_initial_l(default: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(default))
}

/// `exportEntriesFnEx env s` (`_lam_5`): every current-module constant the exported view has
/// (`env.checked.get.constants.foldStage2` filtered by `(env.setExporting true).find?`), with the
/// axioms it depends on, computed in one shared state over the private view (`CollectAxioms.runM
/// (env.setExporting false) (allNames.mapM fun name => return (name, ← collectAndGet s.find?
/// name))`), sorted by `Name.quickLt` and the same at every level (`.uniform`).
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.initFn._lam_5._@.Lean.Util.CollectAxioms.53144371._hygCtx._hyg.2"
)]
pub fn eae_export_entries_ex_l(_capacity: Obj, env: Obj, _s: Obj) -> Obj {
    let entries = entries(&LeanEnvironment::from_obj(env));
    crate::env::environment::olean_entries_uniform(entries.into_obj()).into_obj()
}

/// The entries of `exportedAxiomsExt` in the module that `env` is written as: what [`eae_export_entries_ex_l`] says, by a report on it. And
/// one for each constant that nobody checked, or that's wrong (spec 014 FR103), whether the module shows it or not: whoever imports all of
/// the module sees it, and in v4.33 and v4.34 whoever imports it can come by one that is in the kernel's environment alone.
pub(crate) fn entries(env: &LeanEnvironment) -> LArray<Obj> {
    use lean_types::lean::environment::KernelEnvironmentApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    let exported_env = crate::env::environment::set_exporting(env.clone(), true);
    let taken = crate::env::module_data::taken_in(env);
    let unchecked = taken.unchecked().into_iter();
    let unchecked = unchecked.fold(NameSet::empty(), |all, n| all.insert(quick_cmp, n));
    let kenv = env.checked().get().clone();
    let map2 = {
        use slean_rt::containers::const_map::ConstMapExt as _;
        kenv.constants_unrecorded().local()
    };
    let all_names: Vec<Name> = map2.foldl(Vec::new(), |mut names, name, _| {
        let shown = crate::env::environment::find_q(exported_env.clone(), name.clone(), false);
        if shown.get().is_some() || unchecked.contains(quick_cmp, name) {
            names.push(name.clone());
        }
        names
    });
    let init = State::mk(Seen::empty().into_obj(), NameSet::empty());
    let (mut entries, _) = run(report(env, taken), env, init, |m| {
        all_names
            .iter()
            .map(|n| {
                m.collect(n);
                // `collect` records `n` in `seen`, so the original's panic is unreachable
                let axs = m.seen.get(quick_cmp, n).cloned().unwrap_or_default();
                (n.clone(), axs)
            })
            .collect::<Vec<_>>()
    });
    // `qsort (Name.quickLt ·.1 ·.1)`: the names are distinct, so any sort gives Lean's order
    entries.sort_by(|a, b| quick_cmp(&a.0, &b.0));
    LArray::from_vec(
        entries
            .into_iter()
            .map(|(n, axs)| Prod::<Name, LArray<Name>>::new(n, axs).into_obj())
            .collect(),
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{nat, obj};
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Util.CollectAxioms.0.Lean.instInhabitedExportedAxiomsState", module = "Lean.Util.CollectAxioms")] pub c_l_private_lean_util_collectaxioms_0_lean_instinhabitedexportedaxiomsstate "_private.Lean.Util.CollectAxioms.0.Lean.instInhabitedExportedAxiomsState" = {
        let _x_1 = nat(0);
        obj(lean_obj::LArray::<lean_obj::Obj>::new())
    } }
}
