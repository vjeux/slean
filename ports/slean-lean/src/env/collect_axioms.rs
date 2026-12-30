//! Lean/Util/CollectAxioms.lean: the axioms a constant depends on (`CollectAxioms.collect`,
//! `collectAndGet`), with the pre-computed entries of imported declarations
//! (`ExportedAxiomsState.find?`). The state (`seen`, `axioms`) is Lean's maps, updated as Lean's
//! code updates them; `collectAxioms` itself (generic over the monad) and the extension's export
//! function stay Lean's and call these.

use crate::data::vocab::declaration as decl;
use crate::env::environment::get_module_idx_for_q;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView};
use lean_types::lean::environment::{
    KernelEnvironment, LeanEnvironment, PersistentEnvExtensionDescrCoreApi as _,
};
use lean_types::lean::util::collect_axioms::{
    ExportedAxiomsState, ExportedAxiomsStateApi, State, StateApi,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_kernel_lean::environment::TakenIn;
use slean_kernel_lean::names::NamesOnce;
use slean_kernel_lean::rests_on::{Ask, RestsOn};
use slean_olean::equiv::EXPORTED_AXIOMS;
use slean_record::ConstPart;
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

/// `CollectAxioms.collect` as it's defined, over `extFind?` as it is given. (It's a pure function of an environment, which anyone can put together.)
struct M<'a> {
    ext_find: Closure,
    env: &'a LeanEnvironment,
    kenv: &'a KernelEnvironment,
    seen: Seen,
    axioms: NameSet,
}

impl M<'_> {
    fn saw(&mut self, c: &Name, axs: LArray<Name>) {
        let seen = std::mem::replace(&mut self.seen, Seen::empty());
        self.seen = seen.insert(quick_cmp, c.clone(), axs);
    }
    /// `CollectAxioms.collect extFind? c`.
    fn collect(&mut self, c: &Name) {
        let before = std::mem::replace(&mut self.axioms, NameSet::empty());
        let found = (self.ext_find).apply2(self.env.clone().into_obj(), c.clone().into_obj());
        if let Some(axs) = LOption::<LArray<Name>>::from_obj(found).get() {
            self.axioms = insert_array(before, axs);
            return self.saw(c, axs.clone());
        }
        if let Some(axs) = self.seen.get(quick_cmp, c) {
            self.axioms = insert_array(before, axs);
            return;
        }
        self.saw(c, LArray::from_vec(Vec::new()));
        // A read of the constant's proof or value (spec 043 FR5).
        let info = crate::env::environment::kernel_find(self.kenv, c, ConstPart::Body).cloned();
        let (is_an_axiom, to) = info.as_ref().map(goes_to).unwrap_or_default();
        if is_an_axiom {
            self.axioms = NameSet::empty().insert(quick_cmp, c.clone());
        }
        to.iter().for_each(|c| self.collect(c));
        let result = in_order(self.axioms.foldl(Vec::new(), |mut v, n| {
            v.push(n.clone());
            v
        }));
        self.axioms = insert_array(before, &result);
        self.saw(c, result);
    }
}

/// The `match` of `CollectAxioms.collect`: whether a constant is an axiom, the constants of its type and of its value, and the constructors after those.
fn goes_to(info: &ConstantInfo) -> (bool, Vec<Name>) {
    let of = crate::data::util::fold_consts::constants;
    let mut to = of(&decl::ci_type(info));
    match info.view() {
        ConstantInfoView::AxiomInfo { .. } => return (true, to),
        ConstantInfoView::QuotInfo { .. } => to.clear(),
        ConstantInfoView::InductInfo { val } => to.extend(val.ctors().iter().cloned()),
        _ => to.extend((decl::value_q(info.clone(), true).get().into_iter()).flat_map(of)),
    }
    (false, to)
}

fn run<R>(
    ext_find: Obj,
    env: &LeanEnvironment,
    s: State,
    f: impl FnOnce(&mut M<'_>) -> R,
) -> (R, State) {
    let kenv = env.checked().get().clone();
    let mut m = M {
        ext_find: Closure::from_obj(ext_find),
        env,
        kenv: &kenv,
        seen: Seen::from_obj(s.seen().clone()),
        axioms: s.axioms().clone(),
    };
    drop(s);
    let r = f(&mut m);
    (r, State::mk(m.seen.into_obj(), m.axioms))
}

/// Where a report compares Lean's objects with what the kernel took in: of each constant that it comes by, or somebody else does of all of them behind it, before
/// anybody goes by the report, as a module's writer does (`TakenIn::check_saved`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Compared {
    Here,
    Later,
}

/// What a report goes by: what the kernel took in, and what the data of the modules that the environment imports says of the axioms of
/// their constants. (Never the state of `exportedAxiomsExt`, which the file's own code can replace.)
struct Report<'a> {
    taken: TakenIn,
    kenv: &'a KernelEnvironment,
    compared: Compared,
    /// The environment with these modules in its header.
    env: LeanEnvironment,
    /// What the modules say that were asked, by their numbers.
    said: std::collections::HashMap<usize, Option<Entries>>,
    names: NamesOnce,
}

/// `exportedAxiomsExt`'s entries of a module, in the order of `Name.quickLt`.
type Entries = LArray<Prod<Name, LArray<Name>>>;

impl Report<'_> {
    /// What the module says that the imported constant `n` is from. `None` where it says nothing (then what `n` is made of tells), or
    /// where `n` isn't imported.
    fn axioms(&mut self, n: &Name) -> Option<LArray<Name>> {
        let (from, at) = self.taken.module_of(n)?;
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
        let entry = crate::compiler_ir::bin_search_named(said.as_ref()?, n);
        entry.map(|e| e.snd().clone())
    }
}

impl Ask for Report<'_> {
    fn said(&mut self, c: u32) -> Option<Vec<u32>> {
        // spec 014 FR105: of a constant in an environment that isn't the kernel's nothing is known
        if !self.taken.is_known() {
            return Some(vec![c]);
        }
        let axioms = self.axioms(&self.names.object(c))?;
        Some(axioms.iter().map(|n| self.names.number(n)).collect())
    }
    fn leads_to(&mut self, c: u32) -> (bool, Vec<u32>) {
        let c = &self.names.object(c);
        if self.compared == Compared::Later
            && let Some(told) = self.taken.leads_to(c, &mut self.names)
        {
            return told;
        }
        // spec 014 FR99: in a report, one that isn't what the kernel took in is an axiom of its own
        let info = crate::env::environment::kernel_find(self.kenv, c, ConstPart::Body).cloned();
        let is_another = !self.taken.has(c, info.as_ref());
        let (is_an_axiom, to) = info.as_ref().map(goes_to).unwrap_or_default();
        let to = to.iter().map(|c| self.names.number(c)).collect();
        (is_an_axiom || is_another, to)
    }
}

/// A report on `kenv`, whose own constants were declared over the imports of `env`.
fn report<'a>(
    env: &LeanEnvironment,
    kenv: &'a KernelEnvironment,
    taken: TakenIn,
    compared: Compared,
) -> RestsOn<Report<'a>> {
    RestsOn::new(Report {
        taken,
        kenv,
        compared,
        env: crate::env::environment::set_exporting(env.clone(), false),
        said: Default::default(),
        names: NamesOnce::default(),
    })
}

/// What `c` rests on: a number for the set.
fn set(report: &mut RestsOn<Report<'_>>, c: &Name) -> u32 {
    let c = report.asks.names.number(c);
    report.collect(c)
}

/// A set's names, in no order.
fn names(report: &RestsOn<Report<'_>>, set: u32) -> Vec<Name> {
    let its = report.names(set).iter();
    its.map(|name| report.asks.names.object(*name)).collect()
}

/// `axioms`, as Lean has them.
fn in_order(mut axioms: Vec<Name>) -> LArray<Name> {
    slean_base::sort::qsort(&mut axioms, crate::data::data::name::lt);
    LArray::from_vec(axioms)
}

/// spec 033 FR12: the axioms `roots` rest on in the kernel's environment `kenv`, one made from
/// `imported`: an imported constant's as the modules say that `imported` has, before any code of the file ran.
pub fn axioms_of(
    imported: &LeanEnvironment,
    kenv: &KernelEnvironment,
    roots: &[Name],
) -> Vec<Name> {
    let taken = TakenIn::over(kenv, imported.checked().get());
    let mut report = report(imported, kenv, taken, Compared::Here);
    let mut all = 0;
    for c in roots {
        let its = set(&mut report, c);
        all = report.both(all, its);
    }
    let mut names = names(&report, all);
    // order: a set has each name once
    names.sort_by(quick_cmp);
    names
}

/// What `c` rests on in `env`, for whoever tells it: `collectAxioms`, with what the kernel didn't take in, or nobody checked, among
/// the axioms (spec 014 FR99, FR103). `collectAxioms` itself is a pure function of an environment, which anyone can put together:
/// it has to say what its definition does.
pub fn reported(env: &LeanEnvironment, c: &Name) -> LArray<Name> {
    let (kenv, taken) = (env.checked().get(), crate::env::module_data::taken_in(env));
    let mut report = report(env, kenv, taken, Compared::Here);
    let its = set(&mut report, c);
    in_order(names(&report, its))
}

/// `CollectAxioms.collect extFind? c` (in `ReaderT Environment (StateM State)`).
pub fn collect(ext_find: Obj, c: Name, env: &LeanEnvironment, s: State) -> Obj {
    let ((), s) = run(ext_find, env, s, |m| m.collect(&c));
    Prod::new(Obj::boxed(0), s).into_obj()
}
/// `CollectAxioms.collectAndGet extFind? c`; a name missing from `seen` afterwards is the source's
/// `panic!` (Lean/Util/CollectAxioms.lean:81), whose `default` at `M (Array Name)` is `pure #[]`.
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.collectAndGet",
    boxed
)]
pub fn collect_and_get(ext_find: Obj, c: Name, env: &LeanEnvironment, s: State) -> Obj {
    let (axs, s) = run(ext_find, env, s, |m| {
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
    use lean_types::init::prelude::{Inhabited, Monad};
    use lean_types::lean::environment::{AsyncMode, MonadEnv};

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

    /// `find?` on `env`'s state of `exportedAxiomsExt`, which asks it for one name.
    fn find_in(inh: Obj, env: LeanEnvironment) -> Closure {
        let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
            EXPORTED_AXIOMS_EXT.get(),
        );
        find_q_pap(crate::env::environment::persistent_state_ref(
            || Inhabited::<Obj>::from_obj(inh).default().clone(),
            ext,
            &env,
            &AsyncMode::main_only(),
            &Name::anonymous(),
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
    let entries = entries(&LeanEnvironment::from_obj(env), Compared::Here);
    crate::env::environment::olean_entries_uniform(entries.into_obj()).into_obj()
}

/// The entries of `exportedAxiomsExt` in the module that `env` is written as: what [`eae_export_entries_ex_l`] says, by a report on it. And
/// one for each constant that nobody checked, or that's wrong (spec 014 FR103), whether the module shows it or not: whoever imports all of
/// the module sees it, and in v4.33 and v4.34 whoever imports it can come by one that is in the kernel's environment alone.
pub(crate) fn entries(env: &LeanEnvironment, compared: Compared) -> LArray<Obj> {
    use lean_types::lean::environment::KernelEnvironmentApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    use slean_rt::containers::const_map::ConstMapExt as _;
    let exported_env = crate::env::environment::set_exporting(env.clone(), true);
    let taken = crate::env::module_data::taken_in(env);
    let unchecked = taken.unchecked().into_iter();
    let unchecked = unchecked.fold(NameSet::empty(), |all, n| all.insert(quick_cmp, n));
    let kenv = env.checked().get();
    let map2 = kenv.constants_unrecorded().local();
    let all: Vec<Name> = map2.foldl(Vec::new(), |mut names, name, _| {
        let shown = crate::env::environment::find_q(exported_env.clone(), name.clone(), false);
        if shown.get().is_some() || unchecked.contains(quick_cmp, name) {
            names.push(name.clone());
        }
        names
    });
    let mut report = report(env, kenv, taken, compared);
    let mut arrays = std::collections::HashMap::<u32, LArray<Name>>::new();
    let mut axioms = |n: &Name| {
        let its = set(&mut report, n);
        let array = (arrays.entry(its)).or_insert_with(|| in_order(names(&report, its)));
        array.clone()
    };
    let entries = all.into_iter().map(|n| (axioms(&n), n));
    let mut entries: Vec<_> = entries.map(|(axs, n)| (n, axs)).collect();
    // `qsort (Name.quickLt ·.1 ·.1)`
    slean_base::sort::qsort(&mut entries, |a, b| quick_cmp(&a.0, &b.0).is_lt());
    let entries = entries.into_iter();
    let entries = entries.map(|(n, axs)| Prod::<Name, LArray<Name>>::new(n, axs).into_obj());
    LArray::from_vec(entries.collect())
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
