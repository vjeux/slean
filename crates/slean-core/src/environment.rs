//! Lean/Environment.lean
//!
//! The import path as one piece (PORT-DESIGN.md): `importModulesCore` (each module's level in the
//! import DAG), `finalizeImport` (the environment from the imported modules' data),
//! `importModules`, `withImportModules`, `mkEmptyEnvironment` and the `ImportState` helpers. The
//! rest of the module is still the first attempt's port (crates/slean-olean-abi/src/lean/
//! environment); the private helpers not yet ported here are called through lean-abi's skeleton.

#![allow(non_snake_case, clippy::missing_safety_doc)]

use crate::abi::*;
use lean_abi::init::prelude::Name;
use lean_abi::init::system::file_path::FilePath;
use lean_abi::lean::compacted_region::CompactedRegion;
use lean_abi::lean::data::options::Options;
use lean_abi::lean::environment::{
    self as ev, EffectiveImport, EnvironmentHeader, ImportState, ImportedModule, KernelEnvironment,
    LeanEnvironment, ModuleData, RealizationContext, VisibilityMap,
};
use lean_abi::lean::setup::{IRPhases, Import, Plugin};
use lean_abi::{Array, Closure, Handle, Obj, Option as LOption, Prod, Str};
use slean_rt::lean::*;

use crate::data::smap;
use crate::std_data::{hash_map, tree_map};

pub const MODULE: &str = "Lean.Environment";

const EXPORTED: u8 = 0;
const SERVER: u8 = 1;
const PRIVATE: u8 = 2;

type Part = Prod<ModuleData, CompactedRegion>;
type IOResult<T> = Result<T, O>;

// ---------------------------------------------------------------------------------------------
// ABI: calls into compiled Lean and slean's own externs
// ---------------------------------------------------------------------------------------------

unsafe extern "C" {
    fn slean_import_const_maps(
        module_data: O,
        extra_const_names: O,
        public_data: O,
        leak_env: u8,
    ) -> O;
    fn slean_import_image_load(
        imports: O,
        opts: O,
        trust_level: u32,
        flags: u32,
        names: O,
        regions: O,
    ) -> O;
    fn slean_import_image_save(
        imports: O,
        opts: O,
        trust_level: u32,
        flags: u32,
        names: O,
        regions: O,
        env: O,
    ) -> O;
    fn lean_environment_free_regions(env: O) -> O;
    fn lean_io_initializing() -> u8;
    fn l_Lean_Name_toString(n: O, escape: u8) -> O;
    static l_Lean_instInhabitedAsyncConsts_default: O;
    static l_Lean_instInhabitedDeclChangeLog_default: O;
    static l_Lean_instInhabitedImportState: O;
}

/// `toString n` (`Name.toString`, escaped).
fn name_to_string(n: &Name) -> String {
    unsafe {
        lean_inc(n.as_raw());
        let s: Str = Str::from_raw(l_Lean_Name_toString(n.as_raw(), 1));
        s.as_str().to_string()
    }
}

fn eio<T: Handle>(r: Result<T, lean_abi::init::system::io_error::Error>) -> IOResult<T> {
    r.map_err(io_error)
}

// ---------------------------------------------------------------------------------------------
// `ImportedModule` (private)
// ---------------------------------------------------------------------------------------------

fn import_of(m: &ImportedModule) -> &Import {
    m.to_effective_import().to_import()
}

/// `ImportedModule.publicModule?`
fn public_module(m: &ImportedModule) -> Option<&ModuleData> {
    if m.to_effective_import().has_data() {
        m.parts().get(0).map(|p| p.fst())
    } else {
        m.ir_parts().back().map(|p| p.fst())
    }
}

/// `ImportedModule.getData?`
fn get_data(m: &ImportedModule, level: u8) -> Option<&ModuleData> {
    let level = if public_module(m)?.is_module() {
        level
    } else {
        EXPORTED
    };
    m.parts().get(level as usize).map(|p| p.fst())
}

/// `ImportedModule.mainModule?`
fn main_module(m: &ImportedModule) -> Option<&ModuleData> {
    if m.to_effective_import().has_data() {
        get_data(
            m,
            if import_of(m).import_all() {
                PRIVATE
            } else {
                EXPORTED
            },
        )
    } else {
        m.ir_parts().back().map(|p| p.fst())
    }
}

/// `ImportedModule.serverData?`
fn server_data(m: &ImportedModule, level: u8) -> Option<&ModuleData> {
    let level = if import_of(m).import_all() {
        PRIVATE
    } else if level >= SERVER {
        level
    } else {
        EXPORTED
    };
    get_data(m, level)
}

/// `ImportedModule.irData?`
fn ir_data(m: &ImportedModule, load_ir_sig: bool) -> Option<&ModuleData> {
    if m.ir_parts().is_empty() || !main_module(m).is_some_and(|d| d.is_module()) {
        main_module(m)
    } else if !load_ir_sig || import_of(m).import_all() {
        m.ir_parts().back().map(|p| p.fst())
    } else {
        m.ir_parts().get(0).map(|p| p.fst())
    }
}

/// `{ mod with importAll, isExported, irPhases, parts, irParts, hasData, needsIRTrans }` for a
/// module of import `i`.
fn mk_imported(
    i: &Import,
    import_all: bool,
    is_exported: bool,
    ir_phases: u8,
    parts: Array<Part>,
    ir_parts: Array<Part>,
    needs_ir_trans: bool,
    has_data: bool,
) -> ImportedModule {
    let imp = i
        .clone()
        .with_import_all(import_all)
        .with_is_exported(is_exported);
    let ei = EffectiveImport::mk(imp, IRPhases::from_repr(ir_phases), has_data);
    ImportedModule::mk(ei, parts, ir_parts, needs_ir_trans)
}

// ---------------------------------------------------------------------------------------------
// `ImportState`
// ---------------------------------------------------------------------------------------------

fn module_name_map(s: &ImportState) -> O {
    s.module_name_map().as_raw()
}

/// `s.moduleNameMap[n]?` (a new reference).
fn find_module(s: &ImportState, n: &Name) -> Option<ImportedModule> {
    unsafe {
        hash_map::get_borrowed(&hash_map::NAME, module_name_map(s), n.as_raw()).map(|v| {
            lean_inc(v);
            ImportedModule::from_raw(v)
        })
    }
}

/// `s.moduleNames.filterMap (s.moduleNameMap[·]?)`
fn imported_modules(s: &ImportState) -> Vec<ImportedModule> {
    s.module_names()
        .iter()
        .filter_map(|n| find_module(s, n))
        .collect()
}

/// `ImportState.markAllExported`: every module's `isExported` set (for `shake`).
pub fn import_state_mark_all_exported(s: ImportState) -> ImportState {
    let mut pending: Vec<(Name, ImportedModule)> = Vec::new();
    unsafe {
        hash_map::for_each(module_name_map(&s), &mut |k, v| {
            let m = &*(&v as *const O as *const ImportedModule);
            if !import_of(m).is_exported() {
                lean_inc(k);
                pending.push((Name::from_raw(k), m.clone()));
            }
        });
    }
    let mut s = s;
    for (k, m) in pending {
        let ei = m.to_effective_import().clone();
        let imp = ei.to_import().clone().with_is_exported(true);
        let m = m.with_to_effective_import(ei.with_to_import(imp));
        let map: Obj = share(s.module_name_map());
        let map = unsafe {
            Obj::from_raw(hash_map::insert(
                &hash_map::NAME,
                map.into_raw(),
                k.into_raw(),
                m.into_raw(),
            ))
        };
        s = s.with_module_name_map(cast(map));
    }
    s
}

/// `throwAlreadyImported`: the error of a constant imported twice incompatibly.
pub fn throw_already_imported(
    s: &ImportState,
    const2_mod_idx: &Obj,
    mod_idx: &Obj,
    cname: Name,
) -> O {
    let names = s.module_names();
    let name_at = |i: usize| {
        names
            .get(i)
            .map(name_to_string)
            .unwrap_or_else(|| "[anonymous]".into())
    };
    let idx = if mod_idx.is_scalar() {
        mod_idx.unbox()
    } else {
        usize::MAX
    };
    let mod_name = name_at(idx);
    let c_idx = unsafe {
        let r = hash_map::get_opt(&hash_map::NAME, const2_mod_idx.as_raw(), cname.as_raw());
        if lean_is_scalar(r) {
            0
        } else {
            let v = lean_ctor_get(r, 0);
            let i = if lean_is_scalar(v) {
                lean_unbox(v)
            } else {
                usize::MAX
            };
            lean_dec(r);
            i
        }
    };
    let const_mod_name = name_at(c_idx);
    io_user_error(&format!(
        "import {mod_name} failed, environment already contains '{}' from {const_mod_name}",
        name_to_string(&cname)
    ))
}

/// `ImportState.imageKey`: the module closure and its regions, as `finalizeImport` computes them.
pub fn import_state_image_key(s: &ImportState) -> Prod<Array<Name>, Array<CompactedRegion>> {
    let modules = imported_modules(s);
    Prod::new(
        s.module_names().clone(),
        Array::from_vec(regions_of(&modules)),
    )
}

/// `modules.flatMap (·.parts.map (·.2)) ++ modules.flatMap (·.irParts.map (·.2))`
fn regions_of(modules: &[ImportedModule]) -> Vec<CompactedRegion> {
    let mut v: Vec<CompactedRegion> = Vec::new();
    for m in modules {
        v.extend(m.parts().iter().map(|p| p.snd().clone()));
    }
    for m in modules {
        v.extend(m.ir_parts().iter().map(|p| p.snd().clone()));
    }
    v
}

// ---------------------------------------------------------------------------------------------
// `importModulesCore`
// ---------------------------------------------------------------------------------------------

/// `ImportArtifacts.oleanParts inServer arts`
fn olean_parts(in_server: bool, arts: &Obj) -> Array<FilePath> {
    // `arts.toArrays : Array (Array FilePath)` (a single-field structure: the array itself).
    let arrays: &Array<Array<FilePath>> =
        unsafe { &*(arts as *const Obj as *const Array<Array<FilePath>>) };
    let mut fnames: Vec<FilePath> = Vec::new();
    if let Some(olean) = arrays.get(0) {
        if let Some(m) = olean.get(0) {
            fnames.push(m.clone());
            if let Some(s) = olean.get(1) {
                if in_server || olean.get(2).is_some() {
                    fnames.push(s.clone());
                }
                if let Some(p) = olean.get(2) {
                    fnames.push(p.clone());
                }
            }
        }
    }
    Array::from_vec(fnames)
}

/// `ImportArtifacts.irParts arts`
fn ir_parts_of(arts: &Obj) -> Array<FilePath> {
    let arrays: &Array<Array<FilePath>> =
        unsafe { &*(arts as *const Obj as *const Array<Array<FilePath>>) };
    arrays.get(1).cloned().unwrap_or_else(Array::empty)
}

struct CoreCtx<'a> {
    global_level: u8,
    arts: &'a Obj,
    load_ir_sig: bool,
    state_ref: O,
}

impl CoreCtx<'_> {
    fn get(&self) -> ImportState {
        unsafe { ImportState::from_raw(lean_st_ref_get(self.state_ref)) }
    }

    fn modify(&self, f: impl FnOnce(ImportState) -> ImportState) {
        unsafe {
            let s = ImportState::from_raw(lean_st_ref_take(self.state_ref));
            let s = f(s);
            lean_st_ref_put(self.state_ref, s.into_raw());
        }
    }

    /// `arts.find? i.module` (a new reference)
    fn arts_for(&self, module: &Name) -> Option<Obj> {
        unsafe {
            tree_map::get(crate::name::quick_cmp, self.arts.as_raw(), module.as_raw()).map(|p| {
                lean_inc(p);
                Obj::from_raw(p)
            })
        }
    }

    /// `.olean` + `.olean.server` (optional) + `.olean.private` (optional)
    fn load_data(&self, i: &Import) -> IOResult<Array<Part>> {
        match self.arts_for(i.module()) {
            Some(arts) => eio(ev::read_module_data_parts(&olean_parts(
                self.global_level >= SERVER,
                &arts,
            ))),
            None => eio(ev::read_module_data_parts_of_mod(i.module().clone())),
        }
    }

    /// `.ir.sig` + `.ir` (optional)
    fn load_ir(&self, i: &Import) -> IOResult<Array<Part>> {
        match self.arts_for(i.module()) {
            Some(arts) => eio(ev::read_module_data_parts(&ir_parts_of(&arts))),
            None => eio(ev::read_ir_parts_of_mod(i.module().clone())),
        }
    }

    /// `importModulesCore.go`
    fn go(
        &self,
        imports: &Array<Import>,
        import_all: bool,
        is_exported: bool,
        needs_data: bool,
        needs_ir_trans: bool,
    ) -> IOResult<()> {
        for i in imports.iter() {
            let needs_data = needs_data && (i.is_exported() || import_all);
            let import_all = self.global_level == PRIVATE || import_all && i.import_all();
            let is_exported = is_exported && i.is_exported();
            let needs_ir_trans = needs_ir_trans || (!self.load_ir_sig && needs_data && i.is_meta());
            let needs_ir = needs_ir_trans
                || import_all
                || self.global_level > EXPORTED
                || (self.load_ir_sig && needs_data);
            if !needs_data && !needs_ir {
                continue;
            }
            let ir_phases: u8 = if import_all {
                IRPhases::All as u8
            } else if needs_ir_trans {
                IRPhases::Comptime as u8
            } else {
                IRPhases::Runtime as u8
            };
            let path = (import_all, is_exported, needs_data, needs_ir_trans);
            let s = self.get();
            if let Some(m) = find_module(&s, i.module()) {
                drop(s);
                // when module is already imported, bump flags
                let ei = m.to_effective_import();
                let import_all = import_all || import_of(&m).import_all();
                let is_exported = is_exported || import_of(&m).is_exported();
                let needs_data = needs_data || ei.has_data();
                let needs_ir_trans = needs_ir_trans || m.needs_ir_trans();
                let needs_ir = needs_ir_trans || import_all || (self.load_ir_sig && needs_data);
                let mod_phases = ei.ir_phases() as u8;
                let ir_phases = if ir_phases == mod_phases {
                    ir_phases
                } else {
                    IRPhases::All as u8
                };
                let parts = if needs_data && m.parts().is_empty() {
                    self.load_data(i)?
                } else {
                    m.parts().clone()
                };
                let ir_parts = if needs_ir && m.ir_parts().is_empty() {
                    self.load_ir(i)?
                } else {
                    m.ir_parts().clone()
                };
                if import_all != import_of(&m).import_all()
                    || is_exported != import_of(&m).is_exported()
                    || needs_ir_trans != m.needs_ir_trans()
                    || needs_data != ei.has_data()
                    || ir_phases != mod_phases
                {
                    let updated = {
                        let imp = import_of(&m)
                            .clone()
                            .with_import_all(import_all)
                            .with_is_exported(is_exported);
                        let ei2 =
                            EffectiveImport::mk(imp, IRPhases::from_repr(ir_phases), needs_data);
                        ImportedModule::mk(ei2, parts, ir_parts, needs_ir_trans)
                    };
                    let key = i.module().clone();
                    self.modify(|s| insert_module(s, key, updated, false));
                    // bump entire closure (`goRec` closes over the flags of this path, before the
                    // bump)
                    if let Some(d) = main_module(&m) {
                        self.go(d.imports(), path.0, path.1, path.2, path.3)?;
                    }
                }
                continue;
            }
            drop(s);
            // newly discovered module
            let parts = if needs_data {
                self.load_data(i)?
            } else {
                Array::empty()
            };
            let ir_parts = if needs_ir {
                self.load_ir(i)?
            } else {
                Array::empty()
            };
            let m = mk_imported(
                i,
                import_all,
                is_exported,
                ir_phases,
                parts,
                ir_parts,
                needs_ir_trans,
                needs_data,
            );
            if let Some(d) = main_module(&m) {
                self.go(
                    d.imports(),
                    import_all,
                    is_exported,
                    needs_data,
                    needs_ir_trans,
                )?;
            }
            let key = i.module().clone();
            self.modify(|s| insert_module(s, key, m, true));
        }
        Ok(())
    }
}

/// `{ s with moduleNameMap := s.moduleNameMap.insert key m, moduleNames := s.moduleNames.push key }`
/// (the push only for a new module).
fn insert_module(s: ImportState, key: Name, m: ImportedModule, push: bool) -> ImportState {
    let map: Obj = share(s.module_name_map());
    let names: Array<Name> = s.module_names().clone();
    drop(s);
    let map = unsafe {
        Obj::from_raw(hash_map::insert(
            &hash_map::NAME,
            map.into_raw(),
            key.clone().into_raw(),
            m.into_raw(),
        ))
    };
    let names = if push { names.push(key) } else { names };
    ImportState::mk(cast(map), names)
}

/// `importModulesCore`: loads the import DAG of `imports` into the `ImportState` behind
/// `state_ref` (`ImportStateM`), each module at the level its importers need.
pub fn import_modules_core(
    imports: &Array<Import>,
    global_level: u8,
    arts: Obj,
    is_exported: bool,
    load_ir_sig: bool,
    state_ref: O,
) -> O {
    let ctx = CoreCtx {
        global_level,
        arts: &arts,
        load_ir_sig,
        state_ref,
    };
    if let Err(e) = ctx.go(imports, true, is_exported, true, false) {
        return e;
    }
    if global_level < PRIVATE {
        for i in imports.iter() {
            let s = ctx.get();
            if let Some(m) = find_module(&s, i.module()) {
                if main_module(&m).is_some_and(|d| !d.is_module()) {
                    return io_user_error(&format!(
                        "cannot import non-`module` {} from `module`",
                        name_to_string(i.module())
                    ));
                }
            }
        }
    }
    io_ok(Obj::boxed(0))
}

// ---------------------------------------------------------------------------------------------
// `finalizeImport`
// ---------------------------------------------------------------------------------------------

/// `{}` : `PHashMap α β` (a `PersistentHashMap` is its root node: `Node.entries mkEmptyEntriesArray`).
fn empty_phash_map() -> Obj {
    unsafe { Obj::from_raw(slean_leanobj::containers::phash_map::empty_entries()) }
}

/// The `EnvironmentHeader` literal of `finalizeImport` and `mkEmptyEnvironment`: the given fields,
/// `mainModule := default`, and `moduleNames`, `moduleName2Idx`, `importAllModules` computed from
/// `modules` as their defaults do.
fn mk_header(
    trust_level: u32,
    is_module: bool,
    imports: Array<Import>,
    regions: Array<CompactedRegion>,
    modules: Array<EffectiveImport>,
    module_data: Array<ModuleData>,
) -> EnvironmentHeader {
    let module_names: Array<Name> = Array::from_vec(
        modules
            .iter()
            .map(|m| m.to_import().module().clone())
            .collect(),
    );
    let mut name2idx = unsafe { Obj::from_raw(hash_map::empty()) };
    for (idx, m) in modules.iter().enumerate() {
        let k = m.to_import().module().clone();
        name2idx = unsafe {
            Obj::from_raw(hash_map::insert(
                &hash_map::NAME,
                name2idx.into_raw(),
                k.into_raw(),
                lean_usize_to_nat(idx),
            ))
        };
    }
    let import_all: Array<EffectiveImport> = Array::from_vec(
        modules
            .iter()
            .filter(|m| m.to_import().import_all())
            .cloned()
            .collect(),
    );
    EnvironmentHeader::mk(
        trust_level,
        anonymous(),
        is_module,
        imports,
        regions,
        modules,
        module_names,
        cast(name2idx),
        import_all,
        module_data,
    )
}

/// The `Environment` literal of `finalizeImport` and `mkEmptyEnvironment`: `base` and
/// `serverBaseExts` given, `checked := .pure base.private`, the other fields their defaults.
fn mk_environment(
    private_base: KernelEnvironment,
    public_base: KernelEnvironment,
    server_base_exts: Array<Obj>,
) -> LeanEnvironment {
    let checked =
        unsafe { lean_abi::Task::from_raw(lean_task_pure(private_base.clone().into_raw())) };
    let async_consts: Obj = unsafe { global(l_Lean_instInhabitedAsyncConsts_default) };
    let decl_change_log: Obj = unsafe { global(l_Lean_instInhabitedDeclChangeLog_default) };
    let all_realizations = unsafe { lean_abi::Task::from_raw(lean_task_pure(lean_box(1))) };
    LeanEnvironment::mk(
        VisibilityMap::mk(private_base, public_base),
        server_base_exts,
        checked,
        VisibilityMap::mk(cast(async_consts.clone()), cast(async_consts)),
        LOption::none(),
        LOption::none(),
        Obj::boxed(1),
        all_realizations,
        false,
        false,
        LOption::none(),
        cast(decl_change_log),
        lean_abi::Nat::from_u64(0),
        empty_phash_map(),
        lean_abi::Nat::from_u64(0),
    )
}

/// `Std.HashMap.getThenInsertIfNew? m k v`: the previous value of `k` (a new reference) and the map
/// with `k ↦ v` added when `k` was absent.
fn get_then_insert_if_new(m: Obj, k: &Name, v: &Obj) -> (Option<Obj>, Obj) {
    unsafe {
        match hash_map::get_borrowed(&hash_map::NAME, m.as_raw(), k.as_raw()) {
            Some(prev) => {
                lean_inc(prev);
                (Some(Obj::from_raw(prev)), m)
            }
            None => (
                None,
                Obj::from_raw(hash_map::insert(
                    &hash_map::NAME,
                    m.into_raw(),
                    share::<Obj>(k).into_raw(),
                    v.clone().into_raw(),
                )),
            ),
        }
    }
}

fn insert_if_new(m: Obj, k: &Name, v: O) -> Obj {
    unsafe {
        Obj::from_raw(hash_map::insert_if_new(
            &hash_map::NAME,
            m.into_raw(),
            share::<Obj>(k).into_raw(),
            v,
        ))
    }
}

fn hm_insert(m: Obj, k: &Name, v: &Obj) -> Obj {
    unsafe {
        Obj::from_raw(hash_map::insert(
            &hash_map::NAME,
            m.into_raw(),
            share::<Obj>(k).into_raw(),
            v.clone().into_raw(),
        ))
    }
}

fn subsumes(map: &Obj, c1: &Obj, c2: &Obj) -> bool {
    ev::subsumes_info(cast_ref(map), cast(c1.clone()), cast_ref(c2))
}

/// A borrowed view as another type.
fn cast_ref<T: Handle>(o: &impl Handle) -> &T {
    unsafe { &*(o as *const _ as *const T) }
}

/// `finalizeImport.buildConstMaps`: the constant maps in Lean, when Rust declines
/// (`slean_import_const_maps` answers `none` for a constant imported twice incompatibly, which this
/// reports) or under `SLEAN_IMPORT_CHECK=1`.
fn build_const_maps(
    s: &ImportState,
    modules: &[ImportedModule],
    module_data: &Array<ModuleData>,
    ir_data: &Array<ModuleData>,
    is_module: bool,
) -> IOResult<(Obj, Obj, Obj)> {
    let num_private: usize = module_data.iter().map(|d| d.constants().len()).sum();
    let num_extra: usize = ir_data.iter().map(|d| d.extra_const_names().len()).sum();
    let num_public: usize = modules
        .iter()
        .filter(|m| import_of(m).is_exported())
        .filter_map(|m| public_module(m))
        .map(|d| d.constants().len())
        .sum();
    let mut const2mod =
        unsafe { Obj::from_raw(hash_map::empty_with_capacity(num_private + num_extra)) };
    let mut private_map = unsafe { Obj::from_raw(hash_map::empty_with_capacity(num_private)) };
    let mut public_map = unsafe { Obj::from_raw(hash_map::empty_with_capacity(num_public)) };
    for (mod_idx, data) in module_data.iter().enumerate() {
        for (cname, cinfo) in data.const_names().iter().zip(data.constants().iter()) {
            let cinfo: &Obj = cast_ref(cinfo);
            let (prev, m) = get_then_insert_if_new(private_map, cname, cinfo);
            private_map = m;
            if let Some(prev) = prev {
                if subsumes(&private_map, cinfo, &prev) {
                    private_map = hm_insert(private_map, cname, cinfo);
                } else if !subsumes(&private_map, &prev, cinfo) {
                    return Err(throw_already_imported(
                        s,
                        &const2mod,
                        &Obj::boxed(mod_idx),
                        cname.clone(),
                    ));
                }
            }
            const2mod = insert_if_new(const2mod, cname, unsafe { lean_usize_to_nat(mod_idx) });
        }
        if let Some(d) = ir_data.get(mod_idx) {
            for cname in d.extra_const_names().iter() {
                const2mod = insert_if_new(const2mod, cname, unsafe { lean_usize_to_nat(mod_idx) });
            }
        }
    }
    if is_module {
        for m in modules.iter().filter(|m| import_of(m).is_exported()) {
            let Some(data) = public_module(m) else {
                continue;
            };
            for (cname, cinfo) in data.const_names().iter().zip(data.constants().iter()) {
                let cinfo: &Obj = cast_ref(cinfo);
                let (prev, map) = get_then_insert_if_new(public_map, cname, cinfo);
                public_map = map;
                if let Some(prev) = prev {
                    if subsumes(&public_map, cinfo, &prev) {
                        public_map = hm_insert(public_map, cname, cinfo);
                    }
                }
            }
        }
    }
    Ok((const2mod, private_map, public_map))
}

/// `finalizeImport`: the environment of the modules `importModulesCore` loaded into `s`.
#[allow(clippy::too_many_arguments)]
pub fn finalize_import(
    s: &ImportState,
    imports: Array<Import>,
    opts: Options,
    trust_level: u32,
    leak_env: bool,
    load_exts: bool,
    level: u8,
    is_module: bool,
    load_ir_sig: bool,
) -> O {
    match finalize_import_core(
        s,
        imports,
        opts,
        trust_level,
        leak_env,
        load_exts,
        level,
        is_module,
        load_ir_sig,
    ) {
        Ok(env) => io_ok(env),
        Err(e) => e,
    }
}

#[allow(clippy::too_many_arguments)]
fn finalize_import_core(
    s: &ImportState,
    imports: Array<Import>,
    opts: Options,
    trust_level: u32,
    leak_env: bool,
    load_exts: bool,
    level: u8,
    is_module: bool,
    load_ir_sig: bool,
) -> IOResult<LeanEnvironment> {
    let modules = imported_modules(s);
    let mut module_data: Vec<ModuleData> = Vec::with_capacity(modules.len());
    for m in &modules {
        match main_module(m) {
            Some(d) => module_data.push(d.clone()),
            None => {
                return Err(io_user_error(&format!(
                    "missing data file for module {}",
                    name_to_string(import_of(m).module())
                )));
            }
        }
    }
    let mut ir: Vec<ModuleData> = Vec::with_capacity(modules.len());
    for m in &modules {
        match ir_data(m, load_ir_sig) {
            Some(d) => ir.push(d.clone()),
            None => {
                return Err(io_user_error(&format!(
                    "missing IR data file for module {}",
                    name_to_string(import_of(m).module())
                )));
            }
        }
    }
    let module_data = Array::from_vec(module_data);
    let ir_data_arr = Array::from_vec(ir);
    let public_data: Array<ModuleData> = if is_module {
        Array::from_vec(
            modules
                .iter()
                .filter(|m| import_of(m).is_exported())
                .filter_map(|m| public_module(m).cloned())
                .collect(),
        )
    } else {
        Array::empty()
    };
    let extra: Array<Array<Name>> = Array::from_vec(
        ir_data_arr
            .iter()
            .map(|d| d.extra_const_names().clone())
            .collect(),
    );
    let maps = unsafe {
        Obj::from_raw(slean_import_const_maps(
            module_data.as_raw(),
            extra.as_raw(),
            public_data.as_raw(),
            leak_env as u8,
        ))
    };
    let (const2mod, private_map, public_map) = if maps.is_scalar() {
        build_const_maps(s, &modules, &module_data, &ir_data_arr, is_module)?
    } else {
        let maps: Obj = unsafe { maps.field::<Obj>(0) }.clone();
        if std::env::var("SLEAN_IMPORT_CHECK").is_ok_and(|v| v == "1") {
            let (a, b, c) = build_const_maps(s, &modules, &module_data, &ir_data_arr, is_module)?;
            let lean = Obj::ctor(0, [a, Obj::ctor(0, [b, c], 0)], 0);
            let r = unsafe {
                l___private_Lean_Environment_0__Lean_checkImportConstMapsUnsafe(
                    maps.clone().into_raw(),
                    lean.into_raw(),
                )
            };
            io_value(r)?;
        }
        let a: Obj = unsafe { maps.field::<Obj>(0) }.clone();
        let bc: Obj = unsafe { maps.field::<Obj>(1) }.clone();
        let b: Obj = unsafe { bc.field::<Obj>(0) }.clone();
        let c: Obj = unsafe { bc.field::<Obj>(1) }.clone();
        (a, b, c)
    };
    let exts = eio(ev::mk_initial_extension_states())?;
    let private_constants =
        unsafe { Obj::from_raw(smap::from_hash_map(private_map.into_raw(), false)) };
    let ext_gens = eio(ev::ensure_gens_array_size(empty_array()))?;
    let effective: Array<EffectiveImport> = Array::from_vec(
        modules
            .iter()
            .map(|m| m.to_effective_import().clone())
            .collect(),
    );
    let header = mk_header(
        trust_level,
        is_module,
        imports.clone(),
        Array::from_vec(regions_of(&modules)),
        effective,
        module_data.clone(),
    );
    let private_base = KernelEnvironment::mk(
        cast(private_constants),
        !imports.is_empty(),
        ev::Diagnostics::mk(empty_phash_map(), false),
        cast(const2mod),
        exts.clone(),
        exts,
        ext_gens,
        lean_abi::Nat::from_u64(0),
        header.clone(),
    );
    let public_constants =
        unsafe { Obj::from_raw(smap::from_hash_map(public_map.into_raw(), false)) };
    let public_base = private_base
        .clone()
        .with_constants(cast(public_constants))
        .with_header(header.with_regions(empty_array()));
    let extensions = eio(ev::set_imported_entries(
        private_base.extensions().clone(),
        module_data.clone(),
        lean_abi::Nat::from_u64(0),
    ))?;
    // fall back to basic data when not in server
    let server_data: Array<ModuleData> = Array::from_vec(
        modules
            .iter()
            .enumerate()
            .map(|(idx, m)| {
                server_data(m, level)
                    .cloned()
                    .unwrap_or_else(|| module_data.get(idx).cloned().unwrap())
            })
            .collect(),
    );
    let server_is_main = level != SERVER;
    let ir_base_exts = eio(ev::set_imported_ir_entries(
        private_base.extensions().clone(),
        ir_data_arr,
    ))?;
    let server_base_exts = if server_is_main {
        extensions.clone()
    } else {
        eio(ev::set_imported_entries(
            private_base.extensions().clone(),
            server_data,
            lean_abi::Nat::from_u64(0),
        ))?
    };
    let private_base = private_base
        .with_extensions(extensions)
        .with_ir_base_exts(ir_base_exts);
    let mut env = mk_environment(private_base, public_base, server_base_exts);
    if leak_env {
        env = unsafe { LeanEnvironment::from_raw(lean_runtime_mark_persistent(env.into_raw())) };
    }
    if load_exts {
        env = eio(ev::finalize_persistent_extensions(
            env,
            module_data,
            opts.clone(),
        ))?;
        if leak_env {
            env =
                unsafe { LeanEnvironment::from_raw(lean_runtime_mark_persistent(env.into_raw())) };
        }
    }
    let realize_map_ref = unsafe { Obj::from_raw(lean_st_mk_ref(lean_box(1))) };
    let ctx = RealizationContext::mk(cast(env.clone()), opts, realize_map_ref);
    Ok(env.with_import_realization_ctx_q(LOption::some(ctx)))
}

/// A new reference to a global constant of compiled code.
unsafe fn global(p: O) -> Obj {
    unsafe {
        lean_inc(p);
        Obj::from_raw(p)
    }
}

unsafe extern "C" {
    fn l___private_Lean_Environment_0__Lean_checkImportConstMapsUnsafe(rust: O, lean: O) -> O;
}

// ---------------------------------------------------------------------------------------------
// `importModules`, `withImportModules`, `ImportStateM.run`, `mkEmptyEnvironment`
// ---------------------------------------------------------------------------------------------

/// `ImportStateM.run x s`: `x` run on a reference holding `s`; the result and the final state.
pub fn import_state_m_run(x: Closure, s: ImportState) -> O {
    unsafe {
        let r = lean_st_mk_ref(s.into_raw());
        lean_inc(r);
        let res = lean_apply_2(x.into_raw(), r, lean_box(0));
        if lean_io_result_is_error(res) {
            lean_dec(r);
            return res;
        }
        let a = lean_io_result_get_value(res);
        lean_inc(a);
        lean_dec(res);
        let s = lean_st_ref_get(r);
        lean_dec(r);
        io_ok(Prod::new(Obj::from_raw(a), Obj::from_raw(s)))
    }
}

/// `withImporting do plugins.forM loadPlugin; importModulesCore …; finalizeImport …`
unsafe extern "C" fn import_modules_inner(
    imports: O,
    opts: O,
    trust_level: O,
    plugins: O,
    leak_env: O,
    load_exts: O,
    level: O,
    arts: O,
    _w: O,
) -> O {
    unsafe {
        let imports: Array<Import> = Array::from_raw(imports);
        let opts: Options = Options::from_raw(opts);
        let plugins: Array<Plugin> = Array::from_raw(plugins);
        let arts = Obj::from_raw(arts);
        let level = lean_unbox(level) as u8;
        for p in plugins.iter() {
            if let Err(e) =
                lean_abi::lean::load_dynlib::load_plugin(p.path().clone(), p.init_fn_q().clone())
            {
                return io_error(e);
            }
        }
        let state: ImportState =
            ImportState::from_raw(global(l_Lean_instInhabitedImportState).into_raw());
        let r = lean_st_mk_ref(state.into_raw());
        let res = import_modules_core(&imports, level, arts, level < PRIVATE, false, r);
        if lean_io_result_is_error(res) {
            lean_dec(r);
            return res;
        }
        lean_dec(res);
        let s = ImportState::from_raw(lean_st_ref_get(r));
        lean_dec(r);
        finalize_import(
            &s,
            imports,
            opts,
            lean_unbox(trust_level) as u32,
            lean_unbox(leak_env) != 0,
            lean_unbox(load_exts) != 0,
            level,
            level != PRIVATE,
            false,
        )
    }
}

/// `importModules`: the environment of `imports` (`profileitIO "import"`, `withImporting`).
#[allow(clippy::too_many_arguments)]
pub fn import_modules(
    imports: Array<Import>,
    opts: Options,
    trust_level: u32,
    plugins: Array<Plugin>,
    leak_env: bool,
    load_exts: bool,
    level: u8,
    arts: Obj,
) -> O {
    let act = closure(
        import_modules_outer as *const (),
        9,
        [
            cast(imports),
            cast(opts.clone()),
            Obj::boxed(trust_level as usize),
            cast(plugins),
            Obj::boxed(leak_env as usize),
            Obj::boxed(load_exts as usize),
            Obj::boxed(level as usize),
            arts,
        ],
    );
    match lean_abi::lean::util::profile::profileit_io_unsafe::<Obj, Obj>(
        &Str::new("import"),
        &opts,
        cast(act),
        anonymous(),
    ) {
        Ok(env) => io_ok(env),
        Err(e) => unsafe { lean_io_result_mk_error(e.into_raw()) },
    }
}

/// `importModules`' action under `profileitIO "import"`: the import names checked, then the rest
/// `withImporting`.
unsafe extern "C" fn import_modules_outer(
    imports: O,
    opts: O,
    trust_level: O,
    plugins: O,
    leak_env: O,
    load_exts: O,
    level: O,
    arts: O,
    _w: O,
) -> O {
    unsafe {
        let names: &Array<Import> = bor(&imports);
        for imp in names.iter() {
            if imp.module().as_raw() == lean_box(0) {
                for o in [imports, opts, plugins, arts] {
                    lean_dec(o);
                }
                return io_user_error("import failed, trying to import module with anonymous name");
            }
        }
        let inner = closure(
            import_modules_inner as *const (),
            9,
            [
                Obj::from_raw(imports),
                Obj::from_raw(opts),
                Obj::from_raw(trust_level),
                Obj::from_raw(plugins),
                Obj::from_raw(leak_env),
                Obj::from_raw(load_exts),
                Obj::from_raw(level),
                Obj::from_raw(arts),
            ],
        );
        match lean_abi::lean::importing_flag::with_importing::<Obj>(cast(inner)) {
            Ok(v) => io_ok(v),
            Err(e) => io_error(e),
        }
    }
}

/// `withImportModules imports opts act trustLevel`: `act` on the environment of `imports` (loaded
/// without extensions), the regions freed afterwards.
pub fn with_import_modules(
    imports: Array<Import>,
    opts: Options,
    act: Closure,
    trust_level: u32,
) -> O {
    let r = import_modules(
        imports,
        opts,
        trust_level,
        empty_array(),
        false,
        false,
        PRIVATE,
        Obj::boxed(1),
    );
    let env = match io_value(r) {
        Ok(env) => env,
        Err(e) => return e,
    };
    unsafe {
        lean_inc(env.as_raw());
        let res = lean_apply_2(act.into_raw(), env.as_raw(), lean_box(0));
        let fr = lean_environment_free_regions(env.into_raw());
        if lean_io_result_is_error(res) {
            lean_dec(fr);
            return res;
        }
        if lean_io_result_is_error(fr) {
            lean_dec(res);
            return fr;
        }
        lean_dec(fr);
        res
    }
}

/// `mkEmptyEnvironment trustLevel`
pub fn mk_empty_environment(trust_level: u32) -> O {
    if unsafe { lean_io_initializing() } != 0 {
        return io_user_error("environment objects cannot be created during initialization");
    }
    let exts = match eio(ev::mk_initial_extension_states()) {
        Ok(e) => e,
        Err(e) => return e,
    };
    let ext_gens = match eio(ev::ensure_gens_array_size(empty_array())) {
        Ok(g) => g,
        Err(e) => return e,
    };
    // `SMap.empty.switch`: a sharing-friendly map in stage 2, like `finalizeImport`'s.
    let constants =
        unsafe { Obj::from_raw(smap::switch(smap::from_hash_map(hash_map::empty(), true))) };
    let header = mk_header(
        trust_level,
        false,
        empty_array(),
        empty_array(),
        empty_array(),
        empty_array(),
    );
    let base = KernelEnvironment::mk(
        cast(constants),
        false,
        ev::Diagnostics::mk(empty_phash_map(), false),
        cast(unsafe { Obj::from_raw(hash_map::empty()) }),
        exts.clone(),
        exts.clone(),
        ext_gens,
        lean_abi::Nat::from_u64(0),
        header,
    );
    io_ok(mk_environment(base.clone(), base, exts))
}

// ---------------------------------------------------------------------------------------------
// ABI: the compiled symbols
// ---------------------------------------------------------------------------------------------

unsafe fn bor<'a, T: Handle>(p: &'a O) -> &'a T {
    unsafe { &*(p as *const O as *const T) }
}

unsafe fn own<T: Handle>(p: O) -> T {
    unsafe { T::from_raw(p) }
}

slean_leanobj::entry!(MODULE, "Lean.importModulesCore",
    fn l_Lean_importModulesCore(imports: O, global_level: u8, arts: O, is_exported: u8, load_ir_sig: u8, state_ref: O) -> O, unchecked,
    import_modules_core(bor(&imports), global_level, own(arts), is_exported != 0, load_ir_sig != 0, state_ref));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_importModulesCore___boxed(
    imports: O,
    global_level: O,
    arts: O,
    is_exported: O,
    load_ir_sig: O,
    state_ref: O,
    _w: O,
) -> O {
    unsafe {
        let r = l_Lean_importModulesCore(
            imports,
            lean_unbox(global_level) as u8,
            arts,
            lean_unbox(is_exported) as u8,
            lean_unbox(load_ir_sig) as u8,
            state_ref,
        );
        lean_dec(imports);
        lean_dec(state_ref);
        r
    }
}

slean_leanobj::entry!(MODULE, "Lean.finalizeImport",
    fn l_Lean_finalizeImport(s: O, imports: O, opts: O, trust_level: u32, leak_env: u8, load_exts: u8, level: u8, is_module: u8, load_ir_sig: u8) -> O, unchecked,
    finalize_import(bor(&s), own(imports), own(opts), trust_level, leak_env != 0, load_exts != 0, level, is_module != 0, load_ir_sig != 0));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_finalizeImport___boxed(
    s: O,
    imports: O,
    opts: O,
    trust_level: O,
    leak_env: O,
    load_exts: O,
    level: O,
    is_module: O,
    load_ir_sig: O,
    _w: O,
) -> O {
    unsafe {
        let r = l_Lean_finalizeImport(
            s,
            imports,
            opts,
            lean_unbox_uint32(trust_level),
            lean_unbox(leak_env) as u8,
            lean_unbox(load_exts) as u8,
            lean_unbox(level) as u8,
            lean_unbox(is_module) as u8,
            lean_unbox(load_ir_sig) as u8,
        );
        lean_dec(trust_level);
        lean_dec(s);
        r
    }
}

slean_leanobj::entry!(MODULE, "Lean.importModules",
    fn l_Lean_importModules(imports: O, opts: O, trust_level: u32, plugins: O, leak_env: u8, load_exts: u8, level: u8, arts: O) -> O, unchecked,
    import_modules(own(imports), own(opts), trust_level, own(plugins), leak_env != 0, load_exts != 0, level, own(arts)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_importModules___boxed(
    imports: O,
    opts: O,
    trust_level: O,
    plugins: O,
    leak_env: O,
    load_exts: O,
    level: O,
    arts: O,
    _w: O,
) -> O {
    unsafe {
        let tl = lean_unbox_uint32(trust_level);
        lean_dec(trust_level);
        l_Lean_importModules(
            imports,
            opts,
            tl,
            plugins,
            lean_unbox(leak_env) as u8,
            lean_unbox(load_exts) as u8,
            lean_unbox(level) as u8,
            arts,
        )
    }
}

slean_leanobj::entry!(MODULE, "Lean.withImportModules",
    fn l_Lean_withImportModules(_alpha: O, imports: O, opts: O, act: O, trust_level: u32) -> O, unchecked,
    with_import_modules(own(imports), own(opts), own(act), trust_level));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_withImportModules___boxed(
    alpha: O,
    imports: O,
    opts: O,
    act: O,
    trust_level: O,
    _w: O,
) -> O {
    unsafe {
        let tl = lean_unbox_uint32(trust_level);
        lean_dec(trust_level);
        l_Lean_withImportModules(alpha, imports, opts, act, tl)
    }
}

slean_leanobj::entry!(MODULE, "Lean.ImportStateM.run",
    fn l_Lean_ImportStateM_run(_alpha: O, x: O, s: O) -> O, unchecked,
    import_state_m_run(own(x), own(s)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ImportStateM_run___boxed(alpha: O, x: O, s: O, _w: O) -> O {
    unsafe { l_Lean_ImportStateM_run(alpha, x, s) }
}

slean_leanobj::entry!(MODULE, "Lean.ImportState.imageKey",
    fn l_Lean_ImportState_imageKey(s: O) -> O, unchecked,
    import_state_image_key(bor(&s)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ImportState_imageKey___boxed(s: O) -> O {
    unsafe {
        let r = l_Lean_ImportState_imageKey(s);
        lean_dec(s);
        r
    }
}

slean_leanobj::entry!(MODULE, "Lean.ImportState.markAllExported",
    fn l_Lean_ImportState_markAllExported(s: O) -> O, unchecked,
    import_state_mark_all_exported(own(s)).into_raw());

slean_leanobj::entry!(MODULE, "Lean.throwAlreadyImported",
    fn l_Lean_throwAlreadyImported(_alpha: O, s: O, const2_mod_idx: O, mod_idx: O, cname: O) -> O, unchecked,
    throw_already_imported(bor(&s), bor(&const2_mod_idx), bor(&mod_idx), own(cname)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_throwAlreadyImported___boxed(
    alpha: O,
    s: O,
    const2_mod_idx: O,
    mod_idx: O,
    cname: O,
    _w: O,
) -> O {
    unsafe {
        let r = l_Lean_throwAlreadyImported(alpha, s, const2_mod_idx, mod_idx, cname);
        lean_dec(s);
        lean_dec(const2_mod_idx);
        lean_dec(mod_idx);
        r
    }
}

slean_leanobj::entry!(MODULE, "Lean.mkEmptyEnvironment",
    fn l_Lean_mkEmptyEnvironment(trust_level: u32) -> O, unchecked,
    mk_empty_environment(trust_level));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkEmptyEnvironment___boxed(trust_level: O, _w: O) -> O {
    unsafe {
        let tl = lean_unbox_uint32(trust_level);
        lean_dec(trust_level);
        l_Lean_mkEmptyEnvironment(tl)
    }
}

/// `importImageLoad`'s boxed form (the extern itself is slean's `slean_import_image_load`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_importImageLoad___boxed(
    imports: O,
    opts: O,
    trust_level: O,
    flags: O,
    names: O,
    regions: O,
    _w: O,
) -> O {
    unsafe {
        let r = slean_import_image_load(
            imports,
            opts,
            lean_unbox_uint32(trust_level),
            lean_unbox_uint32(flags),
            names,
            regions,
        );
        lean_dec(trust_level);
        lean_dec(flags);
        lean_dec(imports);
        lean_dec(opts);
        lean_dec(names);
        lean_dec(regions);
        r
    }
}

/// `importImageSave`'s boxed form (the extern itself is slean's `slean_import_image_save`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_importImageSave___boxed(
    imports: O,
    opts: O,
    trust_level: O,
    flags: O,
    names: O,
    regions: O,
    env: O,
    _w: O,
) -> O {
    unsafe {
        let r = slean_import_image_save(
            imports,
            opts,
            lean_unbox_uint32(trust_level),
            lean_unbox_uint32(flags),
            names,
            regions,
            env,
        );
        lean_dec(trust_level);
        lean_dec(flags);
        lean_dec(imports);
        lean_dec(opts);
        lean_dec(names);
        lean_dec(regions);
        lean_dec(env);
        r
    }
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_importModulesCore as *const (),
        l_Lean_importModulesCore___boxed as *const (),
        l_Lean_finalizeImport as *const (),
        l_Lean_finalizeImport___boxed as *const (),
        l_Lean_importModules as *const (),
        l_Lean_importModules___boxed as *const (),
        l_Lean_withImportModules as *const (),
        l_Lean_withImportModules___boxed as *const (),
        l_Lean_ImportStateM_run as *const (),
        l_Lean_ImportStateM_run___boxed as *const (),
        l_Lean_ImportState_imageKey as *const (),
        l_Lean_ImportState_imageKey___boxed as *const (),
        l_Lean_ImportState_markAllExported as *const (),
        l_Lean_throwAlreadyImported as *const (),
        l_Lean_throwAlreadyImported___boxed as *const (),
        l_Lean_mkEmptyEnvironment as *const (),
        l_Lean_mkEmptyEnvironment___boxed as *const (),
        l_Lean_importImageLoad___boxed as *const (),
        l_Lean_importImageSave___boxed as *const (),
    ]
}
