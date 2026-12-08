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
    let mut v = entry_points_kernel();
    v.extend(entry_points_helpers());
    v.extend(entry_points_writer());
    v.extend(entry_points_eval());
    v.extend(entry_points_import());
    v
}

/// The import path's entry points.
fn entry_points_import() -> Vec<*const ()> {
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

// ---------------------------------------------------------------------------------------------
// Kernel diagnostics, main module, kernel environments, list suffixes, async checks
// ---------------------------------------------------------------------------------------------

/// `Kernel.Environment.resetDiag`: `{ env with diagnostics.unfoldCounter := {} }`.
pub fn kernel_env_reset_diag(env: KernelEnvironment) -> KernelEnvironment {
    let d = env
        .diagnostics()
        .clone()
        .with_unfold_counter(empty_phash_map());
    env.with_diagnostics(d)
}

unsafe extern "C" fn kernel_reset_diag_lam(kenv: O) -> O {
    unsafe { kernel_env_reset_diag(KernelEnvironment::from_raw(kenv)).into_raw() }
}

unsafe extern "C" fn kernel_enable_diag_lam(flag: O, kenv: O) -> O {
    unsafe {
        let kenv = KernelEnvironment::from_raw(kenv);
        let d = kenv
            .diagnostics()
            .clone()
            .with_enabled(lean_unbox(flag) != 0);
        kenv.with_diagnostics(d).into_raw()
    }
}

unsafe extern "C" fn kernel_set_diagnostics_lam(diag: O, kenv: O) -> O {
    unsafe {
        KernelEnvironment::from_raw(kenv)
            .with_diagnostics(ev::Diagnostics::from_raw(diag))
            .into_raw()
    }
}

static KERNEL_RESET_DIAG_LAM: slean_leanobj::statics::StaticClosure =
    slean_leanobj::statics::StaticClosure::new(kernel_reset_diag_lam as *const _, 1);

/// `Kernel.enableDiag env flag`: `env.modifyCheckedAsync (·.enableDiag flag)`.
pub fn kernel_enable_diag(env: LeanEnvironment, flag: bool) -> LeanEnvironment {
    ev::modify_checked_async(
        env,
        closure(
            kernel_enable_diag_lam as *const (),
            2,
            [Obj::boxed(flag as usize)],
        ),
    )
}

/// `Kernel.resetDiag env`: `env.modifyCheckedAsync (·.resetDiag)`.
pub fn kernel_reset_diag(env: LeanEnvironment) -> LeanEnvironment {
    ev::modify_checked_async(env, unsafe {
        Closure::from_raw(KERNEL_RESET_DIAG_LAM.get())
    })
}

/// `Kernel.setDiagnostics env diag`: `env.modifyCheckedAsync (·.setDiagnostics diag)`.
pub fn kernel_set_diagnostics(env: LeanEnvironment, diag: ev::Diagnostics) -> LeanEnvironment {
    ev::modify_checked_async(
        env,
        closure(kernel_set_diagnostics_lam as *const (), 2, [cast(diag)]),
    )
}

unsafe extern "C" fn set_main_module_lam(m: O, kenv: O) -> O {
    unsafe {
        let kenv = KernelEnvironment::from_raw(kenv);
        let h = kenv.header().clone().with_main_module(Name::from_raw(m));
        kenv.with_header(h).into_raw()
    }
}

/// `Environment.setMainModule env m`: the header's main module, also in the import-time
/// environment of the realization context.
pub fn set_main_module(env: LeanEnvironment, m: Name) -> LeanEnvironment {
    let env =
        ev::modify_checked_async(env, closure(set_main_module_lam as *const (), 2, [cast(m)]));
    let ctx = match env.import_realization_ctx_q().get() {
        None => LOption::none(),
        Some(c) => LOption::some(c.clone().with_env(cast(env.clone()))),
    };
    env.with_import_realization_ctx_q(ctx)
}

/// `Environment.importEnv? env`: the environment just after importing.
pub fn import_env_q(env: LeanEnvironment) -> LOption<LeanEnvironment> {
    match env.import_realization_ctx_q().get() {
        None => LOption::none(),
        Some(c) => LOption::some(cast(c.env().clone())),
    }
}

/// `Environment.ofKernelEnv env`: both visibility levels `env`, everything else empty.
pub fn of_kernel_env(env: KernelEnvironment) -> LeanEnvironment {
    let exts = env.extensions().clone();
    mk_environment(env.clone(), env, exts)
}

/// `takeNewEntriesRevUnsafe newEntries oldEntries`: the cells of `newEntries` before its physical
/// suffix `oldEntries`, reversed; when `oldEntries` is not a physical suffix, the leading
/// `length newEntries - length oldEntries` entries, reversed.
pub fn take_new_entries_rev(new_entries: O, old_entries: O) -> O {
    unsafe {
        let mut acc: Vec<O> = Vec::new();
        let mut l = new_entries;
        let found = loop {
            if l == old_entries {
                break true;
            }
            if lean_is_scalar(l) {
                break false;
            }
            acc.push(lean_ctor_get(l, 0));
            l = lean_ctor_get(l, 1);
        };
        if !found {
            let len = |mut c: O| {
                let mut n = 0usize;
                while !lean_is_scalar(c) {
                    n += 1;
                    c = lean_ctor_get(c, 1);
                }
                n
            };
            let take = len(new_entries).saturating_sub(len(old_entries));
            acc.truncate(take);
        }
        // `acc` is in `newEntries` order; the result lists it reversed.
        let mut r = lean_box(0);
        for &a in acc.iter() {
            lean_inc(a);
            let c = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(c, 0, a);
            lean_ctor_set(c, 1, r);
            r = c;
        }
        lean_dec(new_entries);
        r
    }
}

/// `takeNewEntries newEntries oldEntries`: the new entries in their order in `newEntries`.
pub fn take_new_entries(new_entries: O, old_entries: O) -> O {
    unsafe {
        let rev = take_new_entries_rev(new_entries, old_entries);
        let mut r = lean_box(0);
        let mut c = rev;
        while !lean_is_scalar(c) {
            let h = lean_ctor_get(c, 0);
            lean_inc(h);
            let n = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(n, 0, h);
            lean_ctor_set(n, 1, r);
            r = n;
            c = lean_ctor_get(c, 1);
        }
        lean_dec(rev);
        r
    }
}

/// `EnvExtension.asyncMayModify ext env asyncDecl asyncMode` (`asyncMode` borrowed).
pub fn async_may_modify(
    env: LeanEnvironment,
    async_decl: Name,
    async_mode: &ev::AsyncMode,
) -> bool {
    let Some(ctx) = env.async_ctx_q().get() else {
        return true;
    };
    match async_mode.view() {
        ev::AsyncModeView::Async {
            branch: ev::AsyncBranch::MainEnv,
            ..
        } => ev::may_contain(ctx, &async_decl) && !name_eq(ctx.decl_prefix(), &async_decl),
        ev::AsyncModeView::Async {
            branch: ev::AsyncBranch::AsyncEnv,
            ..
        } => {
            name_eq(ctx.decl_prefix(), &async_decl)
                || (ev::may_contain(ctx, &async_decl)
                    && ev::find_async_const_q(env.clone(), async_decl.clone(), false)
                        .get()
                        .is_some_and(|c| c.exts_q().get().is_none()))
        }
        _ => true,
    }
}

/// `EnvExtension.panicUnloggedWrite ext env` (`env` borrowed): the panic of an unlogged write to
/// an extension that logs writes; `env` is the result.
pub fn panic_unlogged_write(ext: Obj, env: &Obj) -> O {
    let name: Name = unsafe { ext.field::<Name>(4) }.clone();
    let msg = format!(
        "environment extension `{}` logs writes, so a write must name its declaration (`log := .decl`) or be marked `.unlogged`",
        name_to_string(&name)
    );
    drop(ext);
    unsafe {
        let m = l_mkPanicMessageWithDecl(
            Str::new("Lean.Environment").as_raw(),
            Str::new("_private.Lean.Environment.0.Lean.EnvExtension.panicUnloggedWrite").as_raw(),
            lean_usize_to_nat(1692),
            lean_usize_to_nat(2),
            Str::new(&msg).as_raw(),
        );
        lean_panic_fn_borrowed(env.as_raw(), m)
    }
}

unsafe extern "C" {
    fn l_mkPanicMessageWithDecl(module: O, decl: O, line: O, col: O, msg: O) -> O;
}

/// `a == b` on names (`Name.beq`).
fn name_eq(a: &Name, b: &Name) -> bool {
    unsafe { lean_name_eq(a.as_raw(), b.as_raw()) != 0 }
}

const DELTA: lean_abi::crosscheck::Shape<'static> =
    lean_abi::crosscheck::Shape::Custom(&crate::check::write_delta);

slean_leanobj::entry!(MODULE, "Lean.Kernel.Environment.resetDiag",
    fn l_Lean_Kernel_Environment_resetDiag(env: O) -> O, owned [env], shape: DELTA,
    kernel_env_reset_diag(own(env)).into_raw());

slean_leanobj::entry!(MODULE, "Lean.Kernel.enableDiag",
    fn l_Lean_Kernel_enableDiag(env: O, flag: u8) -> O, owned [env], shape: DELTA,
    kernel_enable_diag(own(env), flag != 0).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_enableDiag___boxed(env: O, flag: O) -> O {
    unsafe { l_Lean_Kernel_enableDiag(env, lean_unbox(flag) as u8) }
}

slean_leanobj::entry!(MODULE, "Lean.Kernel.resetDiag",
    fn l_Lean_Kernel_resetDiag(env: O) -> O, owned [env], shape: DELTA,
    kernel_reset_diag(own(env)).into_raw());

slean_leanobj::entry!(MODULE, "Lean.Kernel.setDiagnostics",
    fn l_Lean_Kernel_setDiagnostics(env: O, diag: O) -> O, owned [env, diag], shape: DELTA,
    kernel_set_diagnostics(own(env), own(diag)).into_raw());

slean_leanobj::entry!(MODULE, "Lean.Environment.setMainModule",
    fn l_Lean_Environment_setMainModule(env: O, m: O) -> O, owned [env, m], shape: DELTA,
    set_main_module(own(env), own(m)).into_raw());

slean_leanobj::entry!(MODULE, "Lean.Environment.importEnv?",
    fn l_Lean_Environment_importEnv_x3f(env: O) -> O, owned [env], shape: DELTA,
    import_env_q(own(env)).into_raw());

slean_leanobj::entry!(MODULE, "Lean.Environment.ofKernelEnv",
    fn l_Lean_Environment_ofKernelEnv(env: O) -> O, owned [env], shape: DELTA,
    of_kernel_env(own(env)).into_raw());

slean_leanobj::entry!(MODULE, "Lean.takeNewEntries",
    fn l_Lean_takeNewEntries___redArg(new_entries: O, old_entries: O) -> O, owned [new_entries], shape: DELTA,
    take_new_entries(new_entries, old_entries));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_takeNewEntries(_a: O, new_entries: O, old_entries: O) -> O {
    unsafe { l_Lean_takeNewEntries___redArg(new_entries, old_entries) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_takeNewEntries___boxed(_a: O, new_entries: O, old_entries: O) -> O {
    unsafe {
        let r = l_Lean_takeNewEntries___redArg(new_entries, old_entries);
        lean_dec(old_entries);
        r
    }
}

slean_leanobj::entry!(MODULE, "Lean.takeNewEntriesRevUnsafe",
    fn l___private_Lean_Environment_0__Lean_takeNewEntriesRevUnsafe___redArg(new_entries: O, old_entries: O) -> O, owned [new_entries], shape: DELTA,
    take_new_entries_rev(new_entries, old_entries));

slean_leanobj::entry!(MODULE, "Lean.EnvExtension.asyncMayModify",
    fn l_Lean_EnvExtension_asyncMayModify___redArg(env: O, async_decl: O, async_mode: O) -> u8, owned [env, async_decl],
    async_may_modify(own(env), own(async_decl), bor(&async_mode)) as u8);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_EnvExtension_asyncMayModify(
    _s: O,
    _ext: O,
    env: O,
    async_decl: O,
    async_mode: O,
) -> u8 {
    unsafe { l_Lean_EnvExtension_asyncMayModify___redArg(env, async_decl, async_mode) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_EnvExtension_asyncMayModify___boxed(
    _s: O,
    ext: O,
    env: O,
    async_decl: O,
    async_mode: O,
) -> O {
    unsafe {
        let r = l_Lean_EnvExtension_asyncMayModify___redArg(env, async_decl, async_mode);
        lean_dec(ext);
        lean_dec(async_mode);
        lean_box(r as usize)
    }
}

slean_leanobj::entry!(MODULE, "Lean.EnvExtension.panicUnloggedWrite",
    fn l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(_s: O, ext: O, env: O) -> O, unchecked,
    panic_unlogged_write(own(ext), bor(&env)));

/// The entry points of the batch above.
pub fn entry_points_kernel() -> Vec<*const ()> {
    vec![
        l_Lean_Kernel_Environment_resetDiag as *const (),
        l_Lean_Kernel_enableDiag as *const (),
        l_Lean_Kernel_enableDiag___boxed as *const (),
        l_Lean_Kernel_resetDiag as *const (),
        l_Lean_Kernel_setDiagnostics as *const (),
        l_Lean_Environment_setMainModule as *const (),
        l_Lean_Environment_importEnv_x3f as *const (),
        l_Lean_Environment_ofKernelEnv as *const (),
        l_Lean_takeNewEntries as *const (),
        l_Lean_takeNewEntries___boxed as *const (),
        l_Lean_takeNewEntries___redArg as *const (),
        l___private_Lean_Environment_0__Lean_takeNewEntriesRevUnsafe___redArg as *const (),
        l_Lean_EnvExtension_asyncMayModify as *const (),
        l_Lean_EnvExtension_asyncMayModify___boxed as *const (),
        l_Lean_EnvExtension_asyncMayModify___redArg as *const (),
        l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite as *const (),
    ]
}

// ---------------------------------------------------------------------------------------------
// Unsafety, heights, realization contexts, and the monad-generic helpers
// ---------------------------------------------------------------------------------------------

use lean_abi::lean::declaration::{
    ConstantInfoView, Declaration, DefinitionSafety, DefinitionVal, ReducibilityHints,
    ReducibilityHintsView, TheoremVal,
};
use lean_abi::lean::expr::Expr;

unsafe extern "C" {
    fn l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(
        inst: O,
        ext: O,
        env: O,
        async_mode: O,
        async_decl: O,
        gen_recorded: u8,
    ) -> O;
    fn l_Lean_EnvExtension_modifyState___redArg(
        ext: O,
        env: O,
        f: O,
        async_mode: O,
        async_decl: O,
        bump_gen: u8,
        log: O,
    ) -> O;
    static l_Lean_defHeightOverrideExt: O;
}

/// Every distinct subterm of `e` once (by address), parents before children.
fn for_each_subterm(e: O, f: &mut impl FnMut(O) -> bool) {
    let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        unsafe {
            if lean_is_scalar(x) || !seen.insert(x as usize) {
                continue;
            }
            if !f(x) {
                return;
            }
            // Expr: bvar 0, fvar 1, mvar 2, sort 3, const 4, app 5, lam 6, forallE 7, letE 8,
            // lit 9, mdata 10, proj 11.
            let kids: &[u32] = match lean_ptr_tag(x) {
                5 => &[1, 0],
                6 | 7 => &[2, 1],
                8 => &[3, 2, 1],
                10 => &[1],
                11 => &[2],
                _ => &[],
            };
            for &i in kids {
                stack.push(lean_ctor_get(x, i));
            }
        }
    }
}

/// `Environment.hasUnsafe env e`: whether `e` mentions an unsafe constant (`e` borrowed).
pub fn has_unsafe(env: LeanEnvironment, e: &Expr) -> bool {
    let env = ev::set_exporting(env, false);
    let mut found = false;
    for_each_subterm(e.as_raw(), &mut |x| unsafe {
        if lean_ptr_tag(x) == 4 {
            let c: Name = share(&*(&lean_ctor_get(x, 0) as *const O as *const Name));
            if let Some(ci) = ev::find_async_q(env.clone(), c, false).get() {
                if ev::is_unsafe(ci.clone()) {
                    found = true;
                    return false;
                }
            }
        }
        true
    });
    found
}

/// `getMaxHeight env e`: the greatest height override or regular definition height among the
/// constants `e` mentions.
pub fn get_max_height(env: LeanEnvironment, e: Expr) -> u32 {
    unsafe {
        let ext = l_Lean_defHeightOverrideExt;
        let overrides = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(
            lean_box(1),
            ext,
            share::<Obj>(&env).into_raw(),
            lean_ctor_get(ext, 2),
            lean_box(0),
            0,
        );
        let mut names: Vec<O> = Vec::new();
        let mut seen: std::collections::HashSet<u128> = std::collections::HashSet::new();
        for_each_subterm(e.as_raw(), &mut |x| {
            if lean_ptr_tag(x) == 4 {
                let n = lean_ctor_get(x, 0);
                // distinct constants by name (`foldConsts` keeps a visited name set)
                let h = slean_leanobj::fingerprint::name_fp(n);
                if seen.insert(h) {
                    names.push(n);
                }
            }
            true
        });
        let mut max: u32 = 0;
        for &n in &names {
            if let Some(h) = tree_map::get(crate::name::quick_cmp, overrides, n) {
                let h = lean_unbox(h) as u32;
                if h > max {
                    max = h;
                }
                continue;
            }
            lean_inc(n);
            let Some(ci) = ev::find_async_q(env.clone(), Name::from_raw(n), false)
                .get()
                .cloned()
            else {
                continue;
            };
            if ci.kind() as u8 != 0 {
                continue;
            }
            if let ConstantInfoView::DefnInfo { val } = ci.const_info().get().view() {
                if let ReducibilityHintsView::Regular { a0: h } = val.hints().view() {
                    if h > max {
                        max = h;
                    }
                }
            }
        }
        lean_dec(overrides);
        drop(e);
        max
    }
}

unsafe extern "C" fn set_def_height_lam(decl_name: O, height: O, m: O) -> O {
    unsafe {
        let h = lean_unbox(height) as u32;
        match tree_map::get(crate::name::quick_cmp, m, decl_name) {
            Some(prev) => {
                if lean_unbox(prev) as u32 != h {
                    let msg = format!(
                        "definition height override for `{}` is already set",
                        name_to_string(&*(&decl_name as *const O as *const Name))
                    );
                    let pm = l_mkPanicMessageWithDecl(
                        Str::new("Lean.Environment").as_raw(),
                        Str::new("Lean.setDefHeightOverride").as_raw(),
                        lean_usize_to_nat(3335),
                        lean_usize_to_nat(8),
                        Str::new(&msg).as_raw(),
                    );
                    let r = lean_panic_fn_borrowed(m, pm);
                    lean_dec(m);
                    lean_dec(decl_name);
                    return r;
                }
                lean_dec(decl_name);
                m
            }
            None => tree_map::insert(crate::name::quick_cmp, decl_name, height, m),
        }
    }
}

/// `setDefHeightOverride env declName height`: a write-once height override.
pub fn set_def_height_override(env: Obj, decl_name: Name, height: u32) -> Obj {
    unsafe {
        let ext = l_Lean_defHeightOverrideExt;
        lean_inc(ext);
        lean_inc(decl_name.as_raw());
        let f = closure(
            set_def_height_lam as *const (),
            3,
            [cast(decl_name.clone()), Obj::boxed(height as usize)],
        );
        let log = Obj::ctor(1, [cast(decl_name)], 0);
        Obj::from_raw(l_Lean_EnvExtension_modifyState___redArg(
            ext,
            env.into_raw(),
            f.into_raw(),
            lean_ctor_get(ext, 2),
            lean_box(0),
            1,
            log.into_raw(),
        ))
    }
}

/// `Environment.areRealizationsEnabledForConst env c` (borrowed)
pub fn are_realizations_enabled_for_const(env: &LeanEnvironment, c: &Name) -> bool {
    ev::is_imported_const(env, c)
        || unsafe {
            tree_map::contains(
                crate::name::quick_cmp,
                env.local_realization_ctx_map().as_raw(),
                c.as_raw(),
            )
        }
}

/// `Environment.realizationEnvContains env forConst c`
pub fn realization_env_contains(env: LeanEnvironment, for_const: &Name, c: Name) -> bool {
    let env = ev::set_exporting(env, false);
    if ev::is_imported_const(&env, for_const) {
        return ev::is_imported_const(&env, &c);
    }
    match unsafe {
        tree_map::get(
            crate::name::quick_cmp,
            env.local_realization_ctx_map().as_raw(),
            for_const.as_raw(),
        )
    } {
        Some(ctx) => unsafe {
            let ctx = &*(&ctx as *const O as *const RealizationContext);
            let renv: LeanEnvironment = cast(ctx.env().clone());
            ev::contains(ev::set_exporting(renv, false), c, true)
        },
        None => false,
    }
}

/// `getMainModule` (`[Monad m] [MonadEnv m]`): `return (← getEnv).header.mainModule`.
pub fn get_main_module_m(monad: Obj, monad_env: Obj) -> Obj {
    let k = closure(main_module_lam as *const (), 2, [monad.clone()]);
    bind(&monad, get_env(&monad_env), k)
}

unsafe extern "C" fn main_module_lam(monad: O, env: O) -> O {
    unsafe {
        let monad = Obj::from_raw(monad);
        let env = LeanEnvironment::from_raw(env);
        let h: &EnvironmentHeader = env.base().private().header();
        let m: Obj = cast(h.main_module().clone());
        drop(env);
        pure(&monad, m).into_raw()
    }
}

unsafe extern "C" fn set_exporting_lam(flag: O, env: O) -> O {
    unsafe { ev::set_exporting(LeanEnvironment::from_raw(env), lean_unbox(flag) != 0).into_raw() }
}

unsafe extern "C" fn const_lam(c: O, x: O) -> O {
    unsafe {
        lean_dec(x);
        c
    }
}

unsafe extern "C" fn fst_lam(p: O) -> O {
    unsafe {
        let a = lean_ctor_get(p, 0);
        lean_inc(a);
        lean_dec(p);
        a
    }
}

static FST_LAM: slean_leanobj::statics::StaticClosure =
    slean_leanobj::statics::StaticClosure::new(fst_lam as *const _, 1);

/// `withExporting x isExporting` (`[Monad m] [MonadEnv m] [MonadFinally m] [MonadOptions m]`):
/// `x` with `isExporting` set, restored afterwards (`tryFinally`); `x` alone when that changes
/// nothing.
pub fn with_exporting_m(
    monad: Obj,
    monad_env: Obj,
    finally: Obj,
    x: Obj,
    is_exporting: bool,
) -> Obj {
    let get = get_env(&monad_env);
    let k = closure(
        with_exporting_lam1 as *const (),
        6,
        [
            monad.clone(),
            monad_env,
            finally,
            x,
            Obj::boxed(is_exporting as usize),
        ],
    );
    bind(&monad, get, k)
}

unsafe extern "C" fn with_exporting_lam1(
    monad: O,
    monad_env: O,
    finally: O,
    x: O,
    is_exporting: O,
    env: O,
) -> O {
    unsafe {
        let env = LeanEnvironment::from_raw(env);
        let old = env.is_exporting();
        let is_module = env.base().private().header().is_module();
        drop(env);
        let is_exp = lean_unbox(is_exporting) != 0;
        if !is_module || old == is_exp {
            lean_dec(monad);
            lean_dec(monad_env);
            lean_dec(finally);
            return x;
        }
        let monad = Obj::from_raw(monad);
        let monad_env = Obj::from_raw(monad_env);
        let set = modify_env(
            &monad_env,
            closure(
                set_exporting_lam as *const (),
                2,
                [Obj::boxed(is_exp as usize)],
            ),
        );
        let k = closure(
            with_exporting_lam2 as *const (),
            6,
            [
                monad.clone(),
                monad_env,
                Obj::from_raw(finally),
                Obj::from_raw(x),
                Obj::boxed(old as usize),
            ],
        );
        bind(&monad, set, k).into_raw()
    }
}

/// `try x finally modifyEnv (·.setExporting old)`: `(·.1) <$> tryFinally' x (fun _ => restore)`.
unsafe extern "C" fn with_exporting_lam2(
    monad: O,
    monad_env: O,
    finally: O,
    x: O,
    old: O,
    u: O,
) -> O {
    unsafe {
        lean_dec(u);
        let monad = Obj::from_raw(monad);
        let monad_env = Obj::from_raw(monad_env);
        let restore = modify_env(
            &monad_env,
            closure(set_exporting_lam as *const (), 2, [Obj::from_raw(old)]),
        );
        let k = closure(const_lam as *const (), 2, [restore]);
        let y = lean_apply_4(finally, lean_box(0), lean_box(0), x, k.into_raw());
        map(&monad, Closure::from_raw(FST_LAM.get()), Obj::from_raw(y)).into_raw()
    }
}

/// `withoutExporting x when`: `withExporting (isExporting := false) x` when `when`.
pub fn without_exporting_m(monad: Obj, monad_env: Obj, finally: Obj, x: Obj, when: bool) -> Obj {
    if when {
        with_exporting_m(monad, monad_env, finally, x, false)
    } else {
        x
    }
}

/// `mkDefinitionValInferringUnsafe name levelParams type value hints` (`[Monad m] [MonadEnv m]`)
pub fn mk_definition_val_inferring_unsafe_m(
    monad: Obj,
    monad_env: Obj,
    name: Obj,
    level_params: Obj,
    ty: Obj,
    value: Obj,
    hints: Obj,
) -> Obj {
    let k = closure(
        mk_defn_val_lam as *const (),
        7,
        [monad.clone(), name, level_params, ty, value, hints],
    );
    bind(&monad, get_env(&monad_env), k)
}

unsafe extern "C" fn mk_defn_val_lam(
    monad: O,
    name: O,
    level_params: O,
    ty: O,
    value: O,
    hints: O,
    env: O,
) -> O {
    unsafe {
        let monad = Obj::from_raw(monad);
        let env = LeanEnvironment::from_raw(env);
        let ty: Expr = Expr::from_raw(ty);
        let value: Expr = Expr::from_raw(value);
        let unsafe_ = has_unsafe(env.clone(), &ty) || has_unsafe(env, &value);
        let safety = if unsafe_ {
            DefinitionSafety::Unsafe
        } else {
            DefinitionSafety::Safe
        };
        let name: Name = Name::from_raw(name);
        let cv = lean_abi::lean::declaration::ConstantVal::mk(
            name.clone(),
            lean_abi::List::from_raw(level_params),
            ty,
        );
        let dv = DefinitionVal::mk(
            cv,
            value,
            ReducibilityHints::from_raw(hints),
            safety,
            lean_abi::List::cons(name, lean_abi::List::nil()),
        );
        pure(&monad, cast(dv)).into_raw()
    }
}

/// `mkThmOrUnsafeDef thm` (`[Monad m] [MonadEnv m]`): the theorem, or an unsafe opaque definition
/// when it mentions unsafe constants.
pub fn mk_thm_or_unsafe_def_m(monad: Obj, monad_env: Obj, thm: Obj) -> Obj {
    let k = closure(mk_thm_lam as *const (), 3, [monad.clone(), thm]);
    bind(&monad, get_env(&monad_env), k)
}

unsafe extern "C" fn mk_thm_lam(monad: O, thm: O, env: O) -> O {
    unsafe {
        let monad = Obj::from_raw(monad);
        let env = LeanEnvironment::from_raw(env);
        let thm = TheoremVal::from_raw(thm);
        let unsafe_ =
            has_unsafe(env.clone(), thm.to_constant_val().r#type()) || has_unsafe(env, thm.value());
        let d = if unsafe_ {
            let dv = DefinitionVal::mk(
                thm.to_constant_val().clone(),
                thm.value().clone(),
                ReducibilityHints::opaque(),
                DefinitionSafety::Unsafe,
                thm.all().clone(),
            );
            Declaration::defn_decl(dv)
        } else {
            Declaration::thm_decl(thm)
        };
        pure(&monad, cast(d)).into_raw()
    }
}

/// `instMonadEnvOfMonadLift` (`[MonadLift m n] [MonadEnv m]`): `getEnv := liftM getEnv`,
/// `modifyEnv := fun f => liftM (modifyEnv f)`.
pub fn inst_monad_env_of_monad_lift(lift: Obj, monad_env: Obj) -> Obj {
    let get: Obj = get_env(&monad_env);
    let modify: Obj = unsafe { monad_env.field::<Obj>(1) }.clone();
    drop(monad_env);
    let lifted = unsafe {
        Obj::from_raw(lean_apply_2(
            {
                lean_inc(lift.as_raw());
                lift.as_raw()
            },
            lean_box(0),
            get.into_raw(),
        ))
    };
    let m = closure(
        l_Lean_instMonadEnvOfMonadLift___redArg___lam__0 as *const (),
        3,
        [modify, lift],
    );
    Obj::ctor(0, [lifted, cast(m)], 0)
}

slean_leanobj::entry!(MODULE, "Lean.Environment.hasUnsafe",
    fn l_Lean_Environment_hasUnsafe(env: O, e: O) -> u8, owned [env],
    has_unsafe(own(env), bor(&e)) as u8);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_hasUnsafe___boxed(env: O, e: O) -> O {
    unsafe {
        let r = l_Lean_Environment_hasUnsafe(env, e);
        lean_dec(e);
        lean_box(r as usize)
    }
}

slean_leanobj::entry!(MODULE, "Lean.getMaxHeight",
    fn l_Lean_getMaxHeight(env: O, e: O) -> u32, owned [env, e],
    get_max_height(own(env), own(e)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getMaxHeight___boxed(env: O, e: O) -> O {
    unsafe { lean_box_uint32(l_Lean_getMaxHeight(env, e)) }
}

slean_leanobj::entry!(MODULE, "Lean.setDefHeightOverride",
    fn l_Lean_setDefHeightOverride(env: O, decl_name: O, height: u32) -> O, owned [env, decl_name], shape: DELTA,
    set_def_height_override(own(env), own(decl_name), height).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_setDefHeightOverride___boxed(env: O, decl_name: O, height: O) -> O {
    unsafe {
        let h = lean_unbox_uint32(height);
        lean_dec(height);
        l_Lean_setDefHeightOverride(env, decl_name, h)
    }
}

slean_leanobj::entry!(MODULE, "Lean.Environment.areRealizationsEnabledForConst",
    fn l_Lean_Environment_areRealizationsEnabledForConst(env: O, c: O) -> u8, owned [],
    are_realizations_enabled_for_const(bor(&env), bor(&c)) as u8);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_areRealizationsEnabledForConst___boxed(
    env: O,
    c: O,
) -> O {
    unsafe {
        let r = l_Lean_Environment_areRealizationsEnabledForConst(env, c);
        lean_dec(env);
        lean_dec(c);
        lean_box(r as usize)
    }
}

slean_leanobj::entry!(MODULE, "Lean.Environment.realizationEnvContains",
    fn l_Lean_Environment_realizationEnvContains(env: O, for_const: O, c: O) -> u8, owned [env, c],
    realization_env_contains(own(env), bor(&for_const), own(c)) as u8);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_realizationEnvContains___boxed(
    env: O,
    for_const: O,
    c: O,
) -> O {
    unsafe {
        let r = l_Lean_Environment_realizationEnvContains(env, for_const, c);
        lean_dec(for_const);
        lean_box(r as usize)
    }
}

slean_leanobj::entry!(MODULE, "Lean.getMainModule",
    fn l_Lean_getMainModule___redArg(monad: O, monad_env: O) -> O, unchecked,
    get_main_module_m(own(monad), own(monad_env)).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getMainModule(_m: O, monad: O, monad_env: O) -> O {
    unsafe { l_Lean_getMainModule___redArg(monad, monad_env) }
}

slean_leanobj::entry!(MODULE, "Lean.withExporting",
    fn l_Lean_withExporting(_m: O, _a: O, monad: O, monad_env: O, finally: O, _opts: O, x: O, is_exporting: u8) -> O, unchecked,
    with_exporting_m(own(monad), own(monad_env), own(finally), own(x), is_exporting != 0).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_withExporting___boxed(
    m: O,
    a: O,
    monad: O,
    monad_env: O,
    finally: O,
    opts: O,
    x: O,
    is_exporting: O,
) -> O {
    unsafe {
        let r = l_Lean_withExporting(
            m,
            a,
            monad,
            monad_env,
            finally,
            opts,
            x,
            lean_unbox(is_exporting) as u8,
        );
        lean_dec(opts);
        r
    }
}

slean_leanobj::entry!(MODULE, "Lean.withoutExporting",
    fn l_Lean_withoutExporting___redArg(monad: O, monad_env: O, finally: O, x: O, when: u8) -> O, unchecked,
    without_exporting_m(own(monad), own(monad_env), own(finally), own(x), when != 0).into_raw());

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_withoutExporting(
    _m: O,
    _a: O,
    monad: O,
    monad_env: O,
    finally: O,
    _opts: O,
    x: O,
    when: u8,
) -> O {
    unsafe { l_Lean_withoutExporting___redArg(monad, monad_env, finally, x, when) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_withoutExporting___boxed(
    m: O,
    a: O,
    monad: O,
    monad_env: O,
    finally: O,
    opts: O,
    x: O,
    when: O,
) -> O {
    unsafe {
        let r = l_Lean_withoutExporting(
            m,
            a,
            monad,
            monad_env,
            finally,
            opts,
            x,
            lean_unbox(when) as u8,
        );
        lean_dec(opts);
        r
    }
}

slean_leanobj::entry!(MODULE, "Lean.mkDefinitionValInferringUnsafe",
    fn l_Lean_mkDefinitionValInferringUnsafe(_m: O, monad: O, monad_env: O, name: O, level_params: O, ty: O, value: O, hints: O) -> O, unchecked,
    mk_definition_val_inferring_unsafe_m(own(monad), own(monad_env), own(name), own(level_params), own(ty), own(value), own(hints)).into_raw());

slean_leanobj::entry!(MODULE, "Lean.mkThmOrUnsafeDef",
    fn l_Lean_mkThmOrUnsafeDef(_m: O, monad: O, monad_env: O, thm: O) -> O, unchecked,
    mk_thm_or_unsafe_def_m(own(monad), own(monad_env), own(thm)).into_raw());

slean_leanobj::entry!(MODULE, "Lean.instMonadEnvOfMonadLift",
    fn l_Lean_instMonadEnvOfMonadLift(_m: O, _n: O, lift: O, monad_env: O) -> O, unchecked,
    inst_monad_env_of_monad_lift(own(lift), own(monad_env)).into_raw());

/// `fun f => liftM (modifyEnv f)` (the compiled lambda's parameters: `modifyEnv`, the lift, `f`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instMonadEnvOfMonadLift___redArg___lam__0(
    modify_env: O,
    lift: O,
    f: O,
) -> O {
    unsafe {
        let x = lean_apply_1(modify_env, f);
        lean_apply_2(lift, lean_box(0), x)
    }
}

/// The entry points of the batch above.
pub fn entry_points_helpers() -> Vec<*const ()> {
    vec![
        l_Lean_Environment_hasUnsafe as *const (),
        l_Lean_Environment_hasUnsafe___boxed as *const (),
        l_Lean_getMaxHeight as *const (),
        l_Lean_getMaxHeight___boxed as *const (),
        l_Lean_setDefHeightOverride as *const (),
        l_Lean_setDefHeightOverride___boxed as *const (),
        l_Lean_Environment_areRealizationsEnabledForConst as *const (),
        l_Lean_Environment_areRealizationsEnabledForConst___boxed as *const (),
        l_Lean_Environment_realizationEnvContains as *const (),
        l_Lean_Environment_realizationEnvContains___boxed as *const (),
        l_Lean_getMainModule as *const (),
        l_Lean_getMainModule___redArg as *const (),
        l_Lean_withExporting as *const (),
        l_Lean_withExporting___boxed as *const (),
        l_Lean_withoutExporting as *const (),
        l_Lean_withoutExporting___boxed as *const (),
        l_Lean_withoutExporting___redArg as *const (),
        l_Lean_mkDefinitionValInferringUnsafe as *const (),
        l_Lean_mkThmOrUnsafeDef as *const (),
        l_Lean_instMonadEnvOfMonadLift as *const (),
        l_Lean_instMonadEnvOfMonadLift___redArg___lam__0 as *const (),
    ]
}

// ---------------------------------------------------------------------------------------------
// The module data written to .olean files
// ---------------------------------------------------------------------------------------------

unsafe extern "C" {
    fn l_System_FilePath_addExtension(p: O, ext: O) -> O;
    fn l_System_FilePath_withExtension(p: O, ext: O) -> O;
    fn l_Lean_Name_append(a: O, b: O) -> O;
    static l_Lean_instInhabitedModuleData: O;
}

/// `OLeanEntries.get e level`
fn olean_entries_get(e: &Obj, level: u8) -> Obj {
    unsafe { e.field::<Obj>(level as usize).clone() }
}

/// `mkModuleData env level extEntries?`: the module data of `env` at `level` (`extEntries?`
/// borrowed: the extension entries of all levels, when computed already).
pub fn mk_module_data(
    env: LeanEnvironment,
    level: u8,
    ext_entries_q: &Obj,
) -> IOResult<ModuleData> {
    let env = ev::set_exporting(env, level != PRIVATE);
    let entries: Obj = if ext_entries_q.is_scalar() {
        let ee = eio(ev::compute_ext_entries(env.clone()))?;
        olean_entries_get(&cast(ee), level)
    } else {
        olean_entries_get(unsafe { ext_entries_q.field::<Obj>(0) }, level)
    };
    let kenv = ev::to_kernel_env(env.clone());
    // `kenv.constants.foldStage2`: the stage-2 map (`SMap` field 1) in `PersistentHashMap.foldl`
    // order.
    let map2 = unsafe { lean_ctor_get(kenv.constants().as_raw(), 1) };
    let mut names: Vec<O> = Vec::new();
    let mut infos: Vec<O> = Vec::new();
    unsafe {
        crate::data::persistent_hash_map::for_each(map2, &mut |k, v| {
            names.push(k);
            infos.push(v);
        });
    }
    let constants: Vec<Obj> = if level == PRIVATE {
        infos
            .iter()
            .map(|&c| unsafe { share(&*(&c as *const O as *const Obj)) })
            .collect()
    } else {
        // Not all kernel constants are exported below `.private`; re-sorted by name so that the
        // order does not depend on the filtered-out ones.
        let mut cs: Vec<Obj> = names
            .iter()
            .filter_map(|&n| {
                let n: Name = unsafe { share(&*(&n as *const O as *const Name)) };
                ev::environment_find_q_(env.clone(), n, false)
                    .get()
                    .map(|c| cast::<Obj>(c.clone()))
            })
            .collect();
        cs.sort_by(|a, b| unsafe {
            crate::name::quick_cmp(const_info_name(a.as_raw()), const_info_name(b.as_raw()))
        });
        cs
    };
    // `ConstantInfo`'s first field is its `…Val`, whose first is the `ConstantVal`, whose first is
    // the name.
    let const_names: Vec<Name> = constants
        .iter()
        .map(|c| unsafe {
            share(
                &*(&lean_ctor_get(lean_ctor_get(lean_ctor_get(c.as_raw(), 0), 0), 0) as *const O
                    as *const Name),
            )
        })
        .collect();
    let header = env.base().private().header().clone();
    let extra = ev::get_ir_extra_const_names(env, ev::OLeanLevel::from_repr(level), false);
    Ok(ModuleData::mk(
        header.is_module(),
        header.imports().clone(),
        Array::from_vec(const_names),
        Array::from_vec(constants.into_iter().map(cast).collect()),
        extra,
        cast(entries),
    ))
}

/// `OLeanLevel.adjustFileName base level`
fn adjust_file_name(base: &FilePath, level: u8) -> FilePath {
    unsafe {
        match level {
            EXPORTED => base.clone(),
            SERVER => FilePath::from_raw(l_System_FilePath_addExtension(
                base.clone().into_raw(),
                Str::new("server").as_raw(),
            )),
            _ => FilePath::from_raw(l_System_FilePath_addExtension(
                base.clone().into_raw(),
                Str::new("private").as_raw(),
            )),
        }
    }
}

/// `writeModule env fname writeIR`: the module's `.olean` (its three parts under the module
/// system, and the `.ir.sig`/`.ir` pair when `writeIR`).
pub fn write_module(env: LeanEnvironment, fname: FilePath, write_ir: bool) -> IOResult<()> {
    let main_module: Name = env.base().private().header().main_module().clone();
    if env.base().private().header().is_module() {
        let ext_entries = eio(ev::compute_ext_entries(env.clone()))?;
        let ee: Obj = Obj::ctor(1, [cast(ext_entries)], 0);
        let mut parts: Vec<Prod<FilePath, ModuleData>> = Vec::new();
        for level in [EXPORTED, SERVER, PRIVATE] {
            let data = mk_module_data(env.clone(), level, &ee)?;
            parts.push(Prod::new(adjust_file_name(&fname, level), data));
        }
        eio(ev::save_module_data_parts(
            &main_module,
            &Array::from_vec(parts),
        ))?;
        if write_ir {
            let ir_data = ev::mk_ir_data(env);
            let ir_name: Name = unsafe {
                Name::from_raw(l_Lean_Name_append(
                    main_module.into_raw(),
                    name_of("ir").into_raw(),
                ))
            };
            let with_ext = |e: &str| unsafe {
                FilePath::from_raw(l_System_FilePath_withExtension(
                    fname.clone().into_raw(),
                    Str::new(e).as_raw(),
                ))
            };
            let default_data: ModuleData = unsafe { cast(global(l_Lean_instInhabitedModuleData)) };
            let parts = Array::from_vec(vec![
                Prod::new(with_ext("ir.sig"), default_data),
                Prod::new(with_ext("ir"), ir_data),
            ]);
            eio(ev::save_module_data_parts(&ir_name, &parts))?;
        }
        Ok(())
    } else {
        let data = mk_module_data(env, PRIVATE, &Obj::boxed(0))?;
        eio(ev::save_module_data(&fname, &main_module, &data))?;
        Ok(())
    }
}

slean_leanobj::entry!(MODULE, "Lean.mkModuleData",
fn l_Lean_mkModuleData(env: O, level: u8, ext_entries_q: O) -> O, unchecked,
match mk_module_data(own(env), level, bor(&ext_entries_q)) {
    Ok(d) => io_ok(d),
    Err(e) => e,
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkModuleData___boxed(
    env: O,
    level: O,
    ext_entries_q: O,
    _w: O,
) -> O {
    unsafe {
        let r = l_Lean_mkModuleData(env, lean_unbox(level) as u8, ext_entries_q);
        lean_dec(ext_entries_q);
        r
    }
}

slean_leanobj::entry!(MODULE, "Lean.writeModule",
fn l_Lean_writeModule(env: O, fname: O, write_ir: u8) -> O, unchecked,
match write_module(own(env), own(fname), write_ir != 0) {
    Ok(()) => io_ok(Obj::boxed(0)),
    Err(e) => e,
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_writeModule___boxed(env: O, fname: O, write_ir: O, _w: O) -> O {
    unsafe { l_Lean_writeModule(env, fname, lean_unbox(write_ir) as u8) }
}

/// The entry points of the writer.
pub fn entry_points_writer() -> Vec<*const ()> {
    vec![
        l_Lean_mkModuleData as *const (),
        l_Lean_mkModuleData___boxed as *const (),
        l_Lean_writeModule as *const (),
        l_Lean_writeModule___boxed as *const (),
    ]
}

// ---------------------------------------------------------------------------------------------
// evalConst, the kernel's addDeclCore, branch lookups
// ---------------------------------------------------------------------------------------------

unsafe extern "C" {
    fn lean_eval_const(env: O, opts: O, const_name: O) -> O;
    fn lean_eval_check_meta(env: O, const_name: O) -> O;
    fn lean_add_decl(
        env: O,
        max_heartbeats: usize,
        max_rec_depth: usize,
        decl: O,
        cancel_tk: O,
    ) -> O;
}

/// `Environment.evalConst α env opts constName checkMeta` (all borrowed): `Except String α`.
pub fn eval_const(env: O, opts: O, const_name: O, check_meta: bool) -> O {
    unsafe {
        if check_meta {
            lean_inc(env);
            lean_inc(const_name);
            let r = lean_eval_check_meta(env, const_name);
            if lean_ptr_tag(r) == 0 {
                return r;
            }
            lean_dec(r);
        }
        lean_eval_const(env, opts, const_name)
    }
}

/// `Except.error (msg)`
fn except_error(msg: &str) -> O {
    Obj::ctor(0, [cast(Str::new(msg))], 0).into_raw()
}

/// `Environment.evalConstCheck α env opts typeName constName`: `evalConst` once `constName` is
/// found with type `typeName` (`opts` borrowed).
pub fn eval_const_check(env: LeanEnvironment, opts: O, type_name: Name, const_name: Name) -> O {
    let unexpected = || {
        except_error(&format!(
            "unexpected type at '{}', `{}` expected",
            name_to_string(&const_name),
            name_to_string(&type_name)
        ))
    };
    let info = ev::environment_find_q_(env.clone(), const_name.clone(), false);
    let Some(info) = info.get() else {
        return except_error(&format!(
            "Unknown constant `{}`",
            name_to_string(&const_name)
        ));
    };
    // `ConstantInfo` → its `…Val` → `ConstantVal` → `type` (field 2)
    let ty = unsafe { lean_ctor_get(lean_ctor_get(lean_ctor_get(info.as_raw(), 0), 0), 2) };
    unsafe {
        if lean_is_scalar(ty) || lean_ptr_tag(ty) != 4 {
            return unexpected();
        }
        let c: &Name = &*(&lean_ctor_get(ty, 0) as *const O as *const Name);
        if !name_eq(c, &type_name) {
            return unexpected();
        }
    }
    eval_const(env.as_raw(), opts, const_name.as_raw(), true)
}

/// `Environment.containsOnBranch env n` (borrowed): known on this branch, so that `findAsync?`
/// does not block.
pub fn contains_on_branch(env: &LeanEnvironment, n: &Name) -> bool {
    if ev::async_consts_find_q(&ev::async_consts(env), n)
        .get()
        .is_some()
    {
        return true;
    }
    let base = if env.is_exporting() {
        env.base().public()
    } else {
        env.base().private()
    };
    unsafe { smap::contains(&CONST_MAP_OPS, base.constants().as_raw(), n.as_raw()) }
}

static CONST_MAP_EMPTY: slean_leanobj::statics::ObjOnce = slean_leanobj::statics::ObjOnce::new();
/// `ConstMap` (`SMap Name ConstantInfo`) lookups.
static CONST_MAP_OPS: smap::SMapOps = smap::SMapOps {
    key: &slean_leanobj::containers::NAME,
    shape: crate::data::persistent_hash_map::REUSE,
    empty: &CONST_MAP_EMPTY,
};

slean_leanobj::entry!(MODULE, "Lean.Environment.evalConst",
    fn l_Lean_Environment_evalConst___redArg(env: O, opts: O, const_name: O, check_meta: u8) -> O, unchecked,
    eval_const(env, opts, const_name, check_meta != 0));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_evalConst(
    _a: O,
    env: O,
    opts: O,
    const_name: O,
    check_meta: u8,
) -> O {
    unsafe { l_Lean_Environment_evalConst___redArg(env, opts, const_name, check_meta) }
}

slean_leanobj::entry!(MODULE, "Lean.Environment.evalConstCheck",
    fn l_Lean_Environment_evalConstCheck___redArg(env: O, opts: O, type_name: O, const_name: O) -> O, unchecked,
    eval_const_check(own(env), opts, own(type_name), own(const_name)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_evalConstCheck(
    _a: O,
    env: O,
    opts: O,
    type_name: O,
    const_name: O,
) -> O {
    unsafe { l_Lean_Environment_evalConstCheck___redArg(env, opts, type_name, const_name) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_evalConstCheck___boxed(
    a: O,
    env: O,
    opts: O,
    type_name: O,
    const_name: O,
) -> O {
    unsafe {
        let r = l_Lean_Environment_evalConstCheck(a, env, opts, type_name, const_name);
        lean_dec(opts);
        r
    }
}

/// `Kernel.Environment.addDeclCore`'s boxed form (the extern itself is `lean_add_decl`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_Environment_addDeclCore___boxed(
    env: O,
    max_heartbeats: O,
    max_rec_depth: O,
    decl: O,
    cancel_tk: O,
) -> O {
    unsafe {
        let r = lean_add_decl(
            env,
            lean_unbox_usize(max_heartbeats),
            lean_unbox_usize(max_rec_depth),
            decl,
            cancel_tk,
        );
        lean_dec(max_heartbeats);
        lean_dec(max_rec_depth);
        lean_dec(decl);
        lean_dec(cancel_tk);
        r
    }
}

slean_leanobj::entry!(MODULE, "Lean.Environment.containsOnBranch",
    fn l_Lean_Environment_containsOnBranch(env: O, n: O) -> u8, owned [],
    contains_on_branch(bor(&env), bor(&n)) as u8);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_containsOnBranch___boxed(env: O, n: O) -> O {
    unsafe {
        let r = l_Lean_Environment_containsOnBranch(env, n);
        lean_dec(env);
        lean_dec(n);
        lean_box(r as usize)
    }
}

/// The entry points of the batch above.
pub fn entry_points_eval() -> Vec<*const ()> {
    vec![
        l_Lean_Environment_evalConst as *const (),
        l_Lean_Environment_evalConst___boxed as *const (),
        l_Lean_Environment_evalConst___redArg as *const (),
        l_Lean_Environment_evalConstCheck as *const (),
        l_Lean_Environment_evalConstCheck___boxed as *const (),
        l_Lean_Environment_evalConstCheck___redArg as *const (),
        l_Lean_Kernel_Environment_addDeclCore___boxed as *const (),
        l_Lean_Environment_containsOnBranch as *const (),
        l_Lean_Environment_containsOnBranch___boxed as *const (),
    ]
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_evalConst___boxed(
    a: O,
    env: O,
    opts: O,
    const_name: O,
    check_meta: O,
) -> O {
    unsafe {
        let r =
            l_Lean_Environment_evalConst(a, env, opts, const_name, lean_unbox(check_meta) as u8);
        lean_dec(env);
        lean_dec(opts);
        lean_dec(const_name);
        r
    }
}

/// A `ConstantInfo`'s name (borrowed): its `…Val`'s `ConstantVal`'s first field.
unsafe fn const_info_name(c: O) -> O {
    unsafe { lean_ctor_get(lean_ctor_get(lean_ctor_get(c, 0), 0), 0) }
}
