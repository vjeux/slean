//! Port of `Lean/Server/References.lean`: references within and across modules, the .ilean data
//! and the queries over it.

use crate::server::server::watchdog::cmp_str;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::lsp::basic_aux::{Position, Range};
use lean_types::lean::data::lsp::internal::{
    DeclInfo, ImportInfo, ImportInfoApi, Location as RefLocation, LocationApi as _, RefIdent,
    RefIdentApi, RefInfo as LspRefInfo, RefInfoApi as _,
};
use lean_types::lean::server::references::{
    DirectImportsApi, DocumentRefInfoApi, IleanApi, LoadedILeanApi, MatchedDefinitionApi,
    ModuleImportApi, ParentDeclApi, ReferencesApi, TransientWorkerILeanApi,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_init::core_data::init::data::to_string::name::name_to_string;
use slean_rt::containers::tree_map::TreeMapExt;
use std::cmp::Ordering;

/// `compare` of two reference identifiers (the derived `Ord RefIdent`).
pub fn cmp_ref_ident(a: &RefIdent, b: &RefIdent) -> Ordering {
    lean_types::derive::LeanOrd::ord(a, b)
}

/// `Lsp.Decls`.
pub type Decls = TreeMap<LString, DeclInfo>;

/// `Lean.Server.ImportInfo.ofImport i`.
pub fn import_info_of_import(i: lean_types::lean::setup::Import) -> ImportInfo {
    ImportInfo::mk(
        name_to_string(i.module().clone(), true),
        !i.is_exported(),
        i.import_all(),
        i.is_meta(),
    )
}

/// `Lean.Server.collectImports headerStx`: the header's imports, without `Init`.
pub fn collect_imports(header_stx: lean_types::init::prelude::TSyntax) -> LArray<ImportInfo> {
    let imports = crate::elab::import::header_to_imports(header_stx, false);
    LArray::from_vec(imports.iter().cloned().map(import_info_of_import).collect())
}

/// Where `env` says that the declaration `n` is.
fn decl_info(env: &lean_types::lean::environment::LeanEnvironment, n: &Name) -> Option<DeclInfo> {
    crate::env::env_extension::map_find_with(
        lean_obj::retype_ref(crate::lean_globals::lean::declaration_range::DECL_RANGE_EXT.get()),
        env,
        n,
        &lean_types::lean::environment::AsyncMode::local(),
        lean_types::lean::environment::OLeanLevel::from_repr(0),
        |ranges| {
            let ranges = lean_obj::Value::cast_ref(ranges?);
            Some(crate::data::data::lsp::decl_info_of_declaration_ranges(
                ranges,
            ))
        },
    )
}

/// `Lean.Lsp.ModuleRefs`.
pub type LspModuleRefs = TreeMap<RefIdent, LspRefInfo>;

/// `Lean.Lsp.RefInfo.merge a b`: the usages of both, `b`'s definition first.
pub fn lsp_ref_info_merge(a: LspRefInfo, b: LspRefInfo) -> LspRefInfo {
    let definition = match b.definition_q().get() {
        Some(d) => LOption::some(d.clone()),
        None => a.definition_q().clone(),
    };
    let mut usages: Vec<RefLocation> = a.usages().iter().cloned().collect();
    usages.extend(b.usages().iter().cloned());
    LspRefInfo::mk(definition, LArray::from_vec(usages))
}

fn location_range(l: &RefLocation) -> Range {
    Range::mk(
        Position::mk(l.start_pos_line().clone(), l.start_pos_character().clone()),
        Position::mk(l.end_pos_line().clone(), l.end_pos_character().clone()),
    )
}

fn pos_le(a: &Position, b: &Position) -> bool {
    (a.line(), a.character()) <= (b.line(), b.character())
}

/// `Lean.Lsp.RefInfo.findReferenceLocation? self pos includeStop`: the first location (the
/// definition, then the usages) containing the position.
pub fn lsp_ref_info_find_reference_location_q(
    this: &LspRefInfo,
    pos: &Position,
    include_stop: bool,
) -> LOption<RefLocation> {
    if let Some(loc) = this.definition_q().get()
        && lsp_ref_info_find_reference_location_q_contains(include_stop, &location_range(loc), pos)
    {
        return LOption::some(loc.clone());
    }
    for loc in this.usages().iter() {
        if lsp_ref_info_find_reference_location_q_contains(include_stop, &location_range(loc), pos)
        {
            return LOption::some(loc.clone());
        }
    }
    LOption::none()
}

/// `findReferenceLocation?.contains range pos`.
pub fn lsp_ref_info_find_reference_location_q_contains(
    include_stop: bool,
    range: &Range,
    pos: &Position,
) -> bool {
    pos_le(range.start(), pos)
        && if include_stop {
            pos_le(pos, range.end())
        } else {
            !pos_le(range.end(), pos)
        }
}

/// `Lean.Lsp.RefInfo.contains self pos includeStop`.
pub fn lsp_ref_info_contains(this: &LspRefInfo, pos: &Position, include_stop: bool) -> bool {
    lsp_ref_info_find_reference_location_q(this, pos, include_stop)
        .get()
        .is_some()
}

/// `Lean.Lsp.ModuleRefs.findAt self pos includeStop`: the identifiers with a reference at the
/// position.
pub fn lsp_module_refs_find_at(
    this: LspModuleRefs,
    pos: &Position,
    include_stop: bool,
) -> LArray<RefIdent> {
    let result = this.foldl(Vec::new(), |mut acc, ident, info| {
        if lsp_ref_info_contains(info, pos, include_stop) {
            acc.push(ident.clone());
        }
        acc
    });
    LArray::from_vec(result)
}

/// `Lean.Lsp.ModuleRefs.findRange? self pos includeStop`: the first reference range containing
/// the position.
pub fn lsp_module_refs_find_range_q(
    this: &LspModuleRefs,
    pos: &Position,
    include_stop: bool,
) -> LOption<Range> {
    let found = this.foldl(None, |acc: Option<Range>, _, info| {
        if acc.is_some() {
            return acc;
        }
        lsp_ref_info_find_reference_location_q(info, pos, include_stop)
            .get()
            .map(location_range)
    });
    LOption::from_option(found)
}

// ---------------------------------------------------------------------------------------------
// Collecting definitions and usages.

use lean_types::init::prelude::{Except, ExceptView};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::server::references::Ilean;

/// `Lean.Server.Ilean.load path` (IO): the parsed .ilean file.
pub fn ilean_load(path: &lean_types::init::system::file_path::FilePath) -> Result<Ilean, IoError> {
    // spec 031 FR118: a module's `.ilean` its pack holds is read there, built from its tree
    // without JSON text when it can be.
    use lean_types::init::system::file_path::FilePathApi as _;
    let at = std::path::Path::new(path.to_string().as_str()).to_path_buf();
    let of_tree =
        |t: slean_pack::ilean::Tree<'_>| crate::data::data::lsp::ilean_json::ilean_of_tree(&t);
    if let Some(Some(ilean)) = slean_pack::ilean::with_tree(&at, of_tree) {
        return Ok(ilean);
    }
    // A file of its own (the toolchain's, `SLEAN_PACK=0`'s): its text parsed into the same tree.
    if let Ok(bytes) = std::fs::read(&at)
        && let Some(Some(ilean)) = slean_pack::ilean::with_text_tree(&bytes, of_tree)
    {
        return Ok(ilean);
    }
    let held = slean_pack::ilean::get(&at).and_then(|b| String::from_utf8(b).ok());
    let content = match held {
        Some(text) => LString::new(&text),
        None => slean_init::system::init::system::io::read_file(path)?,
    };
    let parsed: Result<Ilean, LString> = match crate::data::data::json_parse::parse(content).view()
    {
        ExceptView::Ok { a0: j } => {
            let inst = crate::lean_globals::lean::server::references::INST_FROM_JSON_ILEAN
                .get()
                .clone();
            match Except::<LString, Obj>::from_obj(
                Closure::from_obj(inst.into_obj()).into_apply1(j.clone().into_obj()),
            )
            .view()
            {
                ExceptView::Ok { a0 } => Ok(Ilean::cast_ref(a0).clone()),
                ExceptView::Error { a0 } => Err(a0.clone()),
                _ => unreachable!(),
            }
        }
        ExceptView::Error { a0 } => Err(a0.clone()),
        _ => unreachable!(),
    };
    parsed.map_err(|msg| {
        IoError::user_error(LString::new(&format!(
            "Failed to load ilean at {}: {}",
            path.to_string().as_str(),
            msg.as_str()
        )))
    })
}

/// `Lean.Server.getModuleContainingDecl? env declName`.
pub fn get_module_containing_decl_q(env: &LeanEnvironment, decl_name: &Name) -> LOption<Name> {
    let Some(idx) = crate::env::environment::get_module_idx_for_q(env, decl_name)
        .get()
        .cloned()
    else {
        return LOption::some(crate::env::environment::main_module(env));
    };
    let names = crate::env::environment::all_imported_module_names(env);
    LOption::from_option(idx.to_small().and_then(|i| names.get(i)).cloned())
}

/// What `InfoTree.visitM'` panics with at a node that no context is around.
fn no_context() {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Elab.InfoTree.Util"),
        &LString::new("_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM.go"),
        Nat::small(65),
        Nat::small(21),
        &LString::new("unexpected context-free info tree node"),
    );
    let _ = lean_types::externs::init::prelude::panic_core::<Obj>(
        &lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0)),
        msg,
    );
}

// ---------------------------------------------------------------------------------------------
// Reference data from .ilean files and workers.

use lean_types::lean::data::lsp::extra::LeanImportMetaKind;
use lean_types::lean::server::references::{
    DirectImports, LoadedILean, ModuleImport, References, TransientWorkerILean,
};
use slean_rt::containers::name::quick_cmp;

/// `Lean.Server.ModuleImport.collapseIdenticalImports? identicalImports`: the imports of one
/// module merged (`none` if empty or not all the same module and uri).
pub fn module_import_collapse_identical_imports_q(
    identical_imports: &LArray<ModuleImport>,
) -> LOption<ModuleImport> {
    let Some(mut acc) = identical_imports.get(0).cloned() else {
        return LOption::none();
    };
    for import in identical_imports.iter().skip(1) {
        if acc.module() != import.module() || acc.uri().as_bytes() != import.uri().as_bytes() {
            return LOption::none();
        }
        let is_all = acc.is_all() || import.is_all();
        let is_private = acc.is_private() && import.is_private();
        let meta_kind = module_import_collapse_identical_imports_q_collapse_meta_kinds(
            acc.meta_kind(),
            import.meta_kind(),
        );
        acc = acc
            .with_is_all(is_all)
            .with_is_private(is_private)
            .with_meta_kind(meta_kind);
    }
    LOption::some(acc)
}

/// `collapseIdenticalImports?.collapseMetaKinds a b`.
pub fn module_import_collapse_identical_imports_q_collapse_meta_kinds(
    a: LeanImportMetaKind,
    b: LeanImportMetaKind,
) -> LeanImportMetaKind {
    use LeanImportMetaKind::*;
    match (a, b) {
        (Full, _) | (_, Full) => Full,
        (NonMeta, Meta) | (Meta, NonMeta) => Full,
        (Meta, Meta) => Meta,
        (NonMeta, NonMeta) => NonMeta,
    }
}

/// `Lean.Server.DirectImports.convertImportInfos infos` (IO): the imports whose modules resolve
/// to a document, in order, with an index by module.
pub fn direct_imports_convert_import_infos(
    infos: &LArray<ImportInfo>,
) -> Result<DirectImports, IoError> {
    let mut ordered: Vec<ModuleImport> = Vec::new();
    for i in infos.iter() {
        let module = slean_init::core_data::init::meta::defs::string_to_name(i.module().clone());
        let Some(uri) = crate::server::server::utils::document_uri_from_module_q(module.clone())?
            .get()
            .cloned()
        else {
            continue;
        };
        ordered.push(ModuleImport::mk(
            module,
            uri,
            i.is_all(),
            i.is_private(),
            if i.is_meta() {
                LeanImportMetaKind::Meta
            } else {
                LeanImportMetaKind::NonMeta
            },
        ));
    }
    // `ordered.groupByKey (·.module) |>.toArray |> Std.TreeMap.ofArray (cmp := Name.quickCmp)`.
    let mut index: TreeMap<Name, LArray<ModuleImport>> = TreeMap::empty();
    for m in &ordered {
        let group = index
            .get(quick_cmp, m.module())
            .cloned()
            .unwrap_or_else(LArray::new)
            .push(m.clone());
        index = index.insert(quick_cmp, m.module().clone(), group);
    }
    Ok(DirectImports::mk(LArray::from_vec(ordered), index))
}

/// `∅ : DirectImports`.
fn direct_imports_empty() -> DirectImports {
    DirectImports::mk(LArray::new(), TreeMap::empty())
}

/// `Lean.Server.TransientWorkerILean.hasRefs i`: setup succeeded for this version.
pub fn transient_worker_ilean_has_refs(i: &TransientWorkerILean) -> bool {
    i.is_setup_failure_q().get().is_some_and(|f| !f.get())
}

/// `Lean.Server.References.addIlean self path ilean` (IO).
pub fn references_add_ilean(
    this: References,
    path: lean_types::init::system::file_path::FilePath,
    ilean: Ilean,
) -> Result<References, IoError> {
    let Some(module_uri) =
        crate::server::server::utils::document_uri_from_module_q(ilean.module().clone())?
            .get()
            .cloned()
    else {
        return Ok(this);
    };
    let direct_imports = direct_imports_convert_import_infos(ilean.direct_imports())?;
    let loaded = LoadedILean::mk(
        module_uri,
        path,
        direct_imports,
        ilean.references().clone(),
        ilean.decls().clone(),
    );
    let ileans = this
        .ileans()
        .clone()
        .insert(quick_cmp, ilean.module().clone(), loaded);
    Ok(this.with_ileans(ileans))
}

/// `Lean.Server.References.removeIlean self path`: the .ileans loaded from `path` forgotten.
pub fn references_remove_ilean(
    this: References,
    path: &lean_types::init::system::file_path::FilePath,
) -> References {
    let names = this.ileans().foldl(Vec::new(), |mut acc, name, l| {
        if l.ilean_path().to_string().as_bytes() == path.to_string().as_bytes() {
            acc.push(name.clone());
        }
        acc
    });
    names.into_iter().fold(this, |this, name| {
        this.update_ileans(|ileans| ileans.erase(quick_cmp, &name))
    })
}

fn insert_worker(this: References, name: Name, w: TransientWorkerILean) -> References {
    this.update_workers(|workers| workers.insert(quick_cmp, name, w))
}

/// `Lean.Server.References.updateWorkerSetupInfo self name moduleUri version directImports
/// isSetupFailure` (IO): the worker's imports and setup status for the version.
pub fn references_update_worker_setup_info(
    this: References,
    name: Name,
    module_uri: LString,
    version: Nat,
    direct_imports: &LArray<ImportInfo>,
    is_setup_failure: bool,
) -> Result<References, IoError> {
    let direct_imports = direct_imports_convert_import_infos(direct_imports)?;
    let is_setup_failure_q = LOption::some(lean_types::Boxed::new(is_setup_failure));
    let there = this.workers().get(quick_cmp, &name);
    if there.is_some_and(|w| version < *w.version()) {
        return Ok(this);
    }
    let (refs, decls) = match there.filter(|w| *w.version() == version) {
        Some(w) => (w.refs().clone(), w.decls().clone()),
        None => (TreeMap::empty(), TreeMap::empty()),
    };
    let w = TransientWorkerILean::mk(
        module_uri,
        version,
        direct_imports,
        is_setup_failure_q,
        refs,
        decls,
    );
    Ok(insert_worker(this, name, w))
}

/// `Lean.Server.References.updateWorkerRefs self name moduleUri version refs decls` (IO): newer
/// references replace the worker's, references of the same version are merged.
pub fn references_update_worker_refs(
    this: References,
    name: Name,
    module_uri: LString,
    version: Nat,
    mut refs: LspModuleRefs,
    mut decls: Decls,
) -> Result<References, IoError> {
    let there = this.workers().get(quick_cmp, &name);
    if let Some(there) = there.filter(|w| *w.version() == version) {
        refs = refs.foldl(there.refs().clone(), |m, ident, info| {
            let old = m.get(cmp_ref_ident, ident).cloned().unwrap_or_else(|| {
                crate::lean_globals::lean::server::references::REF_INFO_EMPTY
                    .get()
                    .clone()
            });
            let merged = lsp_ref_info_merge(old, info.clone());
            m.insert(cmp_ref_ident, ident.clone(), merged)
        });
        decls = decls.foldl(there.decls().clone(), |m, k, v| {
            m.insert(cmp_str, k.clone(), v.clone())
        });
    }
    references_finalize_worker_refs(this, name, module_uri, version, refs, decls)
}

/// `Lean.Server.References.finalizeWorkerRefs self name moduleUri version refs decls` (IO): the
/// worker's final references for a version at least as new.
pub fn references_finalize_worker_refs(
    this: References,
    name: Name,
    module_uri: LString,
    version: Nat,
    refs: LspModuleRefs,
    decls: Decls,
) -> Result<References, IoError> {
    let (direct_imports, is_setup_failure_q) = match this.workers().get(quick_cmp, &name) {
        Some(w) if version < *w.version() => return Ok(this),
        Some(w) => (w.direct_imports().clone(), w.is_setup_failure_q().clone()),
        None => (direct_imports_empty(), LOption::none()),
    };
    let w = TransientWorkerILean::mk(
        module_uri,
        version,
        direct_imports,
        is_setup_failure_q,
        refs,
        decls,
    );
    Ok(insert_worker(this, name, w))
}

/// `Lean.Server.References.removeWorkerRefs self name`.
pub fn references_remove_worker_refs(this: References, name: &Name) -> References {
    this.update_workers(|workers| workers.erase(quick_cmp, name))
}

type RefsEntry = Prod<LString, Prod<LspModuleRefs, Decls>>;

fn refs_entry(uri: &LString, refs: &LspModuleRefs, decls: &Decls) -> RefsEntry {
    Prod::new(uri.clone(), Prod::new(refs.clone(), decls.clone()))
}

/// `Lean.Server.References.allRefs self`: every module's references, the workers' first.
pub fn references_all_refs(this: References) -> TreeMap<Name, RefsEntry> {
    let ilean_refs =
        this.ileans()
            .foldl(TreeMap::empty(), |m: TreeMap<Name, RefsEntry>, name, l| {
                m.insert(
                    quick_cmp,
                    name.clone(),
                    refs_entry(l.module_uri(), l.refs(), l.decls()),
                )
            });
    this.workers().foldl(ilean_refs, |m, name, i| {
        if transient_worker_ilean_has_refs(i) {
            m.insert(
                quick_cmp,
                name.clone(),
                refs_entry(i.module_uri(), i.refs(), i.decls()),
            )
        } else {
            m
        }
    })
}

/// `Lean.Server.References.allDirectImports self`: every module's direct imports, the workers'
/// first.
pub fn references_all_direct_imports(
    this: References,
) -> TreeMap<Name, Prod<LString, DirectImports>> {
    let all = this.ileans().foldl(
        TreeMap::empty(),
        |m: TreeMap<Name, Prod<LString, DirectImports>>, name, l| {
            m.insert(
                quick_cmp,
                name.clone(),
                Prod::new(l.module_uri().clone(), l.direct_imports().clone()),
            )
        },
    );
    this.workers().foldl(all, |m, name, w| {
        if transient_worker_ilean_has_refs(w) {
            m.insert(
                quick_cmp,
                name.clone(),
                Prod::new(w.module_uri().clone(), w.direct_imports().clone()),
            )
        } else {
            m
        }
    })
}

/// `Lean.Server.References.getModuleRefs? self mod`.
pub fn references_get_module_refs_q(this: References, r#mod: &Name) -> LOption<RefsEntry> {
    if let Some(w) = this.workers().get(quick_cmp, r#mod)
        && transient_worker_ilean_has_refs(w)
    {
        return LOption::some(refs_entry(w.module_uri(), w.refs(), w.decls()));
    }
    if let Some(l) = this.ileans().get(quick_cmp, r#mod) {
        return LOption::some(refs_entry(l.module_uri(), l.refs(), l.decls()));
    }
    LOption::none()
}

/// `Lean.Server.References.getDirectImports? self mod`.
pub fn references_get_direct_imports_q(this: &References, r#mod: &Name) -> LOption<DirectImports> {
    if let Some(w) = this.workers().get(quick_cmp, r#mod)
        && transient_worker_ilean_has_refs(w)
    {
        return LOption::some(w.direct_imports().clone());
    }
    if let Some(l) = this.ileans().get(quick_cmp, r#mod) {
        return LOption::some(l.direct_imports().clone());
    }
    LOption::none()
}

type RefsFor = Prod<LString, Prod<Name, Prod<LspRefInfo, Decls>>>;

/// `Lean.Server.References.allRefsFor self ident`: the identifier's references in every module
/// (a local's in its module only).
pub fn references_all_refs_for(this: References, ident: RefIdent) -> LArray<RefsFor> {
    let refs_to_check: Vec<(Name, RefsEntry)> = match ident.view() {
        lean_types::lean::data::lsp::internal::RefIdentView::Const { .. } => {
            references_all_refs(this).foldl(Vec::new(), |mut acc, k, v| {
                acc.push((k.clone(), v.clone()));
                acc
            })
        }
        lean_types::lean::data::lsp::internal::RefIdentView::Fvar { module_name, .. } => {
            let ident_module_name =
                slean_init::core_data::init::meta::defs::string_to_name(module_name.clone());
            match references_get_module_refs_q(this, &ident_module_name).get() {
                None => Vec::new(),
                Some(e) => vec![(ident_module_name, e.clone())],
            }
        }
        _ => unreachable!(),
    };
    let mut result = Vec::new();
    for (module, entry) in refs_to_check {
        let (module_uri, rest) = entry.view();
        let (refs, decls) = rest.view();
        let Some(info) = refs.get(cmp_ref_ident, &ident) else {
            continue;
        };
        result.push(Prod::new(
            module_uri.clone(),
            Prod::new(module, Prod::new(info.clone(), decls.clone())),
        ));
    }
    LArray::from_vec(result)
}

/// `Lean.Server.References.findAt self module pos includeStop`.
pub fn references_find_at(
    this: References,
    module: &Name,
    pos: &Position,
    include_stop: bool,
) -> LArray<RefIdent> {
    match references_get_module_refs_q(this, module).get() {
        Some(e) => lsp_module_refs_find_at(e.view().1.view().0.clone(), pos, include_stop),
        None => LArray::new(),
    }
}

/// `Lean.Server.References.findRange? self module pos includeStop`.
pub fn references_find_range_q(
    this: References,
    module: &Name,
    pos: &Position,
    include_stop: bool,
) -> LOption<Range> {
    match references_get_module_refs_q(this, module).get() {
        Some(e) => lsp_module_refs_find_range_q(e.view().1.view().0, pos, include_stop),
        None => LOption::none(),
    }
}

use lean_types::lean::server::references::{DocumentRefInfo, MatchedDefinition, ParentDecl};

/// `Lean.Server.References.ParentDecl.ofDecls? ds name`.
pub fn parent_decl_of_decls_q(ds: &Decls, name: LString) -> LOption<ParentDecl> {
    match ds.get(cmp_str, &name) {
        Some(d) => LOption::some(ParentDecl::mk(
            name,
            crate::data::data::lsp::decl_info_range(d),
            crate::data::data::lsp::decl_info_selection_range(d),
        )),
        None => LOption::none(),
    }
}

fn document_ref_info(
    module_uri: &LString,
    module: &Name,
    loc: &RefLocation,
    decls: &Decls,
) -> DocumentRefInfo {
    let parent_decl = match crate::data::data::lsp::ref_location_parent_decl_q(loc).get() {
        Some(p) => parent_decl_of_decls_q(decls, p.clone()),
        None => LOption::none(),
    };
    DocumentRefInfo::mk(
        lean_types::lean::data::lsp::basic::Location::mk(module_uri.clone(), location_range(loc)),
        module.clone(),
        parent_decl,
    )
}

/// `Lean.Server.References.referringTo self ident includeDefinition`: the identifier's
/// references in every module.
pub fn references_referring_to(
    this: References,
    ident: RefIdent,
    include_definition: bool,
) -> LArray<DocumentRefInfo> {
    let mut result = Vec::new();
    for e in references_all_refs_for(this, ident).iter() {
        let (module_uri, rest) = e.view();
        let (module, rest) = rest.view();
        let (info, decls) = rest.view();
        if include_definition && let Some(loc) = info.definition_q().get() {
            result.push(document_ref_info(module_uri, module, loc, decls));
        }
        for loc in info.usages().iter() {
            result.push(document_ref_info(module_uri, module, loc, decls));
        }
    }
    LArray::from_vec(result)
}

/// `Lean.Server.References.definitionOf? self ident`: the first definition of the identifier.
pub fn references_definition_of_q(this: References, ident: RefIdent) -> LOption<DocumentRefInfo> {
    for e in references_all_refs_for(this, ident).iter() {
        let (module_uri, rest) = e.view();
        let (module, rest) = rest.view();
        let (info, decls) = rest.view();
        let Some(loc) = info.definition_q().get() else {
            continue;
        };
        return LOption::some(document_ref_info(module_uri, module, loc, decls));
    }
    LOption::none()
}

/// `Lean.Server.References.definitionsMatching self filterMapIdent cancelTk?` (BaseIO): the
/// constant definitions whose names `filterMapIdent` maps to something (stopping early when
/// cancelled).
pub fn references_definitions_matching(
    this: References,
    filter_map_ident: Obj,
    cancel_tk_q: LOption<lean_types::init::system::cancel_token::CancelToken>,
) -> LArray<MatchedDefinition<Obj>> {
    let mut result = Vec::new();
    let f = Closure::from_obj(filter_map_ident);
    let all = references_all_refs(this).foldl(Vec::new(), |mut acc, k, v| {
        acc.push((k.clone(), v.clone()));
        acc
    });
    for (module, entry) in all {
        if let Some(tk) = cancel_tk_q.get()
            && slean_init::system::init::system::cancel_token::is_set(tk)
        {
            return LArray::from_vec(result);
        }
        let (module_uri, rest) = entry.view();
        let refs = rest.view().0;
        refs.foldl((), |(), ident, info| {
            let lean_types::lean::data::lsp::internal::RefIdentView::Const { ident_name, .. } =
                ident.view()
            else {
                return;
            };
            let Some(loc) = info.definition_q().get() else {
                return;
            };
            let name = slean_init::core_data::init::meta::defs::string_to_name(ident_name.clone());
            let v = LOption::<Obj>::from_obj(f.clone().apply1(name.into_obj()));
            let Some(v) = v.get() else {
                return;
            };
            result.push(MatchedDefinition::mk(
                module.clone(),
                module_uri.clone(),
                v.clone(),
                location_range(loc),
            ));
        });
    }
    LArray::from_vec(result)
}

/// `Lean.Server.References.importedBy self requestedMod`: the modules importing the module.
pub fn references_imported_by(this: References, requested_mod: &Name) -> LArray<ModuleImport> {
    let mut result = Vec::new();
    for (importer, entry) in
        references_all_direct_imports(this).foldl(Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        })
    {
        let (importer_uri, direct_imports) = entry.view();
        let Some(imports) = direct_imports.index().get(quick_cmp, requested_mod) else {
            continue;
        };
        let import = match module_import_collapse_identical_imports_q(imports).get() {
            Some(i) => i.clone(),
            None => {
                let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Init.Data.Option.BasicAux"),
                    &LString::new("Option.get!"),
                    Nat::small(22),
                    Nat::small(14),
                    &LString::new("value is none"),
                );
                lean_types::externs::init::prelude::panic_core::<ModuleImport>(
                    crate::lean_globals::lean::server::references::INST_INHABITED_MODULE_IMPORT
                        .get(),
                    msg,
                )
            }
        };
        result.push(ModuleImport::mk(
            importer,
            importer_uri.clone(),
            import.is_all(),
            import.is_private(),
            import.meta_kind(),
        ));
    }
    LArray::from_vec(result)
}

// The module's constants and instances, built here (spec 002 FR16).

/// `Lean.Lsp.RefInfo.empty`: no definition, no usages.
#[lean_obj::lean_export("Lean.Lsp.RefInfo.empty", module = "Lean.Server.References")]
pub fn ref_info_empty() -> lean_types::lean::data::lsp::internal::RefInfo {
    use lean_types::lean::data::lsp::internal::RefInfoApi as _;
    lean_types::lean::data::lsp::internal::RefInfo::mk(LOption::none(), LArray::new())
}

/// `Lean.Server.RefInfo.empty`: no definition, no usages.
#[lean_obj::lean_export("Lean.Server.RefInfo.empty", module = "Lean.Server.References")]
pub fn server_ref_info_empty() -> lean_types::lean::server::references::RefInfo {
    use lean_types::lean::server::references::{RefInfo, RefInfoApi as _};
    RefInfo::mk(LOption::none(), LArray::new())
}

// ---------------------------------------------------------------------------------------------
// Lean's exact `Std.HashMap`, for the handlers whose answers have its order.

pub mod combine {
    //! Lean's exact `Std.HashMap` (bucket layout and iteration order), for whoever answers in its order.
    use crate::server::server::file_worker::request_handling::handlers::*;

    pub(crate) use lean_types::derive::{BEq, Hashable};
    pub(crate) use slean_init::core_data::init::data::to_string::name::name_to_string;
    pub(crate) use slean_rt::containers::hash_map::raw as hm;
    pub(crate) use slean_rt::containers::key::KeyOps;

    pub(crate) use lean_types::lean::data::lsp::internal::RefIdentApi;

    /// Keys of the type `K`, by its `Hashable` and `BEq` instances: Lean's, as lean-types derives them.
    pub(crate) struct By<K>(std::marker::PhantomData<K>);

    impl<K> By<K> {
        pub(crate) const KEY: By<K> = By(std::marker::PhantomData);
    }

    impl<K: Value + Hashable + BEq> KeyOps for By<K> {
        fn hash(&self, k: &Obj) -> u64 {
            K::cast_ref(k).hash()
        }
        fn eq(&self, a: &Obj, b: &Obj) -> bool {
            K::cast_ref(a).beq(K::cast_ref(b))
        }
    }

    /// `∅ : Std.HashMap α β` (initial capacity 8).
    pub(crate) fn hm_empty() -> Obj {
        hm::empty(8)
    }

    /// `m[k]?`.
    pub(crate) fn hm_get(ops: &impl KeyOps, m: &Obj, k: &Obj) -> Option<Obj> {
        hm::find_entry(ops, m, k).map(|(_, v)| v.clone())
    }

    /// `m.insert k v`.
    pub(crate) fn hm_insert(ops: &impl KeyOps, m: Obj, k: Obj, v: Obj) -> Obj {
        hm::insert(ops, m, k, v, true)
    }

    /// The entries of `m` in its iteration order (`fold`, `forIn`, `toArray`).
    pub(crate) fn hm_entries(m: &Obj) -> Vec<(Obj, Obj)> {
        hm::fold(m, Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        })
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "references/derived.rs"]
pub mod derived;

#[path = "references/classes.rs"]
pub mod classes;
pub mod found;
pub mod kept;
pub mod moved;

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.Ilean.compactedExt", module = "Lean.Server.References")] pub c_l_lean_server_ilean_compactedext "Lean.Server.Ilean.compactedExt" = {
        let x_1 = c_l_lean_server_ilean_compactedext_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_server_ilean_compactedext_closed_0 "Lean.Server.Ilean.compactedExt._closed_0" = {
        let x_1 = s("ilean.mmap");
        x_1
    } }
}
pub use found::module_refs;
