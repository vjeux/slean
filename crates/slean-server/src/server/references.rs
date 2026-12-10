//! Port of `Lean/Server/References.lean`: references within and across modules, the .ilean data
//! and the queries over it.

use crate::server::watchdog::cmp_str;
use lean_containers::tree_map::TreeMapExt;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::lsp::basic_aux::{Position, Range};
use lean_types::lean::data::lsp::internal::{
    DeclInfo, ImportInfo, Location as RefLocation, RefIdent, RefInfo as LspRefInfo,
};
use lean_types::lean::server::references::{RefInfo, Reference};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use std::cmp::Ordering;

/// `compare` of two reference identifiers (the derived `Ord RefIdent`).
pub fn cmp_ref_ident(a: &RefIdent, b: &RefIdent) -> Ordering {
    let ord = lean_calls::lean::data::lsp::internal::INST_ORD_REF_IDENT
        .get()
        .clone();
    let r = Closure::from_obj(ord.into_obj()).apply2(a.clone().into_obj(), b.clone().into_obj());
    match r.unbox() {
        Some(0) => Ordering::Less,
        Some(1) => Ordering::Equal,
        _ => Ordering::Greater,
    }
}

/// `Lsp.Decls`.
pub type Decls = TreeMap<LString, DeclInfo>;

/// `Lean.Server.ImportInfo.ofImport i`.
pub fn import_info_of_import(i: lean_types::lean::setup::Import) -> ImportInfo {
    ImportInfo::mk(
        crate::support::name_to_string(i.module()),
        !i.is_exported(),
        i.import_all(),
        i.is_meta(),
    )
}

/// `Lean.Server.collectImports headerStx`: the header's imports, without `Init`.
pub fn collect_imports(header_stx: lean_types::init::prelude::TSyntax) -> LArray<ImportInfo> {
    let imports = lean_calls::lean::elab::import::header_to_imports(header_stx, false);
    LArray::from_vec(imports.iter().cloned().map(import_info_of_import).collect())
}

/// `Lean.Server.RefInfo.addRef i ref`: a binder becomes the definition (when there is none yet),
/// anything else a usage.
pub fn ref_info_add_ref(i: RefInfo, r: Reference) -> RefInfo {
    match (i.definition().get().is_some(), r.is_binder()) {
        (false, true) => i.with_definition(LOption::some(r)),
        (true, true) => i,
        (_, false) => {
            let usages = i.usages().clone().push(r);
            i.with_usages(usages)
        }
    }
}

/// `Lean.Server.RefInfo.toLspRefInfo i` (`StateT Decls BaseIO`): the locations of the definition
/// and usages, their parent declarations' ranges collected.
pub fn ref_info_to_lsp_ref_info(i: RefInfo, decls: Decls) -> Prod<LspRefInfo, Decls> {
    let mut decls = decls;
    let mut ref_to_location = |r: &Reference| -> RefLocation {
        let ci = r.ci();
        let parent_decl_name = ci.parent_decl_q().clone();
        let parent_decl_name_string = parent_decl_name.get().map(crate::support::name_to_string);
        let parent_decl_info: Option<DeclInfo> = (|| {
            let cmd_env = ci.to_command_context_info().cmd_env_q().get()?.clone();
            let parent = parent_decl_name.get()?.clone();
            let inhabited =
                lean_calls::lean::data::declaration_range::INST_INHABITED_DECLARATION_RANGES
                    .get()
                    .clone();
            let ranges = lean_calls::lean::env_extension::find_q(
                inhabited,
                lean_calls::lean::declaration_range::DECL_RANGE_EXT.get(),
                cmd_env,
                parent,
                &lean_types::lean::environment::AsyncMode::local(),
                0,
            );
            let ranges = ranges.get()?.clone();
            Some(lean_calls::lean::data::lsp::internal::of_declaration_ranges(&ranges))
        })();
        if let Some(s) = &parent_decl_name_string
            && let Some(info) = parent_decl_info
        {
            decls =
                std::mem::replace(&mut decls, TreeMap::empty()).insert(cmp_str, s.clone(), info);
        }
        let range = r.range();
        RefLocation::mk(
            range.start().line().clone(),
            range.start().character().clone(),
            range.end().line().clone(),
            range.end().character().clone(),
            parent_decl_name_string.unwrap_or_else(|| LString::new("")),
        )
    };
    let definition = i.definition().get().map(&mut ref_to_location);
    let usages: Vec<RefLocation> = i.usages().iter().map(&mut ref_to_location).collect();
    Prod::new(
        LspRefInfo::mk(LOption::from_option(definition), LArray::from_vec(usages)),
        decls,
    )
}

/// `Lean.Server.ModuleRefs`.
pub type ModuleRefs = TreeMap<RefIdent, RefInfo>;

/// `Lean.Server.ModuleRefs.addRef self ref`.
pub fn module_refs_add_ref(this: ModuleRefs, r: Reference) -> ModuleRefs {
    let key = r.ident().clone();
    let info = match this.get(cmp_ref_ident, &key) {
        Some(info) => ref_info_add_ref(info.clone(), r),
        None => ref_info_add_ref(
            lean_calls::lean::server::references::REF_INFO_EMPTY_
                .get()
                .clone(),
            r,
        ),
    };
    this.insert(cmp_ref_ident, key, info)
}

/// `Lean.Lsp.ModuleRefs`.
pub type LspModuleRefs = TreeMap<RefIdent, LspRefInfo>;

/// `Lean.Server.ModuleRefs.toLspModuleRefs refs` (BaseIO): the serializable references and their
/// declarations.
pub fn module_refs_to_lsp_module_refs(refs: ModuleRefs) -> Prod<LspModuleRefs, Decls> {
    let mut out: LspModuleRefs = TreeMap::empty();
    let mut decls: Decls = TreeMap::empty();
    for (k, v) in refs.foldl(Vec::new(), |mut acc, k, v| {
        acc.push((k.clone(), v.clone()));
        acc
    }) {
        let r = ref_info_to_lsp_ref_info(v, decls);
        let (info, d) = r.view();
        decls = d.clone();
        out = out.insert(cmp_ref_ident, k, info.clone());
    }
    Prod::new(out, decls)
}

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

#[allow(dead_code)]
fn _unused_references(_: Syntax, _: Nat, _: Obj) {}

// ---------------------------------------------------------------------------------------------
// Collecting definitions and usages.

use lean_containers::persistent_array::PersistentArrayExt;
use lean_types::init::prelude::{Except, ExceptView, SourceInfoView};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::types::{
    ContextInfo, Info, InfoTree, InfoTreeView, InfoView,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::ExprView;
use lean_types::lean::server::references::Ilean;

/// `Lean.Server.Ilean.load path` (IO): the parsed .ilean file.
pub fn ilean_load(path: &lean_types::init::system::file_path::FilePath) -> Result<Ilean, IoError> {
    let content = lean_calls::init::system::io::read_file(path)?;
    let parsed: Result<Ilean, LString> =
        match lean_calls::lean::data::json::parser::parse(content).view() {
            ExceptView::Ok { a0: j } => {
                let inst = lean_calls::lean::server::references::INST_FROM_JSON_ILEAN
                    .get()
                    .clone();
                match Except::<LString, Obj>::from_obj(
                    Closure::from_obj(inst.into_obj()).apply1(j.clone().into_obj()),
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
    let Some(idx) = lean_calls::lean::environment::get_module_idx_for_q(env, decl_name)
        .get()
        .cloned()
    else {
        return LOption::some(lean_calls::lean::environment::main_module(env));
    };
    let names = lean_calls::lean::environment::all_imported_module_names(env);
    LOption::from_option(idx.to_small().and_then(|i| names.get(i)).cloned())
}

fn const_ident(
    env: &LeanEnvironment,
    n: &Name,
    is_binder: bool,
) -> LOption<Prod<RefIdent, lean_types::Boxed<bool>>> {
    match get_module_containing_decl_q(env, n).get() {
        Some(m) => LOption::some(Prod::new(
            RefIdent::r#const(
                crate::support::name_to_string(m),
                crate::support::name_to_string(n),
            ),
            lean_types::Boxed::new(is_binder),
        )),
        None => LOption::none(),
    }
}

/// `Lean.Server.identOf ci i`: the reference identifier of an identifier's info, and whether it
/// declares it.
pub fn ident_of(ci: &ContextInfo, i: Info) -> LOption<Prod<RefIdent, lean_types::Boxed<bool>>> {
    let env = ci.to_command_context_info().env();
    match i.view() {
        InfoView::OfTermInfo { i: ti } => match ti.expr().view() {
            ExprView::Const { decl_name, .. } => const_ident(env, decl_name, ti.is_binder()),
            ExprView::Fvar { fvar_id } => LOption::some(Prod::new(
                RefIdent::fvar(
                    crate::support::name_to_string(&lean_calls::lean::environment::main_module(
                        env,
                    )),
                    crate::support::name_to_string(fvar_id.name()),
                ),
                lean_types::Boxed::new(ti.is_binder()),
            )),
            _ => LOption::none(),
        },
        InfoView::OfFieldInfo { i: fi } => const_ident(env, fi.proj_name(), false),
        InfoView::OfOptionInfo { i: oi } => const_ident(env, oi.decl_name(), false),
        InfoView::OfDocElabInfo { i: dei } => const_ident(env, dei.name(), false),
        _ => LOption::none(),
    }
}

/// `InfoTree.visitM' (postNode := post) ctx? t` at a pure monad: `post` on every node with
/// context, children first.
pub fn visit_post(
    ctx: LOption<ContextInfo>,
    t: &InfoTree,
    post: &mut impl FnMut(&ContextInfo, &Info),
) {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            let ctx = lean_calls::lean::elab::info_tree::basic::merge_into_outer_q(i.clone(), ctx);
            visit_post(ctx, t, post);
        }
        InfoTreeView::Node { i, children } => match ctx.get() {
            Some(c) => {
                let child_ctx =
                    lean_calls::lean::elab::info_tree::basic::update_context_q(ctx.clone(), i);
                children.foldl((), |(), child| visit_post(child_ctx.clone(), child, post));
                post(c, i);
            }
            None => {
                let msg = lean_calls::init::util::mk_panic_message_with_decl(
                    &LString::new("Lean.Elab.InfoTree.Util"),
                    &LString::new("Lean.Elab.InfoTree.visitM.go"),
                    Nat::small(65),
                    Nat::small(21),
                    &LString::new("unexpected context-free info tree node"),
                );
                let _ = lean_calls::init::prelude::panic_core::<Obj>(
                    &lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0)),
                    msg,
                );
            }
        },
        InfoTreeView::Hole { .. } => {}
        _ => unreachable!(),
    }
}

/// `Lean.Server.findReferences text trees`: the references of the original syntax in the trees.
pub fn find_references(text: FileMap, trees: &LArray<InfoTree>) -> LArray<Reference> {
    let mut refs: Vec<Reference> = Vec::new();
    for tree in trees.iter() {
        visit_post(LOption::none(), tree, &mut |ci, info| {
            let Some(r) = ident_of(ci, info.clone()).get().cloned() else {
                return;
            };
            let (ident, is_binder) = r.view();
            let Some(range) = lean_calls::lean::elab::info_tree::util::range_q(info)
                .get()
                .cloned()
            else {
                return;
            };
            let stx = lean_calls::lean::elab::info_tree::basic::info_stx(info);
            // Only original syntax: canonical syntax is not a reference.
            if matches!(
                lean_calls::init::prelude::get_head_info(&stx).view(),
                SourceInfoView::Original { .. }
            ) {
                refs.push(Reference::mk(
                    ident.clone(),
                    LArray::new(),
                    crate::server::utils::syntax_range_to_lsp_range(text.clone(), range),
                    stx,
                    ci.clone(),
                    info.clone(),
                    is_binder.get(),
                ));
            }
        });
    }
    LArray::from_vec(refs)
}

/// `Lean.Server.findModuleRefs text trees localVars allowSimultaneousBinderUse`: the trees'
/// references, combined and deduplicated, by identifier.
pub fn find_module_refs(
    text: FileMap,
    trees: &LArray<InfoTree>,
    local_vars: bool,
    allow_simultaneous_binder_use: bool,
) -> ModuleRefs {
    let refs = find_references(text, trees);
    let refs = lean_calls::lean::server::references::combine_idents(trees, &refs);
    let mut refs = lean_calls::lean::server::references::dedup_references(
        &refs,
        allow_simultaneous_binder_use,
    );
    if !local_vars {
        refs = LArray::from_vec(
            refs.iter()
                .filter(|r| {
                    !matches!(
                        r.ident().view(),
                        lean_types::lean::data::lsp::internal::RefIdentView::Fvar { .. }
                    )
                })
                .cloned()
                .collect(),
        );
    }
    refs.iter()
        .cloned()
        .fold(TreeMap::empty(), module_refs_add_ref)
}

// ---------------------------------------------------------------------------------------------
// Reference data from .ilean files and workers.

use lean_containers::name::quick_cmp;
use lean_types::lean::data::lsp::extra::LeanImportMetaKind;
use lean_types::lean::server::references::{
    DirectImports, LoadedILean, ModuleImport, References, TransientWorkerILean,
};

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
        let module = lean_calls::init::meta::defs::string_to_name(i.module().clone());
        let Some(uri) = crate::server::utils::document_uri_from_module_q(module.clone())?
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
        crate::server::utils::document_uri_from_module_q(ilean.module().clone())?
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
        let ileans = this.ileans().clone().erase(quick_cmp, &name);
        this.with_ileans(ileans)
    })
}

fn insert_worker(this: References, name: Name, w: TransientWorkerILean) -> References {
    let workers = this.workers().clone().insert(quick_cmp, name, w);
    this.with_workers(workers)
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
    let Some(worker_refs) = this.workers().get(quick_cmp, &name).cloned() else {
        let w = TransientWorkerILean::mk(
            module_uri,
            version,
            direct_imports,
            is_setup_failure_q,
            TreeMap::empty(),
            TreeMap::empty(),
        );
        return Ok(insert_worker(this, name, w));
    };
    match version.cmp(worker_refs.version()) {
        Ordering::Less => Ok(this),
        Ordering::Greater => {
            let w = TransientWorkerILean::mk(
                module_uri,
                version,
                direct_imports,
                is_setup_failure_q,
                TreeMap::empty(),
                TreeMap::empty(),
            );
            Ok(insert_worker(this, name, w))
        }
        Ordering::Equal => {
            let w = TransientWorkerILean::mk(
                module_uri,
                version,
                direct_imports,
                is_setup_failure_q,
                worker_refs.refs().clone(),
                worker_refs.decls().clone(),
            );
            Ok(insert_worker(this, name, w))
        }
    }
}

/// `Lean.Server.References.updateWorkerRefs self name moduleUri version refs decls` (IO): newer
/// references replace the worker's, references of the same version are merged.
pub fn references_update_worker_refs(
    this: References,
    name: Name,
    module_uri: LString,
    version: Nat,
    refs: LspModuleRefs,
    decls: Decls,
) -> Result<References, IoError> {
    let Some(worker_refs) = this.workers().get(quick_cmp, &name).cloned() else {
        let w = TransientWorkerILean::mk(
            module_uri,
            version,
            direct_imports_empty(),
            LOption::none(),
            refs,
            decls,
        );
        return Ok(insert_worker(this, name, w));
    };
    let direct_imports = worker_refs.direct_imports().clone();
    let is_setup_failure_q = worker_refs.is_setup_failure_q().clone();
    match version.cmp(worker_refs.version()) {
        Ordering::Less => Ok(this),
        Ordering::Greater => {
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
        Ordering::Equal => {
            let merged_refs = refs.foldl(worker_refs.refs().clone(), |m, ident, info| {
                let old = m.get(cmp_ref_ident, ident).cloned().unwrap_or_else(|| {
                    lean_calls::lean::server::references::REF_INFO_EMPTY
                        .get()
                        .clone()
                });
                m.insert(
                    cmp_ref_ident,
                    ident.clone(),
                    lsp_ref_info_merge(old, info.clone()),
                )
            });
            let merged_decls = decls.foldl(worker_refs.decls().clone(), |m, k, v| {
                m.insert(cmp_str, k.clone(), v.clone())
            });
            let w = TransientWorkerILean::mk(
                module_uri,
                version,
                direct_imports,
                is_setup_failure_q,
                merged_refs,
                merged_decls,
            );
            Ok(insert_worker(this, name, w))
        }
    }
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
    let Some(worker_refs) = this.workers().get(quick_cmp, &name).cloned() else {
        let w = TransientWorkerILean::mk(
            module_uri,
            version,
            direct_imports_empty(),
            LOption::none(),
            refs,
            decls,
        );
        return Ok(insert_worker(this, name, w));
    };
    let direct_imports = worker_refs.direct_imports().clone();
    let is_setup_failure_q = worker_refs.is_setup_failure_q().clone();
    match version.cmp(worker_refs.version()) {
        Ordering::Less => Ok(this),
        _ => {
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
    }
}

/// `Lean.Server.References.removeWorkerRefs self name`.
pub fn references_remove_worker_refs(this: References, name: &Name) -> References {
    let workers = this.workers().clone().erase(quick_cmp, name);
    this.with_workers(workers)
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

/// `Lean.Server.References.getDecls? self mod`.
pub fn references_get_decls_q(this: &References, r#mod: &Name) -> LOption<Decls> {
    if let Some(w) = this.workers().get(quick_cmp, r#mod)
        && transient_worker_ilean_has_refs(w)
    {
        return LOption::some(w.decls().clone());
    }
    if let Some(l) = this.ileans().get(quick_cmp, r#mod) {
        return LOption::some(l.decls().clone());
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
                lean_calls::init::meta::defs::string_to_name(module_name.clone());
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
            lean_calls::lean::data::lsp::internal::decl_info_range(d),
            lean_calls::lean::data::lsp::internal::selection_range(d),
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
    let parent_decl = match lean_calls::lean::data::lsp::internal::parent_decl_q(loc).get() {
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
            && lean_calls::init::system::cancel_token::is_set(tk)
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
            let name = lean_calls::init::meta::defs::string_to_name(ident_name.clone());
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
                let msg = lean_calls::init::util::mk_panic_message_with_decl(
                    &LString::new("Init.Data.Option.BasicAux"),
                    &LString::new("Option.get!"),
                    Nat::small(22),
                    Nat::small(14),
                    &LString::new("value is none"),
                );
                lean_calls::init::prelude::panic_core::<ModuleImport>(
                    lean_calls::lean::server::references::INST_INHABITED_MODULE_IMPORT.get(),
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

lean_obj::import! {
    pap fn inst_to_json_ilean_to_json_pap() -> lean_obj::closure::Closure = "l_Lean_Server_instToJsonIlean_toJson" / 1;
    pap fn inst_from_json_ilean_from_json_pap() -> lean_obj::closure::Closure = "l_Lean_Server_instFromJsonIlean_fromJson" / 1;
}

/// `Lean.Lsp.RefInfo.empty`: no definition, no usages.
pub fn ref_info_empty() -> lean_types::lean::data::lsp::internal::RefInfo {
    use lean_types::lean::data::lsp::internal::RefInfoApi as _;
    lean_types::lean::data::lsp::internal::RefInfo::mk(LOption::none(), LArray::new())
}

/// `Lean.Server.RefInfo.empty`: no definition, no usages.
pub fn server_ref_info_empty() -> RefInfo {
    use lean_types::lean::server::references::RefInfoApi as _;
    RefInfo::mk(LOption::none(), LArray::new())
}

/// `Lean.Server.References.empty`: no loaded or worker ILeans.
pub fn references_empty() -> lean_types::lean::server::references::References {
    use lean_types::lean::server::references::ReferencesApi as _;
    lean_types::lean::server::references::References::mk(TreeMap::empty(), TreeMap::empty())
}

/// `Lean.Server.instInhabitedReferences.default` (`deriving Inhabited`: empty maps).
pub fn inst_inhabited_references_default() -> lean_types::lean::server::references::References {
    references_empty()
}

/// `Lean.Server.instInhabitedReferences`.
pub fn inst_inhabited_references()
-> lean_types::init::prelude::Inhabited<lean_types::lean::server::references::References> {
    lean_types::init::prelude::Inhabited::from_obj(inst_inhabited_references_default().into_obj())
}

/// `Lean.Server.instInhabitedModuleImport.default` (`deriving Inhabited`).
pub fn inst_inhabited_module_import_default() -> lean_types::lean::server::references::ModuleImport
{
    use lean_types::lean::server::references::ModuleImportApi as _;
    lean_types::lean::server::references::ModuleImport::mk(
        Name::anonymous(),
        LString::new(""),
        false,
        false,
        lean_types::lean::data::lsp::extra::LeanImportMetaKind::from_repr(0),
    )
}

/// `Lean.Server.instInhabitedModuleImport`.
pub fn inst_inhabited_module_import()
-> lean_types::init::prelude::Inhabited<lean_types::lean::server::references::ModuleImport> {
    lean_types::init::prelude::Inhabited::from_obj(
        inst_inhabited_module_import_default().into_obj(),
    )
}

/// `Lean.Server.instEmptyCollectionDirectImports`: `⟨#[], {}⟩`.
pub fn inst_empty_collection_direct_imports()
-> lean_types::init::core::EmptyCollection<lean_types::lean::server::references::DirectImports> {
    use lean_types::lean::server::references::DirectImportsApi as _;
    lean_types::init::core::EmptyCollection::from_obj(
        lean_types::lean::server::references::DirectImports::mk(LArray::new(), TreeMap::empty())
            .into_obj(),
    )
}

/// `Lean.Server.instToJsonIlean` (`deriving ToJson`).
pub fn inst_to_json_ilean() -> lean_types::lean::data::json::from_to_json::basic::ToJson<Ilean> {
    lean_types::lean::data::json::from_to_json::basic::ToJson::from_obj(
        inst_to_json_ilean_to_json_pap().into_obj(),
    )
}

/// `Lean.Server.instFromJsonIlean` (`deriving FromJson`).
pub fn inst_from_json_ilean() -> lean_types::lean::data::json::from_to_json::basic::FromJson<Ilean>
{
    lean_types::lean::data::json::from_to_json::basic::FromJson::from_obj(
        inst_from_json_ilean_from_json_pap().into_obj(),
    )
}
