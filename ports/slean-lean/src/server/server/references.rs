//! Port of `Lean/Server/References.lean`: references within and across modules, the .ilean data
//! and the queries over it.

use crate::server::server::watchdog::cmp_str;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::lsp::basic_aux::{Position, Range};
use lean_types::lean::data::lsp::internal::{
    DeclInfo, ImportInfo, Location as RefLocation, RefIdent, RefInfo as LspRefInfo,
};
use lean_types::lean::server::references::{RefInfo, Reference};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_rt::containers::tree_map::TreeMapExt;
use std::cmp::Ordering;

/// `compare` of two reference identifiers (the derived `Ord RefIdent`).
pub fn cmp_ref_ident(a: &RefIdent, b: &RefIdent) -> Ordering {
    let ord = crate::lean_globals::lean::data::lsp::internal::INST_ORD_REF_IDENT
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
#[lean_obj::lean_export("Lean.Server.ImportInfo.ofImport")]
pub fn import_info_of_import(i: lean_types::lean::setup::Import) -> ImportInfo {
    ImportInfo::mk(
        crate::server::support::name_to_string(i.module()),
        !i.is_exported(),
        i.import_all(),
        i.is_meta(),
    )
}

/// `Lean.Server.collectImports headerStx`: the header's imports, without `Init`.
#[lean_obj::lean_export("Lean.Server.collectImports")]
pub fn collect_imports(header_stx: lean_types::init::prelude::TSyntax) -> LArray<ImportInfo> {
    let imports = crate::elab::import::header_to_imports(header_stx, false);
    LArray::from_vec(imports.iter().cloned().map(import_info_of_import).collect())
}

/// `Lean.Server.RefInfo.addRef i ref`: a binder becomes the definition (when there is none yet),
/// anything else a usage.
#[lean_obj::lean_export("Lean.Server.RefInfo.addRef")]
pub fn ref_info_add_ref(i: RefInfo, r: Reference) -> RefInfo {
    match (i.definition().get().is_some(), r.is_binder()) {
        (false, true) => i.with_definition(LOption::some(r)),
        (true, true) => i,
        // The usages taken out of `i`, so the push reuses the array when nothing else holds it.
        (_, false) => i.update_usages(|usages| usages.push(r)),
    }
}

/// `Lean.Server.RefInfo.toLspRefInfo i` (`StateT Decls BaseIO`): the locations of the definition
/// and usages, their parent declarations' ranges collected.
#[lean_obj::lean_export("Lean.Server.RefInfo.toLspRefInfo", world, boxed)]
pub fn ref_info_to_lsp_ref_info(i: RefInfo, decls: Decls) -> Prod<LspRefInfo, Decls> {
    let mut decls = decls;
    let mut ref_to_location = |r: &Reference| -> RefLocation {
        let ci = r.ci();
        let parent_decl_name = ci.parent_decl_q().clone();
        let parent_decl_name_string = parent_decl_name
            .get()
            .map(crate::server::support::name_to_string);
        let parent_decl_info: Option<DeclInfo> = (|| {
            let cmd_env = ci.to_command_context_info().cmd_env_q().get()?.clone();
            let parent = parent_decl_name.get()?.clone();
            let inhabited =
                crate::lean_globals::lean::data::declaration_range::INST_INHABITED_DECLARATION_RANGES
                    .get()
                    .clone();
            let ranges = crate::env::env_extension::map_find(
                lean_types::init::prelude::Inhabited::from_obj(inhabited.into_obj()),
                crate::lean_globals::lean::declaration_range::DECL_RANGE_EXT.get(),
                cmd_env,
                parent,
                &lean_types::lean::environment::AsyncMode::local(),
                lean_types::lean::environment::OLeanLevel::from_repr(0),
            );
            let ranges = ranges.get()?.clone();
            Some(crate::data::data::lsp::decl_info_of_declaration_ranges(
                ::lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(&ranges)),
            ))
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
#[lean_obj::lean_export("Lean.Server.ModuleRefs.addRef")]
pub fn module_refs_add_ref(this: ModuleRefs, r: Reference) -> ModuleRefs {
    let key = r.ident().clone();
    let info = match this.get(cmp_ref_ident, &key) {
        Some(info) => ref_info_add_ref(info.clone(), r),
        None => ref_info_add_ref(
            crate::lean_globals::lean::server::references::REF_INFO_EMPTY_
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
#[lean_obj::lean_export("Lean.Server.ModuleRefs.toLspModuleRefs", world, boxed)]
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
#[lean_obj::lean_export("Lean.Lsp.RefInfo.merge")]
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
#[lean_obj::lean_export("Lean.Lsp.RefInfo.findReferenceLocation?", boxed)]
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
#[lean_obj::lean_export(
    "_private.Lean.Server.References.0.Lean.Lsp.RefInfo.findReferenceLocation?.contains",
    boxed
)]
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
#[lean_obj::lean_export("Lean.Lsp.RefInfo.contains", boxed)]
pub fn lsp_ref_info_contains(this: &LspRefInfo, pos: &Position, include_stop: bool) -> bool {
    lsp_ref_info_find_reference_location_q(this, pos, include_stop)
        .get()
        .is_some()
}

/// `Lean.Lsp.ModuleRefs.findAt self pos includeStop`: the identifiers with a reference at the
/// position.
#[lean_obj::lean_export("Lean.Lsp.ModuleRefs.findAt", boxed)]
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
#[lean_obj::lean_export("Lean.Lsp.ModuleRefs.findRange?", boxed)]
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

use lean_types::init::prelude::{Except, ExceptView, SourceInfoView};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::types::{
    ContextInfo, Info, InfoTree, InfoTreeView, InfoView,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::ExprView;
use lean_types::lean::server::references::Ilean;
use slean_rt::containers::persistent_array::PersistentArrayExt;

/// `Lean.Server.Ilean.load path` (IO): the parsed .ilean file.
#[lean_obj::lean_export("Lean.Server.Ilean.load", io, boxed)]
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
#[lean_obj::lean_export("Lean.Server.getModuleContainingDecl?", boxed)]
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

fn const_ident(
    env: &LeanEnvironment,
    n: &Name,
    is_binder: bool,
) -> LOption<Prod<RefIdent, lean_types::Boxed<bool>>> {
    match get_module_containing_decl_q(env, n).get() {
        Some(m) => LOption::some(Prod::new(
            RefIdent::r#const(
                crate::server::support::name_to_string(m),
                crate::server::support::name_to_string(n),
            ),
            lean_types::Boxed::new(is_binder),
        )),
        None => LOption::none(),
    }
}

/// `Lean.Server.identOf ci i`: the reference identifier of an identifier's info, and whether it
/// declares it.
#[lean_obj::lean_export("Lean.Server.identOf", boxed)]
pub fn ident_of(ci: &ContextInfo, i: Info) -> LOption<Prod<RefIdent, lean_types::Boxed<bool>>> {
    let env = ci.to_command_context_info().env();
    match i.view() {
        InfoView::OfTermInfo { i: ti } => match ti.expr().view() {
            ExprView::Const { decl_name, .. } => const_ident(env, decl_name, ti.is_binder()),
            ExprView::Fvar { fvar_id } => LOption::some(Prod::new(
                RefIdent::fvar(
                    crate::server::support::name_to_string(&crate::env::environment::main_module(
                        env,
                    )),
                    crate::server::support::name_to_string(fvar_id.name()),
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
            let ctx = crate::elab::info_tree::basic::merge_into_outer_q(i.clone(), ctx);
            visit_post(ctx, t, post);
        }
        InfoTreeView::Node { i, children } => match ctx.get() {
            Some(c) => {
                let child_ctx = crate::elab::info_tree::basic::update_context_q(ctx.clone(), i);
                children.foldl((), |(), child| visit_post(child_ctx.clone(), child, post));
                post(c, i);
            }
            None => {
                let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                    &LString::new("Lean.Elab.InfoTree.Util"),
                    &LString::new("Lean.Elab.InfoTree.visitM.go"),
                    Nat::small(65),
                    Nat::small(21),
                    &LString::new("unexpected context-free info tree node"),
                );
                let _ = lean_types::externs::init::prelude::panic_core::<Obj>(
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
#[lean_obj::lean_export("Lean.Server.findReferences", boxed)]
pub fn find_references(text: FileMap, trees: &LArray<InfoTree>) -> LArray<Reference> {
    let mut refs: Vec<Reference> = Vec::new();
    for tree in trees.iter() {
        visit_post(LOption::none(), tree, &mut |ci, info| {
            let Some(r) = ident_of(ci, info.clone()).get().cloned() else {
                return;
            };
            let (ident, is_binder) = r.view();
            let Some(range) = crate::elab::info_tree::util::range_q(info).get().cloned() else {
                return;
            };
            let stx = crate::elab::info_tree::basic::info_stx(info);
            // Only original syntax: canonical syntax is not a reference.
            if matches!(
                slean_init::core_data::init::prelude::syntax_get_head_info(&stx).view(),
                SourceInfoView::Original { .. }
            ) {
                refs.push(Reference::mk(
                    ident.clone(),
                    LArray::new(),
                    crate::server::server::utils::syntax_range_to_lsp_range(text.clone(), range),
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
#[lean_obj::lean_export("Lean.Server.findModuleRefs", boxed)]
pub fn find_module_refs(
    text: FileMap,
    trees: &LArray<InfoTree>,
    local_vars: bool,
    allow_simultaneous_binder_use: bool,
) -> ModuleRefs {
    let refs = find_references(text, trees);
    let refs = crate::server::server::references::combine::combine_idents(trees, &refs);
    let mut refs = crate::server::server::references::combine::dedup_references(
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

use lean_types::lean::data::lsp::extra::LeanImportMetaKind;
use lean_types::lean::server::references::{
    DirectImports, LoadedILean, ModuleImport, References, TransientWorkerILean,
};
use slean_rt::containers::name::quick_cmp;

/// `Lean.Server.ModuleImport.collapseIdenticalImports? identicalImports`: the imports of one
/// module merged (`none` if empty or not all the same module and uri).
#[lean_obj::lean_export("Lean.Server.ModuleImport.collapseIdenticalImports?", boxed)]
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
#[lean_obj::lean_export("_private.Lean.Server.References.0.Lean.Server.ModuleImport.collapseIdenticalImports?.collapseMetaKinds", boxed, repr(x0 = u8, x1 = u8), ret_repr = u8)]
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
#[lean_obj::lean_export("Lean.Server.DirectImports.convertImportInfos", io, boxed)]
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
#[lean_obj::lean_export("Lean.Server.TransientWorkerILean.hasRefs", boxed)]
pub fn transient_worker_ilean_has_refs(i: &TransientWorkerILean) -> bool {
    i.is_setup_failure_q().get().is_some_and(|f| !f.get())
}

/// `Lean.Server.References.addIlean self path ilean` (IO).
#[lean_obj::lean_export("Lean.Server.References.addIlean", io, boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.removeIlean", boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.updateWorkerSetupInfo", io, boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.updateWorkerRefs", io, boxed)]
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
                    crate::lean_globals::lean::server::references::REF_INFO_EMPTY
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
#[lean_obj::lean_export("Lean.Server.References.finalizeWorkerRefs", io, boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.removeWorkerRefs", boxed)]
pub fn references_remove_worker_refs(this: References, name: &Name) -> References {
    let workers = this.workers().clone().erase(quick_cmp, name);
    this.with_workers(workers)
}

type RefsEntry = Prod<LString, Prod<LspModuleRefs, Decls>>;

fn refs_entry(uri: &LString, refs: &LspModuleRefs, decls: &Decls) -> RefsEntry {
    Prod::new(uri.clone(), Prod::new(refs.clone(), decls.clone()))
}

/// `Lean.Server.References.allRefs self`: every module's references, the workers' first.
#[lean_obj::lean_export("Lean.Server.References.allRefs")]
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
#[lean_obj::lean_export("Lean.Server.References.allDirectImports")]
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
#[lean_obj::lean_export("Lean.Server.References.getModuleRefs?", boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.getDirectImports?", boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.getDecls?", boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.allRefsFor")]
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
#[lean_obj::lean_export("Lean.Server.References.findAt", boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.findRange?", boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.ParentDecl.ofDecls?", boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.referringTo", boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.definitionOf?")]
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
#[lean_obj::lean_export("Lean.Server.References.definitionsMatching", erased = [0], world, boxed, red_arg(x1, x2, x3, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Server.References.importedBy", boxed)]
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
pub fn server_ref_info_empty() -> RefInfo {
    use lean_types::lean::server::references::RefInfoApi as _;
    RefInfo::mk(LOption::none(), LArray::new())
}

/// `Lean.Server.References.empty`: no loaded or worker ILeans.
#[lean_obj::lean_export("Lean.Server.References.empty", module = "Lean.Server.References")]
pub fn references_empty() -> lean_types::lean::server::references::References {
    use lean_types::lean::server::references::ReferencesApi as _;
    lean_types::lean::server::references::References::mk(TreeMap::empty(), TreeMap::empty())
}

/// `Lean.Server.instEmptyCollectionDirectImports`: `⟨#[], {}⟩`.
#[lean_obj::lean_export(
    "Lean.Server.instEmptyCollectionDirectImports",
    module = "Lean.Server.References"
)]
pub fn inst_empty_collection_direct_imports()
-> lean_types::init::core::EmptyCollection<lean_types::lean::server::references::DirectImports> {
    use lean_types::lean::server::references::DirectImportsApi as _;
    lean_types::init::core::EmptyCollection::from_obj(
        lean_types::lean::server::references::DirectImports::mk(LArray::new(), TreeMap::empty())
            .into_obj(),
    )
}

// ---------------------------------------------------------------------------------------------
// `combineIdents` and `dedupReferences` (meta-match's share of References.lean), on Lean's
// exact `Std.HashMap`.

pub mod combine {
    //! Identifier merging and reference deduplication in Lean's hash map order.
    use crate::server::server::file_worker::request_handling::handlers::*;

    // ---------------------------------------------------------------------------------------------
    // The HashMap-order functions of References.lean (meta-match's share): `combineIdents` and
    // `dedupReferences`, on Lean's exact `Std.HashMap` (bucket layout and iteration order).

    pub(crate) use slean_rt::containers::hash_map::raw as hm;
    pub(crate) use slean_rt::containers::key::{Instances, KeyOps};

    pub(crate) use lean_types::Boxed;
    pub(crate) use lean_types::lean::data::lsp::internal::{RefIdentApi, RefIdentView};
    pub(crate) use lean_types::lean::server::references::{Reference, ReferenceApi};

    /// `Array.qsort xs lt` (`Init/Data/Array/QSort/Basic.lean`): Lean's median-of-three quicksort,
    /// which is not stable, so equal elements end up in its order.
    pub(crate) fn lean_qsort<T>(mut xs: Vec<T>, lt: impl Fn(&T, &T) -> bool) -> Vec<T> {
        if xs.is_empty() {
            return xs;
        }
        let hi = xs.len() - 1;
        qsort_sort(&mut xs, &lt, 0, hi);
        xs
    }

    /// `qsort.sort as lo hi`: the recursive call on `[lo, mid]`, then (a tail call) `[mid+1, hi]`.
    pub(crate) fn qsort_sort<T>(
        xs: &mut [T],
        lt: &impl Fn(&T, &T) -> bool,
        mut lo: usize,
        hi: usize,
    ) {
        while lo < hi {
            let mid = qpartition(xs, lt, lo, hi);
            if mid >= hi {
                return;
            }
            qsort_sort(xs, lt, lo, mid);
            lo = mid + 1;
        }
    }

    /// `qpartition as lt lo hi`: the pivot (median of `lo`, `mid`, `hi`) moved to `hi`, the smaller
    /// elements before it; returns the pivot's final index.
    pub(crate) fn qpartition<T>(
        xs: &mut [T],
        lt: &impl Fn(&T, &T) -> bool,
        lo: usize,
        hi: usize,
    ) -> usize {
        let mid = (lo + hi) / 2;
        if lt(&xs[mid], &xs[lo]) {
            xs.swap(lo, mid);
        }
        if lt(&xs[hi], &xs[lo]) {
            xs.swap(lo, hi);
        }
        if lt(&xs[mid], &xs[hi]) {
            xs.swap(mid, hi);
        }
        // The pivot stays at `hi` during the loop: `i ≤ k < hi`.
        let mut i = lo;
        for k in lo..hi {
            if lt(&xs[k], &xs[hi]) {
                xs.swap(i, k);
                i += 1;
            }
        }
        xs.swap(i, hi);
        i
    }

    /// The `BEq`/`Hashable` instances of `RefIdent`.
    pub(crate) fn ref_ident_ops() -> (Obj, Obj) {
        (
            crate::lean_globals::lean::data::lsp::internal::INST_B_EQ_REF_IDENT
                .get()
                .clone()
                .into_obj(),
            crate::lean_globals::lean::data::lsp::internal::INST_HASHABLE_REF_IDENT
                .get()
                .clone()
                .into_obj(),
        )
    }

    /// The `BEq`/`Hashable` instances of `Lsp.Range`.
    pub(crate) fn lsp_range_ops() -> (Obj, Obj) {
        (
            crate::lean_globals::lean::data::lsp::basic_aux::INST_B_EQ_RANGE
                .get()
                .clone()
                .into_obj(),
            crate::lean_globals::lean::data::lsp::basic_aux::INST_HASHABLE_RANGE
                .get()
                .clone()
                .into_obj(),
        )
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

    /// `combineIdents.findCanonicalRepresentative idMap id`.
    pub(crate) fn find_canonical_representative(ops: &impl KeyOps, id_map: &Obj, id: &Obj) -> Obj {
        let mut c = id.clone();
        while let Some(next) = hm_get(ops, id_map, &c) {
            c = next;
        }
        c
    }

    /// `combineIdents.insertIdMap id baseId` (a poor man's union-find).
    pub(crate) fn insert_id_map(ops: &impl KeyOps, id_map: Obj, id: &Obj, base_id: &Obj) -> Obj {
        let id = find_canonical_representative(ops, &id_map, id);
        let base_id = find_canonical_representative(ops, &id_map, base_id);
        if !ops.eq(&base_id, &id) {
            hm_insert(ops, id_map, id, base_id)
        } else {
            id_map
        }
    }

    /// `RefIdent.fvar m id`.
    pub(crate) fn ref_ident_fvar(m: LString, id: LString) -> RefIdent {
        RefIdent::fvar(m, id)
    }

    /// `combineIdents.buildIdMap posMap`: fvar definitions mapped to the overlapping definitions or
    /// uses, then the `FVarAliasInfo`s of the trees applied.
    pub(crate) fn build_id_map(
        trees: &LArray<InfoTree>,
        refs: &LArray<Reference>,
        pos_map: &Obj,
    ) -> Obj {
        let (beq, hash) = ref_ident_ops();
        let ops = Instances {
            beq: &beq,
            hash: &hash,
        };
        let (rbeq, rhash) = lsp_range_ops();
        let range_ops = Instances {
            beq: &rbeq,
            hash: &rhash,
        };
        let mut id_map = hm_empty();
        for r in refs.iter() {
            let base_id = r.ident().clone().into_obj();
            if let Some(id) = hm_get(&range_ops, pos_map, &r.range().clone().into_obj()) {
                id_map = insert_id_map(&ops, id_map, &id, &base_id);
            }
        }
        // `trees.forM (·.visitM' (postNode := …))` in `StateT (HashMap RefIdent RefIdent) Id`.
        let monad = slean_init::core_data::init::control::state::inst_monad(
            slean_init::lean_globals::init::control::id::INST_MONAD
                .get()
                .clone(),
        );
        let pre = crate::server::support::closure_fn(4, |a| {
            Prod::<Obj, Obj>::new(support::of_bool(true), a[3].clone()).into_obj()
        });
        let post = crate::server::support::closure_fn(4, move |a| {
            let (beq, hash) = ref_ident_ops();
            let ops = Instances {
                beq: &beq,
                hash: &hash,
            };
            let ci = ContextInfo::from_obj(a[0].clone());
            let info = Info::from_obj(a[1].clone());
            let mut st = a[3].clone();
            if let lean_types::lean::elab::info_tree::types::InfoView::OfFVarAliasInfo { i: ai } =
                info.view()
            {
                use lean_types::lean::elab::info_tree::types::FVarAliasInfoApi;
                use lean_types::lean::elab::info_tree::types::{
                    CommandContextInfoApi, ContextInfoApi,
                };
                use lean_types::lean::environment::EnvironmentHeaderApi;
                let m = crate::env::environment::header(ci.to_command_context_info().env())
                    .main_module()
                    .clone();
                let ms = name_to_string(&m);
                let id = ref_ident_fvar(ms.clone(), name_to_string(ai.id().name())).into_obj();
                let base = ref_ident_fvar(ms, name_to_string(ai.base_id().name())).into_obj();
                st = insert_id_map(&ops, st, &id, &base);
            }
            Prod::<Obj, Obj>::new(Obj::boxed(0), st).into_obj()
        });
        for t in trees.iter() {
            let act: Obj = info_tree_util::visit_m_prime(
                monad.clone(),
                pre.clone().into_obj(),
                post.clone().into_obj(),
                LOption::none(),
                t.clone(),
            );
            let out = Closure::from_obj(act).apply1(id_map);
            id_map = Prod::<Obj, Obj>::from_obj(out).snd().clone();
        }
        id_map
    }

    /// `Name.toString n` (escaped).
    pub(crate) fn name_to_string(n: &Name) -> LString {
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
    }

    /// `combineIdents.useConstRepresentatives idMap`: every identifier of a class mapped to its
    /// best representative (a constant when the class has one).
    pub(crate) fn use_const_representatives(id_map: &Obj) -> Obj {
        let (beq, hash) = ref_ident_ops();
        let ops = Instances {
            beq: &beq,
            hash: &hash,
        };
        let insert_into_class = |classes: Obj, id: &Obj| -> Obj {
            let representative = find_canonical_representative(&ops, id_map, id);
            let class = hm_get(&ops, &classes, &representative).unwrap_or_else(hm_empty);
            // `classesById.erase representative` makes `class` referentially unique.
            let classes = hm::erase(&ops, classes, &representative);
            // `HashSet.insert` keeps an existing element.
            let class = hm::insert(&ops, class, id.clone(), Obj::boxed(0), false);
            hm_insert(&ops, classes, representative, class)
        };
        let mut classes = hm_empty();
        for (id, base_id) in hm_entries(id_map) {
            classes = insert_into_class(classes, &id);
            classes = insert_into_class(classes, &base_id);
        }
        let mut r = hm_empty();
        for (current, class) in hm_entries(&classes) {
            let members: Vec<Obj> = hm_entries(&class).into_iter().map(|(k, _)| k).collect();
            let mut best = RefIdent::from_obj(current);
            for id in &members {
                let id = RefIdent::cast_ref(id);
                best = match (best.view(), id.view()) {
                    (
                        RefIdentView::Fvar { .. },
                        RefIdentView::Const {
                            module_name,
                            ident_name,
                        },
                    ) => RefIdent::r#const(module_name.clone(), ident_name.clone()),
                    (RefIdentView::Fvar { module_name, id }, _) => {
                        RefIdent::fvar(module_name.clone(), id.clone())
                    }
                    (
                        RefIdentView::Const {
                            module_name,
                            ident_name,
                        },
                        _,
                    ) => RefIdent::r#const(module_name.clone(), ident_name.clone()),
                    _ => unreachable!(),
                };
            }
            let best = best.into_obj();
            for id in &members {
                if !ops.eq(id, &best) {
                    r = hm_insert(&ops, r, id.clone(), best.clone());
                }
            }
        }
        r
    }

    /// `combineIdents trees refs`: identifiers that denote the same binder merged into one, the
    /// others recorded as aliases.
    #[lean_obj::lean_export("Lean.Server.combineIdents", boxed)]
    pub fn combine_idents(trees: &LArray<InfoTree>, refs: &LArray<Reference>) -> LArray<Reference> {
        let (rbeq, rhash) = lsp_range_ops();
        let range_ops = Instances {
            beq: &rbeq,
            hash: &rhash,
        };
        let mut pos_map = hm_empty();
        for r in refs.iter() {
            if r.is_binder() {
                pos_map = hm_insert(
                    &range_ops,
                    pos_map,
                    r.range().clone().into_obj(),
                    r.ident().clone().into_obj(),
                );
            }
        }
        let id_map = use_const_representatives(&build_id_map(trees, refs, &pos_map));
        let (beq, hash) = ref_ident_ops();
        let ops = Instances {
            beq: &beq,
            hash: &hash,
        };
        let mut out = Vec::with_capacity(refs.len());
        for r in refs.iter() {
            let id = r.ident().clone().into_obj();
            if hm::find_entry(&ops, &id_map, &id).is_some() {
                let canon = RefIdent::from_obj(find_canonical_representative(&ops, &id_map, &id));
                out.push(
                    r.clone()
                        .with_ident(canon)
                        .with_aliases(LArray::from_vec(vec![r.ident().clone()])),
                );
            } else {
                out.push(r.clone());
            }
        }
        LArray::from_vec(out)
    }

    /// The `Hashable`/`BEq` of the key `(RefIdent × Option Bool × Lsp.Range)` of `dedupReferences`.
    pub(crate) struct DedupKeyOps {
        ident: (Obj, Obj),
        range: (Obj, Obj),
    }

    impl DedupKeyOps {
        fn parts(k: &Obj) -> (&Obj, &Obj, &Obj) {
            let p = Prod::<Obj, Prod<Obj, Obj>>::cast_ref(k);
            (p.fst(), p.snd().fst(), p.snd().snd())
        }
    }

    pub(crate) fn hash_with(inst: &Obj, k: &Obj) -> u64 {
        let r = Closure::cast_ref(inst).apply1(k.clone());
        Boxed::<u64>::cast_ref(&r).get()
    }

    pub(crate) fn beq_with(inst: &Obj, a: &Obj, b: &Obj) -> bool {
        Closure::cast_ref(inst).apply2(a.clone(), b.clone()).unbox() == Some(1)
    }

    /// `hash (o : Option Bool)`: `none ↦ 11`, `some b ↦ mixHash (hash b) 13` (`hash true = 11`,
    /// `hash false = 13`).
    pub(crate) fn hash_option_bool(o: &Obj) -> u64 {
        let o = LOption::<Boxed<bool>>::cast_ref(o);
        match o.get() {
            None => 11,
            Some(b) => slean_leanobj::statics::mix_hash(if b.get() { 11 } else { 13 }, 13),
        }
    }

    impl KeyOps for DedupKeyOps {
        fn hash(&self, k: &Obj) -> u64 {
            let (id, b, r) = Self::parts(k);
            let mix = slean_leanobj::statics::mix_hash;
            mix(
                hash_with(&self.ident.1, id),
                mix(hash_option_bool(b), hash_with(&self.range.1, r)),
            )
        }
        fn eq(&self, a: &Obj, b: &Obj) -> bool {
            let (ia, ba, ra) = Self::parts(a);
            let (ib, bb, rb) = Self::parts(b);
            let ob = |x: &Obj| LOption::<Boxed<bool>>::cast_ref(x).get().map(|b| b.get());
            beq_with(&self.ident.0, ia, ib) && ob(ba) == ob(bb) && beq_with(&self.range.0, ra, rb)
        }
    }

    /// `dedupReferences refs allowSimultaneousBinderUse`: references with the same identifier and
    /// range merged (their aliases appended), sorted by range.
    #[lean_obj::lean_export("Lean.Server.dedupReferences", boxed)]
    pub fn dedup_references(
        refs: &LArray<Reference>,
        allow_simultaneous_binder_use: bool,
    ) -> LArray<Reference> {
        let ops = DedupKeyOps {
            ident: ref_ident_ops(),
            range: lsp_range_ops(),
        };
        let mut m = hm_empty();
        for r in refs.iter() {
            let is_binder: LOption<Boxed<bool>> = if allow_simultaneous_binder_use {
                LOption::some(Boxed::new(r.is_binder()))
            } else {
                LOption::none()
            };
            let key = Prod::new(
                r.ident().clone().into_obj(),
                Prod::new(is_binder.into_obj(), r.range().clone().into_obj()),
            )
            .into_obj();
            let v = match hm_get(&ops, &m, &key) {
                Some(prev) => {
                    let prev = Reference::from_obj(prev);
                    let mut aliases: Vec<RefIdent> = prev.aliases().iter().cloned().collect();
                    aliases.extend(r.aliases().iter().cloned());
                    prev.with_aliases(LArray::from_vec(aliases))
                }
                None => r.clone(),
            };
            m = hm_insert(&ops, m, key, v.into_obj());
        }
        let deduped: Vec<Reference> = hm_entries(&m)
            .into_iter()
            .map(|(_, v)| Reference::from_obj(v))
            .collect();
        let ord = crate::lean_globals::lean::data::lsp::basic_aux::INST_ORD_RANGE
            .get()
            .clone()
            .into_obj();
        let lt = |a: &Reference, b: &Reference| -> bool {
            let o = Closure::cast_ref(&ord)
                .apply2(a.range().clone().into_obj(), b.range().clone().into_obj());
            o.unbox() == Some(0)
        };
        LArray::from_vec(lean_qsort(deduped, lt))
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "references/derived.rs"]
pub mod derived;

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
