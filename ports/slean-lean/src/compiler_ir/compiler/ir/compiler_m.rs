//! Port of `Lean.Compiler.IR.CompilerM` (`src/Lean/Compiler/IR/CompilerM.lean`): the IR
//! compiler's log and traces, and the declarations of `declMapExt` (the interpreter's lookups,
//! `@[export lean_ir_find_env_decl]` and friends, and the `.ir` file's entries). The extension's
//! registration (and the closures it stores) and the monad-generic `logMessage`/`logMessageIf`
//! stay Lean's.

use crate::compiler_ir::compiler::ir::basic::decl_name_ref;
use crate::compiler_ir::compiler::ir::format::{format_decl_ref, pretty};
use crate::core::rt::core_m::CoreOps;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::compiler::ir::basic::{Decl, DeclInfoApi, DeclView};
use lean_types::lean::compiler::ir::compiler_m::{LogEntry, LogEntryView};
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::Options;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, OLeanEntries, OLeanEntriesApi, OLeanLevel,
    PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::name::quick_cmp;

type Ext = PersistentEnvExtension<Obj, Obj, Obj>;
type Res<T> = Result<T, Exception>;

/// `declMapExt` as a persistent extension.
fn decl_map_ext() -> &'static Ext {
    Ext::cast_ref(crate::lean_globals::lean::compiler::ir::compiler_m::DECL_MAP_EXT.get())
}

fn async_mode(ext: &Ext) -> lean_types::lean::environment::AsyncMode {
    ext.to_env_extension().async_mode().clone()
}

/// `Lean.IR.LogEntry.fmt`.
pub fn log_entry_fmt_ref(e: &LogEntry) -> Format {
    match e.view() {
        LogEntryView::Step { cls, decls } => {
            let head = slean_init::core_data::init::data::format::basic::bracket(
                LString::new("["),
                Format::text(
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        cls.clone(),
                        true,
                    ),
                ),
                LString::new("]"),
            );
            let body = decls.iter().fold(Format::nil(), |fmt, d| {
                Format::append(
                    Format::append(fmt, Format::line()),
                    format_decl_ref(d, &Nat::small(2)),
                )
            });
            Format::append(head, body)
        }
        LogEntryView::Message { msg } => msg.clone(),
        LogEntryView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.LogEntry.fmt`.
#[lean_obj::lean_export("Lean.IR.LogEntry.fmt")]
pub fn log_entry_fmt(e: LogEntry) -> Format {
    log_entry_fmt_ref(&e)
}

/// `Lean.IR.Log.format`: the entries, each on a new line.
#[lean_obj::lean_export("Lean.IR.Log.format", boxed)]
pub fn log_format(log: &LArray<LogEntry>) -> Format {
    log.iter().fold(Format::nil(), |fmt, entry| {
        Format::append(
            Format::append(fmt, Format::line()),
            log_entry_fmt_ref(entry),
        )
    })
}

/// `Lean.IR.Log.toString`.
#[lean_obj::lean_export("Lean.IR.Log.toString", boxed)]
pub fn log_to_string(log: &LArray<LogEntry>) -> LString {
    pretty(log_format(log))
}

crate::static_name! {
    COMPILER_IR = "Compiler.IR";
}

/// `Lean.IR.log`: `addTrace `Compiler.IR m!"{entry}"`.
#[lean_obj::lean_export("Lean.IR.log", boxed, types(ret = "()"))]
pub fn log(m: &mut CoreM<'_>, entry: LogEntry) -> Res<Obj> {
    let msg = crate::core::rt::message::of_format(log_entry_fmt_ref(&entry));
    crate::core::rt::trace::add_trace(m, COMPILER_IR.get(), msg)?;
    Ok(Obj::boxed(0))
}

/// `Lean.IR.isLogEnabledFor` (private): the option `optName` if it is set to a `Bool`, else
/// `trace.compiler.ir`.
#[lean_obj::lean_export("_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.isLogEnabledFor", boxed)]
pub fn is_log_enabled_for(opts: &Options, opt_name: &Name) -> bool {
    match crate::core::rt::imports::options_find(opts, opt_name).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => v,
            _ => crate::core::rt::imports::options_get_bool(
                opts,
                crate::lean_globals::lean::compiler::ir::compiler_m::TRACE_PREFIX_OPTION_NAME.get(),
                false,
            ),
        },
        None => crate::core::rt::imports::options_get_bool(
            opts,
            crate::lean_globals::lean::compiler::ir::compiler_m::TRACE_PREFIX_OPTION_NAME.get(),
            false,
        ),
    }
}

/// `Lean.IR.logDeclsAux` (private).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.logDeclsAux",
    boxed,
    types(ret = "()")
)]
pub fn log_decls_aux(
    m: &mut CoreM<'_>,
    opt_name: &Name,
    cls: Name,
    decls: LArray<Decl>,
) -> Res<Obj> {
    if is_log_enabled_for(m.options(), opt_name) {
        log(m, LogEntry::step(cls, decls))?;
    }
    Ok(Obj::boxed(0))
}

/// `Lean.IR.logDecls`: logs `decls` under `trace.compiler.ir.<cls>`.
#[lean_obj::lean_export("Lean.IR.logDecls", boxed, types(ret = "()"))]
pub fn log_decls(m: &mut CoreM<'_>, cls: Name, decls: LArray<Decl>) -> Res<Obj> {
    let opt = slean_init::core_data::init::prelude::name_append(
        crate::lean_globals::lean::compiler::ir::compiler_m::TRACE_PREFIX_OPTION_NAME
            .get()
            .clone(),
        cls.clone(),
    );
    log_decls_aux(m, &opt, cls, decls)
}

/// `Lean.IR.declLt` (private): by `Name.quickLt` of the names.
#[lean_obj::lean_export("_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.declLt", boxed)]
pub fn decl_lt(a: &Decl, b: &Decl) -> bool {
    quick_cmp(decl_name_ref(a), decl_name_ref(b)).is_lt()
}

/// `Lean.IR.sortDecls` (private): `decls.qsort declLt`.
#[lean_obj::lean_export("_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.sortDecls")]
pub fn sort_decls(decls: LArray<Decl>) -> LArray<Decl> {
    let mut v: Vec<Decl> = decls.iter().cloned().collect();
    crate::compiler_ir::qsort(&mut v, &decl_lt);
    LArray::from_vec(v)
}

/// `Lean.IR.findAtSorted?` (private): binary search by name in decls sorted by `declLt`.
pub fn find_at_sorted_q_ref<'a>(decls: &'a LArray<Decl>, decl_name: &Name) -> Option<&'a Decl> {
    crate::compiler_ir::bin_search_by(decls, decl_name, decl_name_ref, |a, b| {
        quick_cmp(a, b).is_lt()
    })
}

/// `Lean.IR.findAtSorted?` (private).
#[lean_obj::lean_export("_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.findAtSorted?", boxed)]
pub fn find_at_sorted_q(decls: &LArray<Decl>, decl_name: Name) -> LOption<Decl> {
    LOption::from_option(find_at_sorted_q_ref(decls, &decl_name).cloned())
}

/// spec 023 FR76: `findAtSorted?` over a module's IR entries by their names' hashes, when the file
/// they are mapped from has its column recorded (`crate::env::module_data::ir_decl_hashes`, spec
/// 017 FR27): otherwise the binary search, whose every step reads a declaration and its name, each
/// in a page of its own.
fn find_ir_entry<'a>(ir: &'a LArray<Decl>, decl_name: &Name) -> Option<&'a Decl> {
    match crate::env::module_data::ir_decl_hashes(lean_obj::retype_ref(ir)) {
        Some(hashes) if hashes.len() == ir.len() => find_by_hashes(&hashes, ir, decl_name),
        _ => find_at_sorted_q_ref(ir, decl_name),
    }
}

/// spec 023 FR76: the declaration named `decl_name` in `decls` (sorted by `Name.quickLt`, so by name
/// hash first), `hashes` holding each one's name hash in order: the run of equal hash holds it if
/// any, and only its names are compared (`Name.beq`), as `findAtSorted?` finds it.
pub fn find_by_hashes<'a>(
    hashes: &[u64],
    decls: &'a LArray<Decl>,
    decl_name: &Name,
) -> Option<&'a Decl> {
    use slean_rt::containers::Key as _;
    let h = decl_name.key_hash();
    let start = hashes.partition_point(|&x| x < h);
    hashes[start..]
        .iter()
        .take_while(|&&x| x == h)
        .enumerate()
        .find_map(|(k, _)| {
            let d = decls.get(start + k)?;
            decl_name_ref(d).key_eq(decl_name).then_some(d)
        })
}

/// The declaration `decl_name` of module `mod_idx`: from its `.ir` entries, then its `.olean` ones,
/// built alone where they are a pack's deferred ones (spec 017 FR59: a lookup of one declaration
/// built the module's every declaration), else found in them as `findAtSorted?` finds it.
fn module_decl(env: &LeanEnvironment, mod_idx: &Nat, decl_name: &Name) -> Option<Decl> {
    type Find = for<'a> fn(&'a LArray<Decl>, &Name) -> Option<&'a Decl>;
    use crate::env::environment::{imported_module_entries, imported_module_ir_entries};
    let one = |entries, find: Find| {
        crate::env::pack_read::module_entry(entries, decl_name, |es| {
            find(LArray::cast_ref(es.as_obj()), decl_name).map(|d| d.clone().into_obj())
        })
    };
    let (inst, ext) = (crate::compiler_ir::unused_inhabited, decl_map_ext());
    let ir = imported_module_ir_entries(inst(), ext, env, mod_idx);
    let found = one(ir, find_ir_entry).or_else(|| {
        let olean = imported_module_entries(inst(), ext, env, mod_idx, OLeanLevel::Exported);
        one(olean, find_at_sorted_q_ref)
    });
    found.map(Decl::from_obj)
}

/// spec 015 FR92: every declaration that the imported module `mod_idx`, or the one being elaborated, has under the
/// name `decl_name`. A lookup finds one of them ([`find_interp_decl_at`]); there are several where a program
/// gives a function of its own a name that the compiler makes too, and where one is compiled again.
pub fn decls_named(env: &LeanEnvironment, decl_name: &Name, mod_idx: Option<&Nat>) -> Vec<Decl> {
    use crate::env::environment::{imported_module_entries, imported_module_ir_entries};
    let (inst, ext) = (crate::compiler_ir::unused_inhabited, decl_map_ext());
    fn name_of(d: &Obj) -> &Name {
        decl_name_ref(Decl::cast_ref(d))
    }
    let named = |es| crate::env::pack_read::entries_named(es, decl_name, name_of);
    let found = slean_record::unrecorded(|| match mod_idx {
        Some(m) => {
            let ir = named(imported_module_ir_entries(inst(), ext, env, m));
            match ir.is_empty() {
                true => named(imported_module_entries(
                    inst(),
                    ext,
                    env,
                    m,
                    OLeanLevel::Exported,
                )),
                false => ir,
            }
        }
        None => {
            use slean_rt::containers::Key as _;
            let is = |d: &Decl| decl_name_ref(d).key_eq(decl_name);
            let all = get_decls(env.clone());
            all.iter()
                .filter(|d| is(d))
                .map(|d| d.clone().into_obj())
                .collect()
        }
    });
    found.into_iter().map(Decl::from_obj).collect()
}

/// spec 015 FR92: whether the module being elaborated may have a declaration of the name `decl_name` beside the one
/// that a lookup of it finds, another of its own or an imported module's: whether this process declared something
/// under a name that had a declaration.
pub fn may_be_declared_again(decl_name: &Name) -> bool {
    use slean_rt::containers::Key as _;
    let again = |e: std::sync::PoisonError<_>| e.into_inner();
    ANY_AGAIN.load(std::sync::atomic::Ordering::Acquire)
        && (DECLARED_AGAIN.read().unwrap_or_else(again)).contains(&decl_name.key_hash())
}

/// Whether the module being elaborated has a declaration of a name that [`may_be_declared_again`].
pub fn declares_again(env: &LeanEnvironment) -> bool {
    let any = ANY_AGAIN.load(std::sync::atomic::Ordering::Acquire);
    any && get_decls(env.clone())
        .iter()
        .any(|d| may_be_declared_again(decl_name_ref(d)))
}

/// The names, by their hashes, that a declaration was added under where the environment had another of the name
/// ([`may_be_declared_again`]).
static DECLARED_AGAIN: crate::sync::RwLock<std::collections::BTreeSet<u64>> =
    crate::sync::RwLock::new(std::collections::BTreeSet::new());

/// Notes that a declaration is added under the name `name`, which another one has.
fn note_declared_again(name: &Name) {
    use slean_rt::containers::Key as _;
    let mut again = DECLARED_AGAIN.write().unwrap_or_else(|e| e.into_inner());
    again.insert(name.key_hash());
    ANY_AGAIN.store(true, std::sync::atomic::Ordering::Release);
}

/// Whether [`DECLARED_AGAIN`] has any: every function that the interpreter finds asks for it.
static ANY_AGAIN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 015 FR64: where module `mod_idx`'s IR declaration `decl_name` is in a pack, when the module's IR
/// entries are a pack's deferred ones (spec 017 FR59, [`crate::env::pack_read::find_deferred`]);
/// `Some(None)` when they lack it.
pub fn interp_decl_row(
    env: &LeanEnvironment,
    decl_name: &Name,
    mod_idx: &Nat,
) -> Option<Option<crate::env::pack_read::DeferredEntry>> {
    let imported = slean_record::unrecorded(|| {
        crate::env::environment::imported_module_ir_entries(
            crate::compiler_ir::unused_inhabited(),
            decl_map_ext(),
            env,
            mod_idx,
        )
    });
    crate::env::pack_read::find_deferred(&imported, decl_name)
}

/// spec 015 FR73: each imported module's IR declarations, by its index, as imported
/// ([`crate::env::environment::imported_ir_entries`]).
pub fn imported_ir_entries(env: &LeanEnvironment) -> LArray<LArray<Obj>> {
    crate::env::environment::imported_ir_entries(decl_map_ext(), env)
}

/// `declMapExt.getState env` (the `DeclMap` of the simple extension).
fn decl_map(env: LeanEnvironment) -> PersistentHashMap<Name, Decl> {
    let ext = crate::lean_globals::lean::compiler::ir::compiler_m::DECL_MAP_EXT.get();
    let s = crate::env::env_extension::simple_get_state(
        crate::compiler_ir::unused_inhabited(),
        ext,
        env,
        &async_mode(decl_map_ext()),
        Name::anonymous(),
    );
    PersistentHashMap::from_obj(s)
}

/// `Lean.IR.exportIREntries` (private, `@[export lean_ir_export_entries]`): the `.ir` file's
/// entries: every IR declaration (sorted), every `[init]` declaration and the module's package.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries",
    symbol = "lean_ir_export_entries"
)]
pub fn export_ir_entries(env: LeanEnvironment) -> LArray<Prod<Name, LArray<Obj>>> {
    let dext = decl_map_ext();
    let entries = crate::env::env_extension::simple_get_entries(
        crate::compiler_ir::unused_inhabited(),
        crate::lean_globals::lean::compiler::ir::compiler_m::DECL_MAP_EXT.get(),
        env.clone(),
        &async_mode(dext),
    );
    let ir_decls: LArray<Decl> =
        LArray::from_vec(entries.iter().map(|d| Decl::cast_ref(d).clone()).collect());
    let ir_entries = sort_decls(ir_decls);
    let private_entries = |ext: &Ext| -> LArray<Obj> {
        let state = crate::env::environment::persistent_get_state(
            crate::compiler_ir::unused_inhabited(),
            ext,
            env.clone(),
            &async_mode(ext),
            Name::anonymous(),
            false,
        );
        let e = Closure::cast_ref(ext.export_entries_fn()).apply2(env.clone().into_obj(), state);
        let e = OLeanEntries::<LArray<Obj>>::from_obj(e);
        e.private().clone()
    };
    let init_ext = Ext::cast_ref(
        crate::lean_globals::lean::compiler::init_attr::REGULAR_INIT_ATTR
            .get()
            .ext()
            .as_obj(),
    );
    let init_decls = private_entries(init_ext);
    let mod_ext =
        Ext::cast_ref(crate::lean_globals::lean::compiler::mod_pkg_ext::MOD_PKG_EXT.get());
    let mod_pkg = private_entries(mod_ext);
    LArray::from_vec(vec![
        Prod::new(
            dext.name().clone(),
            LArray::<Obj>::from_obj(ir_entries.into_obj()),
        ),
        Prod::new(init_ext.name().clone(), init_decls),
        Prod::new(mod_ext.name().clone(), mod_pkg),
    ])
}

/// `Lean.IR.findEnvDecl` (`LCNF.findExtEntry?` over `declMapExt`): an imported declaration from
/// its module's `.ir` entries, then its `.olean` entries, then the local state.
pub fn find_env_decl_ref(env: &LeanEnvironment, decl_name: &Name) -> Option<Decl> {
    if let Some(mod_idx) = crate::env::environment::get_module_idx_for_q(env, decl_name).get()
        && let Some(found) = module_decl(env, mod_idx, decl_name)
    {
        return Some(found);
    }
    let dext = decl_map_ext();
    // spec 031 FR99: a read of the declaration's key only (the local state is a map by name).
    read_decl_key(decl_name);
    let s = slean_record::unrecorded(|| {
        crate::env::environment::persistent_get_state(
            crate::compiler_ir::unused_inhabited(),
            dext,
            env.clone(),
            &async_mode(dext),
            Name::anonymous(),
            false,
        )
    });
    let s = Prod::<List<Decl>, PersistentHashMap<Name, Decl>>::cast_ref(&s);
    s.snd().find(decl_name).cloned()
}

/// spec 031 FR99: records a read of `declMapExt` at the declaration `decl_name` only.
fn read_decl_key(decl_name: &Name) {
    if slean_record::active() {
        slean_record::keyed::read(
            slean_record::keyed::ext_fp(decl_map_ext().name()),
            decl_name,
        );
    }
}

/// `Lean.IR.findEnvDecl`.
#[lean_obj::lean_export("Lean.IR.findEnvDecl")]
pub fn find_env_decl(env: LeanEnvironment, decl_name: Name) -> LOption<Decl> {
    LOption::from_option(find_env_decl_ref(&env, &decl_name))
}

/// `Lean.IR.findInterpDecl` (private, `@[export lean_ir_find_env_decl]`): the interpreter's
/// lookup (the server's extra IR first, then the `meta` closure's).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.findInterpDecl",
    symbol = "lean_ir_find_env_decl"
)]
pub fn find_interp_decl(env: LeanEnvironment, decl_name: Name) -> LOption<Decl> {
    let mod_idx = crate::env::environment::get_module_idx_for_q(&env, &decl_name);
    LOption::from_option(find_interp_decl_at(&env, &decl_name, mod_idx.get()))
}

/// [`find_interp_decl`] with the module index of `decl_name` (`env.getModuleIdxFor? declName`)
/// given: slean-ir looks it up once for each declaration it loads, and its native lookups use it
/// too (spec 015 FR34: the interpreter's queries of one declaration looked it up four times).
pub fn find_interp_decl_at(
    env: &LeanEnvironment,
    decl_name: &Name,
    mod_idx: Option<&Nat>,
) -> Option<Decl> {
    match mod_idx {
        Some(mod_idx) => slean_record::unrecorded(|| module_decl(env, mod_idx, decl_name)),
        None => {
            read_decl_key(decl_name);
            slean_record::unrecorded(|| decl_map(env.clone()))
                .find(decl_name)
                .cloned()
        }
    }
}

/// `Lean.IR.findInterpDeclBoxed` (private, `@[export lean_ir_find_env_decl_boxed]`):
/// `findInterpDecl env (declName ++ `_boxed)`, with the module index of the base name.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.findInterpDeclBoxed",
    symbol = "lean_ir_find_env_decl_boxed"
)]
pub fn find_interp_decl_boxed(env: LeanEnvironment, decl_name: Name) -> LOption<Decl> {
    let mod_idx = crate::env::environment::get_module_idx_for_q(&env, &decl_name);
    let boxed = Name::str(decl_name, LString::new("_boxed"));
    LOption::from_option(match mod_idx.get() {
        Some(mod_idx) => slean_record::unrecorded(|| module_decl(&env, mod_idx, &boxed)),
        None => decl_map(env).find(&boxed).cloned(),
    })
}

/// `Lean.IR.hasCompileError` (private, `@[export lean_has_compile_error]`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.hasCompileError",
    symbol = "lean_has_compile_error",
    boxed
)]
pub fn has_compile_error(env: LeanEnvironment, const_name: Name) -> bool {
    match crate::env::environment::get_module_idx_for_q(&env, &const_name).get() {
        Some(_) => false,
        None => !decl_map(env).contains(&const_name),
    }
}

/// `Lean.IR.findDecl`.
#[lean_obj::lean_export("Lean.IR.findDecl", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn find_decl(m: &mut CoreM<'_>, n: Name) -> Res<LOption<Decl>> {
    Ok(LOption::from_option(
        m.with_env_ref(|env| find_env_decl_ref(env, &n)),
    ))
}

/// `Lean.IR.containsDecl`.
#[lean_obj::lean_export("Lean.IR.containsDecl", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn contains_decl(m: &mut CoreM<'_>, n: Name) -> Res<bool> {
    Ok(m.with_env_ref(|env| find_env_decl_ref(env, &n)).is_some())
}

/// `throwError s!"unknown declaration `{n}`"`.
fn unknown_declaration<T>(m: &mut CoreM<'_>, n: &Name) -> Res<T> {
    let msg = format!(
        "unknown declaration `{}`",
        crate::compiler_ir::compiler::old::name_to_string(n)
    );
    crate::compiler_ir::throw_error(m, crate::core::rt::message::of_str(&msg))
}

/// `Lean.IR.getDecl`.
#[lean_obj::lean_export("Lean.IR.getDecl", boxed)]
pub fn get_decl(m: &mut CoreM<'_>, n: Name) -> Res<Decl> {
    match m.with_env_ref(|env| find_env_decl_ref(env, &n)) {
        Some(d) => Ok(d),
        None => unknown_declaration(m, &n),
    }
}

/// `Lean.IR.findLocalDecl`.
#[lean_obj::lean_export("Lean.IR.findLocalDecl", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn find_local_decl(m: &mut CoreM<'_>, n: &Name) -> Res<LOption<Decl>> {
    Ok(LOption::from_option(decl_map(m.env()).find(n).cloned()))
}

/// `Lean.IR.getDecls`: the IR declarations, in reverse declaration order.
#[lean_obj::lean_export("Lean.IR.getDecls")]
pub fn get_decls(env: LeanEnvironment) -> List<Decl> {
    let entries = crate::env::env_extension::simple_get_entries(
        crate::compiler_ir::unused_inhabited(),
        crate::lean_globals::lean::compiler::ir::compiler_m::DECL_MAP_EXT.get(),
        env,
        &async_mode(decl_map_ext()),
    );
    List::from_obj(entries.into_obj())
}

/// `declMapExt.addEntry env decl`.
pub fn add_decl_to_env(env: LeanEnvironment, decl: Decl) -> LeanEnvironment {
    let dext = decl_map_ext();
    let name = decl_name_ref(&decl);
    if crate::env::environment::get_module_idx_for_q(&env, name)
        .get()
        .is_some()
    {
        note_declared_again(name);
    }
    crate::env::environment::add_entry(
        dext.clone(),
        env,
        decl.into_obj(),
        &async_mode(dext),
        Name::anonymous(),
        lean_types::compat::write_log_missing(),
    )
}

/// `Lean.IR.addDecl`.
#[lean_obj::lean_export("Lean.IR.addDecl", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn add_decl(m: &mut CoreM<'_>, decl: Decl) -> Res<Obj> {
    m.modify_env(|env| add_decl_to_env(env, decl));
    Ok(Obj::boxed(0))
}

/// `Lean.IR.addDecls`.
#[lean_obj::lean_export("Lean.IR.addDecls", boxed, types(ret = "()"))]
pub fn add_decls(m: &mut CoreM<'_>, decls: &LArray<Decl>) -> Res<Obj> {
    for d in decls.iter() {
        add_decl(m, d.clone())?;
    }
    Ok(Obj::boxed(0))
}

/// `Lean.IR.findEnvDecl'`: among `decls` first, then in the environment.
pub fn find_env_decl_prime_ref(
    env: &LeanEnvironment,
    n: &Name,
    decls: &LArray<Decl>,
) -> Option<Decl> {
    match decls.iter().find(|d| decl_name_ref(d) == n) {
        Some(d) => Some(d.clone()),
        None => find_env_decl_ref(env, n),
    }
}

/// `Lean.IR.findEnvDecl'`.
#[lean_obj::lean_export("Lean.IR.findEnvDecl'", boxed)]
pub fn find_env_decl_prime(env: LeanEnvironment, n: Name, decls: &LArray<Decl>) -> LOption<Decl> {
    LOption::from_option(find_env_decl_prime_ref(&env, &n, decls))
}

/// `Lean.IR.findDecl'`.
#[lean_obj::lean_export("Lean.IR.findDecl'", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn find_decl_prime(m: &mut CoreM<'_>, n: Name, decls: &LArray<Decl>) -> Res<LOption<Decl>> {
    Ok(LOption::from_option(m.with_env_ref(|env| {
        find_env_decl_prime_ref(env, &n, decls)
    })))
}

/// `Lean.IR.containsDecl'`.
#[lean_obj::lean_export("Lean.IR.containsDecl'", boxed, red_arg(x0, x1 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn contains_decl_prime(m: &mut CoreM<'_>, n: Name, decls: &LArray<Decl>) -> Res<bool> {
    if decls.iter().any(|d| decl_name_ref(d) == &n) {
        Ok(true)
    } else {
        contains_decl(m, n)
    }
}

/// `Lean.IR.getDecl'`.
#[lean_obj::lean_export("Lean.IR.getDecl'", boxed)]
pub fn get_decl_prime(m: &mut CoreM<'_>, n: Name, decls: &LArray<Decl>) -> Res<Decl> {
    match m.with_env_ref(|env| find_env_decl_prime_ref(env, &n, decls)) {
        Some(d) => Ok(d),
        None => unknown_declaration(m, &n),
    }
}

/// `Lean.IR.getSorryDep` (`@[export lean_decl_get_sorry_dep]`).
#[lean_obj::lean_export("Lean.IR.getSorryDep", symbol = "lean_decl_get_sorry_dep")]
pub fn get_sorry_dep(env: LeanEnvironment, decl_name: Name) -> LOption<Name> {
    match find_env_decl_ref(&env, &decl_name) {
        Some(d) => match d.view() {
            DeclView::Fdecl { info, .. } => info.sorry_dep_q().clone(),
            _ => LOption::none(),
        },
        None => LOption::none(),
    }
}

/// `Lean.IR.getIRExtraConstNames` (private, `@[export lean_get_ir_extra_const_names]`): names
/// compiler extensions may look up a module index for.
#[lean_obj::lean_export("_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.getIRExtraConstNames", symbol = "lean_get_ir_extra_const_names", boxed, repr(x1 = u8))]
pub fn get_ir_extra_const_names(
    env: LeanEnvironment,
    level: OLeanLevel,
    include_decls: bool,
) -> LArray<Name> {
    let env = crate::env::environment::set_exporting(env, level == OLeanLevel::Exported);
    let entries = get_decls(env.clone());
    LArray::from_vec(
        entries
            .iter()
            .map(|d| decl_name_ref(d).clone())
            .filter(|n| {
                (include_decls || !crate::env::environment::contains(env.clone(), n.clone(), true))
                    && (level == OLeanLevel::Private
                        || crate::compiler_ir::compiler::lcnf::public_decls_ext::entries::is_decl_public(
                            env.clone(),
                            n,
                        )
                        || crate::compiler_ir::compiler::meta_attr::is_decl_meta(env.clone(), n))
            })
            .collect(),
    )
}

#[allow(dead_code)]
fn _unused(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}

crate::static_name! {
    LEAN_IR_DECL_MAP_EXT = "Lean.IR.declMapExt";
    ALL = "all";
}

/// `builtin_initialize declMapExt : SimplePersistentEnvExtension Decl DeclMap ←
/// registerSimplePersistentEnvExtension {…}`: its `initFn`, the defaults spelled out (`name :=
/// decl_name%`, `toArrayFn := fun es => es.toArray`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.initFn._@.Lean.Compiler.IR.CompilerM.3612076334._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::init::prelude::{Inhabited, InhabitedApi};
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let replay = replay_of_filter(
        Obj::boxed(0),
        Obj::boxed(0),
        decl_map_ext_lam_2().into_obj(),
        decl_map_ext_lam_4().into_obj(),
    );
    let descr = lean_types::compat::simple_persistent_env_ext_descr_mk::<Decl, Obj>(
        LEAN_IR_DECL_MAP_EXT.get().clone(),
        decl_map_ext_lam_4().into_obj(),
        decl_map_ext_lam_3().into_obj(),
        decl_map_ext_lam_1().into_obj(),
        LOption::some(decl_map_ext_lam_0().into_obj()),
        AsyncMode::sync(),
        LOption::some(replay.into_obj()),
        false,
    );
    let empty = PersistentHashMap::<Name, Decl>::empty().into_obj();
    crate::env::env_extension::register_simple_persistent_env_extension(
        &crate::compiler_ir::shared(Inhabited::mk(empty)),
        crate::compiler_ir::shared(crate::compiler_ir::recast(descr)),
    )
    .map(lean_obj::Value::into_obj)
}

/// `initFn`'s `addImportedFn := fun _ => {}`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.initFn._lam_3._@.Lean.Compiler.IR.CompilerM.3612076334._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_3(_imported: &Obj) -> Obj {
    PersistentHashMap::<Name, Decl>::empty().into_obj()
}

/// `initFn`'s `addEntryFn := fun s d => s.insert d.name d` (the replay's add too).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.initFn._lam_4._@.Lean.Compiler.IR.CompilerM.3612076334._hygCtx._hyg.2"
)]
pub fn init_fn_lam_4(s: Obj, d: Obj) -> Obj {
    let d = Decl::from_obj(d);
    let s = PersistentHashMap::<Name, Decl>::from_obj(s);
    let name = decl_name_ref(&d).clone();
    if s.contains(&name) {
        note_declared_again(&name);
    }
    s.insert(name, d).into_obj()
}

/// `initFn`'s `toArrayFn := fun es => es.toArray` (the field's default).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.initFn._lam_1._@.Lean.Compiler.IR.CompilerM.3612076334._hygCtx._hyg.2"
)]
pub fn init_fn_lam_1(es: Obj) -> Obj {
    let es = List::<Decl>::from_obj(es);
    LArray::from_iter(es.iter().map(|d| d.clone().into_obj())).into_obj()
}

/// `initFn`'s `replay?` filter `(!·.contains ·.name)`: whether the replayed declaration is new.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.initFn._lam_2._@.Lean.Compiler.IR.CompilerM.3612076334._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_2(s: &Obj, d: &Obj) -> u8 {
    let s = PersistentHashMap::<Name, Decl>::cast_ref(s);
    u8::from(!s.contains(decl_name_ref(Decl::cast_ref(d))))
}

/// `initFn`'s `exportEntriesFnEx?`: the declarations sorted by name (`sortDecls`), the same at
/// every level (`.uniform`); in a module, only `meta` declarations, public ones' boxed forms of
/// externs, other public declarations as opaque externs (exported ones under their export name),
/// and public non-function declarations as they are.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.initFn._lam_0._@.Lean.Compiler.IR.CompilerM.3612076334._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_0(env: Obj, _s: &Obj, entries: Obj) -> Obj {
    use lean_types::lean::compiler::extern_attr::{
        ExternAttrData, ExternAttrDataApi as _, ExternEntry, ExternEntryApi as _,
    };
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let env = LeanEnvironment::from_obj(env);
    let entries = List::<Decl>::from_obj(entries);
    let mut decls: Vec<Decl> = entries.iter().cloned().collect();
    // `sortDecls`: `qsort` by `Name.quickLt` of the names (distinct, so any sort agrees).
    decls.sort_by(|a, b| quick_cmp(decl_name_ref(a), decl_name_ref(b)));
    let is_module = crate::env::environment::header(&env).is_module();
    let kept: Vec<Decl> = if is_module {
        decls
            .into_iter()
            .filter_map(|d| {
                let name = decl_name_ref(&d).clone();
                if crate::compiler_ir::compiler::meta_attr::is_decl_meta(env.clone(), &name) {
                    return Some(d);
                }
                if !crate::compiler_ir::compiler::lcnf::public_decls_ext::entries::is_decl_public(
                    env.clone(),
                    &name,
                ) {
                    return None;
                }
                if is_boxed_name(&name)
                    && crate::compiler_ir::compiler::extern_attr::is_extern(
                        env.clone(),
                        get_prefix(&name),
                    )
                {
                    return Some(d);
                }
                match d.view() {
                    DeclView::Fdecl { f, xs, r#type, .. } => {
                        let export =
                            crate::compiler_ir::compiler::export_attr::get_export_name_for_q(
                                env.clone(),
                                f.clone(),
                            );
                        let entry = match export.get().map(|n| n.view()) {
                            Some(NameView::Str { str, .. }) => {
                                ExternEntry::standard(ALL.get().clone(), str.clone())
                            }
                            _ => ExternEntry::opaque(),
                        };
                        let ext = ExternAttrData::mk(List::cons(entry, List::nil()));
                        Some(Decl::r#extern(f.clone(), xs.clone(), r#type.clone(), ext))
                    }
                    _ => Some(d.clone()),
                }
            })
            .collect()
    } else {
        decls
    };
    let arr = LArray::from_iter(kept.into_iter().map(|d| d.into_obj()));
    // `OLeanEntries.uniform`
    OLeanEntries::<LArray<Obj>>::mk(arr.clone(), arr.clone(), arr).into_obj()
}

lean_obj::import! {
    pap fn replay_of_filter(alpha: Obj, sigma: Obj, p: Obj, f: Obj) -> Closure = "l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed" / 7;
    pap fn decl_map_ext_lam_0() -> Closure = "l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed" / 3;
    pap fn decl_map_ext_lam_1() -> Closure = "l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_" / 1;
    pap fn decl_map_ext_lam_2() -> Closure = "l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed" / 2;
    pap fn decl_map_ext_lam_3() -> Closure = "l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed" / 1;
    pap fn decl_map_ext_lam_4() -> Closure = "l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_" / 2;
}

/// `Name.getPrefix`.
fn get_prefix(n: &Name) -> Name {
    match n.view() {
        NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.clone(),
        _ => Name::anonymous(),
    }
}

/// `def tracePrefixOptionName := `trace.compiler.ir` (own constant, spec 002 FR16).
#[lean_obj::lean_export("Lean.IR.tracePrefixOptionName", module = "Lean.Compiler.IR.CompilerM")]
pub fn trace_prefix_option_name() -> Name {
    static N: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| crate::core::rt::names::name(&["trace", "compiler", "ir"]));
    N.get().clone()
}

/// `instance : ToFormat LogEntry := ⟨LogEntry.fmt⟩` (own constant, spec 002 FR16).
#[lean_obj::lean_export("Lean.IR.LogEntry.instToFormat", module = "Lean.Compiler.IR.CompilerM")]
pub fn log_entry_inst_to_format() -> Obj {
    static I: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| log_entry_fmt_pap().into_obj());
    I.get().clone()
}

lean_obj::import! {
    pap fn log_entry_fmt_pap() -> Closure = "l_Lean_IR_LogEntry_fmt" / 1;
}

/// `Lean.Compiler.LCNF.isBoxedName name` (`name matches .str _ "_boxed"`), which slean-compiler
/// ports above this crate.
fn is_boxed_name(name: &Name) -> bool {
    matches!(name.view(), NameView::Str { str, .. } if str.as_str() == "_boxed")
}
