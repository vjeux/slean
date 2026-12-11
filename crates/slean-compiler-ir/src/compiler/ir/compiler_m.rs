//! Port of `Lean.Compiler.IR.CompilerM` (`src/Lean/Compiler/IR/CompilerM.lean`): the IR
//! compiler's log and traces, and the declarations of `declMapExt` (the interpreter's lookups,
//! `@[export lean_ir_find_env_decl]` and friends, and the `.ir` file's entries). The extension's
//! registration (and the closures it stores) and the monad-generic `logMessage`/`logMessageIf`
//! stay Lean's.

use crate::compiler::ir::basic::decl_name_ref;
use crate::compiler::ir::format::{format_decl_ref, pretty};
use lean_calls::lean::compiler::init_attr::REGULAR_INIT_ATTR;
use lean_calls::lean::compiler::ir::compiler_m::{DECL_MAP_EXT, TRACE_PREFIX_OPTION_NAME};
use lean_calls::lean::compiler::mod_pkg_ext::MOD_PKG_EXT;
use lean_containers::PersistentHashMapExt;
use lean_containers::name::quick_cmp;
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
    PersistentEnvExtension, PersistentEnvExtensionApi, WriteLog, WriteLogApi,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};
use slean_core::rt::core_m::CoreOps;

type Ext = PersistentEnvExtension<Obj, Obj, Obj>;
type Res<T> = Result<T, Exception>;

/// `declMapExt` as a persistent extension.
fn decl_map_ext() -> &'static Ext {
    Ext::cast_ref(DECL_MAP_EXT.get())
}

fn async_mode(ext: &Ext) -> lean_types::lean::environment::AsyncMode {
    ext.to_env_extension().async_mode().clone()
}

/// `Lean.IR.LogEntry.fmt`.
pub fn log_entry_fmt_ref(e: &LogEntry) -> Format {
    match e.view() {
        LogEntryView::Step { cls, decls } => {
            let head = lean_calls::init::data::format::basic::bracket(
                LString::new("["),
                Format::text(lean_calls::init::data::to_string::name::to_string(
                    cls.clone(),
                    true,
                )),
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
pub fn log_entry_fmt(e: LogEntry) -> Format {
    log_entry_fmt_ref(&e)
}

/// `Lean.IR.Log.format`: the entries, each on a new line.
pub fn log_format(log: &LArray<LogEntry>) -> Format {
    log.iter().fold(Format::nil(), |fmt, entry| {
        Format::append(
            Format::append(fmt, Format::line()),
            log_entry_fmt_ref(entry),
        )
    })
}

/// `Lean.IR.Log.toString`.
pub fn log_to_string(log: &LArray<LogEntry>) -> LString {
    pretty(log_format(log))
}

slean_core::static_name! {
    COMPILER_IR = "Compiler.IR";
}

/// `Lean.IR.log`: `addTrace `Compiler.IR m!"{entry}"`.
pub fn log(m: &mut CoreM<'_>, entry: LogEntry) -> Res<Obj> {
    let msg = slean_core::rt::message::of_format(log_entry_fmt_ref(&entry));
    slean_core::rt::trace::add_trace(m, COMPILER_IR.get(), msg)?;
    Ok(Obj::boxed(0))
}

/// `Lean.IR.isLogEnabledFor` (private): the option `optName` if it is set to a `Bool`, else
/// `trace.compiler.ir`.
pub fn is_log_enabled_for(opts: &Options, opt_name: &Name) -> bool {
    match slean_core::rt::imports::options_find(opts, opt_name).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => v,
            _ => slean_core::rt::imports::options_get_bool(
                opts,
                TRACE_PREFIX_OPTION_NAME.get(),
                false,
            ),
        },
        None => {
            slean_core::rt::imports::options_get_bool(opts, TRACE_PREFIX_OPTION_NAME.get(), false)
        }
    }
}

/// `Lean.IR.logDeclsAux` (private).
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
pub fn log_decls(m: &mut CoreM<'_>, cls: Name, decls: LArray<Decl>) -> Res<Obj> {
    let opt =
        lean_calls::init::prelude::name_append(TRACE_PREFIX_OPTION_NAME.get().clone(), cls.clone());
    log_decls_aux(m, &opt, cls, decls)
}

/// `Lean.IR.declLt` (private): by `Name.quickLt` of the names.
pub fn decl_lt(a: &Decl, b: &Decl) -> bool {
    quick_cmp(decl_name_ref(a), decl_name_ref(b)).is_lt()
}

/// `Lean.IR.sortDecls` (private): `decls.qsort declLt`.
pub fn sort_decls(decls: LArray<Decl>) -> LArray<Decl> {
    let mut v: Vec<Decl> = decls.iter().cloned().collect();
    crate::qsort(&mut v, &decl_lt);
    LArray::from_vec(v)
}

/// `Lean.IR.findAtSorted?` (private): binary search by name in decls sorted by `declLt`.
pub fn find_at_sorted_q_ref<'a>(decls: &'a LArray<Decl>, decl_name: &Name) -> Option<&'a Decl> {
    crate::bin_search_by(decls, decl_name, decl_name_ref, |a, b| {
        quick_cmp(a, b).is_lt()
    })
}

/// `Lean.IR.findAtSorted?` (private).
pub fn find_at_sorted_q(decls: &LArray<Decl>, decl_name: Name) -> LOption<Decl> {
    LOption::from_option(find_at_sorted_q_ref(decls, &decl_name).cloned())
}

fn module_ir_entries(env: &LeanEnvironment, mod_idx: &Nat) -> LArray<Decl> {
    LArray::<Decl>::from_obj(
        slean_env::environment::get_module_ir_entries(
            crate::unused_inhabited(),
            decl_map_ext(),
            env,
            mod_idx,
        )
        .into_obj(),
    )
}

fn module_entries(env: &LeanEnvironment, mod_idx: &Nat) -> LArray<Decl> {
    LArray::<Decl>::from_obj(
        slean_env::environment::get_module_entries(
            crate::unused_inhabited(),
            decl_map_ext(),
            env,
            mod_idx,
            OLeanLevel::Exported,
        )
        .into_obj(),
    )
}

/// `declMapExt.getState env` (the `DeclMap` of the simple extension).
fn decl_map(env: LeanEnvironment) -> PersistentHashMap<Name, Decl> {
    let ext = DECL_MAP_EXT.get();
    let s = slean_env::env_extension::simple_get_state(
        crate::unused_inhabited(),
        ext,
        env,
        &async_mode(decl_map_ext()),
        Name::anonymous(),
    );
    PersistentHashMap::from_obj(s)
}

/// `Lean.IR.exportIREntries` (private, `@[export lean_ir_export_entries]`): the `.ir` file's
/// entries: every IR declaration (sorted), every `[init]` declaration and the module's package.
pub fn export_ir_entries(env: LeanEnvironment) -> LArray<Prod<Name, LArray<Obj>>> {
    let dext = decl_map_ext();
    let entries = slean_env::env_extension::simple_get_entries(
        crate::unused_inhabited(),
        DECL_MAP_EXT.get(),
        env.clone(),
        &async_mode(dext),
    );
    let ir_decls: LArray<Decl> =
        LArray::from_vec(entries.iter().map(|d| Decl::cast_ref(d).clone()).collect());
    let ir_entries = sort_decls(ir_decls);
    let private_entries = |ext: &Ext| -> LArray<Obj> {
        let state = slean_env::environment::persistent_get_state(
            crate::unused_inhabited(),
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
    let init_ext = Ext::cast_ref(REGULAR_INIT_ATTR.get().ext().as_obj());
    let init_decls = private_entries(init_ext);
    let mod_ext = Ext::cast_ref(MOD_PKG_EXT.get());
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
    if let Some(mod_idx) = slean_env::environment::get_module_idx_for_q(env, decl_name).get() {
        let ir = module_ir_entries(env, mod_idx);
        if let Some(d) = find_at_sorted_q_ref(&ir, decl_name) {
            return Some(d.clone());
        }
        let es = module_entries(env, mod_idx);
        if let Some(d) = find_at_sorted_q_ref(&es, decl_name) {
            return Some(d.clone());
        }
    }
    let dext = decl_map_ext();
    let s = slean_env::environment::persistent_get_state(
        crate::unused_inhabited(),
        dext,
        env.clone(),
        &async_mode(dext),
        Name::anonymous(),
        false,
    );
    let s = Prod::<List<Decl>, PersistentHashMap<Name, Decl>>::cast_ref(&s);
    s.snd().find(decl_name).cloned()
}

/// `Lean.IR.findEnvDecl`.
pub fn find_env_decl(env: LeanEnvironment, decl_name: Name) -> LOption<Decl> {
    LOption::from_option(find_env_decl_ref(&env, &decl_name))
}

/// `Lean.IR.findInterpDecl` (private, `@[export lean_ir_find_env_decl]`): the interpreter's
/// lookup (the server's extra IR first, then the `meta` closure's).
pub fn find_interp_decl(env: LeanEnvironment, decl_name: Name) -> LOption<Decl> {
    LOption::from_option(
        match slean_env::environment::get_module_idx_for_q(&env, &decl_name).get() {
            Some(mod_idx) => {
                let ir = module_ir_entries(&env, mod_idx);
                match find_at_sorted_q_ref(&ir, &decl_name) {
                    Some(d) => Some(d.clone()),
                    None => {
                        find_at_sorted_q_ref(&module_entries(&env, mod_idx), &decl_name).cloned()
                    }
                }
            }
            None => decl_map(env).find(&decl_name).cloned(),
        },
    )
}

/// `Lean.IR.findInterpDeclBoxed` (private, `@[export lean_ir_find_env_decl_boxed]`):
/// `findInterpDecl env (declName ++ `_boxed)`, with the module index of the base name.
pub fn find_interp_decl_boxed(env: LeanEnvironment, decl_name: Name) -> LOption<Decl> {
    let boxed = Name::str(decl_name.clone(), LString::new("_boxed"));
    LOption::from_option(
        match slean_env::environment::get_module_idx_for_q(&env, &decl_name).get() {
            Some(mod_idx) => {
                let ir = module_ir_entries(&env, mod_idx);
                match find_at_sorted_q_ref(&ir, &boxed) {
                    Some(d) => Some(d.clone()),
                    None => find_at_sorted_q_ref(&module_entries(&env, mod_idx), &boxed).cloned(),
                }
            }
            None => decl_map(env).find(&boxed).cloned(),
        },
    )
}

/// `Lean.IR.hasCompileError` (private, `@[export lean_has_compile_error]`).
pub fn has_compile_error(env: LeanEnvironment, const_name: Name) -> bool {
    match slean_env::environment::get_module_idx_for_q(&env, &const_name).get() {
        Some(_) => false,
        None => !decl_map(env).contains(&const_name),
    }
}

/// `Lean.IR.findDecl`.
pub fn find_decl(m: &mut CoreM<'_>, n: Name) -> Res<LOption<Decl>> {
    Ok(LOption::from_option(
        m.with_env_ref(|env| find_env_decl_ref(env, &n)),
    ))
}

/// `Lean.IR.containsDecl`.
pub fn contains_decl(m: &mut CoreM<'_>, n: Name) -> Res<bool> {
    Ok(m.with_env_ref(|env| find_env_decl_ref(env, &n)).is_some())
}

/// `throwError s!"unknown declaration `{n}`"`.
fn unknown_declaration<T>(m: &mut CoreM<'_>, n: &Name) -> Res<T> {
    let msg = format!(
        "unknown declaration `{}`",
        crate::compiler::old::name_to_string(n)
    );
    crate::throw_error(m, slean_core::rt::message::of_str(&msg))
}

/// `Lean.IR.getDecl`.
pub fn get_decl(m: &mut CoreM<'_>, n: Name) -> Res<Decl> {
    match m.with_env_ref(|env| find_env_decl_ref(env, &n)) {
        Some(d) => Ok(d),
        None => unknown_declaration(m, &n),
    }
}

/// `Lean.IR.findLocalDecl`.
pub fn find_local_decl(m: &mut CoreM<'_>, n: &Name) -> Res<LOption<Decl>> {
    Ok(LOption::from_option(decl_map(m.env()).find(n).cloned()))
}

/// `Lean.IR.getDecls`: the IR declarations, in reverse declaration order.
pub fn get_decls(env: LeanEnvironment) -> List<Decl> {
    let entries = slean_env::env_extension::simple_get_entries(
        crate::unused_inhabited(),
        DECL_MAP_EXT.get(),
        env,
        &async_mode(decl_map_ext()),
    );
    List::from_obj(entries.into_obj())
}

/// `declMapExt.addEntry env decl`.
pub(crate) fn add_decl_to_env(env: LeanEnvironment, decl: Decl) -> LeanEnvironment {
    let dext = decl_map_ext();
    slean_env::environment::add_entry(
        dext.clone(),
        env,
        decl.into_obj(),
        &async_mode(dext),
        Name::anonymous(),
        WriteLog::missing(),
    )
}

/// `Lean.IR.addDecl`.
pub fn add_decl(m: &mut CoreM<'_>, decl: Decl) -> Res<Obj> {
    m.modify_env(|env| add_decl_to_env(env, decl));
    Ok(Obj::boxed(0))
}

/// `Lean.IR.addDecls`.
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
pub fn find_env_decl_prime(env: LeanEnvironment, n: Name, decls: &LArray<Decl>) -> LOption<Decl> {
    LOption::from_option(find_env_decl_prime_ref(&env, &n, decls))
}

/// `Lean.IR.findDecl'`.
pub fn find_decl_prime(m: &mut CoreM<'_>, n: Name, decls: &LArray<Decl>) -> Res<LOption<Decl>> {
    Ok(LOption::from_option(m.with_env_ref(|env| {
        find_env_decl_prime_ref(env, &n, decls)
    })))
}

/// `Lean.IR.containsDecl'`.
pub fn contains_decl_prime(m: &mut CoreM<'_>, n: Name, decls: &LArray<Decl>) -> Res<bool> {
    if decls.iter().any(|d| decl_name_ref(d) == &n) {
        Ok(true)
    } else {
        contains_decl(m, n)
    }
}

/// `Lean.IR.getDecl'`.
pub fn get_decl_prime(m: &mut CoreM<'_>, n: Name, decls: &LArray<Decl>) -> Res<Decl> {
    match m.with_env_ref(|env| find_env_decl_prime_ref(env, &n, decls)) {
        Some(d) => Ok(d),
        None => unknown_declaration(m, &n),
    }
}

/// `Lean.IR.getSorryDep` (`@[export lean_decl_get_sorry_dep]`).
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
pub fn get_ir_extra_const_names(
    env: LeanEnvironment,
    level: OLeanLevel,
    include_decls: bool,
) -> LArray<Name> {
    let env = slean_env::environment::set_exporting(env, level == OLeanLevel::Exported);
    let entries = get_decls(env.clone());
    LArray::from_vec(
        entries
            .iter()
            .map(|d| decl_name_ref(d).clone())
            .filter(|n| {
                (include_decls || !slean_env::environment::contains(env.clone(), n.clone(), true))
                    && (level == OLeanLevel::Private
                        || lean_calls::lean::compiler::lcnf::public_decls_ext::is_decl_public(
                            env.clone(),
                            n,
                        )
                        || crate::compiler::meta_attr::is_decl_meta(env.clone(), n))
            })
            .collect(),
    )
}

#[allow(dead_code)]
fn _unused(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}
