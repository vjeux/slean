//! Port of Lean v4.37.0's `src/Lean/Linter/EnvLinter/Frontend.lean` (Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: which declarations an environment linter runs on.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat, Value};
use lean_types::Prod;
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::lean::const_map::ConstMapApi as _;
use lean_types::lean::data::declaration_range::DeclarationRanges;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::env_linter::basic::{NamedEnvLinter, NamedEnvLinterApi as _};
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::hash_map::HashMapExt;

/// `isLinterEnabledFor env linter decl`: the linter's snapshot entry for `decl`, `false` if none.
pub fn is_linter_enabled_for(env: LeanEnvironment, linter: &NamedEnvLinter, decl: Name) -> bool {
    crate::elab::linter::init::get_env_linter_snapshot_entry_q(env, decl, linter.opt_name())
        .get()
        .map(|b| b.get())
        .unwrap_or(false)
}

fn env(m: &mut CoreM<'_>) -> LeanEnvironment {
    m.with_state(|s| s.env().clone())
}

/// The declarations of the current module, in `map₂`'s fold order.
fn decls_in_curr_module(env: &LeanEnvironment) -> Vec<Name> {
    let consts = crate::env::environment::constants_up_to(env, slean_record::ConstPart::Exists);
    let map2 = PersistentHashMap::<Name, ConstantInfo>::from_obj(consts.map2().clone());
    map2.foldl(Vec::new(), |mut r, k, _| {
        r.push(k.clone());
        r
    })
}

/// `getDeclsInCurrModule`.
pub fn get_decls_in_curr_module(m: &mut CoreM<'_>) -> Vec<Name> {
    decls_in_curr_module(&env(m))
}

/// `getAllDecls`: the current module's declarations, then the imported ones in `map₁`'s order.
pub fn get_all_decls(m: &mut CoreM<'_>) -> Vec<Name> {
    let env = env(m);
    let init = decls_in_curr_module(&env);
<<<<<<< branch
    // `env.constants.map₁.foldl (init := ← getDeclsInCurrModule) (fun r k _ => r.push k)`.
    let consts = crate::env::environment::constants(env);
    slean_rt::containers::const_trie::fold(consts.map1().as_obj(), init, |mut r, k, _| {
||||||| base
    let consts = crate::env::environment::constants(env);
    consts.map1().fold(init, |mut r, k, _| {
=======
    let consts = crate::env::environment::constants_up_to(&env, slean_record::ConstPart::Exists);
    consts.map1().fold(init, |mut r, k, _| {
>>>>>>> main
        r.push(k.clone());
        r
    })
}

/// `getDeclsInPackage pkg`: the current module's declarations, then the imported ones from
/// modules under `pkg`.
pub fn get_decls_in_package(m: &mut CoreM<'_>, pkg: &Name) -> Vec<Name> {
    let env = env(m);
    let init = decls_in_curr_module(&env);
    let header = crate::env::environment::header(&env);
<<<<<<< branch
    let modules: Vec<bool> =
        lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
            .clone()
            .iter()
            .map(|n| crate::data::data::name::is_prefix_of(pkg, n))
            .collect();
    let consts = crate::env::environment::constants(env);
    // `env.constants.map₁.foldlEntriesM (init := decls) fun decls declName (_, modIdx) =>
    // if modules[modIdx]! then decls.push declName else decls`.
    slean_rt::containers::const_trie::fold_entries(
        consts.map1().as_obj(),
        init,
        |mut decls, k, _, mod_idx| {
            let inside = Nat::cast_ref(mod_idx)
                .to_u64()
                .and_then(|i| modules.get(i as usize).copied())
                .unwrap_or(false);
            if inside {
                decls.push(k.clone());
            }
            decls
        },
    )
||||||| base
    let modules: Vec<bool> = lean_types::compat::env_header_module_names(&header)
        .iter()
        .map(|n| crate::data::data::name::is_prefix_of(pkg, n))
        .collect();
    let c2m = crate::env::environment::const2_mod_idx(env.clone());
    let consts = crate::env::environment::constants(env);
    consts.map1().fold(init, |mut decls, k, _| {
        // `modules[env.const2ModIdx[declName]?.get!]!`.
        let idx = c2m.get(k).cloned().unwrap_or_else(|| Nat::small(0));
        let inside = idx
            .to_u64()
            .and_then(|i| modules.get(i as usize).copied())
            .unwrap_or(false);
        if inside {
            decls.push(k.clone());
        }
        decls
    })
=======
    let modules: Vec<bool> = lean_types::compat::env_header_module_names(&header)
        .iter()
        .map(|n| crate::data::data::name::is_prefix_of(pkg, n))
        .collect();
    let c2m = crate::env::environment::const2_mod_idx(env.clone());
    let consts = crate::env::environment::constants_up_to(&env, slean_record::ConstPart::Exists);
    consts.map1().fold(init, |mut decls, k, _| {
        // `modules[env.const2ModIdx[declName]?.get!]!`.
        let idx = c2m.get(k).cloned().unwrap_or_else(|| Nat::small(0));
        let inside = idx
            .to_u64()
            .and_then(|i| modules.get(i as usize).copied())
            .unwrap_or(false);
        if inside {
            decls.push(k.clone());
        }
        decls
    })
>>>>>>> main
}

// ---------------------------------------------------------------------------------------------
// The linters' runner and the formatting of their results (tactic-meta track).

type R<T> = Result<T, Exception>;
type HashMapOf<V> = lean_types::lean_std::data::hash_map::basic::HashMap<Name, V>;

fn msg(t: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
}

/// `m!"…"`: the pieces composed from the left.
fn cat(parts: Vec<MessageData>) -> MessageData {
    parts
        .into_iter()
        .reduce(MessageData::compose)
        .unwrap_or_else(|| msg(""))
}

/// `toMessageData n` for a `Nat`: its decimal text.
fn nat_msg(n: &Nat) -> MessageData {
    crate::data::vocab::message::message_of_format(Format::text(
        slean_init::core_data::init::data::repr::nat_repr_fast(n.clone()),
    ))
}

fn core_env(m: &CoreM<'_>) -> LeanEnvironment {
    crate::core::rt::core_m::CoreOps::env(m)
}

/// `liftIOCore`'s conversion of an `IO.Error` at the current ref.
fn io_exception(m: &CoreM<'_>, err: lean_types::init::system::io_error::Error) -> Exception {
    let s = slean_init::system::init::system::io_error::to_string(err);
    Exception::error(
        crate::core::rt::core_m::CoreOps::ref_(m),
        crate::data::vocab::message_format::string_to_message_data_port(s),
    )
}

/// `addMessageContextPartial msg` at `CoreM`: the environment and options, empty metavariable and
/// local contexts.
pub(crate) fn add_message_context_partial(m: &CoreM<'_>, msg: MessageData) -> MessageData {
    use lean_types::init::prelude::InhabitedApi as _;
    use lean_types::lean::message::{MessageDataContext, MessageDataContextApi as _};
    let mctx = crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
        .get()
        .default()
        .clone();
    let ctx = MessageDataContext::mk(
        core_env(m),
        mctx,
        crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        crate::core::rt::core_m::CoreOps::options(m).clone(),
    );
    MessageData::with_context(ctx, msg)
}

/// `findDeclarationRanges? declName` at `CoreM` (Lean/DeclarationRange.lean): the ranges of the
/// declaration (of the declaration an auxiliary recursor, `noConfusion` or recursor belongs to),
/// at the exported level then the server level, else the builtin ranges.
fn find_declaration_ranges_q(m: &CoreM<'_>, decl: &Name) -> Option<DeclarationRanges> {
    use lean_types::init::prelude::{NameApi as _, NameView};
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let env = core_env(m);
    let target = if crate::core::aux_recursor::is_aux_recursor(env.clone(), decl.clone())
        || crate::core::aux_recursor::is_no_confusion(env.clone(), decl.clone())
        || crate::env::monad_env::is_rec_core(env.clone(), decl.clone())
    {
        match decl.view() {
            NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.clone(),
            _ => Name::anonymous(),
        }
    } else {
        decl.clone()
    };
    let ext = crate::lean_globals::lean::declaration_range::DECL_RANGE_EXT.get();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let find = |level: u8| {
        let inh = lean_types::init::prelude::Inhabited::from_obj(lean_obj::Obj::boxed(0));
        // `MapDeclarationExtension.find?` borrows its instance since v4.37.

        crate::env::env_extension::map_find(
            inh,
            ext,
            env.clone(),
            target.clone(),
            &mode,
            lean_types::lean::environment::OLeanLevel::from_repr(level),
        )
        .get()
        .cloned()
    };
    // `declRangeExt.find? (level := .exported) <|> declRangeExt.find? (level := .server)`.
    if let Some(r) = find(0).or_else(|| find(1)) {
        return Some(r);
    }
    let builtin = lean_obj::monad::LeanRef::<
        lean_types::lean_std::data::tree_map::basic::TreeMap<Name, DeclarationRanges>,
    >::new(
        crate::lean_globals::lean::declaration_range::BUILTIN_DECL_RANGES
            .get()
            .clone(),
    )
    .expect("builtinDeclRanges is an IO.Ref")
    .get();
    use slean_rt::containers::tree_map::TreeMapExt as _;
    builtin
        .get(slean_rt::containers::name::quick_cmp, decl)
        .cloned()
}

/// `findModuleOf? declName` at `CoreM`: the module of a declaration that exists.
fn find_module_of_q(m: &mut CoreM<'_>, decl: &Name) -> R<Option<Name>> {
    let env = core_env(m);
    // `discard <| getConstInfo declName`.
    crate::core::rt::monad_env::get_const_info(m, decl.clone())?;
    Ok(crate::env::environment::get_module_idx_for_q(&env, decl)
        .get()
        .map(|i| {
            let names = crate::env::environment::all_imported_module_names(&env);
            let i = i.to_u64().unwrap_or(u64::MAX) as usize;
            names.get(i).cloned().unwrap_or_else(Name::anonymous)
        }))
}

/// `Array.qsort as lt` (Init/Data/Array/QSort/Basic.lean): Lean's quicksort, so that elements
/// `lt` does not order end up where compiled Lean puts them.
fn qsort<T>(v: &mut [T], lt: &mut impl FnMut(&T, &T) -> bool) {
    fn sort<T>(v: &mut [T], lt: &mut impl FnMut(&T, &T) -> bool, lo: usize, hi: usize) {
        if lo < hi {
            let mid = (lo + hi) / 2;
            if lt(&v[mid], &v[lo]) {
                v.swap(lo, mid);
            }
            if lt(&v[hi], &v[lo]) {
                v.swap(lo, hi);
            }
            if lt(&v[mid], &v[hi]) {
                v.swap(mid, hi);
            }
            let mut i = lo;
            for k in lo..hi {
                if lt(&v[k], &v[hi]) {
                    v.swap(i, k);
                    i += 1;
                }
            }
            v.swap(i, hi);
            if i >= hi {
                return;
            }
            sort(v, lt, lo, i);
            sort(v, lt, i + 1, hi);
        }
    }
    if !v.is_empty() {
        let hi = v.len() - 1;
        sort(v, lt, 0, hi);
    }
}

/// `results.toArray`: the entries in the map's fold order.
fn to_vec<V: lean_obj::Value>(results: &HashMapOf<V>) -> Vec<(Name, V)> {
    results.fold(Vec::new(), |mut v, k, x| {
        v.push((k.clone(), x.clone()));
        v
    })
}

/// `sortResults results`: the entries ordered by their declaration's line (0 without ranges).
pub fn sort_results<V: lean_obj::Value>(
    m: &mut CoreM<'_>,
    results: &HashMapOf<V>,
) -> Vec<(Name, V)> {
    use lean_types::lean::data::declaration_range::{
        DeclarationRangeApi as _, DeclarationRangesApi as _,
    };
    use lean_types::lean::data::position::PositionApi as _;
    let mut arr = to_vec(results);
    let mut key: std::collections::HashMap<String, u64> = std::collections::HashMap::new();
    let name_key = |n: &Name| {
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), false)
            .as_str()
            .to_string()
    };
    for (n, _) in &arr {
        if let Some(r) = find_declaration_ranges_q(m, n) {
            let line = r.range().pos().line().to_u64().unwrap_or(u64::MAX);
            key.insert(name_key(n), line);
        }
    }
    let get = |n: &Name| key.get(&name_key(n)).copied().unwrap_or(0);
    qsort(&mut arr, &mut |a: &(Name, V), b: &(Name, V)| {
        get(&a.0) < get(&b.0)
    });
    arr
}

/// `printWarning declName warning useErrorFormat filePath`: a `#check` command with the warning
/// in a comment, or a `file:line:col: error:` line.
pub fn print_warning(
    m: &mut CoreM<'_>,
    decl: &Name,
    warning: MessageData,
    use_error_format: bool,
    file_path: &FilePath,
) -> R<MessageData> {
    use lean_types::init::system::file_path::FilePathApi as _;
    use lean_types::lean::data::declaration_range::{
        DeclarationRangeApi as _, DeclarationRangesApi as _,
    };
    use lean_types::lean::data::position::PositionApi as _;
    if use_error_format {
        if let Some(range) = find_declaration_ranges_q(m, decl) {
            let pos = range.range().pos().clone();
            let e = crate::core::rt::monad_env::mk_const_with_level_params(m, decl)?;
            let fp = crate::data::vocab::message::message_of_format(Format::text(
                file_path.to_string().clone(),
            ));
            let col = pos.column().clone().add(&Nat::small(1));
            let text = cat(vec![
                fp,
                msg(":"),
                nat_msg(pos.line()),
                msg(":"),
                nat_msg(&col),
                msg(": error: "),
                crate::data::vocab::message_format::of_expr_port(e),
                msg(" "),
                warning,
            ]);
            return Ok(add_message_context_partial(m, text));
        }
    }
    let e = crate::core::rt::monad_env::mk_const_with_level_params(m, decl)?;
    let text = cat(vec![
        msg("#check "),
        crate::data::vocab::message_format::of_expr_port(e),
        msg(" /- "),
        warning,
        msg(" -/"),
    ]);
    Ok(add_message_context_partial(m, text))
}

/// `printWarnings results filePath useErrorFormat`: the warnings by line, one per line.
pub fn print_warnings(
    m: &mut CoreM<'_>,
    results: &HashMapOf<MessageData>,
    file_path: &FilePath,
    use_error_format: bool,
) -> R<MessageData> {
    let mut out = Vec::new();
    for (decl, warning) in sort_results(m, results) {
        out.push(print_warning(
            m,
            &decl,
            warning,
            use_error_format,
            file_path,
        )?);
    }
    Ok(crate::data::vocab::message::message_join_sep(
        lean_types::List::from_vec(out),
        crate::data::vocab::message::message_of_format(Format::line()),
    ))
}

/// `groupedByFilename results useErrorFormat`: the warnings grouped by module under `-- module`
/// comments, the modules in name order.
pub fn grouped_by_filename(
    m: &mut CoreM<'_>,
    results: &HashMapOf<MessageData>,
    use_error_format: bool,
) -> R<MessageData> {
    let sp = if use_error_format {
        crate::data::util::path::get_src_search_path().map_err(|e| io_exception(m, e))?
    } else {
        lean_types::List::nil()
    };
    let mut grouped: HashMapOf<Prod<FilePath, HashMapOf<MessageData>>> = HashMapOf::empty();
    for (decl, w) in to_vec(results) {
        let module = match find_module_of_q(m, &decl)? {
            Some(n) => n,
            None => crate::env::environment::main_module(&core_env(m)),
        };
        let entry = match grouped.get(&module).cloned() {
            Some(p) => Prod::new(p.fst().clone(), p.snd().clone().insert(decl, w)),
            None => {
                let fp = if use_error_format {
                    let found = crate::data::util::path::find_with_ext(
                        sp.clone(),
                        &LString::new("lean"),
                        module.clone(),
                    )
                    .map_err(|e| io_exception(m, e))?;
                    match found.get() {
                        Some(f) => f.clone(),
                        None => crate::data::util::path::mod_to_file_path(
                            &FilePath::mk(LString::new(".")),
                            module.clone(),
                            &LString::new("lean"),
                        ),
                    }
                } else {
                    FilePath::mk(LString::new(""))
                };
                Prod::new(fp, HashMapOf::<MessageData>::empty().insert(decl, w))
            }
        };
        grouped = grouped.insert(module, entry);
    }
    let mut arr = to_vec(&grouped);
    let s = |n: &Name| {
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
    };
    qsort(&mut arr, &mut |a: &(
        Name,
        Prod<FilePath, HashMapOf<MessageData>>,
    ),
                          b: &(
        Name,
        Prod<FilePath, HashMapOf<MessageData>>,
    )| {
        s(&a.0).as_str() < s(&b.0).as_str()
    });
    let mut out = Vec::new();
    for (module, p) in arr {
        let warnings = print_warnings(m, p.snd(), p.fst(), use_error_format)?;
        out.push(cat(vec![
            msg("-- "),
            crate::data::vocab::message::message_of_name(module),
            msg("\n"),
            warnings,
        ]));
    }
    Ok(crate::data::vocab::message::message_join_sep(
        lean_types::List::from_vec(out),
        crate::data::vocab::message::message_of_format(Format::append(
            Format::line(),
            Format::line(),
        )),
    ))
}

/// `formatLinterResults results decls groupByFilename whereDesc numLinters useErrorFormat`.
pub fn format_linter_results(
    m: &mut CoreM<'_>,
    results: &LArray<Prod<NamedEnvLinter, HashMapOf<MessageData>>>,
    decls: &LArray<Name>,
    group_by_filename: bool,
    where_desc: &LString,
    num_linters: &Nat,
    use_error_format: bool,
) -> R<MessageData> {
    use lean_types::lean::linter::env_linter::basic::EnvLinterApi as _;
    let mut formatted = Vec::new();
    for p in results.iter() {
        let (linter, res) = (p.fst(), p.snd());
        if res.is_empty() {
            continue;
        }
        let warnings = if group_by_filename || use_error_format {
            grouped_by_filename(m, res, use_error_format)?
        } else {
            print_warnings(m, res, &FilePath::mk(LString::new("")), false)?
        };
        formatted.push(cat(vec![
            msg("/- The `"),
            crate::data::vocab::message::message_of_name(linter.opt_name().clone()),
            msg("` linter reports:\n"),
            linter.to_env_linter().errors_found().clone(),
            msg(" -/\n"),
            warnings,
            msg("\n"),
        ]));
    }
    let s = crate::data::vocab::message::message_join_sep(
        lean_types::List::from_vec(formatted),
        crate::data::vocab::message::message_of_format(Format::line()),
    );
    let mut num_auto = 0u64;
    for d in decls.iter() {
        if crate::env::auto_decl::is_auto_decl_or_private_internal(m, d.clone())? {
            num_auto += 1;
        }
    }
    let failed: u64 = results.iter().map(|p| p.snd().size() as u64).sum();
    let n = |v: u64| nat_msg(&Nat::from_u64(v));
    Ok(cat(vec![
        msg("-- Found "),
        n(failed),
        msg(" error"),
        msg(if failed == 1 { "" } else { "s" }),
        msg(" in "),
        n((decls.len() as u64).saturating_sub(num_auto)),
        msg(" declarations (plus "),
        n(num_auto),
        msg(" automatically generated ones) "),
        msg(where_desc.as_str()),
        msg(" with "),
        nat_msg(num_linters),
        msg(" linters\n\n"),
        s,
    ]))
}

/// `getEnvLinter optName declName`: the linter value `declName` (checked to be an `EnvLinter`)
/// with its names.
pub fn get_env_linter(m: &mut CoreM<'_>, opt_name: &Name, decl: &Name) -> R<NamedEnvLinter> {
    use lean_types::init::prelude::{Except, ExceptView};
    let env = core_env(m);
    let opts = crate::core::rt::core_m::CoreOps::options(m).clone();
    let r: Except<LString, lean_types::lean::linter::env_linter::basic::EnvLinter> =
        Except::from_obj(crate::env::environment::eval_const_check(
            env,
            &opts,
            Name::str(
                Name::str(
                    Name::str(
                        Name::str(Name::anonymous(), LString::new("Lean")),
                        LString::new("Linter"),
                    ),
                    LString::new("EnvLinter"),
                ),
                LString::new("EnvLinter"),
            ),
            decl.clone(),
        ));
    match r.view() {
        ExceptView::Ok { a0 } => Ok(NamedEnvLinter::mk(
            a0.clone(),
            opt_name.clone(),
            decl.clone(),
        )),
        ExceptView::Error { a0 } => {
            // `ofExcept`: `throwError (toMessageData e)` at `CoreM`.
            let text = add_message_context_partial(
                m,
                crate::data::vocab::message_format::string_to_message_data_port(a0.clone()),
            );
            Err(Exception::error(
                crate::core::rt::core_m::CoreOps::ref_(m),
                text,
            ))
        }
        _ => unreachable!(),
    }
}

/// `getEnvLinters opts?`: the registered environment linters enabled by `opts?`, ordered by
/// option name.
pub fn get_env_linters(
    m: &mut CoreM<'_>,
    opts_q: Option<&lean_types::lean::linter::init::LinterOptions>,
) -> R<Vec<NamedEnvLinter>> {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let ext = crate::lean_globals::lean::linter::env_linter::basic::ENV_LINTER_EXT.get();
    let mode = lean_types::lean::environment::PersistentEnvExtension::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    >::cast_ref(ext)
    .to_env_extension()
    .async_mode()
    .clone();
    let inh = lean_types::init::prelude::Inhabited::from_obj(
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Name>::empty().into_obj(),
    );
    let state: lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Name> =
        ::lean_obj::retype(crate::env::env_extension::simple_get_state(
            inh,
            ext,
            core_env(m),
            &mode,
            Name::anonymous(),
        ));
    let entries: Vec<(Name, Name)> = state.foldl(Vec::new(), |mut v, k, d| {
        v.push((k.clone(), d.clone()));
        v
    });
    let mut result: Vec<NamedEnvLinter> = Vec::new();
    for (opt_name, decl) in entries {
        let enabled = match opts_q {
            Some(o) => crate::elab::linter::entries::is_linter_enabled_by_options(&opt_name, o),
            None => true,
        };
        if !enabled {
            continue;
        }
        let linter = get_env_linter(m, &opt_name, &decl)?;
        // `result.binInsert (·.optName.lt ·.optName) linter`.
        let lt = |a: &Name, b: &Name| crate::data::data::name::lt(a, b);
        match result.binary_search_by(|x| {
            if lt(x.opt_name(), linter.opt_name()) {
                std::cmp::Ordering::Less
            } else if lt(linter.opt_name(), x.opt_name()) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        }) {
            Ok(i) => result[i] = linter,
            Err(i) => result.insert(i, linter),
        }
    }
    Ok(result)
}

/// `lintCore decls linters`: each linter on each declaration it is enabled for, each run in its
/// own task (`Core.wrapAsync` over `MetaM.run'` with the command's meta context), the results
/// collected per linter in order; a failing run reports `LINTER FAILED:` with its exception.
pub fn lint_core(
    m: &mut CoreM<'_>,
    decls: &LArray<Name>,
    linters: &LArray<NamedEnvLinter>,
) -> R<Vec<Prod<NamedEnvLinter, HashMapOf<MessageData>>>> {
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::{Except, ExceptView, InhabitedApi as _};
    use lean_types::lean::linter::env_linter::basic::EnvLinterApi as _;
    type Out = Except<Exception, lean_types::Option<MessageData>>;
    let env = core_env(m);
    let mut tasks: Vec<(NamedEnvLinter, Vec<(Name, lean_types::Task<Out>)>)> = Vec::new();
    for linter in linters.iter() {
        let enabled: Vec<Name> = decls
            .iter()
            .filter(|d| is_linter_enabled_for(env.clone(), linter, (*d).clone()))
            .cloned()
            .collect();
        let mut ts = Vec::new();
        for decl in enabled {
            // `act : MetaM (Option MessageData) := linter.test decl`.
            let act = Closure::from_obj(linter.to_env_linter().test().clone())
                .apply1(decl.clone().into_obj());
            let act = lean_obj::Shared::new(act);
            // `fun _ => act |>.run' Elab.Command.mkMetaContext`.
            let thunk =
                Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(1, move |c, _| {
                    let ctx = crate::lean_globals::lean::elab::command::MK_META_CONTEXT
                        .get()
                        .clone();
                    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE
                        .get()
                        .default()
                        .clone();
                    crate::meta::basic_misc::exports::meta_m_run_prime(
                        c,
                        act.get().clone(),
                        ctx,
                        st,
                    )
                    .map_err(|e| e.into_obj())
                });
            let f = crate::env::core_m_ops::wrap_async(
                m,
                thunk.into_obj(),
                lean_types::Option::none(),
            )?;
            let eio = Closure::from_obj(f).apply1(lean_obj::Obj::boxed(0));
            // `EIO.asTask`: the action's exception becomes the task's `Except.error` (`toBaseIO`).
            let task = ::lean_obj::retype(slean_init::system::init::system::io::eio_as_task(
                eio.into_obj(),
                Nat::small(0),
            ));
            ts.push((decl, task));
        }
        tasks.push((linter.clone(), ts));
    }
    let mut result = Vec::new();
    for (linter, ts) in tasks {
        let mut msgs = HashMapOf::<MessageData>::empty();
        for (decl, t) in ts {
            let msg_q = match t.get().view() {
                ExceptView::Ok { a0 } => a0.get().cloned(),
                ExceptView::Error { a0 } => Some(cat(vec![
                    msg("LINTER FAILED:\n"),
                    crate::env::exception::to_message_data(a0.clone()),
                ])),
                _ => unreachable!(),
            };
            if let Some(w) = msg_q {
                msgs = msgs.insert(decl, w);
            }
        }
        result.push(Prod::new(linter, msgs));
    }
    Ok(result)
}

/// Port entries of `Lean.Linter.EnvLinter.Frontend`.
pub mod entries {
    use super::*;

    /// `getEnvLinters opts?`.
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.getEnvLinters", boxed, slot)]
    pub fn get_env_linters(
        m: &mut CoreM<'_>,
        opts_q: &lean_types::Option<lean_types::lean::linter::init::LinterOptions>,
    ) -> Result<LArray<NamedEnvLinter>, Exception> {
        super::get_env_linters(m, opts_q.get()).map(LArray::from_vec)
    }
    /// `lintCore decls linters`.
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.lintCore", boxed, slot)]
    pub fn lint_core(
        m: &mut CoreM<'_>,
        decls: &LArray<Name>,
        linters: LArray<NamedEnvLinter>,
    ) -> Result<LArray<Prod<NamedEnvLinter, super::HashMapOf<MessageData>>>, Exception> {
        super::lint_core(m, decls, &linters).map(LArray::from_vec)
    }
    /// `sortResults results` (its type argument erased).
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.sortResults", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn sort_results(
        m: &mut CoreM<'_>,
        results: &super::HashMapOf<lean_obj::Obj>,
    ) -> Result<LArray<Prod<Name, lean_obj::Obj>>, Exception> {
        Ok(LArray::from_vec(
            super::sort_results(m, results)
                .into_iter()
                .map(|(n, v)| Prod::new(n, v))
                .collect(),
        ))
    }
    /// `printWarning declName warning useErrorFormat filePath`.
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.printWarning", boxed)]
    pub fn print_warning(
        m: &mut CoreM<'_>,
        decl: Name,
        warning: MessageData,
        use_error_format: bool,
        file_path: FilePath,
    ) -> Result<MessageData, Exception> {
        super::print_warning(m, &decl, warning, use_error_format, &file_path)
    }
    /// `printWarnings results filePath useErrorFormat`.
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.printWarnings", boxed)]
    pub fn print_warnings(
        m: &mut CoreM<'_>,
        results: &super::HashMapOf<MessageData>,
        file_path: FilePath,
        use_error_format: bool,
    ) -> Result<MessageData, Exception> {
        super::print_warnings(m, results, &file_path, use_error_format)
    }
    /// `groupedByFilename results useErrorFormat`.
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.groupedByFilename", boxed)]
    pub fn grouped_by_filename(
        m: &mut CoreM<'_>,
        results: &super::HashMapOf<MessageData>,
        use_error_format: bool,
    ) -> Result<MessageData, Exception> {
        super::grouped_by_filename(m, results, use_error_format)
    }
    /// `formatLinterResults results decls groupByFilename whereDesc numLinters useErrorFormat`.
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.formatLinterResults", boxed, slot)]
    pub fn format_linter_results(
        m: &mut CoreM<'_>,
        results: LArray<Prod<NamedEnvLinter, super::HashMapOf<MessageData>>>,
        decls: &LArray<Name>,
        group_by_filename: bool,
        where_desc: LString,
        num_linters: Nat,
        use_error_format: bool,
    ) -> Result<MessageData, Exception> {
        super::format_linter_results(
            m,
            &results,
            decls,
            group_by_filename,
            &where_desc,
            &num_linters,
            use_error_format,
        )
    }
    /// `getEnvLinter optName declName` (Lean/Linter/EnvLinter/Basic.lean).
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.getEnvLinter", boxed)]
    pub fn get_env_linter(
        m: &mut CoreM<'_>,
        opt_name: Name,
        decl: Name,
    ) -> Result<NamedEnvLinter, Exception> {
        super::get_env_linter(m, &opt_name, &decl)
    }

    /// `isLinterEnabledFor`.
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.isLinterEnabledFor", boxed)]
    pub fn is_linter_enabled_for(
        env: LeanEnvironment,
        linter: &NamedEnvLinter,
        decl: Name,
    ) -> bool {
        super::is_linter_enabled_for(env, linter, decl)
    }
    /// `getDeclsInCurrModule`.
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.getDeclsInCurrModule", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_decls_in_curr_module(m: &mut CoreM<'_>) -> Result<LArray<Name>, Exception> {
        Ok(LArray::from_vec(super::get_decls_in_curr_module(m)))
    }

    /// `getAllDecls`.
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.getAllDecls", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_all_decls(m: &mut CoreM<'_>) -> Result<LArray<Name>, Exception> {
        Ok(LArray::from_vec(super::get_all_decls(m)))
    }
    /// `getDeclsInPackage`.
    #[lean_obj::lean_export("Lean.Linter.EnvLinter.getDeclsInPackage", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed, slot)]
    pub fn get_decls_in_package(m: &mut CoreM<'_>, pkg: &Name) -> Result<LArray<Name>, Exception> {
        Ok(LArray::from_vec(super::get_decls_in_package(m, pkg)))
    }
}

/// Startup code of `Lean.Linter.EnvLinter.Basic`.
pub mod basic_startup {
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Obj, Value};
    use lean_types::init::prelude::{Inhabited, Name};
    use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
    use lean_types::prelude::*;
    use slean_rt::containers::TreeMapExt as _;

    /// `NameMap Name` (`Std.TreeMap Name Name Name.quickCmp`).
    type NameMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Name>;
    /// [`NameMap`], for the attribute.
    pub(crate) type NameMapPub = NameMap;

    /// `addEntryFn := fun m (optName, declName) => m.insert optName declName`.
    fn add_entry(m: NameMap, e: &Obj) -> NameMap {
        let p = lean_types::Prod::<Name, Name>::cast_ref(e);
        m.insert(
            slean_rt::containers::name::quick_cmp,
            p.fst().clone(),
            p.snd().clone(),
        )
    }

    /// `builtin_initialize envLinterExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name)`:
    /// its `initFn` (every descriptor function a Rust closure).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.EnvLinter.Basic.0.Lean.Linter.EnvLinter.initFn._@.Lean.Linter.EnvLinter.Basic.487034324._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_env_linter_ext() -> Result<
        lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>,
        lean_types::init::system::io_error::Error,
    > {
        use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
        let add_entry_fn = Closure::from_fn(2, |mut args| {
            let e = args.pop().expect("two arguments");
            let m = NameMap::from_obj(args.pop().expect("two arguments"));
            add_entry(m, &e).into_obj()
        });
        // `addImportedFn := fun nss => nss.foldl (init := {}) fun m ns => ns.foldl (init := m) addEntryFn`
        let add_imported_fn = Closure::from_fn(1, |mut args| {
            let nss = LArray::<LArray<Obj>>::from_obj(args.pop().expect("one argument"));
            let mut m = NameMap::empty();
            for ns in nss.iter() {
                for e in ns.iter() {
                    m = add_entry(m, e);
                }
            }
            m.into_obj()
        });
        // `toArrayFn := fun es => es.toArray`
        let to_array_fn = Closure::from_fn(1, |mut args| {
            let es = lean_types::List::<Obj>::from_obj(args.pop().expect("one argument"));
            LArray::from_vec(es.iter().cloned().collect()).into_obj()
        });
        let name = ["Lean", "Linter", "EnvLinter", "envLinterExt"]
            .iter()
            .fold(Name::anonymous(), |p, s| {
                Name::str(p, lean_obj::LString::new(s))
            });
        let descr =
            lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
                name,
                add_entry_fn.into_obj(),
                add_imported_fn.into_obj(),
                to_array_fn.into_obj(),
                lean_types::Option::none(),
                AsyncMode::main_only(),
                lean_types::Option::none(),
                false,
            );
        // `Inhabited (NameMap Name)`: `{}`.
        crate::env::env_extension::register_simple_persistent_env_extension(
            &Inhabited::<Obj>::from_obj(NameMap::empty().into_obj()),
            descr,
        )
    }
}

/// The `builtin_env_linter` attribute (`builtin_initialize registerBuiltinAttribute { name :=
/// `builtin_env_linter, … }` in `Lean.Linter.EnvLinter.Basic`).
pub mod builtin_env_linter_attr {
    use lean_types::lean::environment::WriteLogApi as _;
    use slean_rt::containers::TreeMapExt as _;

    use crate::core::rt::trace::TraceM as _;
    use lean_obj::{LString, Obj, Value};
    use lean_types::List;
    use lean_types::init::prelude::{Name, Syntax};
    use lean_types::lean::attributes::AttributeKind;
    use lean_types::lean::exception::Exception;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use lean_types::monad::{CoreM, MetaM};
    use lean_types::prelude::*;

    type R<T> = Result<T, Exception>;

    fn s(t: &str) -> MessageData {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
    }

    fn cat(parts: Vec<MessageData>) -> MessageData {
        parts
            .into_iter()
            .reduce(MessageData::compose)
            .expect("a message")
    }

    use crate::core::rt::names::name;

    /// `throwError msg` at `CoreM` (its `AddErrorMessageContext`: the message in its context).
    pub(crate) fn throw_core<T>(c: &mut CoreM<'_>, msg: MessageData) -> R<T> {
        use lean_types::lean::core_m::ContextApi as _;
        let r = c.ctx().r#ref().clone();
        let msg = c.add_message_context(msg)?;
        Err(Exception::error(r, msg))
    }

    /// `MetaM.run' x` (the default context and state).
    pub(crate) fn run_meta<T>(c: &mut CoreM<'_>, f: impl FnOnce(&mut MetaM<'_>) -> R<T>) -> R<T> {
        use lean_obj::monad::MonadHandle as _;
        let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
            .get()
            .clone();
        let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
            .get()
            .clone();
        let (r, _) = lean_obj::monad::Layer::run(&ctx, st, c.reborrow(), |m2| {
            let mut m3 = m2.reborrow();
            f(&mut m3)
        });
        r
    }

    /// `ConstantInfo.type`.
    pub(crate) fn ci_type(
        info: &lean_types::lean::declaration::ConstantInfo,
    ) -> lean_types::lean::expr::Expr {
        use lean_types::lean::declaration::ConstantInfoView as V;
        let cv = match info.view() {
            V::AxiomInfo { val } => val.view().to_constant_val.clone(),
            V::DefnInfo { val } => val.view().to_constant_val.clone(),
            V::ThmInfo { val } => val.view().to_constant_val.clone(),
            V::OpaqueInfo { val } => val.view().to_constant_val.clone(),
            V::QuotInfo { val } => val.view().to_constant_val.clone(),
            V::InductInfo { val } => val.view().to_constant_val.clone(),
            V::CtorInfo { val } => val.view().to_constant_val.clone(),
            V::RecInfo { val } => val.view().to_constant_val.clone(),
        };
        cv.view().r#type.clone()
    }

    /// `Elab.addConstInfo stx n` at `CoreM`: a term-info leaf for `mkConstWithLevelParams n`,
    /// when info trees are enabled.
    pub(crate) fn add_const_info(c: &mut CoreM<'_>, stx: &Syntax, n: &Name) -> R<()> {
        use lean_types::lean::core_m::StateApi as _;
        use lean_types::lean::elab::info_tree::types::{
            ElabInfo, ElabInfoApi as _, Info, InfoApi as _, InfoStateApi as _, InfoTree,
            InfoTreeApi as _, TermInfo, TermInfoApi as _,
        };
        // `mkConstWithLevelParams n`: `getConstVal n` first (its unknown-constant error).
        let env = c.with_state(|st| st.env().clone());
        let Some(val) = crate::env::environment::find_const_val_q(env, n.clone(), false)
            .get()
            .cloned()
        else {
            return crate::core::rt::monad_env::throw_unknown_constant(c, n.clone());
        };
        use lean_types::lean::declaration::ConstantValApi as _;
        let levels: Vec<lean_types::lean::level::Level> = val
            .level_params()
            .iter()
            .map(|p| lean_types::lean::level::Level::param(p.clone()))
            .collect();
        let e = lean_types::lean::expr::Expr::r#const(n.clone(), List::from_vec(levels));
        if !c.with_state(|st| st.info_state().enabled()) {
            return Ok(());
        }
        let info = TermInfo::mk(
            ElabInfo::mk(Name::anonymous(), stx.clone()),
            crate::lean_globals::lean::local_context::EMPTY
                .get()
                .clone(),
            lean_types::Option::none(),
            e,
            false,
            false,
        );
        let tree = InfoTree::node(
            Info::of_term_info(info),
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        );
        c.state().update(|st: lean_types::lean::core_m::State| {
            let is = st.info_state().clone();
            let trees = slean_rt::containers::persistent_array::PersistentArrayExt::push(
                is.trees().clone(),
                tree,
            );
            st.with_info_state(is.with_trees(trees))
        });
        Ok(())
    }

    /// The attribute's `add decl stx kind`.
    fn add(c: &mut CoreM<'_>, decl: Name, stx: Syntax, kind: AttributeKind) -> R<()> {
        use lean_types::lean::core_m::StateApi as _;
        use lean_types::lean::environment::{
            EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
        };
        if kind != AttributeKind::Global {
            return throw_core(
                c,
                s("invalid attribute `builtin_env_linter`, must be global"),
            );
        }
        // `(attr| builtin_env_linter $id:ident)`
        let kind_name = name(&["Lean", "Linter", "EnvLinter", "builtin_env_linter"]);
        let opt_name = {
            if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &kind_name) {
                return throw_core(
                    c,
                    s("invalid `builtin_env_linter` syntax: expected an option name argument"),
                );
            }
            let id = slean_init::core_data::init::prelude::syntax_get_arg(
                &stx,
                &lean_obj::Nat::small(1),
            );
            if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                id.clone(),
                &name(&["ident"]),
            ) {
                return throw_core(
                    c,
                    s("invalid `builtin_env_linter` syntax: expected an option name argument"),
                );
            }
            slean_init::core_data::init::prelude::syntax_get_id(&id)
        };
        let env = c.with_state(|st| st.env().clone());
        if !crate::env::environment::contains(env.clone(), opt_name.clone(), true) {
            return throw_core(
                c,
                cat(vec![
                    s("invalid attribute `builtin_env_linter`, no constant named `"),
                    crate::data::vocab::message::message_of_name(opt_name.clone()),
                    s("`; did you forget `register_builtin_option "),
                    crate::data::vocab::message::message_of_name(opt_name.clone()),
                    s(" : Bool := ...`?"),
                ]),
            );
        }
        let ext_obj = crate::lean_globals::lean::linter::env_linter::basic::ENV_LINTER_EXT
            .get()
            .clone();
        let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(ext_obj);
        // `(envLinterExt.getState env).find? optName`
        let mode = ext.to_env_extension().async_mode().clone();
        let inh = lean_types::init::prelude::Inhabited::from_obj(
            super::basic_startup::NameMapPub::empty().into_obj(),
        );
        let map: super::basic_startup::NameMapPub =
            ::lean_obj::retype(crate::env::env_extension::simple_get_state(
                inh,
                ext.as_obj(),
                env.clone(),
                &mode,
                Name::anonymous(),
            ));
        if let Some(decl_name) = map
            .get(slean_rt::containers::name::quick_cmp, &opt_name)
            .cloned()
        {
            add_const_info(c, &stx, &decl_name)?;
            return throw_core(
                c,
                cat(vec![
                    s("invalid attribute `builtin_env_linter`, linter `"),
                    crate::data::vocab::message::message_of_name(opt_name.clone()),
                    s("` has already been declared"),
                ]),
            );
        }
        let is_public = !crate::core::private_name::is_private_name(&decl);
        let is_meta =
            crate::compiler_ir::compiler::meta_attr::is_marked_meta(env.clone(), decl.clone());
        if !(is_public && is_meta) {
            return throw_core(
                c,
                cat(vec![
                    s("invalid attribute `builtin_env_linter`, declaration `"),
                    crate::data::vocab::message_format::of_const_name_port(decl.clone(), false),
                    s("` must be marked as `public` and `meta`"),
                    s(if is_public {
                        " but is only marked `public`"
                    } else {
                        ""
                    }),
                    s(if is_meta {
                        " but is only marked `meta`"
                    } else {
                        ""
                    }),
                ]),
            );
        }
        let ci = crate::core::rt::monad_env::get_const_info(c, decl.clone())?;
        let ty = ci_type(&ci);
        let env_linter = lean_types::lean::expr::Expr::r#const(
            name(&["Lean", "Linter", "EnvLinter", "EnvLinter"]),
            List::nil(),
        );
        let ty2 = ty.clone();
        let ok = run_meta(c, |m| {
            use crate::meta::basic::MetaOps as _;
            m.is_def_eq(ty2, env_linter)
        })?;
        if !ok {
            return throw_core(
                c,
                cat(vec![
                    s("`"),
                    crate::data::vocab::message_format::of_const_name_port(decl.clone(), false),
                    s("` must have type `"),
                    crate::data::vocab::message_format::of_const_name_port(
                        name(&["Lean", "Linter", "EnvLinter", "EnvLinter"]),
                        false,
                    ),
                    s("`, got `"),
                    crate::data::vocab::message_format::of_expr_port(ty),
                    s("`"),
                ]),
            );
        }
        // `modifyEnv fun env => envLinterExt.addEntry env (optName, decl)`
        let entry = lean_types::Prod::<Name, Name>::new(opt_name, decl).into_obj();
        use crate::core::rt::core_m::CoreOps as _;
        c.modify_env(|env| {
            crate::env::environment::add_entry(
                ext,
                env,
                entry,
                &mode,
                Name::anonymous(),
                lean_types::lean::environment::WriteLog::missing(),
            )
        });
        Ok(())
    }

    /// The attribute's `initFn`.
    /// The attribute's `add` (`_lam_1`; eight hoisted values first: the anonymous name, the
    /// strings `Lean`, `Linter`, `EnvLinter`, 0, two empty `NameMap`s, `builtin_env_linter`).
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Linter.EnvLinter.Basic.0.Lean.Linter.EnvLinter.initFn._lam_1._@.Lean.Linter.EnvLinter.Basic.3183030336._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn builtin_env_linter_attr_add(
        c: &mut CoreM<'_>,
        _x0: Obj,
        _x1: Obj,
        _x2: Obj,
        _x3: Obj,
        _x4: Obj,
        _x5: Obj,
        _x6: Obj,
        _x7: Obj,
        decl: Obj,
        stx: Obj,
        kind: u8,
    ) -> Result<Obj, lean_types::lean::exception::Exception> {
        add(
            c,
            Name::from_obj(decl),
            Syntax::from_obj(stx),
            AttributeKind::from_repr(kind),
        )
        .map(|()| Obj::boxed(0))
    }

    /// The attribute's `erase` (`_lam_2`; the attribute's name captured): the default.
    #[lean_obj::lean_export(
        "_private.Lean.Linter.EnvLinter.Basic.0.Lean.Linter.EnvLinter.initFn._lam_2._@.Lean.Linter.EnvLinter.Basic.3183030336._hygCtx._hyg.2",
        via = "Lean.Core.CoreM",
        boxed
    )]
    pub fn builtin_env_linter_attr_erase(
        c: &mut CoreM<'_>,
        attr: Obj,
        _decl: &Obj,
    ) -> Result<Obj, lean_types::lean::exception::Exception> {
        crate::meta::startup::attr_cannot_be_erased(c, &attr)
    }

    /// The attribute's `initFn`: `add`/`erase` are paps of the initFn lambdas' exported entries
    /// with the compiled closed term's values (spec 002 FR26).
    #[lean_obj::lean_export(
        "_private.Lean.Linter.EnvLinter.Basic.0.Lean.Linter.EnvLinter.initFn._@.Lean.Linter.EnvLinter.Basic.3183030336._hygCtx._hyg.2",
        io,
        boxed,
        types(ret = "()")
    )]
    pub fn init_fn_builtin_env_linter_attr()
    -> Result<Obj, lean_types::init::system::io_error::Error> {
        let attr_name = name(&["builtin_env_linter"]);
        let r#ref = crate::core::rt::names::hygienic_private_name(
            &["Lean", "Linter", "EnvLinter", "Basic"],
            &["Lean", "Linter", "EnvLinter", "initFn"],
            3183030336,
            2,
        );
        let str_ = |s: &str| {
            lean_obj::Shared::new(LString::new(s))
                .into_inner()
                .into_obj()
        };
        crate::meta::startup::register_builtin_attribute(
            r#ref,
            attr_name.clone(),
            "Use this declaration as a linting test in `lake builtin-lint`",
            lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
            builtin_env_linter_attr_add_pap(
                Obj::boxed(0),
                str_("Lean"),
                str_("Linter"),
                str_("EnvLinter"),
                Obj::boxed(0),
                Obj::boxed(1),
                Obj::boxed(1),
                str_("builtin_env_linter"),
            ),
            builtin_env_linter_attr_erase_pap(
                lean_obj::Shared::new(attr_name).into_inner().into_obj(),
            ),
        )
    }

    lean_obj::import! {
        pap fn builtin_env_linter_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj, x2: lean_obj::Obj, x3: lean_obj::Obj, x4: lean_obj::Obj, x5: lean_obj::Obj, x6: lean_obj::Obj, x7: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_EnvLinter_Basic_0__Lean_Linter_EnvLinter_initFn___lam__1_00___x40_Lean_Linter_EnvLinter_Basic_3183030336____hygCtx___hyg_2____boxed" / 14;
        pap fn builtin_env_linter_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_EnvLinter_Basic_0__Lean_Linter_EnvLinter_initFn___lam__2_00___x40_Lean_Linter_EnvLinter_Basic_3183030336____hygCtx___hyg_2____boxed" / 5;
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Linter.EnvLinter.builtin_env_linter", module = "Lean.Linter.EnvLinter.Basic")] pub c_l_lean_linter_envlinter_builtin_env_linter "Lean.Linter.EnvLinter.builtin_env_linter" = {
        let v913_x_1 = s("ident");
        let v914_x_1 = f_l_lean_name_mkstr1(v913_x_1.clone());
        let v915_x_1 = ctor(0, [v914_x_1.clone()], 0).finish();
        let v911_x_1 = 0u8;
        let v911_x_2 = s("builtin_env_linter ");
        let v915_x_2 = ctor(6, [v911_x_2.clone()], 1).u8(0, v911_x_1).finish();
        let v909_x_1 = s("andthen");
        let v915_x_3 = f_l_lean_name_mkstr1(v909_x_1.clone());
        let v907_x_1 = ctor(2, [v915_x_3.clone(), v915_x_2.clone(), v915_x_1.clone()], 0).finish();
        let v907_x_2 = nat(1022);
        let v906_x_1 = s("builtin_env_linter");
        let v906_x_2 = s("EnvLinter");
        let v906_x_3 = s("Linter");
        let v906_x_4 = s("Lean");
        let v907_x_3 = f_l_lean_name_mkstr4(v906_x_4.clone(), v906_x_3.clone(), v906_x_2.clone(), v906_x_1.clone());
        ctor(3, [v907_x_3.clone(), v907_x_2.clone(), v907_x_1.clone()], 0).finish()
    } }
}
