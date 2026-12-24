//! spec 015 FR92 (DIFFERENCES.md): two functions of one name, one that is declared and one that Lean's compiler made.
//!
//! The compiler names a function that it makes for another one after that (`g._boxed` and `g._redArg`, for `g`), and
//! nothing keeps a file from declaring a function of such a name. In the code the two are one name: neither the types nor
//! the terms tell which is meant. So no second function of a name is compiled ([`declared_after`], [`made_after`]), and
//! code that names one of two that are imported is refused ([`imported`]): a module can have been compiled with both.

use crate::compiler_ir::compiler::ir::compiler_m::{Which, count_functions, find_files_decl};
use crate::env::environment as env_of;
use lean_types::OptionApi as _;
use lean_types::init::prelude::{Name, NameApi as _, NameView};
use lean_types::lean::environment::{
    EnvironmentHeaderApi as _, LeanEnvironment, ModuleDataApi as _,
};
use slean_base::compilers_names::{Two, may_be_made};

/// The parts of the name `n`, the root first: the text of each (`None` for a number), and the name up to it.
fn parts(n: &Name) -> Vec<(Option<&str>, &Name)> {
    let mut parts = Vec::new();
    let mut at = n;
    loop {
        at = match at.view() {
            NameView::Str { pre, str } => {
                parts.push((Some(str.as_str()), at));
                pre
            }
            NameView::Num { pre, .. } => {
                parts.push((None, at));
                pre
            }
            NameView::Anonymous => break,
        };
    }
    parts.reverse();
    parts
}

/// The function that the compiler makes a function of the name `n` for, if it makes one of such a name
/// ([`slean_base::compilers_names::made_for`]).
pub fn made_for(n: &Name) -> Option<Name> {
    let last = match n.view() {
        NameView::Str { str, .. } => Some(str.as_str()),
        _ => None,
    };
    if !may_be_made(last) {
        return None;
    }
    let parts = parts(n);
    let texts: Vec<Option<&str>> = parts.iter().map(|(text, _)| *text).collect();
    let of = slean_base::compilers_names::made_for(&texts)?;
    let add = |f, i: usize| match parts[i].1.view() {
        NameView::Str { str, .. } => Name::str(f, str.clone()),
        NameView::Num { i, .. } => Name::num(f, i.clone()),
        NameView::Anonymous => f,
    };
    Some(of.into_iter().fold(Name::anonymous(), add))
}

/// Whether the compiler gives the name `n` in its first phase, whose code it keeps too
/// ([`slean_base::compilers_names::is_made_first`]).
pub fn is_made_first(n: &Name) -> bool {
    let texts: Vec<Option<&str>> = parts(n).iter().map(|(text, _)| *text).collect();
    slean_base::compilers_names::is_made_first(&texts)
}

/// The name `n` as the program has it.
fn shown(n: &Name) -> String {
    let n = crate::core::private_name::private_to_user_name(n.clone());
    crate::compiler_ir::compiler::old::name_to_string(&n)
}

/// The places of the modules that `env` imports which have the name `n`, a constant's or one of their code.
pub(crate) fn places(env: &LeanEnvironment, n: &Name) -> Vec<usize> {
    let first = env_of::get_module_idx_for_q(env, n);
    let Some(first) = first.get().and_then(|i| i.to_u64()) else {
        return Vec::new();
    };
    let taken = env_of::names_taken(env);
    let name = match taken.is_empty() {
        true => Vec::new(),
        false => crate::env::module_data::name_components(n),
    };
    let others = taken.iter().filter(|t| t.name == name).map(|t| t.module);
    std::iter::once(first as usize)
        .chain(others.map(|m| m as usize))
        .collect()
}

/// Whether the module at place `m` declares its function `f`, which Lean's compiler gives the name of to one that it makes
/// for `of`. (Of a module that the file has only by its IR, the constants aren't there. But the compiler makes one `f` for
/// each `of`.)
fn declares(env: &LeanEnvironment, m: usize, f: &Name, of: &Name, which: Which) -> bool {
    let header = env_of::header(env);
    let data = header.module_data().get(m);
    data.is_some_and(|d| d.const_names().iter().any(|n| n == f))
        || count_functions(env, m, f, which) > count_functions(env, m, of, which)
}

/// The two functions `f` that the modules `among` have, by their places among `env`'s imports: one that is declared, and
/// one that Lean's compiler made.
pub fn among(env: &LeanEnvironment, f: &Name, among: &[usize], which: Which) -> Option<Two> {
    let of = made_for(f)?;
    let (mut declared, mut made) = (None, None);
    for &m in among {
        let functions = count_functions(env, m, f, which);
        if functions == 0 || functions == 1 && among.len() == 1 {
            continue;
        }
        let declares = declares(env, m, f, &of, which);
        if declares {
            declared = declared.or(Some(m));
        }
        if count_functions(env, m, &of, which) > 0 && (functions > 1 || !declares) {
            made = made.or(Some(m));
        }
    }
    Some(Two {
        f: shown(f),
        of: shown(&of),
        declares: module_name(env, declared?),
        made: module_name(env, made?),
    })
}

fn module_name(env: &LeanEnvironment, m: usize) -> String {
    let names = env_of::all_imported_module_names(env);
    names.get(m).map(shown).unwrap_or_default()
}

/// The two functions `f` that the modules which `env` imports have for its file, if they have two ([`among`]).
pub fn imported(env: &LeanEnvironment, f: &Name) -> Option<Two> {
    let of = made_for(f)?;
    let mut all = places(env, f);
    all.extend(places(env, &of));
    all.sort_unstable();
    all.dedup();
    among(env, f, &all, Which::Usable)
}

/// Why the declared function `n` is not compiled, if it isn't: the compiler made one of its name already, in this file or in
/// a module that it imports. (`compiled`: the one in this file is of the declaration itself, which is compiled again.)
pub fn declared_after(env: &LeanEnvironment, n: &Name, compiled: bool) -> Option<String> {
    let of = made_for(n)?;
    let has = |m: usize, n: &Name| count_functions(env, m, n, Which::Usable) > 0;
    let there = match places(env, &of)
        .iter()
        .find(|m| has(**m, n) && has(**m, &of))
    {
        Some(m) => format!(" in the module `{}`", module_name(env, *m)),
        None if compiled => return None,
        None => {
            let _ = find_files_decl(env, n).and(find_files_decl(env, &of))?;
            String::new()
        }
    };
    let (n, of) = (shown(n), shown(&of));
    Some(format!(
        "cannot compile `{n}`: Lean's compiler made a function of that name for `{of}`{there}. Rename this one."
    ))
}

/// Whether the name `n` is of no imported module, but for the one that is being compiled: `leanir`, which compiles a module
/// after itself (`compiler.postponeCompile`), imports that.
fn is_the_files(env: &LeanEnvironment, n: &Name) -> bool {
    let place = |i: &lean_types::Option<lean_obj::Nat>| i.get().and_then(|i| i.to_u64());
    match place(&env_of::get_module_idx_for_q(env, n)) {
        None => true,
        of => of == place(&env_of::get_module_idx_q(env, &env_of::main_module(env))),
    }
}

/// Why the compiler makes no function `n`, if it doesn't: a module that this file imports declares one of its name, or
/// the file does (`has_code`: such a declaration of the file has code, or is being compiled).
pub fn made_after(env: &LeanEnvironment, n: &Name, has_code: bool) -> Option<String> {
    let of = made_for(n)?;
    let which = Which::Usable;
    let declares =
        |m: &usize| count_functions(env, *m, n, which) > 0 && declares(env, *m, n, &of, which);
    let who = match places(env, n).iter().find(|m| declares(m)) {
        Some(m) => format!("the module `{}`", module_name(env, *m)),
        None => {
            let is_here =
                has_code && is_the_files(env, n) && env_of::contains(env.clone(), n.clone(), true);
            is_here.then(|| "this file".to_string())?
        }
    };
    let (n, of) = (shown(n), shown(&of));
    Some(format!(
        "cannot compile `{of}`: Lean's compiler makes a function `{n}` for it, and {who} declares one of that name. \
         Rename that one."
    ))
}
