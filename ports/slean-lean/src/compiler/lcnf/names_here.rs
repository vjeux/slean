//! spec 015 FR96: what the names in an imported function's body mean for the file that takes the body.
//!
//! For a call of an imported function the compiler can take its body (inlining, specialization), and a body has nothing but
//! names in it. The module system hides from a file what the modules that it imports import themselves, so under one of
//! those names the file can have another function, or another type, than the module that the body is of. A body is taken
//! only where each of its names is for the file what it is for that module ([`Here::body`]). Elsewhere the call stays a
//! call, as that of a function whose body its module doesn't export: what it runs is that module's code, whose names mean
//! what they mean there (FR78).

use super::compiler_m::throw_error;
use super::phase_ext::{NKey, with_here};
use crate::compiler_ir::compiler::two_of_a_name::places;
use crate::core::rt::core_m::CoreOps as _;
use crate::core::rt::message::of_str;
use crate::env::environment as env_of;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::extern_attr::{ExternAttrData, ExternEntry};
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Code, CodeView, Decl, DeclValue, DeclValueView, LetValueView, Param,
};
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::{
    EffectiveImportApi as _, EnvironmentHeaderApi as _, LeanEnvironment, ModuleDataApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::setup::ImportApi as _;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::sync::OnceLock;

/// What was asked of the modules that an environment imports.
pub(super) struct Here {
    /// Whether the file is of the module system. One that isn't has all of everything that it reaches.
    hides: bool,
    /// The names that several of the modules have ([`env_of::names_taken`]).
    of_several: FxHashSet<NKey>,
    /// Whether the module at the first place has the declarations of the one at the second ([`has`]).
    had: FxHashMap<(usize, usize), bool>,
}

impl Here {
    pub(super) fn of(env: &LeanEnvironment) -> Here {
        let taken = env_of::names_taken(env);
        let name = |t: &slean_olean_abi::import::Taken| crate::env::module_data::name_with(&t.name);
        Here {
            hides: env_of::header(env).is_module(),
            of_several: taken.iter().map(|t| NKey(name(t))).collect(),
            had: FxHashMap::default(),
        }
    }

    /// The function `decl` of the imported module at place `from`, for `env`'s file: with its body where that means here
    /// what it means there, else as one that has none here.
    pub(super) fn body(&mut self, env: &LeanEnvironment, from: usize, decl: Decl) -> Decl {
        let means_the_same = match decl.value().view() {
            DeclValueView::Code { code } => {
                let mut names = Names {
                    met: FxHashSet::default(),
                    each: &mut |n| self.is_same(env, from, n),
                };
                names.in_params(decl.to_signature().params())
                    && names.in_type(decl.to_signature().r#type())
                    && names.in_code(code)
            }
            _ => true,
        };
        if means_the_same {
            return decl;
        }
        // (what a module's file has of a function whose body isn't exported)
        let none = lean_types::List::cons(ExternEntry::opaque(), lean_types::List::nil());
        decl.with_value(DeclValue::r#extern(ExternAttrData::mk(none)))
    }

    /// Whether the name `n` is, for `env`'s file, what it is for the imported module at place `from`: of that module, or of one
    /// whose declarations both have, and of no other one that's imported.
    fn is_same(&mut self, env: &LeanEnvironment, from: usize, n: &Name) -> bool {
        let Some(of) = place(env, n) else {
            return false;
        };
        (self.of_several.is_empty() || !self.of_several.contains(&NKey(n.clone())))
            && (of == from
                || !self.hides
                || has_declarations(env, of)
                    && *(self.had.entry((from, of))).or_insert_with(|| has(env, from, of)))
    }
}

/// The first of the modules that `env` imports which has the name `n`.
fn place(env: &LeanEnvironment, n: &Name) -> Option<usize> {
    let place = env_of::get_module_idx_for_q(env, n);
    place.get().and_then(|i| i.to_u64()).map(|i| i as usize)
}

/// Whether `env`'s file has the declarations of the imported module at place `m`, and not its code alone, which a `meta`
/// import runs.
fn has_declarations(env: &LeanEnvironment, m: usize) -> bool {
    let header = env_of::header(env);
    header.modules().get(m).is_some_and(|m| m.has_data())
}

/// An error where `new` is another function for the file than for the module of the imported function `f`, which says that
/// `new` implements it: a call of `f` has no code but that one's. (A name that nothing has here is left, for the compiler to
/// say so.)
pub(super) fn implements(m: &mut CompilerM<'_>, f: &Name, new: &Name) -> Result<(), Exception> {
    let env = m.inner().env();
    let Some(from) = place(&env, f) else {
        return Ok(());
    };
    let of = places(&env, new)
        .into_iter()
        .find(|of| has_declarations(&env, *of));
    let same = match of {
        None => !env_of::contains(env.clone(), new.clone(), true),
        Some(of) => {
            with_here(&env, |here| here.is_same(&env, from, new))
                || ASK_THE_FILES
                    .get()
                    .is_some_and(|ask| ask(&env, m.inner().options(), from, of))
        }
    };
    if same {
        return Ok(());
    }
    let names = env_of::all_imported_module_names(&env);
    let shown = |n: &Name| crate::compiler_ir::compiler::old::name_to_string(n);
    let module = |i: usize| names.get(i).map(shown).unwrap_or_default();
    let here = match of {
        None => "this file declares another one".to_owned(),
        Some(of) => format!(
            "the one that this file has is of the module `{}`",
            module(of)
        ),
    };
    let (f, new, from) = (shown(f), shown(new), module(from));
    throw_error(
        m,
        of_str(&format!(
            "cannot compile a call of `{f}`: its module `{from}` says that its function `{new}` implements it, and {here}. \
             Rename one of the two."
        )),
    )
}

/// Whether the imported module at the first place has the declarations of the one at the second, as their files say, where
/// what the file has loaded doesn't show the way: slean-ir-capi's, which reads them (this crate is below it).
static ASK_THE_FILES: OnceLock<AskTheFiles> = OnceLock::new();

type AskTheFiles = fn(&LeanEnvironment, &Options, usize, usize) -> bool;

/// Sets [`ASK_THE_FILES`], once a process.
pub fn ask_the_files_by(ask: AskTheFiles) {
    let _ = ASK_THE_FILES.set(ask);
}

/// Whether the module at place `m` among `env`'s imports has the declarations of the one at place `of`: it imports that
/// one, or one that hands it on. (As far as the modules that are read say: a module that `m` imports and the file doesn't
/// have isn't asked.) What a module hands on comes before it, so the search goes down from `m`, the modules that are the
/// nearest to `of` first.
fn has(env: &LeanEnvironment, m: usize, of: usize) -> bool {
    let header = env_of::header(env);
    let mut met = FxHashSet::default();
    let mut todo = vec![(m, true)];
    while let Some((m, whole)) = todo.pop() {
        let Some(data) = header.module_data().get(m) else {
            continue;
        };
        let from = todo.len();
        for import in data.imports().iter() {
            if !whole && !import.is_exported() {
                continue;
            }
            let place = env_of::get_module_idx_q(env, import.module());
            let Some(at) = place.get().and_then(|i| i.to_u64()) else {
                continue;
            };
            let next = (at as usize, whole && import.import_all());
            if next.0 == of {
                return true;
            }
            if next.0 > of && met.insert(next) {
                todo.push(next);
            }
        }
        todo[from..].sort_unstable_by(|a, b| b.cmp(a));
    }
    false
}

/// The names in a body: of functions and constants, of the types that it takes apart and their constructors, and in its
/// variables' types, which say how a value lies in memory. `each` is asked of one after the other, until it says no.
struct Names<'a> {
    /// The parts of types that were gone through, by their addresses.
    met: FxHashSet<usize>,
    each: &'a mut dyn FnMut(&Name) -> bool,
}

impl Names<'_> {
    fn in_code(&mut self, code: &Code) -> bool {
        let mut code = code;
        loop {
            code = match code.view() {
                CodeView::Let { decl, k } => {
                    let named = match decl.value().view() {
                        LetValueView::Const { decl_name, .. } => (self.each)(decl_name),
                        LetValueView::Proj { type_name, .. } => (self.each)(type_name),
                        _ => true,
                    };
                    if !named || !self.in_type(decl.r#type()) {
                        return false;
                    }
                    k
                }
                CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                    let its = self.in_params(decl.params()) && self.in_type(decl.r#type());
                    if !its || !self.in_code(decl.value()) {
                        return false;
                    }
                    k
                }
                CodeView::Cases { cases } => {
                    return (self.each)(cases.type_name())
                        && self.in_type(cases.result_type())
                        && cases.alts().iter().all(|alt| match alt.view() {
                            AltView::Alt {
                                ctor_name,
                                params,
                                code,
                            } => {
                                (self.each)(ctor_name)
                                    && self.in_params(params)
                                    && self.in_code(code)
                            }
                            _ => self.in_code(super::basic::alt_code(alt)),
                        });
                }
                CodeView::Unreach { r#type } => return self.in_type(r#type),
                _ => return true,
            };
        }
    }

    fn in_params(&mut self, params: &lean_obj::LArray<Param>) -> bool {
        params.iter().all(|p| self.in_type(p.r#type()))
    }

    fn in_type(&mut self, e: &Expr) -> bool {
        let mut e = e;
        loop {
            e = match e.view() {
                ExprView::Const { decl_name, .. } => return (self.each)(decl_name),
                _ if !self.met.insert(e.obj().addr()) => return true,
                ExprView::App { r#fn, arg } => {
                    if !self.in_type(r#fn) {
                        return false;
                    }
                    arg
                }
                ExprView::Lam {
                    binder_type, body, ..
                }
                | ExprView::ForallE {
                    binder_type, body, ..
                } => {
                    if !self.in_type(binder_type) {
                        return false;
                    }
                    body
                }
                ExprView::Mdata { expr, .. } => expr,
                ExprView::Proj {
                    type_name,
                    r#struct,
                    ..
                } => {
                    if !(self.each)(type_name) {
                        return false;
                    }
                    r#struct
                }
                _ => return true,
            };
        }
    }
}
