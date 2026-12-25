//! spec 043 FR28: what a command keeps for the ones below it that knows the file as it was, or changes by itself.
//!
//! A command that isn't elaborated again after an edit gives back what it left, with the edited constants as they are now
//! wherever slean knows that an environment holds them (FR3). In an extension's state a program can keep more than the
//! command's recording tells of: an environment, as it is or in a function that asks it later, whose constants are those
//! from before the edit; or an object that time, the server or the command's own work brings into another state, where
//! stock Lean makes a new one after every edit: a task, which may give a constant as it was as well, a promise, the
//! command's token, an open file, a reference that's filled afterwards. A command that leaves one of these counts as one
//! whose reads nobody knows: it's elaborated again below every edit. (What another command does to such an object is told
//! of where it does it, `slean_record::cells`.)
//!
//! What a command puts into a state is what the function that it changes the state with holds, or the entry that it adds;
//! so that's looked through, as it's given ([`look`]).
//!
//! **Where something stands in the file** is what a program can keep too (FR30): a syntax with its places, a message, a
//! declaration's range. No edit moves them there, so a command that leaves one counts as one whose code read the place. What
//! slean moves by itself is no matter: declarations' ranges and plain module documentation in their own extensions.

use crate::env::raw_fields;
use lean_obj::graph::{Node, node};
use lean_obj::{Obj, Reads, Value as _};
use lean_types::List;
use lean_types::lean::data::options::Options;
use lean_types::lean::declaration::Declaration;
use lean_types::lean::elab::command::scope::{Scope, ScopeApi as _};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;
use slean_base::hash::table::FxHashSet;
use slean_base::name;
use slean_record::{Fp, Read};
use slean_rt::lean::{LeanExternal, LeanPromise, LeanTask};

/// How many objects of one that's given are looked through; what is larger may hold anything.
const BUDGET: usize = 1_000_000;

/// Whom a command gives something to.
pub enum Whom {
    /// An extension, by its key.
    Extension(Fp),
    /// The linters of the next command.
    Linters,
}

/// Whether slean moves the places in `whom`'s state with an edit (FR3).
fn is_moved(whom: Whom) -> bool {
    static MOVED: crate::sync::OnceLock<[Fp; 2]> = crate::sync::OnceLock::new();
    let moved = MOVED.get_or_init(|| {
        [
            name!("Lean.declRangeExt"),
            name!("_private.Lean.DocString.Extension.0.Lean.moduleDocExt"),
        ]
        .map(|n| slean_record::keyed::ext_fp(&lean_types::names::of(n)))
    });
    matches!(whom, Whom::Extension(ext) if moved.contains(&ext))
}

/// The command being elaborated gives `given` to `whom`: an extension's entry or the function that changes its state, whose
/// state is `before` now.
pub fn look(whom: Whom, given: &Obj, before: impl FnOnce() -> Option<Obj>) {
    if !slean_record::active() {
        return;
    }
    let mut kept = Kept::default();
    let what = kept_in(given, before, &mut kept);
    if let Some(what) = what {
        super::batch::log(&format!("a command keeps {what}"));
        slean_record::record(Read::Volatile, 0);
        return;
    }
    if !(kept.place || kept.line) || is_moved(whom) {
        return;
    }
    if kept.place {
        super::batch::log("a command keeps a syntax with its place");
        raw_fields::read_of_the_file(Reads::Place);
    }
    if kept.line {
        super::batch::log("a command keeps a message, or a declaration's range");
        raw_fields::read_of_the_file(Reads::Line);
    }
}

/// The command being elaborated adds the constants of `decl`: one can hold where something stands in the file, in a term's
/// annotation. Lean's elaborator makes such (`mkRecAppWithSyntax`: a recursive call's syntax and its byte; `mkPatternWithRef`:
/// a pattern's syntax) and takes most of them out again, but not all: `f.eq_def` of a function by well-founded recursion has
/// them. (Not whoever makes one is told of: nearly every recursive function would count then.)
pub fn look_at_declaration(decl: &Declaration) {
    if !slean_record::active() {
        return;
    }
    let terms = crate::data::util::sorry::declaration_exprs(decl);
    let holds_a_place = |e: &Expr| {
        let data = match e.view() {
            ExprView::Mdata { data_0, .. } => data_0,
            _ => return false,
        };
        raw_fields::holds_a_place(data)
    };
    if terms
        .iter()
        .any(|e| slean_leanobj::for_each::find(e, holds_a_place).is_some())
    {
        super::batch::log("a command keeps a term's place in a constant");
        raw_fields::read_of_the_file(Reads::Place);
    }
}

/// The command being elaborated leaves the scopes `now`, which were `before`: an option can have a syntax ([`look_at_options`]).
/// (Slean moves the `variable`s and the attributes there with an edit.)
pub fn look_at_scopes(before: &List<Scope>, now: &List<Scope>) {
    if !slean_record::active() {
        return;
    }
    for scope in now.iter() {
        let was = |of: &Scope| of.opts().as_obj().ptr_eq(scope.opts().as_obj());
        if !before.iter().any(was) {
            look_at_options(scope.opts());
        }
    }
}

/// The command being elaborated leaves `opts` for the commands below it, or for what will be worked out of a constant: a program
/// can put a syntax there, whose places stay as they are now.
pub fn look_at_options(opts: &Options) {
    if slean_record::active() && crate::data::data::options::holds_a_syntax(opts) {
        super::batch::log("a command keeps a syntax with its place in an option");
        raw_fields::read_of_the_file(Reads::Place);
    }
}

/// What says where something stands in the file, of what [`kept_in`] looked through.
#[derive(Default)]
struct Kept {
    /// By its bytes.
    place: bool,
    /// By its lines.
    line: bool,
}

/// What `given` holds of the kind and the state before it, which some of it can be taken from, doesn't; and in `kept` whether it
/// holds places.
fn kept_in(
    given: &Obj,
    before: impl FnOnce() -> Option<Obj>,
    kept: &mut Kept,
) -> Option<&'static str> {
    // (what's persistent was imported, or made by an initializer)
    let nothing = |o: &Obj| o.rc() == 0 || lean_obj::closure::is_function_box(o);
    let parts_of = match node(given) {
        Node::Closure { .. } => parts(given),
        _ => std::slice::from_ref(given),
    };
    if parts_of.iter().all(nothing) {
        return None;
    }
    let before = before();
    let (mut seen, mut known) = (FxHashSet::default(), FxHashSet::default());
    // (each keeps its address while the others are looked through)
    let mut all: Vec<Obj> = Vec::new();
    let mut todo: Vec<(Obj, Option<Obj>)> = parts_of
        .iter()
        .map(|o| (o.clone(), before.clone()))
        .collect();
    while let Some((new, old)) = todo.pop() {
        if nothing(&new) || old.as_ref().is_some_and(|old| old.ptr_eq(&new)) {
            continue;
        }
        if let Some(old) = &old {
            known.insert(old.addr());
        }
        if known.contains(&new.addr()) || !seen.insert(new.addr()) {
            continue;
        }
        if is_environment(&new) {
            return Some("an environment");
        }
        if seen.len() > BUDGET {
            return Some("more than is looked through");
        }
        match node(&new) {
            Node::Thunk(Some(value)) => todo.push((value.clone(), None)),
            Node::Thunk(None) => match lean_obj::graph::thunk_closure_shared(&new) {
                Some(run) => todo.push((run, None)),
                None => match node(&new) {
                    // (asked for in between)
                    Node::Thunk(Some(value)) => todo.push((value.clone(), None)),
                    _ => return Some("a thunk that still runs"),
                },
            },
            // (one that's there from the start, or its session's: what's in it is told of, FR19)
            Node::Ref(_) if lean_obj::graph::is_global_cell(&new) => {}
            Node::Ref(_) => return Some("a reference of its own"),
            // (one that has ended may give a constant as it was then, `AsyncConstantInfo`'s)
            Node::Opaque(LEAN_TASK) => return Some("a task"),
            Node::Opaque(LEAN_PROMISE) => return Some("a promise"),
            Node::Opaque(LEAN_EXTERNAL) => return Some("an object of the runtime's"),
            Node::Ctor { .. } if raw_fields::is_place_of_syntax(&new) => kept.place = true,
            Node::Ctor { .. } if raw_fields::is_declaration_range(&new) => kept.line = true,
            _ => {
                kept.line |= raw_fields::is_message(&new);
                kept.place |= raw_fields::is_tagged_format(&new);
                let own = raw_fields::place_in_widget(&new)
                    .or_else(|| raw_fields::place_in_dynamic(&new));
                kept.line |= own == Some(Reads::Line);
                kept.place |= own == Some(Reads::Place);
                let was = old.as_ref().map_or(&[][..], parts);
                let pairs = parts(&new).iter().enumerate();
                todo.extend(pairs.map(|(i, new)| (new.clone(), was.get(i).cloned())));
            }
        }
        all.push(new);
    }
    None
}

const LEAN_TASK: u8 = LeanTask as u8;
const LEAN_PROMISE: u8 = LeanPromise as u8;
const LEAN_EXTERNAL: u8 = LeanExternal as u8;

fn is_environment(o: &Obj) -> bool {
    use crate::env::environment::{is_env, is_kernel_env};
    is_env(o) || is_kernel_env(o)
}

/// The objects that `o`, a constructor, an array or a function, is made of; of a function that the interpreter runs those
/// that its code is given, not the environment that it's looked up in.
fn parts(o: &Obj) -> &[Obj] {
    match node(o) {
        Node::Ctor { fields, .. } | Node::Array(fields) => fields,
        Node::Closure { fun, fixed, .. } => crate::env::session_base::received(fun, fixed),
        _ => &[],
    }
}
