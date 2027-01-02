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
//! slean moves by itself is no matter: declarations' ranges and plain module documentation in their own extensions. **The text
//! itself** is one, too: a piece of it, as an identifier keeps where it was read, or the file map.
//!
//! **A fresh name of its own** has another number below an edit that takes more or fewer names than what was there (FR38): a command that leaves one
//! counts as one whose number showed.

use crate::data::data::position::to_position;
use crate::env::raw_fields;
use lean_obj::graph::{Node, Walk, node};
use lean_obj::{Nat, Obj, Reads, Value as _};
use lean_types::List;
use lean_types::init::prelude::{
    Name, NameView, PosRaw, SourceInfo, SourceInfoView, Syntax, SyntaxView, TSyntax,
};
use lean_types::lean::data::options::Options;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::declaration::Declaration;
use lean_types::lean::elab::command::State;
use lean_types::lean::elab::command::scope::Scope;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashSet;
use slean_base::name;
use slean_base::names::NameLit;
use slean_init::core_data::init::meta::defs::syntax_get_trailing_tail_pos_q;
use slean_record::{Fp, Read, keyed};
use slean_rt::containers::TreeSetExt as _;
use slean_rt::containers::name::quick_cmp;
use slean_rt::lean::{LeanExternal, LeanPromise, LeanTask};

/// spec 043 FR38: the generators of names that a command begins with, of fresh ones and of auxiliary declarations', each with a prefix that's an object of its own; and the quotation contexts that the
/// commands above it have taken. Another generator, one that an older command left somewhere or that a program has as a constant, has another object there, also where it says `_uniq` as well. So a look
/// at the command's end tells whether it leaves the ones that it was given, however they came to where they are then. (Or the ones that an earlier run of it was given, whose first part it has taken over, spec 043 FR43. That
/// one began with the same state, so they count on from the same numbers.)
pub(crate) struct Given {
    contexts: TreeSet<Name>,
}

/// The prefixes of these generators ([`slean_record::names_begin`]). (A program can elaborate commands in an environment of its own, a name of which is in them, and free that.)
type Prefixes = slean_base::regions::Kept<[lean_obj::Shared<Name>; 2]>;

impl Given {
    /// To the command being elaborated, which begins with `state`. It's told of a name by its form, `_uniq.557` or `_private.M.0.foo_1`; so where a program above has given a generator another prefix, a
    /// number counts as one that shows from the start. `goes_on`: it's elaborated, and not one that's given back whose linters run again, which leaves what it left then.
    pub(crate) fn to(state: State, goes_on: bool) -> (State, Option<Given>) {
        if !slean_record::active() {
            return (state, None);
        }
        // (another object of the same name)
        let own = |n: &Name| match n.view() {
            NameView::Anonymous => n.clone(),
            NameView::Str { pre, str } => Name::str(pre.clone(), str.clone()),
            NameView::Num { pre, i } => Name::num(pre.clone(), i.clone()),
        };
        let prefixes = [
            state.ngen().name_prefix(),
            state.aux_decl_n_gen().name_prefix(),
        ]
        .map(own);
        let private = crate::core::modifiers::mk_private_name(state.env(), Name::anonymous());
        if prefixes[0] != *crate::env::core_m_ops::uniq() {
            slean_record::a_number_shows();
        }
        if prefixes[1] != private {
            slean_base::numbers::auxiliary_shows();
        }
        let given = Given {
            contexts: state.used_quot_ctxts().clone(),
        };
        if goes_on {
            let its = Prefixes::new(prefixes.clone().map(lean_obj::Shared::new));
            slean_record::names_begin(std::sync::Arc::new(its));
        }
        let [fresh, auxiliary] = prefixes;
        let fresh = state.ngen().clone().with_name_prefix(fresh);
        let auxiliary = (state.aux_decl_n_gen().clone()).with_name_prefix(auxiliary);
        let state = state.with_ngen(fresh).with_aux_decl_n_gen(auxiliary);
        (state, Some(given))
    }

    /// What's told of the command at its end, where it leaves `state`: nobody knows from where another generator counts on, nor by what it is that it has taken some of the contexts away.
    pub(crate) fn look_at(&self, state: &State) {
        let left = [
            state.ngen().name_prefix(),
            state.aux_decl_n_gen().name_prefix(),
        ];
        let all = slean_record::names().0;
        let all = all
            .iter()
            .filter_map(|its| its.downcast_ref::<Prefixes>()?.held());
        // (nothing is read of them)
        let is = |i: usize, its: &[lean_obj::Shared<Name>; 2]| {
            its[i].get().as_obj().ptr_eq(left[i].as_obj())
        };
        let is_given = |i: usize| all.clone().any(|its| is(i, its));
        let [fresh, auxiliary] = [0, 1].map(is_given);
        if !fresh {
            super::batch::log("a command leaves another generator of fresh names");
            slean_record::a_number_shows();
        }
        if !auxiliary {
            super::batch::log("a command leaves another generator of auxiliary names");
            slean_base::numbers::auxiliary_shows();
        }
        let mut gone = false;
        let taken = state.used_quot_ctxts();
        (self.contexts).added_since(quick_cmp, taken, |_| gone = true);
        if gone {
            super::batch::log("a command takes quotation contexts away");
            slean_record::record(Read::Volatile, 0);
        }
    }
}

/// How many objects of one that's given are looked through; what is larger may hold anything.
const BUDGET: usize = 1_000_000;

/// The node budget of a structural comparison: past it, the states count as different.
pub const COMPARED: usize = 200_000;

/// Whether two objects have the same content (within the budget), whatever in either is one object at several places: that
/// can change from run to run, as an answer of the engine's is made of objects that an earlier answer left.
pub fn same(a: &Obj, b: &Obj) -> bool {
    Walk::new(COMPARED).closures().thunks().same(a, b)
}

/// Where the declarations stand, which an edit moves key by key.
pub const RANGES: NameLit = name!("Lean.declRangeExt");

/// A file's plain documentation, whose places an edit moves too.
pub const MODULE_DOCS: NameLit = name!("_private.Lean.DocString.Extension.0.Lean.moduleDocExt");

/// Of which kind a constant was declared, where a module exports it as another.
pub const CONST_KINDS: NameLit =
    name!("_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt");

/// The modules that a file uses beyond what its imports say of it, for the `.olean`. Elaboration asks its own branch for one of them to add none twice,
/// and slean knows what it would have added after an edit (`patch_dedup_list`), so that question is no key that an edit changes. Who
/// asks for all of them, or says in a trace which one it adds, does read them; and who has something worked out for a constant asks for each that comes with it
/// (`asks_who_noted`).
pub const MOD_USES: NameLit = name!("_private.Lean.ExtraModUses.0.Lean.extraModUses");

/// Extensions that know something of each declaration, in a map by its name: the fields of the state that lead there, and whether the map
/// is hashed. Slean records a question for one declaration by its name (`keyed::read`), so that an edit is told by the declarations of
/// which it changes what's known. These are what an edit of a proof changes: where declarations stand, and what the matchers have
/// that the proof makes. (Below an edit of anything but a proof every command is elaborated again.)
pub const BY_DECLARATION: &[(NameLit, &[usize], bool)] = &[
    (RANGES, &[1], false),
    (CONST_KINDS, &[1], false),
    // (what is worked out for a constant, by the name of what came out: `f.eq_1`, `f.congr_simp`)
    (name!("Lean.defeqAttr"), &[1], false),
    (name!("Lean.backwardDefeqAttr"), &[1], false),
    (name!("Lean.Meta.congrKindsExt"), &[1], false),
    (name!("reducibilityCore"), &[1], false),
    (name!("Lean.Compiler.inlineAttrs"), &[1], false),
    (name!("Lean.Meta.matcherLikeExt"), &[1, 1], false),
    (
        name!("Lean.Meta.Match.Extension.extension"),
        &[1, 1, 1],
        true,
    ),
];

/// Whether `slean-reuse` says of the extension `ext` of which names it knows something else, where only what's known of some of them is another. Who changes such a state by a function that isn't
/// an entry of one name has read all of it then: that function may put in one name by what's there of another.
pub fn is_told_by_name(ext: Fp) -> bool {
    static ALL: crate::sync::OnceLock<FxHashSet<Fp>> = crate::sync::OnceLock::new();
    let all = || {
        let names = BY_DECLARATION.iter().map(|(name, ..)| *name);
        let names = names.chain([MOD_USES]);
        names
            .map(|n| keyed::ext_fp(&lean_types::names::of(n)))
            .collect()
    };
    ALL.get_or_init(all).contains(&ext)
}

/// Whether slean moves the places in the state of the extension with the key `ext` with an edit (FR3).
fn is_moved(ext: Fp) -> bool {
    static MOVED: crate::sync::OnceLock<[Fp; 2]> = crate::sync::OnceLock::new();
    let moved = MOVED.get_or_init(|| {
        [RANGES, MODULE_DOCS].map(|n| slean_record::keyed::ext_fp(&lean_types::names::of(n)))
    });
    moved.contains(&ext)
}

/// The command being elaborated changes the state of the extension with the key `ext` by a function, which can make anything of what's
/// there: what it makes of one name can go by what's there of another, so it has read all of the state (spec 043 FR40). Where slean writes into that state itself after an edit (FR3), nobody
/// can say what the function would have made of it.
pub fn changed_by_a_function(ext: Fp) {
    if !slean_record::active() {
        return;
    }
    if is_moved(ext) {
        super::batch::log("a command changes places that move by a function");
        slean_record::record(Read::Volatile, 0);
    } else if is_told_by_name(ext) {
        slean_record::record_ext(ext);
    }
}

/// The command being elaborated adds `entry`, a name with a declaration's ranges or a module's documentation, to the extension with the
/// key `ext`, where that's one whose places slean moves with an edit; `asked`: only since the name has none there yet. Those in the
/// command's own lines move with it. One elsewhere is made up, or another's.
pub fn look_at_range(ext: Fp, entry: &Obj, asked: bool) {
    if !slean_record::active() || !is_moved(ext) {
        return;
    }
    let Some([first, second]) = entry.ctor().map(|c| c.fields()) else {
        return;
    };
    // (a documentation is a text with its range; a name has two)
    let ranges = match second.ctor().map(|c| c.fields()) {
        Some(both @ [_, _]) => both,
        _ => std::slice::from_ref(second),
    };
    let own = slean_record::own_place().map(|own| own.lines);
    let is_own = |range: &Obj| match (own, raw_fields::lines_of_range(range)) {
        (Some(own), Some((from, to))) => own.0 <= from && to <= own.1,
        _ => false,
    };
    if !ranges.iter().all(is_own) {
        super::batch::log("a command keeps a range outside its own lines");
        raw_fields::read_of_the_file(Reads::Line);
    }
    if !first.is_string() && !asked {
        changed_by_a_function(ext);
    }
}

/// The command being elaborated gives `given` to an extension, whose key is `whom`: an entry or the function that changes its state,
/// which is `before` now; or, without one, to the linters of the next command.
pub fn look(whom: Option<Fp>, given: &Obj, before: impl FnOnce() -> Option<Obj>) {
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
    kept.a_number();
    if kept.text {
        super::batch::log("a command keeps the file's text");
        raw_fields::read_of_the_file(Reads::File);
    }
    if !(kept.place || kept.line) || whom.is_some_and(is_moved) {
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
    let mut kept = Kept::default();
    // (names, and level parameters that no term need have)
    let names = crate::data::vocab::declaration::get_names(decl.clone());
    let levels = level_params(decl);
    let mut all = names.iter().chain(levels.iter().flat_map(|its| its.iter()));
    kept.number = all.any(|n| kept.is_numbered(n));
    let mut has_the_text = |e: &Expr| {
        // (a variable's name, a constant's or a level's, or one in what a program has noted beside a term. None of the variables that a proof in progress has is
        // in what the kernel takes)
        let (name, within) = match e.view() {
            _ if kept.number || kept.own_from.is_none() => (None, None),
            ExprView::Lam { binder_name, .. } | ExprView::ForallE { binder_name, .. } => {
                (Some(binder_name), None)
            }
            ExprView::LetE { decl_name, .. } => (Some(decl_name), None),
            ExprView::Const { decl_name, us, .. } => (Some(decl_name), Some(us.as_obj())),
            ExprView::Sort { u, .. } => (None, Some(u.as_obj())),
            ExprView::Mdata { data_0, .. } => (None, Some(data_0.as_obj())),
            _ => (None, None),
        };
        kept.number |= name.is_some_and(|n| kept.is_numbered(n))
            || within.is_some_and(|its| {
                kept.own_from
                    .is_some_and(|first| lean_obj::numbers::has_number(its, first))
            });
        if let ExprView::Mdata { data_0, .. } = e.view()
            && raw_fields::holds_a_place(data_0)
        {
            kept.place = true;
            let _ = kept_in(data_0.as_obj(), || None, &mut kept);
        }
        kept.text
    };
    let _ = (terms.iter()).any(|e| slean_leanobj::for_each::find(e, &mut has_the_text).is_some());
    kept.of_a_syntax("a term's place in a constant");
    kept.a_number();
}

/// The level parameters of the constants that `decl` adds: a list for each, or one for all.
fn level_params(decl: &Declaration) -> Vec<List<Name>> {
    use lean_types::lean::declaration::DeclarationView;
    use lean_types::prelude::*;
    let of = |v: &lean_types::lean::declaration::ConstantVal| v.level_params().clone();
    match decl.view() {
        DeclarationView::AxiomDecl { val } => vec![of(val.to_constant_val())],
        DeclarationView::DefnDecl { val } => vec![of(val.to_constant_val())],
        DeclarationView::ThmDecl { val } => vec![of(val.to_constant_val())],
        DeclarationView::OpaqueDecl { val } => vec![of(val.to_constant_val())],
        DeclarationView::QuotDecl => Vec::new(),
        DeclarationView::MutualDefnDecl { defns } => {
            defns.iter().map(|d| of(d.to_constant_val())).collect()
        }
        DeclarationView::InductDecl { lparams, .. } => vec![lparams.clone()],
    }
}

/// Where the command being elaborated stands in its file, from its first byte to what's behind it.
#[derive(Clone, Copy)]
pub struct Own {
    from: u64,
    to: u64,
}

impl Own {
    /// Of the command `stx`, which begins at the byte `at` of the file whose map is `map`; told to its recording, with its lines.
    /// `None` where nobody records, or a program made the command.
    pub fn of(stx: &Syntax, at: &PosRaw, map: &FileMap) -> Option<Own> {
        if !slean_record::active() {
            return None;
        }
        let end = syntax_get_trailing_tail_pos_q(stx, false);
        let (from, to) = (at.byte_idx().to_u64()?, end.get()?.byte_idx().to_u64()?);
        // (the line that the next command starts on isn't its own; the one that the file ends on is)
        let last = match to < map.source().as_str().len() as u64 {
            true => to.saturating_sub(1).max(from),
            false => to,
        };
        let line = |at: u64| {
            let at = PosRaw::mk(Nat::from_u64(at));
            to_position(map.clone(), &at).line().to_u64()
        };
        let place = slean_record::Stands {
            lines: (line(from)?, line(last)?),
            bytes: (from, to),
            map: map.as_obj().addr(),
        };
        let map = lean_obj::Shared::new(map.as_obj().clone());
        slean_record::stands_at(place, std::sync::Arc::new(map));
        Some(Own { from, to })
    }

    /// Whether each place in `stx` is in it, but for the parts that are `known`.
    fn has(self, stx: &Syntax, known: &impl Fn(&Syntax) -> bool) -> bool {
        let within = |at: &PosRaw| {
            let at = at.byte_idx().to_u64();
            at.is_some_and(|at| self.from <= at && at <= self.to)
        };
        let info = |info: &SourceInfo| match info.view() {
            SourceInfoView::Original { pos, end_pos, .. } => within(pos) && within(end_pos),
            SourceInfoView::Synthetic { pos, end_pos, .. } => within(pos) && within(end_pos),
            _ => true,
        };
        let own = match stx.view() {
            SyntaxView::Node { info: i, args, .. } => {
                info(i) && args.iter().all(|a| self.has(a, known))
            }
            SyntaxView::Atom { info: i, .. } | SyntaxView::Ident { info: i, .. } => info(i),
            _ => true,
        };
        own || known(stx)
    }
}

/// Whether the syntax `whole` has the very object `part` in it.
fn has_part(whole: &Syntax, part: &Syntax) -> bool {
    whole.as_obj().ptr_eq(part.as_obj())
        || matches!(whole.view(), SyntaxView::Node { args, .. } if args.iter().any(|a| has_part(a, part)))
}

/// The command being elaborated, which stands at `own`, leaves the scopes `now`, which were `before`: an option can have a syntax
/// ([`look_at_options`]). Slean moves the `variable`s and the attributes there with an edit, by where they say that they stand. One that
/// says another place than the command's own was made up, unless it's made of what was there before (`variable {n}` of an `(n : Nat)`).
/// A fresh name there counts as one whose number shows, as any that a command leaves behind.
pub fn look_at_scopes(before: &List<Scope>, now: &List<Scope>, own: Option<Own>) {
    if !slean_record::active() || before.as_obj().ptr_eq(now.as_obj()) {
        return;
    }
    fn placed(scope: &Scope) -> impl Iterator<Item = &TSyntax> {
        scope.var_decls().iter().chain(scope.attrs().iter())
    }
    // (a program can put one of its fresh names into any part of a scope: an option, an open name, the namespace)
    let mut kept = Kept::default();
    let is_new = |scope: &&Scope| !before.iter().any(|old| old.as_obj().ptr_eq(scope.as_obj()));
    for scope in now.iter().filter(is_new) {
        kept.look_for_a_number(scope.as_obj());
    }
    kept.a_number();
    for scope in now.iter() {
        let was = |of: &Scope| of.opts().as_obj().ptr_eq(scope.opts().as_obj());
        if !before.iter().any(was) {
            look_at_options(scope.opts());
        }
        let known = |stx: &Syntax| {
            before
                .iter()
                .flat_map(placed)
                .any(|old| has_part(old.raw(), stx))
        };
        let own = |stx: &TSyntax| match own {
            Some(own) => own.has(stx.raw(), &known),
            None => known(stx.raw()),
        };
        let kept = |stx: &TSyntax| {
            let same = |old: &TSyntax| old.as_obj().ptr_eq(stx.as_obj());
            before.iter().flat_map(placed).any(same)
        };
        if !placed(scope).all(|stx| kept(stx) || own(stx)) {
            super::batch::log("a command keeps a variable that says another place than its own");
            raw_fields::read_of_the_file(Reads::Place);
        }
    }
}

/// The command being elaborated leaves `opts` for the commands below it, or for what will be worked out of a constant: a program
/// can put a syntax there, whose places stay as they are now, or one of its fresh names.
pub fn look_at_options(opts: &Options) {
    if !slean_record::active() {
        return;
    }
    let mut kept = Kept::default();
    kept.look_for_a_number(opts.as_obj());
    kept.a_number();
    if crate::data::data::options::holds_a_syntax(opts) {
        kept.place = true;
        let _ = kept_in(opts.as_obj(), || None, &mut kept);
        kept.of_a_syntax("a syntax with its place in an option");
    }
}

/// What says where something stands in the file, of what [`kept_in`] looked through, or has a number that the command's fresh names have there.
struct Kept {
    /// By its bytes.
    place: bool,
    /// By its lines.
    line: bool,
    /// The file's text itself.
    text: bool,
    /// What the numbers of the command's fresh names begin with, where nobody has noted yet that one shows.
    own_from: Option<u64>,
    /// One of them, or the generator that has the next one.
    number: bool,
    /// The generator that the file's own auxiliary declarations are counted with.
    auxiliary: bool,
}

impl Default for Kept {
    fn default() -> Kept {
        Kept {
            place: false,
            line: false,
            text: false,
            own_from: slean_base::numbers::from(),
            number: false,
            auxiliary: false,
        }
    }
}

impl Kept {
    /// Whether `n` is one of the command's fresh names, or made of one.
    fn is_numbered(&self, n: &Name) -> bool {
        let is = |first| lean_types::names::has_number(n, first);
        self.own_from.is_some_and(is)
    }

    /// Looks in all of `o` for one of the command's fresh names.
    fn look_for_a_number(&mut self, o: &Obj) {
        let has = |first| lean_obj::numbers::has_number(o, first);
        self.number |= self.own_from.is_some_and(has);
    }

    /// The command being elaborated keeps one of its fresh names, if there's one.
    fn a_number(&self) {
        if self.number {
            super::batch::log("a command keeps a fresh name");
            slean_base::numbers::shows();
        }
        if self.auxiliary {
            super::batch::log("a command keeps its generator of auxiliary names");
            slean_base::numbers::auxiliary_shows();
        }
    }

    /// The command being elaborated keeps `what`, if there's a syntax with its place in it. One that the parser made has the file's whole text with it, which
    /// an edit changes also where it moves nothing.
    fn of_a_syntax(&self, what: &str) {
        if !self.place {
            return;
        }
        super::batch::log(&format!("a command keeps {what}"));
        raw_fields::read_of_the_file(Reads::Place);
        if self.text {
            super::batch::log("a command keeps the file's text");
            raw_fields::read_of_the_file(Reads::File);
        }
    }
}

/// Whether the widget `w` of a command that's given back may say another place than a run on the new text would, where lines moved (`lines`)
/// or only the bytes behind the edit. What a program put into its own it had from what its code read, and where that was a place that moved the
/// command isn't given back (FR30), unless the properties are only made when the editor asks for them, of something that holds one. Lean's
/// suggestions are made by slean's code, which tells nothing, and have the lines of a range.
pub fn widget_may_move(w: &Obj, lines: bool) -> bool {
    match raw_fields::place_in_widget(w) {
        None => false,
        Some(Reads::Line) => lines,
        Some(_) => {
            let mut kept = Kept::default();
            let props = w.ctor().and_then(|w| w.fields().get(1).cloned());
            let what = props.map(|props| kept_in(&props, || None, &mut kept));
            what != Some(None) || kept.place || kept.line || kept.text
        }
    }
}

/// What `given` holds of the kind and the state before it, which some of it can be taken from, doesn't; and in `kept` whether it
/// holds places.
fn kept_in(
    given: &Obj,
    before: impl FnOnce() -> Option<Obj>,
    kept: &mut Kept,
) -> Option<&'static str> {
    // (what's persistent was imported, or made by an initializer)
    let nothing = |o: &Obj| o.rc() == 0 || lean_obj::closure::is_plain_function(o);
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
            Node::Ctor { .. } if raw_fields::is_place_of_syntax(&new) => {
                kept.place = true;
                // (one that the parser made has the whole text in it)
                kept.text |= raw_fields::is_original(&new);
            }
            Node::Ctor { .. } if raw_fields::is_declaration_range(&new) => kept.line = true,
            Node::Ctor { .. } if raw_fields::is_part_of_a_text(&new) => kept.text = true,
            Node::Ctor { .. } if raw_fields::is_file_map(&new) => kept.text = true,
            _ => {
                kept.number |= kept
                    .own_from
                    .is_some_and(|first| lean_obj::numbers::is_numbered(&new, first));
                kept.auxiliary |= lean_obj::numbers::is_auxiliary(&new);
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
        Node::Closure { fun, fixed, .. } => lean_obj::states::received(fun, fixed),
        _ => &[],
    }
}
