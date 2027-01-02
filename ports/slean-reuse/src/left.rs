//! spec 043 FR31: what a command leaves to the commands below it, and what two runs of an edited one left otherwise. Every
//! structure that is handed on is taken apart here by the names of all its fields, without `..`: a field that another Lean adds
//! doesn't compile until somebody has said how it's compared, or why it needn't be.

use super::lean::{changed_part, known_by_declaration, same_by_name};
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::containers::ListView;
use lean_types::init::prelude::Name;
use lean_types::lean::const_map::ConstMapApi;
use lean_types::lean::elab::command::scope::{Scope, ScopeView};
use lean_types::lean::elab::command::{State as CmdState, StateView};
use lean_types::lean::elab::info_tree::types::InfoStateView;
use lean_types::lean::environment::{
    AsyncConst, AsyncConstApi, AsyncConstView, AsyncConstantInfoView, AsyncConsts, AsyncConstsView,
    ConstantKind, EnvExtension, KernelEnvironment, KernelEnvironmentView, LeanEnvironment,
    LeanEnvironmentView, RealizationContext, RealizationContextView,
};
use lean_types::lean::parser::module::{ModuleParserState, ModuleParserStateView};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use slean_lean::env::environment::{
    aconsts_get, async_consts_find, env_extensions, ext_key, local_realization_ctxs,
    worked_out_by_a_program,
};
use slean_lean::reuse::kept::{MOD_USES, same};
use slean_record::{ConstPart, Fp, keyed};
use slean_rt::containers::const_map::ConstMapExt as _;
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{PersistentHashMapExt as _, TreeMapExt as _};
use std::collections::{HashMap, HashSet};

/// Whether the parser goes on alike from `was` and `now`, but for where it stands: whether it still recovers from a command that didn't
/// parse, and then says nothing of letters that are no command, and from where on the next command has what stands before it, if it's the file's
/// first.
pub fn parses_alike([was, now]: [&ModuleParserState; 2]) -> bool {
    let [was, now] = [was, now].map(|s| {
        let ModuleParserStateView {
            // (that's the edit's place)
            pos: _,
            recovering,
            leading_start_pos_q,
            _p: _,
        } = s.view();
        let leading = leading_start_pos_q.get().map(|p| p.byte_idx().clone());
        (recovering, leading)
    });
    was == now
}

/// What a command's state hands on, as [`changes`](super::lean::changes) compares it.
pub struct Handed<'a> {
    pub env: &'a LeanEnvironment,
    pub scopes: &'a lean_types::List<Scope>,
    /// The generators of fresh ids, macro scopes and auxiliary declaration names.
    pub names: [&'a Obj; 3],
    pub max_rec_depth: &'a Nat,
    /// Whether info trees are kept.
    pub info_trees: bool,
    /// What the stateful linters hand on, once they're through.
    pub linter_states: Option<&'a lean_types::Task<LArray<Obj>>>,
}

pub fn handed(state: &CmdState) -> Handed<'_> {
    let StateView {
        env,
        // Each command begins with none of these.
        messages: _,
        trace_state: _,
        snapshot_tasks: _,
        code_quality_entry_tasks: _,
        scopes,
        // ([`super::lean::quot_contexts`])
        used_quot_ctxts: _,
        next_macro_scope,
        max_rec_depth,
        ngen,
        aux_decl_n_gen,
        info_state,
        prev_linter_states,
        _p: _,
    } = state.view();
    let InfoStateView {
        enabled,
        // Nor with these.
        assignment: _,
        lazy_assignment: _,
        trees: _,
        _p: _,
    } = info_state.view();
    Handed {
        env,
        scopes,
        names: [
            ngen.as_obj(),
            next_macro_scope.as_obj(),
            aux_decl_n_gen.as_obj(),
        ],
        max_rec_depth,
        info_trees: enabled,
        linter_states: prev_linter_states.get(),
    }
}

/// Whether two scopes are the same up to the source positions of the syntax that they hold (`variable` binders, `attribute` instances,
/// compared by `Syntax.structEq`).
pub fn same_scope(was: &Scope, now: &Scope) -> bool {
    let parts = |s: &Scope| {
        let ScopeView {
            header,
            opts,
            curr_namespace,
            open_decls,
            level_names,
            var_decls,
            var_u_ids,
            included_vars,
            omitted_vars,
            is_noncomputable,
            is_public,
            is_meta,
            attrs,
            _p: _,
        } = s.view();
        let objects = [
            header.as_obj(),
            opts.as_obj(),
            curr_namespace.as_obj(),
            open_decls.as_obj(),
            level_names.as_obj(),
            var_u_ids.as_obj(),
            included_vars.as_obj(),
            omitted_vars.as_obj(),
        ]
        .map(Clone::clone);
        let syntax: [Vec<_>; 2] = [
            var_decls.iter().cloned().collect(),
            attrs.iter().cloned().collect(),
        ];
        (objects, [is_noncomputable, is_public, is_meta], syntax)
    };
    let (was, now) = (parts(was), parts(now));
    let same_syntax = |a: &lean_types::init::prelude::TSyntax,
                       b: &lean_types::init::prelude::TSyntax| {
        use lean_types::init::prelude::TSyntaxApi as _;
        slean_init::core_data::init::meta::defs::syntax_struct_eq(a.raw(), b.raw())
    };
    was.0.iter().zip(&now.0).all(|(a, b)| same(a, b))
        && was.1 == now.1
        && was
            .2
            .iter()
            .zip(&now.2)
            .all(|(a, b)| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same_syntax(a, b)))
}

/// An environment's fields, by how two of them are compared.
struct Fields<'a> {
    /// What nothing below can be told by where it's another: how the environment is used, what it has of the imports, and what the kernel
    /// counted (there with `diagnostics` alone, for the next command).
    others: Vec<Obj>,
    /// What Lean counts: a program that asks makes a volatile read.
    counts: Vec<Obj>,
    /// The file's constants, on the private side and on the public one.
    consts: [&'a AsyncConsts; 2],
    /// The one that the kernel checks in, with the constants that a proof's own task added.
    checked: &'a KernelEnvironment,
    /// Extensions' states where the environment keeps them: `local` and `mainOnly` ones, and `sync` and `async` ones.
    states: [&'a LArray<Obj>; 2],
    /// What's kept with the file's constants for what is worked out of them later.
    contexts: &'a TreeMap<Name, RealizationContext>,
}

fn fields(env: &LeanEnvironment) -> Fields<'_> {
    let LeanEnvironmentView {
        base,
        server_base_exts,
        checked,
        async_consts_map,
        async_ctx_q,
        import_realization_ctx_q,
        // [`local_realization_ctxs`]
        local_realization_ctx_map: _,
        // (what's worked out is a constant of the checked environment as well)
        all_realizations: _,
        is_exporting,
        is_recording_deps,
        // (an instance that was found is given again only where the counts are the same)
        synth_cache_raw_q: _,
        decl_change_log,
        recording_const_gen,
        const_added_gens,
        const_gen,
        _p: _,
    } = env.view();
    let mut others = vec![
        Obj::boxed(usize::from(is_exporting) | usize::from(is_recording_deps) << 1),
        async_ctx_q.as_obj().clone(),
        server_base_exts.as_obj().clone(),
        match import_realization_ctx_q.get().map(|ctx| ctx.view()) {
            // (what's been worked out of the imports' constants so far is compared by who is given it: [`slean_lean::env::journal::is_a_programs`])
            Some(RealizationContextView {
                env,
                opts,
                realize_map_ref: _,
                _p: _,
            }) => LArray::from_vec(vec![env.as_obj().clone(), opts.as_obj().clone()]).into_obj(),
            None => Obj::boxed(0),
        },
        base.private().constants_unrecorded().as_obj().clone(),
    ];
    {
        let KernelEnvironmentView {
            constants_unrecorded,
            quot_init,
            diagnostics,
            imported_extra_consts,
            // (nobody looks at these: a journal is there, where one is kept)
            extensions: _,
            ir_base_exts,
            ext_gens,
            tracked_gen,
            header,
            _p: _,
        } = base.public().view();
        others.extend([
            constants_unrecorded.as_obj().clone(),
            Obj::boxed(quot_init.into()),
            diagnostics.as_obj().clone(),
            imported_extra_consts.as_obj().clone(),
            ir_base_exts.as_obj().clone(),
            ext_gens.as_obj().clone(),
            tracked_gen.as_obj().clone(),
            header.as_obj().clone(),
        ]);
    }
    let mut counts = vec![
        const_gen.as_obj().clone(),
        const_added_gens.clone(),
        recording_const_gen.as_obj().clone(),
        decl_change_log.as_obj().clone(),
    ];
    let checked = checked.get();
    let states = [base.private(), checked].map(|kernel| {
        let KernelEnvironmentView {
            constants_unrecorded,
            quot_init,
            diagnostics,
            imported_extra_consts,
            extensions,
            ir_base_exts,
            ext_gens,
            tracked_gen,
            header,
            _p: _,
        } = kernel.view();
        others.extend([
            // (the file's own: `consts` and `checked`)
            constants_unrecorded.map1().as_obj().clone(),
            Obj::boxed(quot_init.into()),
            diagnostics.as_obj().clone(),
            imported_extra_consts.as_obj().clone(),
            ir_base_exts.as_obj().clone(),
            header.as_obj().clone(),
        ]);
        counts.extend([ext_gens.as_obj().clone(), tracked_gen.as_obj().clone()]);
        extensions
    });
    Fields {
        others,
        counts,
        consts: [async_consts_map.private(), async_consts_map.public()],
        checked,
        states,
        contexts: local_realization_ctxs(env),
    }
}

fn alike(was: &[Obj], now: &[Obj]) -> bool {
    was.iter().zip(now).all(|(a, b)| same(a, b))
}

/// The state at the index of `ext`.
fn state_of(states: &LArray<Obj>, ext: &EnvExtension<Obj>) -> Option<Obj> {
    ext.idx().to_small().and_then(|i| states.get(i).cloned())
}

/// The constants that `of` has and `before` hadn't, the last one first, and whether it has all of those as well. (A state that an earlier
/// edit was put into has a list of its own, of the constants from before.)
fn added(of: &AsyncConsts, before: &AsyncConsts) -> (Vec<AsyncConst>, bool) {
    let list = |of: &AsyncConsts| {
        let AsyncConstsView {
            size,
            rev_list,
            // (the same constants by their names)
            map: _,
            normalized_trie: _,
            _p: _,
        } = of.view();
        (size.clone(), rev_list.clone())
    };
    let ((_, mut left), (size, end)) = (list(of), list(before));
    let (mut added, mut kept) = (Vec::new(), 0);
    while !left.as_obj().ptr_eq(end.as_obj()) {
        let ListView::Cons { head, tail } = left.view() else {
            return (added, size == Nat::small(kept));
        };
        match async_consts_find(before, head.const_info().name()) {
            Some(was) if was.as_obj().ptr_eq(head.as_obj()) => kept += 1,
            _ => added.push(head.clone()),
        }
        let tail = tail.clone();
        left = tail;
    }
    (added, true)
}

/// The first part of a constant that's another ([`changed_part`]), each pair of objects compared once: the kernel has mostly the very
/// same as the elaborator. (Both runs' environments hold them meanwhile, so that no other gets an address.)
#[derive(Default)]
pub(super) struct Parts(HashMap<[usize; 2], Option<ConstPart>>);

impl Parts {
    pub fn changed(&mut self, was: &Obj, now: &Obj) -> Option<ConstPart> {
        let (Some(a), Some(b)) = (was.ctor(), now.ctor()) else {
            return changed_part(was, now);
        };
        if a.tag() != b.tag() {
            return Some(ConstPart::Kind);
        }
        let at = [a.field(0).addr(), b.field(0).addr()];
        let changed = || changed_part(was, now);
        *self.0.entry(at).or_insert_with(changed)
    }
}

/// A constant that the elaborator has otherwise after the second run.
pub(super) struct Otherwise {
    pub name: Name,
    /// The first part of it that's another.
    pub part: ConstPart,
    pub theorem: bool,
    /// Whether it was made on another's branch, a proof's own.
    pub nested: bool,
}

/// What two runs of a command left otherwise in the environment, beside extensions' states and what the kernel has ([`compared`]).
#[derive(Default)]
pub(super) struct Compared {
    /// The constants that each of the two added, by the environments' own lists of them.
    pub added: [Vec<Name>; 2],
    /// Whether the two did that in another order, which who goes through all of them sees.
    pub reordered: bool,
    /// Whether the constants on their own branch are others, or came in another order there.
    pub own_set: bool,
    pub changed: Vec<Otherwise>,
    /// Extensions whose states a constant left otherwise on the branch that it was made on, each with the constant.
    pub branches: HashSet<(Fp, Fp)>,
    /// Whether what Lean counts there is another number.
    pub counts_moved: bool,
}

/// What `was` and `now` differ in, which two runs of a command left that began in `before`. An error where one is another environment
/// altogether: no command below can go by the one in the place of the other.
pub(super) fn compared(
    before: &LeanEnvironment,
    ends: [&LeanEnvironment; 2],
    parts: &mut Parts,
) -> Result<Compared, String> {
    let (before, [was, now]) = (fields(before), ends.map(fields));
    if !alike(&was.others, &now.others) {
        return Err(
            "the edit leaves another environment, or what the kernel counted changed".into(),
        );
    }
    let mut constants = Constants {
        before: before.consts,
        private: now.consts[0],
        parts,
        seen: HashSet::new(),
        found: Compared {
            counts_moved: !alike(&was.counts, &now.counts),
            ..Compared::default()
        },
    };
    for side in 0..2 {
        let (added, all) = constants.side(side, [was.consts[side], now.consts[side]], false);
        if !all {
            return Err("the edited command took constants from before it away".into());
        }
        if side == 0 {
            constants.found.added = added;
        }
    }
    // (what a proof had worked out for a constant above the edit)
    let [was, now] =
        ends.map(|env| TreeMap::<Name, AsyncConst>::cast_ref(env.all_realizations().get()).clone());
    if !was.as_obj().ptr_eq(now.as_obj()) {
        now.foldl((), |(), name, now| {
            if let Some(was) = was.get(quick_cmp, name) {
                constants.one(0, [was, now], true);
            }
        });
    }
    Ok(constants.found)
}

/// The comparison of two runs' constants.
struct Constants<'a> {
    before: [&'a AsyncConsts; 2],
    /// The second run's, with what each of them is: a public side can have a theorem as an axiom.
    private: &'a AsyncConsts,
    parts: &'a mut Parts,
    /// The pairs that were looked at. (A branch has the constants from before it, too, and each of these its own. What's one object in
    /// both, as all from above the edit is, isn't looked at.)
    seen: HashSet<[usize; 2]>,
    found: Compared,
}

impl Constants<'_> {
    /// The constants of a side, the private one or the public one, in both runs: what each added, and whether both have all those from
    /// before.
    fn side(
        &mut self,
        side: usize,
        [was, now]: [&AsyncConsts; 2],
        nested: bool,
    ) -> ([Vec<Name>; 2], bool) {
        let before = self.before[side];
        let ((mut x, x_all), (mut y, y_all)) = (added(was, before), added(now, before));
        if nested {
            // (A branch goes on from what was there when it was made. What's of an earlier version of a constant from before is no other
            // one: who asks for that name finds the file's.)
            let own = |c: &AsyncConst| async_consts_find(before, c.const_info().name()).is_none();
            x.retain(own);
            y.retain(own);
        }
        let name = |c: &AsyncConst| c.const_info().name().clone();
        let names = [&x, &y].map(|all| all.iter().map(name).collect::<Vec<_>>());
        self.found.reordered |= names[0] != names[1];
        self.found.own_set |= !nested && names[0] != names[1];
        for now in &y {
            if let Some(was) = async_consts_find(was, now.const_info().name()) {
                self.one(side, [was, now], nested);
            }
        }
        (names, x_all && y_all)
    }

    /// One constant on that side, with what it left on the branch that it was made on, and the constants that were made there.
    fn one(&mut self, side: usize, both: [&AsyncConst; 2], nested: bool) {
        let [was, now] = both.map(|c| c.as_obj());
        if was.ptr_eq(now) || !self.seen.insert([was.addr(), now.addr()]) {
            return;
        }
        let views = both.map(|c| {
            let AsyncConstView {
                const_info,
                exts_q,
                aconsts_impl: _,
                is_realized,
                _p: _,
            } = c.view();
            let AsyncConstantInfoView {
                name,
                kind,
                sig,
                const_info_unrecorded,
                _p: _,
            } = const_info.view();
            let states = exts_q.get().map(|exts| exts.get());
            let info = const_info_unrecorded.get();
            ((name, info, states), (kind, is_realized), sig.get())
        });
        let [((_, was, was_states), ..), ((name, now, states), ..)] = &views;
        let part = if views[0].1 != views[1].1 {
            Some(ConstPart::Kind)
        } else if !same(views[0].2.as_obj(), views[1].2.as_obj()) {
            // (all that's said of a theorem whose proof doesn't parse: its constant is the same for all of these)
            Some(ConstPart::Interface)
        } else {
            self.parts.changed(was.as_obj(), now.as_obj())
        };
        if let Some(part) = part {
            let kind = |c: &AsyncConst| c.const_info().kind() == ConstantKind::Thm;
            let theorem = async_consts_find(self.private, name).map_or(kind(both[1]), kind);
            self.found.changed.push(Otherwise {
                name: (*name).clone(),
                part,
                theorem,
                nested,
            });
        }
        if was_states.is_some() || states.is_some() {
            let of = keyed::name_fp(name);
            for ext in env_extensions().iter() {
                let at = |states: &Option<&LArray<Obj>>| state_of((*states)?, ext);
                let alike = match (at(was_states), at(states)) {
                    (Some(a), Some(b)) => same(&a, &b) || same_by_name(ext_key(ext), [&a, &b]),
                    (None, None) => true,
                    _ => false,
                };
                if !alike {
                    self.found.branches.insert((ext_key(ext), of));
                }
            }
        }
        let [was, now] = both.map(aconsts_get);
        self.side(side, [&was, &now], true);
    }
}

/// The constants with which `ends`, left by two runs of a command that began in `before`, keep something else for what's worked out of them
/// later: nothing, or another environment, or other options. Or what a program has worked out of them.
pub(super) fn kept_otherwise(before: &LeanEnvironment, ends: [&LeanEnvironment; 2]) -> HashSet<Fp> {
    let mut found = kept_elsewhere(before, ends, same);
    let [was, now] = ends.map(local_realization_ctxs);
    now.foldl((), |(), name, ctx| {
        // (Something is worked out once, by whoever asks first. A program of the edited commands can have done that, and not as Lean would
        // have for a command below.)
        let is_new = |was: &RealizationContext| !was.as_obj().ptr_eq(ctx.as_obj());
        let was = was.get(quick_cmp, name);
        if was.is_some_and(|was| is_new(was) && worked_out_by_a_program(ctx)) {
            found.insert(keyed::name_fp(name));
        }
    });
    found
}

/// Whether two objects have the same content, and functions in them run the same (`Walk::runs`).
pub fn runs_alike(a: &Obj, b: &Obj) -> bool {
    let walk = lean_obj::graph::Walk::new(slean_lean::reuse::kept::COMPARED);
    walk.closures().thunks().runs().same(a, b)
}

/// [`kept_otherwise`], whatever was worked out of them so far; `same`: whether two states have the same content.
pub fn kept_elsewhere(
    before: &LeanEnvironment,
    ends: [&LeanEnvironment; 2],
    same: fn(&Obj, &Obj) -> bool,
) -> HashSet<Fp> {
    let mut found = HashSet::new();
    let [was, now] = ends.map(local_realization_ctxs);
    if was.as_obj().ptr_eq(now.as_obj()) {
        return found;
    }
    let runs = Runs {
        before: fields(before),
        ends: ends.map(fields),
        enabled: [was, now].map(|all| {
            let before = local_realization_ctxs(before);
            all.foldl(Vec::new(), |mut own, name, _| {
                if !before.contains(quick_cmp, name) {
                    own.push(name.clone());
                }
                own
            })
        }),
        compared: HashMap::new().into(),
        same,
    };
    was.foldl((), |(), name, was| {
        if !(now.get(quick_cmp, name)).is_some_and(|now| runs.kept_alike([was, now])) {
            found.insert(keyed::name_fp(name));
        }
    });
    now.foldl((), |(), name, _| {
        if !was.contains(quick_cmp, name) {
            found.insert(keyed::name_fp(name));
        }
    });
    found
}

/// Two runs of a command, for the environments that they enabled their constants in ([`kept_otherwise`]).
struct Runs<'a> {
    before: Fields<'a>,
    ends: [Fields<'a>; 2],
    /// The constants that each enabled.
    enabled: [Vec<Name>; 2],
    /// What two such environments have, by its address in each, and whether that's alike: a type's constructors are all enabled in one.
    compared: std::cell::RefCell<HashMap<[usize; 2], bool>>,
    /// Whether two states have the same content.
    same: fn(&Obj, &Obj) -> bool,
}

impl Runs<'_> {
    /// Whether nobody can tell what the two runs keep with a constant of theirs, for what's worked out of it later: the options, and the
    /// environment that it was enabled in, which is compared by all its fields as the one in the end is. What an edit changes there of a
    /// constant, of a declaration's place or of an extension's state, and is the same in the end, is told by itself.
    fn kept_alike(&self, [was, now]: [&RealizationContext; 2]) -> bool {
        if was.as_obj().ptr_eq(now.as_obj()) {
            return true;
        }
        let [(was_opts, was), (opts, now)] = [was, now].map(|ctx| {
            let RealizationContextView {
                env,
                opts,
                // (what's been worked out so far: Lean's own is the same whoever asked, and whoever is given a program's is elaborated again)
                realize_map_ref: _,
                _p: _,
            } = ctx.view();
            // (`RealizationContext` is private: its saved environment is one)
            (opts, LeanEnvironment::cast_ref(env.as_obj()))
        });
        let [x, y] = [was, now].map(fields);
        same(was_opts.as_obj(), opts.as_obj())
            && alike(&x.others, &y.others)
            && (0..2).all(|side| self.consts_alike(side, [x.consts[side], y.consts[side]]))
            && self.checked_alike([x.checked, y.checked])
            && self.enabled_alike([x.contexts, y.contexts])
            && (0..2).all(|kernel| self.states_alike(kernel, [x.states[kernel], y.states[kernel]]))
    }

    /// `f`, once for two objects of these environments.
    fn once<T: Value>(&self, [x, y]: [&T; 2], f: impl FnOnce() -> bool) -> bool {
        let (x, y) = (x.as_obj(), y.as_obj());
        if x.ptr_eq(y) {
            return true;
        }
        let at = [x.addr(), y.addr()];
        let known = self.compared.borrow().get(&at).copied();
        known.unwrap_or_else(|| {
            let is = f();
            self.compared.borrow_mut().insert(at, is);
            is
        })
    }

    fn consts_alike(&self, side: usize, here: [&AsyncConsts; 2]) -> bool {
        self.once(here, || {
            let own = [0, 1].map(|run| added(here[run], self.before.consts[side]));
            let [(x, true), (y, true)] = own else {
                return false;
            };
            // (in the same order, too)
            let told = |(x, y): (&AsyncConst, &AsyncConst)| {
                let name = x.const_info().name();
                let end = |run: usize| async_consts_find(self.ends[run].consts[side], name);
                let ends = [end(0), end(1)].map(|c| c.map(|c| c.as_obj()));
                name == y.const_info().name() && told_by_name([x.as_obj(), y.as_obj()], ends)
            };
            x.len() == y.len() && x.iter().zip(&y).all(told)
        })
    }

    /// (Nothing is taken out of a kernel's environment, and none is another's: [`Fields::others`], and the constants above.)
    fn checked_alike(&self, here: [&KernelEnvironment; 2]) -> bool {
        let local = |of: &KernelEnvironment| of.constants_unrecorded().local().clone();
        self.once(here, || {
            let own = |of: &KernelEnvironment| {
                let (mut own, before) = (Known::new(), local(self.before.checked));
                local(of).added_since(&before, |name, c| {
                    // (one of the same content, too: a state that an edit was put into keeps what both runs had alike)
                    let was = before.find(name).map(|was| was.as_obj());
                    if !was.is_some_and(|was| same(was, c.as_obj())) {
                        own.insert(name.clone(), c.as_obj().clone());
                    }
                });
                own
            };
            let ends = [0, 1].map(|run| local(self.ends[run].checked));
            let end = |run: usize, name: &Name| ends[run].find(name).map(|c| c.as_obj().clone());
            alike_by_name([&own(here[0]), &own(here[1])], end)
        })
    }

    /// Whether the same constants were enabled there before. (A context is put in once, and stays: what's there of each is what its run
    /// left in the end.)
    fn enabled_alike(&self, here: [&TreeMap<Name, RealizationContext>; 2]) -> bool {
        let own = |run: usize| {
            let has = |name: &&Name| here[run].contains(quick_cmp, name);
            let own: HashSet<&Name> = self.enabled[run].iter().filter(has).collect();
            let before = self
                .before
                .contexts
                .size()
                .add(&Nat::from_u64(own.len() as u64));
            (here[run].size() == before).then_some(own)
        };
        matches!((own(0), own(1)), (Some(x), Some(y)) if x == y)
    }

    fn states_alike(&self, kernel: usize, here: [&LArray<Obj>; 2]) -> bool {
        self.once(here, || {
            env_extensions().iter().all(|ext| {
                let end = [0, 1].map(|run| state_of(self.ends[run].states[kernel], ext));
                match (state_of(here[0], ext), state_of(here[1], ext)) {
                    (Some(x), Some(y)) => {
                        self.once([&x, &y], || state_alike(ext, [&x, &y], &end, self.same))
                    }
                    (None, None) => true,
                    _ => false,
                }
            })
        })
    }
}

/// Something by names.
type Known = HashMap<Name, Obj>;

/// Whether `x` and `y`, which two runs had under a name in the environments that they enabled a constant in, are told by that name:
/// they are one, or each is what its run left under the name in the end, of which whoever reads it sees by itself that an edit
/// changed it.
fn told_by_name([x, y]: [&Obj; 2], ends: [Option<&Obj>; 2]) -> bool {
    let left = |here: &Obj, end: Option<&Obj>| end.is_some_and(|end| end.ptr_eq(here));
    x.ptr_eq(y) || (left(x, ends[0]) && left(y, ends[1]))
}

/// Whether `x` and `y` have the same names, each with something that's told by the name; `end` is what a run, the first or the second, left
/// under one.
fn alike_by_name([x, y]: [&Known; 2], end: impl Fn(usize, &Name) -> Option<Obj>) -> bool {
    let told = |(name, x): (&Name, &Obj)| {
        let y = y.get(name);
        y.is_some_and(|y| {
            let ends = [end(0, name), end(1, name)];
            told_by_name([x, y], [ends[0].as_ref(), ends[1].as_ref()])
        })
    };
    x.len() == y.len() && x.iter().all(told)
}

/// Whether nobody can tell the states `here` of `ext`, of which the two runs left `ends`.
fn state_alike(
    ext: &EnvExtension<Obj>,
    here: [&Obj; 2],
    ends: &[Option<Obj>; 2],
    same: fn(&Obj, &Obj) -> bool,
) -> bool {
    let ext = ext_key(ext);
    let alike = |a: &Obj, b: &Obj| same(a, b) || same_by_name(ext, [a, b]);
    if told_by_name(here, [ends[0].as_ref(), ends[1].as_ref()]) || alike(here[0], here[1]) {
        return true;
    }
    // Who reads all of a state sees by itself that an edit changed it, where it's another in the end, too.
    let [Some(was), Some(now)] = ends else {
        return false;
    };
    if alike(was, now) {
        return false;
    }
    // Of the modules that the file uses, nobody asks for one but to add none twice; and what's known of a declaration is told by its name.
    if ext == keyed::ext_fp(&lean_types::names::of(MOD_USES)) {
        return true;
    }
    let known = |state: &Obj| known_by_declaration(ext, state);
    let (Some(x), Some(y), Some(was), Some(now)) =
        (known(here[0]), known(here[1]), known(was), known(now))
    else {
        return false;
    };
    let ends = [was.1, now.1];
    same(&x.0, &y.0) && alike_by_name([&x.1, &y.1], |run, name| ends[run].get(name).cloned())
}
