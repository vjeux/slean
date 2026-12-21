//! Closed constants' values carried from one check to the next (spec 014 FR23).
//!
//! A worker made per declaration (the kernel on `addDecl`, spec 014 FR15) starts each check
//! with an empty session, so a closed constant whose value takes real work to reach (the global
//! environment of a program, which every fact about the program computes: Verified Zstd's
//! `globalenvC p`) is computed again by every check that unfolds it. A check that spends at
//! least [`MIN_STEPS`] steps bringing a constant applied to nothing to weak head normal form
//! notes it; when the check succeeds, that normal form is read back into a term (constants,
//! literals, sorts and projections, and applications of them: no closure, no free variable)
//! and kept with the buffers the next worker gets. A later check that unfolds the constant
//! evaluates the kept term instead of the constant's definition: a reduct of the constant
//! that this kernel's own reductions found, so a check accepts and rejects what it did before.
//!
//! The kept term names constants and universe levels by their store ids, which every later
//! check's overlay shares; ids of an overlay are never kept. A term is used only while what it
//! was computed from is what it was (spec 014 FR77): its constant ([`crate::EnvLoader::serial`])
//! and every constant of the file the check that kept it loaded
//! ([`crate::EnvLoader::loaded_locals`]), each still the constant it was then. The imports'
//! constants are the same in every environment of those imports (the loader's serial fixes them,
//! and the known store a check uses holds one set of imports). The constant's own identity is
//! not enough: two environments of the same imports can share one constant object whose value
//! names a constant they hold differently (meta code builds such environments), and the value
//! one computed would answer for the other. The kept terms are bounded ([`MAX_NODES`]).

use super::Vk;
use super::value::{BaseLevelId, BaseLevelsId, BaseNameId, Tag, V};
use crate::error::R;
use rustc_hash::FxHashMap;
use slean_term::*;
use std::sync::Arc;

/// The steps (whnf, unfolding, definitional-equality and inference misses) a constant's weak
/// head normal form must take before its value is kept: below this, computing it again costs
/// about what reading the kept term back does.
pub(crate) const MIN_STEPS: u64 = 4096;

/// The most nodes the kept terms hold together (each a few bytes past its children's
/// indexes), and one of them alone.
pub(crate) const MAX_NODES: usize = 1 << 21;
const MAX_ENTRY_NODES: usize = 1 << 20;

/// A node of a kept term; its children come before it. Every store id inside is typed as a
/// base-store id (`BaseNameId`/`BaseLevelsId`/`BaseLevelId`), making overlay IDs inside kept
/// terms unrepresentable at compile time (spec 014 FR20, FR23).
#[derive(Clone, Debug)]
enum Node {
    Const(BaseNameId, BaseLevelsId),
    App(u32, u32),
    Nat(u64),
    Big(Box<num_bigint::BigUint>),
    Str(Box<str>),
    Sort(BaseLevelId),
    Proj(BaseNameId, u32, u32),
}

/// A kept value: its term (the last node is the root), the constant's serial, and the file's
/// constants it may have been computed from with theirs (spec 014 FR77).
#[derive(Clone, Debug)]
struct Entry {
    nodes: Arc<[Node]>,
    serial: u64,
    deps: Arc<[(BaseNameId, u64)]>,
}

/// Why a value was not read back.
enum Unkept {
    /// It names an id of this session's overlay: a later check may keep it.
    Overlay,
    /// It is not data (a closure, a free variable) or too large: it is not tried again for
    /// this serial.
    Refused,
}

/// The kept values of closed constants ([`super::Buffers::keep_closed_values`]).
#[derive(Clone, Debug, Default)]
pub(crate) struct ClosedValues {
    /// Whether checks keep and use them (off unless the worker's owner turns it on).
    pub(crate) enabled: bool,
    entries: FxHashMap<(BaseNameId, BaseLevelsId), Entry>,
    /// The constants whose values were not kept, with the serial they were not kept for.
    refused: FxHashMap<(BaseNameId, BaseLevelsId), u64>,
    /// The nodes of every entry.
    nodes: usize,
    /// Checks' unfoldings answered by a kept value.
    pub(crate) hits: u64,
}

impl ClosedValues {
    /// The constants whose values are kept.
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }
}

/// A constant noted by a check: its levels, its weak head normal form and the steps that took.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Noted {
    name: BaseNameId,
    levels: BaseLevelsId,
    whnf: V,
    steps: u64,
}

impl Noted {
    /// The noted weak head normal form (spec 014 FR30's check after a rollback).
    #[cfg(debug_assertions)]
    pub(crate) fn whnf(&self) -> V {
        self.whnf
    }
}

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Vk<'a, OVERLAY, FLAT, L>
{
    /// The steps counted so far in this check.
    #[inline]
    pub(super) fn step_count(&self) -> u64 {
        self.steps + u64::from(self.poll_interval - self.poll_left)
    }

    /// Notes constant value `v`, whose weak head normal form `whnf` took the steps since
    /// `start` ([`Vk::step_count`]), when they were many.
    #[cold]
    pub(super) fn note_closed(&mut self, v: V, whnf: V, start: u64) {
        let steps = self.step_count().saturating_sub(start);
        if steps < MIN_STEPS {
            return;
        }
        let n = self.node(v);
        debug_assert_eq!(n.tag, Tag::Const);
        // Overlay ids are reassigned in every session: `BaseNameId`/`BaseLevelsId` reject them at
        // construction so they can never enter `closed_noted` or `ClosedValues` (spec 014 FR20, FR23).
        let (Some(name), Some(levels)) = (
            BaseNameId::new(NameId(n.a)),
            BaseLevelsId::new(LevelsId(n.b)),
        ) else {
            return;
        };
        self.closed_noted.push(Noted {
            name,
            levels,
            whnf,
            steps,
        });
    }

    /// The serial of constant `c`: the loader's ([`crate::EnvLoader::serial`]), none for the
    /// declaration's own constants; without a loader, 0 for one the environment holds (fixed
    /// for the worker's life).
    pub(super) fn closed_serial(&self, c: BaseNameId) -> Option<u64> {
        let raw = c.get();
        if L::LOADS {
            // The loader answers for the environment's constants too: it may hold one of the
            // file's own for a check.
            if self.own_consts.contains_key(&raw) {
                return None;
            }
            return self.loading.and_then(|l| l.loader().serial(raw));
        }
        self.env.get(raw).map(|_| 0)
    }

    /// After a successful check: keeps the values of the constants it noted, as far as
    /// [`MAX_NODES`] allows.
    pub(crate) fn keep_closed(&mut self) {
        if !self.closed.enabled {
            return;
        }
        let noted = std::mem::take(&mut self.closed_noted);
        if noted.is_empty() {
            return;
        }
        // What the noted values may have been computed from, besides their constants and the
        // imports (spec 014 FR77): none of them is kept when the loader cannot say.
        let Some(deps) = self.closed_deps() else {
            return;
        };
        for noted in noted {
            let key = (noted.name, noted.levels);
            if self.closed.entries.contains_key(&key) {
                continue;
            }
            let Some(serial) = self.closed_serial(noted.name) else {
                continue;
            };
            if self.closed.refused.get(&key) == Some(&serial) {
                continue;
            }
            // A value larger than the work it saves is not worth keeping.
            let budget = MAX_ENTRY_NODES
                .min(MAX_NODES.saturating_sub(self.closed.nodes))
                .min(usize::try_from(noted.steps.saturating_mul(4)).unwrap_or(usize::MAX));
            // The normal form's fields brought to data first (they are often still the
            // computations the check did not need), within four times the steps it took.
            let forced = self.force_data(noted.whnf, noted.steps.saturating_mul(4), budget);
            let read = forced.and_then(|v| self.read_back(v, budget));
            match read {
                Ok(nodes) => {
                    self.closed.nodes += nodes.len();
                    self.closed.entries.insert(
                        key,
                        Entry {
                            nodes: nodes.into(),
                            serial,
                            deps: deps.clone(),
                        },
                    );
                }
                Err(Unkept::Overlay) => {}
                Err(Unkept::Refused) => {
                    self.closed.refused.insert(key, serial);
                }
            }
        }
    }

    /// The constants of the file this check loaded, with their serials, as the kept values'
    /// dependencies (spec 014 FR77): `None` when the loader cannot vouch for one of them or one
    /// is named by an id of the overlay. Without a loader, the environment is the worker's, the
    /// same for its life: nothing else to check.
    fn closed_deps(&self) -> Option<Arc<[(BaseNameId, u64)]>> {
        if !L::LOADS {
            return Some(Arc::from([]));
        }
        let locals = self.loading?.loader().loaded_locals()?;
        let mut deps = Vec::with_capacity(locals.len());
        for (n, s) in locals {
            deps.push((BaseNameId::new(n)?, s));
        }
        deps.sort_unstable_by_key(|&(n, s)| (n.get().0, s));
        deps.dedup();
        Some(deps.into())
    }

    /// Whether the kept value's dependency `d`, of serial `s` when it was kept, is still that
    /// constant in this check's environment (spec 014 FR77): asked of the loader without
    /// loading it, and never for one of the check's own constants.
    fn closed_dep_holds(&self, d: BaseNameId, s: u64) -> bool {
        let raw = d.get();
        !self.own_consts.contains_key(&raw)
            && self
                .loading
                .is_some_and(|l| l.loader().holds(raw, s, &self.st))
    }

    /// The kept value of constant `c` at levels `ls`, evaluated: `None` when none is kept for
    /// the constant it is now (a stale one is dropped).
    #[cold]
    pub(super) fn closed_value(&mut self, c: NameId, ls: LevelsId) -> R<Option<V>> {
        let (Some(c), Some(ls)) = (BaseNameId::new(c), BaseLevelsId::new(ls)) else {
            return Ok(None);
        };
        let key = (c, ls);
        let Some(entry) = self.closed.entries.get(&key) else {
            return Ok(None);
        };
        let (nodes, deps, serial) = (entry.nodes.clone(), entry.deps.clone(), entry.serial);
        let current = self.closed_serial(c) == Some(serial)
            && deps.iter().all(|&(d, s)| self.closed_dep_holds(d, s));
        if !current {
            let entry = self.closed.entries.remove(&key).expect("present");
            self.closed.nodes -= entry.nodes.len();
            return Ok(None);
        }
        self.closed.hits += 1;
        let e = self.rebuild(&nodes);
        Ok(Some(self.eval(
            e,
            super::value::EnvId::EMPTY,
            super::value::Sub::ID,
        )?))
    }

    /// [`Vk::to_data`] of `v` within `steps` more counted steps (the check's own budget restored
    /// after).
    fn force_data(&mut self, v: V, steps: u64, budget: usize) -> Result<V, Unkept> {
        let saved = self.step_budget;
        self.steps = self.step_count();
        self.step_budget = self.steps.saturating_add(steps.max(MIN_STEPS));
        self.next_poll();
        let mut memo = FxHashMap::default();
        let mut nodes = 0;
        let r = self.to_data(v, &mut memo, &mut nodes, budget);
        self.steps = self.step_count();
        self.step_budget = saved;
        self.next_poll();
        r
    }

    /// Value `v` as data a kept term can hold: what weak head normalization reduces (a
    /// projection; an application of a definition, a recursor or a quotient constant) brought
    /// to its normal form, and the arguments of what that leaves (a constructor, an axiom, an
    /// opaque constant, a theorem applied) likewise. Each is a reduct the kernel's own rules
    /// give. A function, a free variable or a reduction that is stuck is refused.
    #[allow(clippy::indexing_slicing)] // the nodes and memo of the value this function walks
    fn to_data(
        &mut self,
        v: V,
        memo: &mut FxHashMap<V, V>,
        nodes: &mut usize,
        budget: usize,
    ) -> Result<V, Unkept> {
        if let Some(&r) = memo.get(&v) {
            return Ok(r);
        }
        if self.guard().is_err() {
            return Err(Unkept::Refused);
        }
        *nodes += 1;
        if *nodes > budget {
            return Err(Unkept::Refused);
        }
        let r = match self.tag(v) {
            Tag::Const | Tag::Sort | Tag::Nat | Tag::NatBig | Tag::Str => v,
            Tag::App | Tag::Proj => {
                let w = if self.reduces(v) {
                    self.whnf(v).map_err(|_| Unkept::Refused)?
                } else {
                    v
                };
                match self.tag(w) {
                    Tag::App if !self.reduces(w) => {
                        let head = V::of_field(self.node(w).a);
                        let args: smallvec::SmallVec<[V; 8]> =
                            smallvec::SmallVec::from_slice(self.spine_of(w));
                        let mut f = head;
                        for a in args {
                            let d = self.to_data(a, memo, nodes, budget)?;
                            f = self.mk_app(f, d);
                        }
                        f
                    }
                    Tag::Const | Tag::Sort | Tag::Nat | Tag::NatBig | Tag::Str => w,
                    _ => return Err(Unkept::Refused),
                }
            }
            _ => return Err(Unkept::Refused),
        };
        memo.insert(v, r);
        Ok(r)
    }

    /// Whether weak head normalization may reduce `v`: a projection, or an application whose
    /// head is no constant, or a definition, a recursor, a quotient constant or an unknown one.
    fn reduces(&self, v: V) -> bool {
        match self.tag(v) {
            Tag::Proj => true,
            Tag::App => {
                let h = V::of_field(self.node(v).a);
                if self.tag(h) != Tag::Const {
                    return true;
                }
                matches!(
                    self.decl(NameId(self.node(h).a)),
                    None | Some(
                        slean_term::decl::ConstantInfo::Defn(_)
                            | slean_term::decl::ConstantInfo::Rec(_)
                            | slean_term::decl::ConstantInfo::Quot(_)
                    )
                )
            }
            _ => false,
        }
    }

    /// Value `root` as a term: the nodes of the term it denotes, children first, sharing what
    /// the value shares; at most `budget` of them.
    #[allow(clippy::indexing_slicing)] // children are indexed before their parents (the walk's order)
    fn read_back(&self, root: V, budget: usize) -> Result<Vec<Node>, Unkept> {
        let mut out: Vec<Node> = Vec::new();
        let mut index: FxHashMap<V, u32> = FxHashMap::default();
        let mut stack: Vec<(V, bool)> = vec![(root, false)];
        while let Some((v, children_done)) = stack.pop() {
            if index.contains_key(&v) {
                continue;
            }
            let n = self.node(v);
            if !children_done {
                stack.push((v, true));
                match n.tag {
                    Tag::App => {
                        stack.push((V::of_field(n.a), false));
                        stack.extend(self.spine_of(v).iter().map(|&x| (x, false)));
                    }
                    Tag::Proj => stack.push((V::of_field(n.c), false)),
                    _ => {}
                }
                continue;
            }
            let node = match n.tag {
                Tag::Const => {
                    let c = BaseNameId::new(NameId(n.a)).ok_or(Unkept::Overlay)?;
                    let ls = BaseLevelsId::new(LevelsId(n.b)).ok_or(Unkept::Overlay)?;
                    Node::Const(c, ls)
                }
                Tag::Sort => {
                    let l = BaseLevelId::new(LevelId(n.a)).ok_or(Unkept::Overlay)?;
                    Node::Sort(l)
                }
                Tag::Nat => Node::Nat(u64::from(n.a) | (u64::from(n.b) << 32)),
                Tag::NatBig => Node::Big(Box::new(self.big(n.a).clone())),
                Tag::Str => Node::Str(self.st.str(StrId(n.a)).into()),
                Tag::Proj => {
                    let s = BaseNameId::new(NameId(n.a)).ok_or(Unkept::Overlay)?;
                    Node::Proj(s, n.b, index[&V::of_field(n.c)])
                }
                Tag::App => {
                    let mut f = index[&V::of_field(n.a)];
                    for &x in self.spine_of(v) {
                        out.push(Node::App(f, index[&x]));
                        f = (out.len() - 1) as u32;
                    }
                    index.insert(v, f);
                    if out.len() > budget {
                        return Err(Unkept::Refused);
                    }
                    continue;
                }
                Tag::Lam | Tag::Pi | Tag::PiTyped | Tag::FVar | Tag::Let => {
                    return Err(Unkept::Refused);
                }
            };
            out.push(node);
            index.insert(v, (out.len() - 1) as u32);
            if out.len() > budget {
                return Err(Unkept::Refused);
            }
        }
        Ok(out)
    }

    /// The term of kept nodes `nodes`, in the overlay.
    #[allow(clippy::indexing_slicing)] // a kept term's nodes name only nodes before them (`read_back`'s order)
    fn rebuild(&mut self, nodes: &[Node]) -> ExprId {
        let mut ids: Vec<ExprId> = Vec::with_capacity(nodes.len());
        for n in nodes {
            let e = match n {
                Node::Const(c, ls) => self.st.mk_const(c.get(), ls.get()),
                Node::App(f, a) => self.st.mk_app(ids[*f as usize], ids[*a as usize]),
                Node::Nat(k) => self.st.mk_nat_small(*k),
                Node::Big(b) => self.st.mk_nat_lit(b),
                Node::Str(s) => self.st.mk_str_lit(s),
                Node::Sort(l) => self.st.mk_sort(l.get()),
                Node::Proj(s, i, x) => self.st.mk_proj(s.get(), *i, ids[*x as usize]),
            };
            ids.push(e);
        }
        *ids.last().expect("a kept term has a root")
    }
}
