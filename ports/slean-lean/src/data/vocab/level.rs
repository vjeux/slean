//! Lean/Level.lean: universe levels, their cached data, offsets, normalization, equivalence and
//! `geq`, and parameter instantiation (the pretty printer stays Lean's).

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::level::{Level, LevelApi, LevelMVarId, LevelMVarIdApi, LevelView};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt;
use slean_rt::containers::name::{cmp as name_cmp, quick_cmp};
use std::cmp::Ordering;

type LOption<T> = lean_types::Option<T>;

fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}

/// `Nat.imax n m`: 0 when `m` is 0, else `max n m`.
#[lean_obj::lean_export("Lean.Nat.imax", boxed)]
pub fn nat_imax(n: &Nat, m: &Nat) -> Nat {
    if m.is_zero() {
        nat(0)
    } else if n >= m {
        n.clone()
    } else {
        m.clone()
    }
}

/// `Level.Data.hash`: the low 32 bits.
#[lean_obj::lean_export("Lean.Level.Data.hash", boxed)]
pub fn data_hash(c: u64) -> u64 {
    c as u32 as u64
}
/// `Level.Data.depth`: bits 40 and up.
#[lean_obj::lean_export("Lean.Level.Data.depth", boxed)]
pub fn data_depth(c: u64) -> u32 {
    (c >> 40) as u32
}
/// `Level.Data.hasMVar`: bit 32.
#[lean_obj::lean_export("Lean.Level.Data.hasMVar", boxed)]
pub fn data_has_mvar(c: u64) -> bool {
    (c >> 32) & 1 == 1
}
/// `Level.Data.hasParam`: bit 33.
#[lean_obj::lean_export("Lean.Level.Data.hasParam", boxed)]
pub fn data_has_param(c: u64) -> bool {
    (c >> 33) & 1 == 1
}
/// `Level.hash u`.
#[lean_obj::lean_export("Lean.Level.hash", boxed)]
pub fn hash(u: &Level) -> u64 {
    data_hash(u.data())
}
/// `Level.depth u`.
#[lean_obj::lean_export("Lean.Level.depth", boxed)]
pub fn depth(u: &Level) -> Nat {
    nat(data_depth(u.data()) as u64)
}
/// `Level.hasMVar u`.
#[lean_obj::lean_export("Lean.Level.hasMVar", boxed)]
pub fn has_mvar(u: &Level) -> bool {
    data_has_mvar(u.data())
}
/// `Level.hasParam u`.
#[lean_obj::lean_export("Lean.Level.hasParam", boxed)]
pub fn has_param(u: &Level) -> bool {
    data_has_param(u.data())
}
/// `Level.hashEx u` (`lean_level_hash`).
#[lean_obj::lean_export("Lean.Level.hashEx", symbol = "lean_level_hash", boxed)]
pub fn hash_ex(u: Level) -> u32 {
    u.data() as u32
}
/// `Level.hasMVarEx u` (`lean_level_has_mvar`).
#[lean_obj::lean_export("Lean.Level.hasMVarEx", symbol = "lean_level_has_mvar", boxed)]
pub fn has_mvar_ex(u: Level) -> bool {
    has_mvar(&u)
}
/// `Level.hasParamEx u` (`lean_level_has_param`).
#[lean_obj::lean_export("Lean.Level.hasParamEx", symbol = "lean_level_has_param", boxed)]
pub fn has_param_ex(u: Level) -> bool {
    has_param(&u)
}
/// `Level.depthEx u` (`lean_level_depth`).
#[lean_obj::lean_export("Lean.Level.depthEx", symbol = "lean_level_depth", boxed)]
pub fn depth_ex(u: Level) -> u32 {
    data_depth(u.data())
}

/// `mkLevelMVar mvarId`.
#[lean_obj::lean_export("Lean.mkLevelMVar")]
pub fn mk_level_mvar(m: LevelMVarId) -> Level {
    Level::mvar(m)
}
/// `mkLevelParam name`.
#[lean_obj::lean_export("Lean.mkLevelParam")]
pub fn mk_level_param(n: Name) -> Level {
    Level::param(n)
}
/// `mkLevelSucc u`.
#[lean_obj::lean_export("Lean.mkLevelSucc")]
pub fn mk_level_succ(u: Level) -> Level {
    Level::succ(u)
}
/// `mkLevelMax u v`.
#[lean_obj::lean_export("Lean.mkLevelMax")]
pub fn mk_level_max(u: Level, v: Level) -> Level {
    Level::max(u, v)
}
/// `mkLevelIMax u v`.
#[lean_obj::lean_export("Lean.mkLevelIMax")]
pub fn mk_level_imax(u: Level, v: Level) -> Level {
    Level::imax(u, v)
}
/// `mkLevelZeroEx ()` (`lean_level_mk_zero`).
#[lean_obj::lean_export(
    "Lean.mkLevelZeroEx",
    symbol = "lean_level_mk_zero",
    red_arg(void),
    red_arg_boxed
)]
pub fn mk_level_zero_ex(_u: Obj) -> Level {
    Level::zero()
}

/// `Level.isZero`.
#[lean_obj::lean_export("Lean.Level.isZero", boxed)]
pub fn is_zero(u: &Level) -> bool {
    matches!(u.view(), LevelView::Zero)
}
/// `Level.isSucc`.
#[lean_obj::lean_export("Lean.Level.isSucc", boxed)]
pub fn is_succ(u: &Level) -> bool {
    matches!(u.view(), LevelView::Succ { .. })
}
/// `Level.isMax`.
#[lean_obj::lean_export("Lean.Level.isMax", boxed)]
pub fn is_max(u: &Level) -> bool {
    matches!(u.view(), LevelView::Max { .. })
}
/// `Level.isIMax`.
#[lean_obj::lean_export("Lean.Level.isIMax", boxed)]
pub fn is_imax(u: &Level) -> bool {
    matches!(u.view(), LevelView::Imax { .. })
}
/// `Level.isMaxIMax`.
#[lean_obj::lean_export("Lean.Level.isMaxIMax", boxed)]
pub fn is_max_imax(u: &Level) -> bool {
    matches!(u.view(), LevelView::Max { .. } | LevelView::Imax { .. })
}
/// `Level.isParam`.
#[lean_obj::lean_export("Lean.Level.isParam", boxed)]
pub fn is_param(u: &Level) -> bool {
    matches!(u.view(), LevelView::Param { .. })
}
/// `Level.isMVar`.
#[lean_obj::lean_export("Lean.Level.isMVar", boxed)]
pub fn is_mvar(u: &Level) -> bool {
    matches!(u.view(), LevelView::Mvar { .. })
}
/// `Level.mvarId! u`; not a metavariable is the source's `panic!` (Lean/Level.lean:195), returning
/// `default` (the anonymous id). The entry is held compiled: the fallback must not call the
/// compiled `mvarId!`, which is this function once held entries are on.
#[lean_obj::lean_export("Lean.Level.mvarId!", boxed)]
pub fn mvar_id_bang(u: &Level) -> LevelMVarId {
    match u.view() {
        LevelView::Mvar { a0 } => a0.clone(),
        _ => crate::data::panic::panic_with_pos(
            LevelMVarId::from_obj(lean_obj::Obj::boxed(0)),
            "Lean.Level",
            "Lean.Level.mvarId!",
            195,
            19,
            "metavariable expected",
        ),
    }
}
/// `Level.isNeverZero`: nonzero for every instantiation.
#[lean_obj::lean_export("Lean.Level.isNeverZero", boxed)]
pub fn is_never_zero(u: &Level) -> bool {
    match u.view() {
        LevelView::Succ { .. } => true,
        LevelView::Max { a0, a1 } => is_never_zero(a0) || is_never_zero(a1),
        LevelView::Imax { a1, .. } => is_never_zero(a1),
        _ => false,
    }
}
/// `Level.isAlwaysZero`: zero for every instantiation.
#[lean_obj::lean_export("Lean.Level.isAlwaysZero", boxed)]
pub fn is_always_zero(u: &Level) -> bool {
    match u.view() {
        LevelView::Zero => true,
        LevelView::Max { a0, a1 } => is_always_zero(a0) && is_always_zero(a1),
        LevelView::Imax { a1, .. } => is_always_zero(a1),
        _ => false,
    }
}
fn of_u64(n: u64) -> Level {
    (0..n).fold(Level::zero(), |l, _| Level::succ(l))
}
/// `Level.ofNat n`.
#[lean_obj::lean_export("Lean.Level.ofNat", boxed)]
pub fn of_nat(n: &Nat) -> Level {
    of_u64(n.to_u64().expect("Level.ofNat of a huge number"))
}
/// `Nat.toLevel n`.
#[lean_obj::lean_export("Lean.Nat.toLevel", boxed)]
pub fn nat_to_level(n: &Nat) -> Level {
    of_nat(n)
}
fn add_offset_u(u: Level, n: u64) -> Level {
    (0..n).fold(u, |l, _| Level::succ(l))
}
/// `Level.addOffsetAux n u`.
#[lean_obj::lean_export("Lean.Level.addOffsetAux")]
pub fn add_offset_aux(n: Nat, u: Level) -> Level {
    add_offset_u(u, n.to_u64().expect("Level.addOffset of a huge number"))
}
/// `Level.addOffset u n`.
#[lean_obj::lean_export("Lean.Level.addOffset")]
pub fn add_offset(u: Level, n: Nat) -> Level {
    add_offset_aux(n, u)
}
/// `Level.isExplicit u`: `succ^k zero`.
#[lean_obj::lean_export("Lean.Level.isExplicit", boxed)]
pub fn is_explicit(u: &Level) -> bool {
    match u.view() {
        LevelView::Zero => true,
        LevelView::Succ { a0 } => !has_mvar(a0) && !has_param(a0) && is_explicit(a0),
        _ => false,
    }
}
fn offset(u: &Level) -> u64 {
    let mut u = u;
    let mut k = 0;
    while let LevelView::Succ { a0 } = u.view() {
        u = a0;
        k += 1;
    }
    k
}
fn level_offset(u: &Level) -> &Level {
    let mut u = u;
    while let LevelView::Succ { a0 } = u.view() {
        u = a0;
    }
    u
}
/// `Level.getOffsetAux u r`.
#[lean_obj::lean_export("Lean.Level.getOffsetAux", boxed)]
pub fn get_offset_aux(u: &Level, r: Nat) -> Nat {
    r.add(&nat(offset(u)))
}
/// `Level.getOffset u`: the number of `succ`s on top.
#[lean_obj::lean_export("Lean.Level.getOffset", boxed)]
pub fn get_offset(u: &Level) -> Nat {
    nat(offset(u))
}
/// `Level.getLevelOffset u`: `u` without its `succ`s.
#[lean_obj::lean_export("Lean.Level.getLevelOffset", boxed)]
pub fn get_level_offset(u: &Level) -> Level {
    level_offset(u).clone()
}
/// `Level.toNat u`: an explicit level's number.
#[lean_obj::lean_export("Lean.Level.toNat", boxed)]
pub fn to_nat(u: &Level) -> LOption<Nat> {
    LOption::from_option(is_zero(level_offset(u)).then(|| nat(offset(u))))
}
/// `Level.occurs u v`: `u` is a subterm of `v`.
#[lean_obj::lean_export("Lean.Level.occurs", boxed)]
pub fn occurs(u: &Level, v: &Level) -> bool {
    u == v
        || match v.view() {
            LevelView::Succ { a0 } => occurs(u, a0),
            LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
                occurs(u, a0) || occurs(u, a1)
            }
            _ => false,
        }
}
fn ctor_to_nat_u(u: &Level) -> u64 {
    match u.view() {
        LevelView::Zero => 0,
        LevelView::Param { .. } => 1,
        LevelView::Mvar { .. } => 2,
        LevelView::Succ { .. } => 3,
        LevelView::Max { .. } => 4,
        LevelView::Imax { .. } => 5,
        _ => unreachable!(),
    }
}
/// `Level.ctorToNat u`.
#[lean_obj::lean_export("Lean.Level.ctorToNat", boxed)]
pub fn ctor_to_nat(u: &Level) -> Nat {
    nat(ctor_to_nat_u(u))
}
fn norm_lt_aux_u(l1: &Level, k1: u64, l2: &Level, k2: u64) -> bool {
    match (l1.view(), l2.view()) {
        (LevelView::Succ { a0 }, _) => norm_lt_aux_u(a0, k1 + 1, l2, k2),
        (_, LevelView::Succ { a0 }) => norm_lt_aux_u(l1, k1, a0, k2 + 1),
        (LevelView::Max { a0: a1, a1: b1 }, LevelView::Max { a0: a2, a1: b2 })
        | (LevelView::Imax { a0: a1, a1: b1 }, LevelView::Imax { a0: a2, a1: b2 }) => {
            if l1 == l2 {
                k1 < k2
            } else if a1 != a2 {
                norm_lt_aux_u(a1, 0, a2, 0)
            } else {
                norm_lt_aux_u(b1, 0, b2, 0)
            }
        }
        (LevelView::Param { a0: n1 }, LevelView::Param { a0: n2 }) => {
            if n1 == n2 {
                k1 < k2
            } else {
                name_cmp(n1, n2) == Ordering::Less
            }
        }
        (LevelView::Mvar { a0: m1 }, LevelView::Mvar { a0: m2 }) => {
            if m1.name() == m2.name() {
                k1 < k2
            } else {
                name_cmp(m1.name(), m2.name()) == Ordering::Less
            }
        }
        _ => {
            if l1 == l2 {
                k1 < k2
            } else {
                ctor_to_nat_u(l1) < ctor_to_nat_u(l2)
            }
        }
    }
}
/// `Level.normLtAux l₁ k₁ l₂ k₂`.
#[lean_obj::lean_export("Lean.Level.normLtAux", boxed)]
pub fn norm_lt_aux(l1: &Level, k1: Nat, l2: &Level, k2: Nat) -> bool {
    norm_lt_aux_u(
        l1,
        k1.to_u64().unwrap_or(u64::MAX),
        l2,
        k2.to_u64().unwrap_or(u64::MAX),
    )
}
/// `Level.normLt l₁ l₂`: the total order of normalization.
#[lean_obj::lean_export("Lean.Level.normLt", boxed)]
pub fn norm_lt(l1: &Level, l2: &Level) -> bool {
    norm_lt_aux_u(l1, 0, l2, 0)
}
/// `Level.isAlreadyNormalizedCheap u`.
#[lean_obj::lean_export("Lean.Level.isAlreadyNormalizedCheap", boxed)]
pub fn is_already_normalized_cheap(u: &Level) -> bool {
    match u.view() {
        LevelView::Zero | LevelView::Param { .. } | LevelView::Mvar { .. } => true,
        LevelView::Succ { a0 } => is_already_normalized_cheap(a0),
        _ => false,
    }
}
fn mk_imax_aux(u1: Level, u2: Level) -> Level {
    match (u1.view(), u2.view()) {
        (_, LevelView::Zero) => u2,
        (LevelView::Zero, _) => u2,
        (LevelView::Succ { a0 }, _) if is_zero(a0) => u2,
        _ => {
            if u1 == u2 {
                u1
            } else {
                Level::imax(u1, u2)
            }
        }
    }
}
/// `getMaxArgsAux normalize l alreadyNormalized lvls`: the `max` operands, normalized.
fn get_max_args(l: &Level, already: bool, lvls: &mut Vec<Level>) {
    match l.view() {
        LevelView::Max { a0, a1 } => {
            get_max_args(a0, already, lvls);
            get_max_args(a1, already, lvls);
        }
        _ if !already => get_max_args(&normalize(l), true, lvls),
        _ => lvls.push(l.clone()),
    }
}
fn acc_max(result: Level, prev: &Level, off: u64) -> Level {
    if is_zero(&result) {
        add_offset_u(prev.clone(), off)
    } else {
        Level::max(result, add_offset_u(prev.clone(), off))
    }
}
/// `normalize l`: `max` operands flattened, sorted by `normLt`, subsumed ones dropped, offsets
/// pushed inside.
#[lean_obj::lean_export("Lean.Level.normalize", boxed)]
pub fn normalize(l: &Level) -> Level {
    if is_already_normalized_cheap(l) {
        return l.clone();
    }
    let k = offset(l);
    let u = level_offset(l);
    match u.view() {
        LevelView::Max { a0, a1 } => {
            let mut lvls = Vec::new();
            get_max_args(a0, false, &mut lvls);
            get_max_args(a1, false, &mut lvls);
            lvls.sort_by(|a, b| {
                if norm_lt(a, b) {
                    Ordering::Less
                } else if norm_lt(b, a) {
                    Ordering::Greater
                } else {
                    Ordering::Equal
                }
            });
            let first_non_explicit = lvls
                .iter()
                .position(|l| !is_zero(level_offset(l)))
                .unwrap_or(lvls.len());
            let subsumed = first_non_explicit != 0 && {
                let max = offset(&lvls[first_non_explicit - 1]);
                lvls[first_non_explicit..].iter().any(|l| offset(l) >= max)
            };
            // `lvls[i]!`: `i` is in range (a `max` has two operands).
            let i = if subsumed {
                first_non_explicit
            } else {
                first_non_explicit.saturating_sub(1)
            };
            let lvl1 = &lvls[i];
            let mut prev = level_offset(lvl1).clone();
            let mut prev_k = offset(lvl1);
            let mut result = Level::zero();
            for lvl in &lvls[i + 1..] {
                let curr = level_offset(lvl);
                let curr_k = offset(lvl);
                if *curr != prev {
                    result = acc_max(result, &prev, k + prev_k);
                }
                prev = curr.clone();
                prev_k = curr_k;
            }
            acc_max(result, &prev, k + prev_k)
        }
        LevelView::Imax { a0, a1 } => {
            if is_never_zero(a1) {
                add_offset_u(normalize(&Level::max(a0.clone(), a1.clone())), k)
            } else {
                let l1 = normalize(a0);
                let l2 = normalize(a1);
                add_offset_u(mk_imax_aux(l1, l2), k)
            }
        }
        _ => unreachable!(),
    }
}
// ---------------------------------------------------------------------------------------------
// Lean v4.38 `Level.Canonical` normal form (`src/Lean/Level.lean`).

#[derive(Clone, Default, PartialEq, Eq)]
struct CanonNode {
    k: u64,
    vars: Vec<(Name, u64)>,
}

fn name_cmp_ord(a: &Name, b: &Name) -> std::cmp::Ordering {
    slean_rt::containers::name::cmp(a, b)
}

impl CanonNode {
    fn is_empty(&self) -> bool {
        self.k == 0 && self.vars.is_empty()
    }
    fn add_var(&mut self, v: Name, offset: u64) {
        match self.vars.binary_search_by(|(x, _)| name_cmp_ord(x, &v)) {
            Ok(i) => self.vars[i].1 = self.vars[i].1.max(offset),
            Err(i) => self.vars.insert(i, (v, offset)),
        }
    }
    fn subsume_by(&self, same: bool, other: &CanonNode) -> CanonNode {
        let max_other_var = other.vars.iter().map(|&(_, o)| o).max().unwrap_or(0);
        let keep_const = self.k == 0
            || ((same || self.k > other.k)
                && (other.vars.is_empty() || self.k > max_other_var.saturating_add(1)));
        let k = if keep_const { self.k } else { 0 };
        let vars = if same || other.vars.is_empty() {
            self.vars.clone()
        } else {
            let mut out = Vec::with_capacity(self.vars.len());
            let (mut i, mut j) = (0, 0);
            while i < self.vars.len() && j < other.vars.len() {
                match name_cmp_ord(&self.vars[i].0, &other.vars[j].0) {
                    std::cmp::Ordering::Less => {
                        out.push(self.vars[i].clone());
                        i += 1;
                    }
                    std::cmp::Ordering::Equal => {
                        if self.vars[i].1 > other.vars[j].1 {
                            out.push(self.vars[i].clone());
                        }
                        i += 1;
                        j += 1;
                    }
                    std::cmp::Ordering::Greater => j += 1,
                }
            }
            out.extend_from_slice(&self.vars[i..]);
            out
        };
        CanonNode { k, vars }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct CanonPath(Vec<Name>);

impl PartialOrd for CanonPath {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for CanonPath {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        for (a, b) in self.0.iter().zip(other.0.iter()) {
            let c = name_cmp_ord(a, b);
            if c != std::cmp::Ordering::Equal {
                return c;
            }
        }
        self.0.len().cmp(&other.0.len())
    }
}

fn sorted_insert_name(path: &[Name], v: &Name) -> Option<CanonPath> {
    match path.binary_search_by(|x| name_cmp_ord(x, v)) {
        Ok(_) => None,
        Err(i) => {
            let mut out = Vec::with_capacity(path.len() + 1);
            out.extend_from_slice(&path[..i]);
            out.push(v.clone());
            out.extend_from_slice(&path[i..]);
            Some(CanonPath(out))
        }
    }
}

fn is_subset_name(sub: &[Name], sup: &[Name]) -> bool {
    let (mut i, mut j) = (0, 0);
    while i < sub.len() && j < sup.len() {
        match name_cmp_ord(&sub[i], &sup[j]) {
            std::cmp::Ordering::Less => return false,
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
            std::cmp::Ordering::Greater => j += 1,
        }
    }
    i == sub.len()
}

type CanonMap = std::collections::BTreeMap<CanonPath, CanonNode>;

fn canon_add_const(acc: &mut CanonMap, path: &CanonPath, k: u64) {
    if k == 0 || (k == 1 && !path.0.is_empty()) {
        return;
    }
    let entry = acc.entry(path.clone()).or_default();
    entry.k = entry.k.max(k);
}

fn canon_aux(l: &Level, path: &CanonPath, k: u64, acc: &mut CanonMap) {
    match l.view() {
        LevelView::Zero => canon_add_const(acc, path, k),
        LevelView::Succ { a0 } => canon_aux(a0, path, k.saturating_add(1), acc),
        LevelView::Max { a0, a1 } => {
            canon_aux(a0, path, k, acc);
            canon_aux(a1, path, k, acc);
        }
        LevelView::Imax { a0, a1 } => canon_aux_imax(a0, a1, path, k, acc),
        LevelView::Param { a0 } => canon_add_var_or_branch(a0, None, path, k, acc),
        LevelView::Mvar { a0 } => canon_add_var_or_branch(a0.name(), None, path, k, acc),
    }
}

fn canon_add_var_or_branch(
    v: &Name,
    lhs: Option<&Level>,
    path: &CanonPath,
    k: u64,
    acc: &mut CanonMap,
) {
    if let Some(path2) = sorted_insert_name(&path.0, v) {
        canon_add_const(acc, path, k);
        acc.entry(path2.clone()).or_default().add_var(v.clone(), k);
        if let Some(u) = lhs {
            canon_aux(u, &path2, k, acc);
        }
    } else {
        if k != 0 {
            if let Some(n) = acc.get_mut(path) {
                n.add_var(v.clone(), k);
            }
        }
        if let Some(u) = lhs {
            canon_aux(u, path, k, acc);
        }
    }
}

fn canon_aux_imax(u: &Level, v: &Level, path: &CanonPath, k: u64, acc: &mut CanonMap) {
    match v.view() {
        LevelView::Zero => canon_add_const(acc, path, k),
        LevelView::Succ { a0 } => {
            canon_aux(u, path, k, acc);
            canon_aux(a0, path, k.saturating_add(1), acc);
        }
        LevelView::Max { a0, a1 } => {
            canon_aux_imax(u, a0, path, k, acc);
            canon_aux_imax(u, a1, path, k, acc);
        }
        LevelView::Imax { a0, a1 } => {
            canon_aux_imax(u, a1, path, k, acc);
            canon_aux_imax(a0, a1, path, k, acc);
        }
        LevelView::Param { a0 } => canon_add_var_or_branch(a0, Some(u), path, k, acc),
        LevelView::Mvar { a0 } => canon_add_var_or_branch(a0.name(), Some(u), path, k, acc),
    }
}

fn canonical_norm(l: &Level) -> CanonMap {
    let mut acc = CanonMap::new();
    canon_aux(l, &CanonPath(Vec::new()), 0, &mut acc);
    let keys: Vec<CanonPath> = acc.keys().cloned().collect();
    for p1 in keys {
        let Some(mut n1) = acc.get(&p1).cloned() else {
            continue;
        };
        for (p2, n2) in &acc {
            if is_subset_name(&p2.0, &p1.0) {
                n1 = n1.subsume_by(p1.0.len() == p2.0.len(), n2);
            }
        }
        if n1.is_empty() {
            acc.remove(&p1);
        } else {
            acc.insert(p1, n1);
        }
    }
    acc
}

/// `Level.isEquiv u v`.
#[lean_obj::lean_export("Lean.Level.isEquiv", symbol = "lean_level_is_equiv", boxed)]
pub fn is_equiv(u: &Level, v: &Level) -> bool {
    if u == v {
        return true;
    }
    let un = normalize(u);
    let vn = normalize(v);
    un == vn || canonical_norm(&un) == canonical_norm(&vn)
}
fn dec_u(u: &Level) -> Option<Level> {
    match u.view() {
        LevelView::Succ { a0 } => Some(a0.clone()),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            Some(Level::max(dec_u(a0)?, dec_u(a1)?))
        }
        _ => None,
    }
}
/// `Level.dec u`: `u - 1` when it exists.
#[lean_obj::lean_export("Lean.Level.dec", boxed)]
pub fn dec(u: &Level) -> LOption<Level> {
    LOption::from_option(dec_u(u))
}

fn subsumes(u: &Level, v: &Level) -> bool {
    if is_explicit(v) && offset(u) >= offset(v) {
        return true;
    }
    match u.view() {
        LevelView::Max { a0, a1 } => v == a0 || v == a1,
        _ => false,
    }
}
fn mk_level_max_core(u: Level, v: Level, else_k: impl FnOnce(Level, Level) -> Level) -> Level {
    if u == v {
        u
    } else if is_zero(&u) {
        v
    } else if is_zero(&v) {
        u
    } else if subsumes(&u, &v) {
        u
    } else if subsumes(&v, &u) {
        v
    } else if level_offset(&u) == level_offset(&v) {
        if offset(&u) >= offset(&v) { u } else { v }
    } else {
        else_k(u, v)
    }
}
/// `mkLevelMax' u v`: `max u v` simplified.
#[lean_obj::lean_export("Lean.mkLevelMax'")]
pub fn mk_level_max_prime(u: Level, v: Level) -> Level {
    mk_level_max_core(u, v, Level::max)
}
/// `simpLevelMax' u v d`: `max u v` simplified, else `d`.
#[lean_obj::lean_export("Lean.simpLevelMax'", boxed)]
pub fn simp_level_max_prime(u: &Level, v: &Level, d: &Level) -> Level {
    mk_level_max_core(u.clone(), v.clone(), |_, _| d.clone())
}
fn mk_level_imax_core(u: Level, v: Level, else_k: impl FnOnce(Level, Level) -> Level) -> Level {
    if is_never_zero(&v) {
        mk_level_max_prime(u, v)
    } else if is_zero(&v) || is_zero(&u) {
        v
    } else if u == v {
        u
    } else {
        else_k(u, v)
    }
}
/// `mkLevelIMax' u v`: `imax u v` simplified.
#[lean_obj::lean_export("Lean.mkLevelIMax'")]
pub fn mk_level_imax_prime(u: Level, v: Level) -> Level {
    mk_level_imax_core(u, v, Level::imax)
}
/// `simpLevelIMax' u v d`: `imax u v` simplified, else `d`.
#[lean_obj::lean_export("Lean.simpLevelIMax'", boxed)]
pub fn simp_level_imax_prime(u: Level, v: Level, d: &Level) -> Level {
    mk_level_imax_core(u, v, |_, _| d.clone())
}
/// `mkNaryMax us`: the right-nested `mkLevelMax'` of `us`.
#[lean_obj::lean_export("Lean.Level.mkNaryMax")]
pub fn mk_nary_max(us: List<Level>) -> Level {
    let v: Vec<Level> = us.iter().cloned().collect();
    match v.len() {
        0 => Level::zero(),
        _ => {
            let mut it = v.into_iter().rev();
            let last = it.next().unwrap();
            it.fold(last, |acc, u| mk_level_max_prime(u, acc))
        }
    }
}

/// `substParams`'s walk (with the `update*!` implementations: an unchanged node is kept).
fn subst(u: &Level, s: &dyn Fn(&Name) -> Option<Level>) -> Level {
    match u.view() {
        LevelView::Succ { a0 } if has_param(u) => {
            let n = subst(a0, s);
            if n.as_obj().ptr_eq(a0.as_obj()) {
                u.clone()
            } else {
                Level::succ(n)
            }
        }
        LevelView::Max { a0, a1 } if has_param(u) => {
            let (n0, n1) = (subst(a0, s), subst(a1, s));
            if n0.as_obj().ptr_eq(a0.as_obj()) && n1.as_obj().ptr_eq(a1.as_obj()) {
                simp_level_max_prime(&n0, &n1, u)
            } else {
                mk_level_max_prime(n0, n1)
            }
        }
        LevelView::Imax { a0, a1 } if has_param(u) => {
            let (n0, n1) = (subst(a0, s), subst(a1, s));
            if n0.as_obj().ptr_eq(a0.as_obj()) && n1.as_obj().ptr_eq(a1.as_obj()) {
                simp_level_imax_prime(n0, n1, u)
            } else {
                mk_level_imax_prime(n0, n1)
            }
        }
        LevelView::Param { a0 } => s(a0).unwrap_or_else(|| u.clone()),
        _ => u.clone(),
    }
}
/// `Level.substParams u s`.
#[lean_obj::lean_export("Lean.Level.substParams")]
pub fn subst_params(u: Level, s: Obj) -> Level {
    let s = Closure::from_obj(s);
    subst(&u, &|n: &Name| {
        LOption::<Level>::from_obj(s.apply1(n.clone().into_obj()))
            .get()
            .cloned()
    })
}
/// `Level.substParams.go s u` (private): `substParams`' worker, which other modules' compiled
/// specializations of `substParams` call directly.
#[lean_obj::lean_export("_private.Lean.Level.0.Lean.Level.substParams.go")]
pub fn subst_params_go(s: Obj, u: Level) -> Level {
    subst_params(u, s)
}
fn param_subst(ps: &List<Name>, us: &List<Level>, p: &Name) -> Option<Level> {
    ps.iter()
        .zip(us.iter())
        .find(|(q, _)| *q == p)
        .map(|(_, u)| u.clone())
}
/// `Level.getParamSubst ps us p`.
#[lean_obj::lean_export("Lean.Level.getParamSubst", boxed)]
pub fn get_param_subst(ps: &List<Name>, us: &List<Level>, p: &Name) -> LOption<Level> {
    LOption::from_option(param_subst(ps, us, p))
}
/// `Level.instantiateParams u paramNames vs`.
#[lean_obj::lean_export("Lean.Level.instantiateParams")]
pub fn instantiate_params(u: Level, ps: List<Name>, vs: List<Level>) -> Level {
    subst(&u, &|n: &Name| param_subst(&ps, &vs, n))
}
/// `instantiateParamsEx u paramNames vs := u.instantiateParams paramNames vs` (private, v4.37,
/// `@[export lean_level_instantiate_params]`: the kernel's `instantiate_level_params` calls it in
/// C++, all arguments owned).
#[lean_obj::lean_export(
    "_private.Lean.Level.0.Lean.Level.instantiateParamsEx",
    symbol = "lean_level_instantiate_params",
    boxed
)]
pub fn instantiate_params_ex(u: Level, ps: &List<Name>, vs: &List<Level>) -> Level {
    let ps = ps.clone();
    let vs = vs.clone();
    instantiate_params(u, ps, vs)
}
fn geq_go(u: &Level, v: &Level) -> bool {
    if u == v {
        return true;
    }
    let k = || match v.view() {
        LevelView::Imax { a0, a1 } => geq_go(u, a0) && geq_go(u, a1),
        _ => {
            let v2 = level_offset(v);
            (level_offset(u) == v2 || is_zero(v2)) && offset(u) >= offset(v)
        }
    };
    match (u.view(), v.view()) {
        (_, LevelView::Zero) => true,
        (_, LevelView::Max { a0, a1 }) => geq_go(u, a0) && geq_go(u, a1),
        (LevelView::Max { a0, a1 }, _) => geq_go(a0, v) || geq_go(a1, v) || k(),
        (LevelView::Imax { a1, .. }, _) => geq_go(a1, v),
        (LevelView::Succ { a0: u1 }, LevelView::Succ { a0: v1 }) => geq_go(u1, v1),
        _ => k(),
    }
}
/// `Level.geq u v`: `u ≥ v` for every instantiation (on normal forms; incomplete).
#[lean_obj::lean_export("Lean.Level.geq", symbol = "lean_level_geq", boxed)]
pub fn geq(u: &Level, v: &Level) -> bool {
    geq_go(&normalize(u), &normalize(v))
}
/// `Level.collectMVars u s`.
#[lean_obj::lean_export("Lean.Level.collectMVars")]
pub fn collect_mvars(u: Level, s: TreeSet<LevelMVarId>) -> TreeSet<LevelMVarId> {
    fn go(u: &Level, s: TreeSet<LevelMVarId>) -> TreeSet<LevelMVarId> {
        match u.view() {
            LevelView::Succ { a0 } => go(a0, s),
            LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => go(a0, go(a1, s)),
            LevelView::Mvar { a0 } => s.insert(|a, b| quick_cmp(a.name(), b.name()), a0.clone()),
            _ => s,
        }
    }
    go(&u, s)
}
fn find(u: &Level, p: &Closure) -> Option<Level> {
    if p.apply1(u.clone().into_obj()).unbox() == Some(1) {
        return Some(u.clone());
    }
    match u.view() {
        LevelView::Succ { a0 } => find(a0, p),
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            find(a0, p).or_else(|| find(a1, p))
        }
        _ => None,
    }
}
/// `Level.find? u p`: the first subterm (pre-order) satisfying `p`.
#[lean_obj::lean_export("Lean.Level.find?")]
pub fn find_q(u: Level, p: Obj) -> LOption<Level> {
    LOption::from_option(find(&u, &Closure::from_obj(p)))
}
/// `Level.any u p`.
#[lean_obj::lean_export("Lean.Level.any", boxed)]
pub fn any(u: Level, p: Obj) -> bool {
    find(&u, &Closure::from_obj(p)).is_some()
}
/// `mkLevelSuccEx` (`lean_level_mk_succ`).
#[lean_obj::lean_export("Lean.mkLevelSuccEx", symbol = "lean_level_mk_succ")]
pub fn mk_level_succ_ex(u: Level) -> Level {
    Level::succ(u)
}
/// `mkLevelParamEx` (`lean_level_mk_param`).
#[lean_obj::lean_export("Lean.mkLevelParamEx", symbol = "lean_level_mk_param")]
pub fn mk_level_param_ex(n: Name) -> Level {
    Level::param(n)
}
/// `mkLevelMaxEx` (`lean_level_mk_max`).
#[lean_obj::lean_export("Lean.mkLevelMaxEx", symbol = "lean_level_mk_max")]
pub fn mk_level_max_ex(u: Level, v: Level) -> Level {
    Level::max(u, v)
}
/// `mkLevelIMaxEx` (`lean_level_mk_imax`).
#[lean_obj::lean_export("Lean.mkLevelIMaxEx", symbol = "lean_level_mk_imax")]
pub fn mk_level_imax_ex(u: Level, v: Level) -> Level {
    Level::imax(u, v)
}

// ----- The constructors with their computed `data` (`Level.data`, `_override`) -----
//
// The exports of `Lean.Level.<c>._override`, which compiled code calls: lean-types' constructors,
// which build the object with Lean/Level.lean's computed `data` (spec 016; one implementation
// of each formula, `lean_types::computed`).

use lean_types::computed;

/// `Level.succ u`.
#[lean_obj::lean_export("Lean.Level.succ._override")]
pub fn succ_override(u: Level) -> Level {
    computed::level_succ(u)
}

/// `Level.max u v`.
#[lean_obj::lean_export("Lean.Level.max._override")]
pub fn max_override(a: Level, b: Level) -> Level {
    computed::level_max(a, b)
}

/// `Level.imax u v`.
#[lean_obj::lean_export("Lean.Level.imax._override")]
pub fn imax_override(a: Level, b: Level) -> Level {
    computed::level_imax(a, b)
}

/// `Level.param name`.
#[lean_obj::lean_export("Lean.Level.param._override")]
pub fn param_override(n: Name) -> Level {
    computed::level_param(n)
}

/// `Level.mvar mvarId`.
#[lean_obj::lean_export("Lean.Level.mvar._override")]
pub fn mvar_override(id: LevelMVarId) -> Level {
    computed::level_mvar(id)
}

// ----- updateSucc!Impl, updateMax!Impl, updateIMax!Impl (Lean/Level.lean) -----

fn level_panic(msg: &str) -> Level {
    lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(Level::zero()),
        lean_obj::LString::new(msg),
    )
}

/// `updateSucc!Impl lvl newLvl` (private, `updateSucc!`'s implementation): `lvl` itself when its
/// argument is `newLvl` (pointer equality), else `mkLevelSucc newLvl`; a non-successor panics.
#[lean_obj::lean_export("_private.Lean.Level.0.Lean.Level.updateSucc!Impl", boxed)]
pub fn update_succ_bang_impl(lvl: &Level, new_lvl: Level) -> Level {
    match lvl.view() {
        LevelView::Succ { a0: l } => {
            if l.as_obj().ptr_eq(new_lvl.as_obj()) {
                lvl.clone()
            } else {
                Level::succ(new_lvl)
            }
        }
        _ => level_panic(
            "PANIC at _private.Lean.Level.0.Lean.Level.updateSucc!Impl Lean.Level:566:14: succ level expected",
        ),
    }
}

/// `updateMax!Impl lvl newLhs newRhs`: `simpLevelMax' newLhs newRhs lvl` when both arguments are
/// unchanged (pointer equality), else `mkLevelMax' newLhs newRhs`; a non-`max` panics.
#[lean_obj::lean_export("_private.Lean.Level.0.Lean.Level.updateMax!Impl", boxed)]
pub fn update_max_bang_impl(lvl: &Level, new_lhs: Level, new_rhs: Level) -> Level {
    match lvl.view() {
        LevelView::Max { a0: l, a1: r } => {
            if l.as_obj().ptr_eq(new_lhs.as_obj()) && r.as_obj().ptr_eq(new_rhs.as_obj()) {
                simp_level_max_prime(&new_lhs, &new_rhs, lvl)
            } else {
                mk_level_max_prime(new_lhs, new_rhs)
            }
        }
        _ => level_panic(
            "PANIC at _private.Lean.Level.0.Lean.Level.updateMax!Impl Lean.Level:577:19: max level expected",
        ),
    }
}

/// `updateIMax!Impl lvl newLhs newRhs`: `simpLevelIMax' newLhs newRhs lvl` when both arguments
/// are unchanged (pointer equality), else `mkLevelIMax' newLhs newRhs`; a non-`imax` panics.
#[lean_obj::lean_export("_private.Lean.Level.0.Lean.Level.updateIMax!Impl", boxed)]
pub fn update_imax_bang_impl(lvl: &Level, new_lhs: Level, new_rhs: Level) -> Level {
    match lvl.view() {
        LevelView::Imax { a0: l, a1: r } => {
            if l.as_obj().ptr_eq(new_lhs.as_obj()) && r.as_obj().ptr_eq(new_rhs.as_obj()) {
                simp_level_imax_prime(new_lhs, new_rhs, lvl)
            } else {
                mk_level_imax_prime(new_lhs, new_rhs)
            }
        }
        _ => level_panic(
            "PANIC at _private.Lean.Level.0.Lean.Level.updateIMax!Impl Lean.Level:588:20: imax level expected",
        ),
    }
}

/// `Level.find?.visit p u` (Level.find?'s `let rec`): [`find`], the first subterm in pre-order
/// satisfying `p`.
#[lean_obj::lean_export("_private.Lean.Level.0.Lean.Level.find?.visit")]
pub fn find_q_visit(p: Obj, u: Level) -> LOption<Level> {
    LOption::from_option(find(&u, &Closure::from_obj(p)))
}

/// `Level.data._override u`: the computed field's accessor. `zero`, a scalar, has
/// `mkData 2221 0 false false` (Level.lean:99); every other constructor stores its data word at
/// scalar offset 0, after its fields. lean-types' `Level::data` calls this symbol for `zero`, so
/// this must not call it.
#[lean_obj::lean_export("Lean.Level.data._override", boxed)]
pub fn data_override(u: &Level) -> u64 {
    computed::level_data(u)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        fn f_l_lean_level_succ_override(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Level_succ___override";
        pap fn p_l_lean_instreprdata_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instReprData___lam__0___boxed" / 2;
        pap fn p_l_lean_level_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Level_beq___boxed" / 2;
        pap fn p_l_lean_level_hash_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Level_hash___boxed" / 1;
        pap fn p_l_lean_level_instquotemkstr1_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Level_instQuoteMkStr1___lam__1" / 2;
        pap fn p_l_lean_level_insttoformat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Level_instToFormat___lam__0___boxed" / 1;
        pap fn p_l_lean_level_insttoformat_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Level_instToFormat___lam__1" / 2;
        pap fn p_l_lean_level_insttostring_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Level_instToString___lam__1" / 2;
        pap fn p_l_lean_name_reprprec_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Name_reprPrec___boxed" / 2;
        pap fn p_l_uint64_deceq_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_decEq___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instBEqData", module = "Lean.Level")] pub c_l_lean_instbeqdata "Lean.instBEqData" = { obj(p_l_uint64_deceq_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instEmptyCollectionLMVarIdSet", module = "Lean.Level")] pub c_l_lean_instemptycollectionlmvaridset "Lean.instEmptyCollectionLMVarIdSet" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instEmptyCollectionLMVarIdSet._aux_1", module = "Lean.Level")] pub c_l_lean_instemptycollectionlmvaridset_aux_1 "Lean.instEmptyCollectionLMVarIdSet._aux_1" = { boxed(1) } }
    /// `Lean.instInhabitedData`
    #[lean_obj::lean_export("Lean.instInhabitedData", module = "Lean.Level")]
    pub fn c_l_lean_instinhabiteddata() -> u64 {
        0u64
    }
    /// `Lean.instInhabitedData._aux_1`
    #[lean_obj::lean_export("Lean.instInhabitedData._aux_1", module = "Lean.Level")]
    pub fn c_l_lean_instinhabiteddata_aux_1() -> u64 {
        0u64
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedLMVarIdSet", module = "Lean.Level")] pub c_l_lean_instinhabitedlmvaridset "Lean.instInhabitedLMVarIdSet" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedLMVarIdSet._aux_1", module = "Lean.Level")] pub c_l_lean_instinhabitedlmvaridset_aux_1 "Lean.instInhabitedLMVarIdSet._aux_1" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instReprData", module = "Lean.Level")] pub c_l_lean_instreprdata "Lean.instReprData" = { obj(p_l_lean_instreprdata_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instReprLMVarId", module = "Lean.Level")] pub c_l_lean_instreprlmvarid "Lean.instReprLMVarId" = { obj(p_l_lean_name_reprprec_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Level.instBEq", module = "Lean.Level")] pub c_l_lean_level_instbeq "Lean.Level.instBEq" = { obj(p_l_lean_level_beq_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Level.instHashable", module = "Lean.Level")] pub c_l_lean_level_insthashable "Lean.Level.instHashable" = { obj(p_l_lean_level_hash_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Level.instQuoteMkStr1", module = "Lean.Level")] pub c_l_lean_level_instquotemkstr1 "Lean.Level.instQuoteMkStr1" = {
        let v902_x_1 = c_l_lean_level_insttoformat_closed_0();
        obj(p_l_lean_level_instquotemkstr1_lam_1_1(v902_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Level.instToFormat", module = "Lean.Level")] pub c_l_lean_level_insttoformat "Lean.Level.instToFormat" = { let v903_x_1 = c_l_lean_level_insttoformat_closed_0(); obj(p_l_lean_level_insttoformat_lam_1_1(v903_x_1.clone())) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_level_insttoformat_closed_0 "Lean.Level.instToFormat._closed_0" = { obj(p_l_lean_level_insttoformat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Level.instToString", module = "Lean.Level")] pub c_l_lean_level_insttostring "Lean.Level.instToString" = { let v904_x_1 = c_l_lean_level_insttoformat_closed_0(); obj(p_l_lean_level_insttostring_lam_1_1(v904_x_1.clone())) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Level.one", module = "Lean.Level")] pub c_l_lean_level_one "Lean.Level.one" = { c_l_lean_level_one_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_level_one_closed_0 "Lean.Level.one._closed_0" = { let x_1 = boxed(0); f_l_lean_level_succ_override(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Level.zero._override", module = "Lean.Level")] pub c_l_lean_level_zero_override "Lean.Level.zero._override" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.levelOne", module = "Lean.Level")] pub c_l_lean_levelone "Lean.levelOne" = { c_l_lean_level_one_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.levelZero", module = "Lean.Level")] pub c_l_lean_levelzero "Lean.levelZero" = { boxed(0) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "level/derived.rs"]
pub mod derived;
