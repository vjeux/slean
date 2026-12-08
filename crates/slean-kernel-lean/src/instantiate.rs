//! Substitution and traversal over Lean expressions: `kernel/replace_fn.cpp`,
//! `kernel/instantiate.cpp`, `kernel/abstract.cpp`, `kernel/for_each_fn.cpp`,
//! `kernel/find_fn.h`, `kernel/expr_eq_fn.cpp` and the loose-bound-variable functions of
//! `kernel/expr.cpp` (Lean v4.36.0). Caches follow the C++ sharing tests
//! (`is_likely_unshared`, `is_shared`), so the same objects are allocated.

use crate::declaration::ConstantInfo;
use crate::expr::*;
use crate::level::{instantiate_level, level_eq};
use crate::name::name_eq;
use crate::nat::Nat;
use crate::obj::{Obj, list_head, list_is_nil, list_tail};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_rt::lean::*;

unsafe extern "C-unwind" {
    fn lean_data_value_beq(a: *mut lean_object, b: *mut lean_object) -> u8;
}

/// `is_likely_unshared`: reference count 1 (or -1 for a multi-threaded object).
#[inline]
fn is_likely_unshared(e: &Obj) -> bool {
    let rc = e.rc();
    rc == 1 || rc == -1
}

/// `replace_rec_fn` (with the cache on).
struct ReplaceRec<'f, F: FnMut(&Obj, u32) -> Option<Obj>> {
    cache: FxHashMap<(usize, u32), Obj>,
    f: &'f mut F,
}

impl<F: FnMut(&Obj, u32) -> Option<Obj>> ReplaceRec<'_, F> {
    fn save(&mut self, e: &Obj, offset: u32, r: Obj, shared: bool) -> Obj {
        if shared {
            self.cache
                .entry((e.raw() as usize, offset))
                .or_insert_with(|| r.clone());
        }
        r
    }

    fn apply(&mut self, e: &Obj, offset: u32) -> Obj {
        let mut shared = false;
        if !is_likely_unshared(e) {
            if let Some(r) = self.cache.get(&(e.raw() as usize, offset)) {
                return r.clone();
            }
            shared = true;
        }
        if let Some(r) = (self.f)(e, offset) {
            return self.save(e, offset, r, shared);
        }
        match expr_kind(e) {
            ExprKind::Const
            | ExprKind::Sort
            | ExprKind::BVar
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => self.save(e, offset, e.clone(), shared),
            ExprKind::MData => {
                let new_e = self.apply(mdata_expr(e), offset);
                let u = update_mdata(e, &new_e);
                self.save(e, offset, u, shared)
            }
            ExprKind::Proj => {
                let new_e = self.apply(proj_expr(e), offset);
                let u = update_proj(e, &new_e);
                self.save(e, offset, u, shared)
            }
            ExprKind::App => {
                let new_f = self.apply(app_fn(e), offset);
                let new_a = self.apply(app_arg(e), offset);
                let u = update_app(e, &new_f, &new_a);
                self.save(e, offset, u, shared)
            }
            ExprKind::Pi | ExprKind::Lambda => {
                let new_d = self.apply(binding_domain(e), offset);
                let new_b = self.apply(binding_body(e), offset + 1);
                let u = update_binding(e, &new_d, &new_b);
                self.save(e, offset, u, shared)
            }
            ExprKind::Let => {
                let new_t = self.apply(let_type(e), offset);
                let new_v = self.apply(let_value(e), offset);
                let new_b = self.apply(let_body(e), offset + 1);
                let u = update_let(e, &new_t, &new_v, &new_b);
                self.save(e, offset, u, shared)
            }
        }
    }
}

/// `replace(e, f)` with an offset-aware `f`.
pub fn replace_offset(e: &Obj, f: &mut impl FnMut(&Obj, u32) -> Option<Obj>) -> Obj {
    ReplaceRec {
        cache: FxHashMap::default(),
        f,
    }
    .apply(e, 0)
}

fn nat_ge_u32(n: &Obj, v: u32) -> bool {
    let nv = Nat::view(n);
    !nv.is_small() || nv.get_small_value() >= v as usize
}

/// `instantiate(a, s, n, subst)`.
pub fn instantiate_from(a: &Obj, s: u32, subst: &[Obj]) -> Obj {
    let n = subst.len() as u32;
    if s >= get_loose_bvar_range(a) || n == 0 {
        return a.clone();
    }
    replace_offset(a, &mut |m, offset| {
        let s1 = s.wrapping_add(offset);
        if s1 < s {
            return Some(m.clone());
        }
        if s1 >= get_loose_bvar_range(m) {
            return Some(m.clone());
        }
        if is_bvar(m) {
            let vidx = bvar_idx(m);
            if nat_ge_u32(vidx, s1) {
                let h = s1.wrapping_add(n);
                let vi = Nat::view(vidx);
                if h < s1 || (vi.is_small() && vi.get_small_value() < h as usize) {
                    return Some(lift_loose_bvars(
                        &subst[vi.get_small_value() - s1 as usize],
                        0,
                        offset,
                    ));
                } else {
                    let nn = Nat::from_u64(u64::from(n));
                    return Some(mk_bvar(&Nat::sub(vidx, &nn)));
                }
            }
        }
        None
    })
}

/// `instantiate(e, n, s)`.
pub fn instantiate(e: &Obj, subst: &[Obj]) -> Obj {
    instantiate_from(e, 0, subst)
}

/// `instantiate(e, s)`.
pub fn instantiate1(e: &Obj, s: &Obj) -> Obj {
    instantiate_from(e, 0, std::slice::from_ref(s))
}

/// `instantiate_rev(a, n, subst)`.
pub fn instantiate_rev(a: &Obj, subst: &[Obj]) -> Obj {
    if !has_loose_bvars(a) {
        return a.clone();
    }
    let n = subst.len();
    replace_offset(a, &mut |m, offset| {
        if offset >= get_loose_bvar_range(m) {
            return Some(m.clone());
        }
        if is_bvar(m) {
            let vidx = bvar_idx(m);
            if nat_ge_u32(vidx, offset) {
                let h = offset as usize + n;
                let vi = Nat::view(vidx);
                if h < offset as usize || (vi.is_small() && vi.get_small_value() < h) {
                    let k = n - (vi.get_small_value() - offset as usize) - 1;
                    return Some(lift_loose_bvars(&subst[k], 0, offset));
                } else {
                    let nn = Nat::from_u64(n as u64);
                    return Some(mk_bvar(&Nat::sub(vidx, &nn)));
                }
            }
        }
        None
    })
}

/// `abstract(e, n, subst)`: replaces the free variables `subst[..n]` by bound variables.
pub fn abstract_range(e: &Obj, n: usize, subst: &[Obj]) -> Obj {
    if !has_fvar(e) {
        return e.clone();
    }
    replace_offset(e, &mut |m, offset| {
        if !has_fvar(m) {
            return Some(m.clone());
        }
        if is_fvar(m) {
            let mut i = n;
            while i > 0 {
                i -= 1;
                if name_eq(fvar_name(&subst[i]), fvar_name(m)) {
                    let idx = Nat::from_u64(u64::from(offset) + (n - i - 1) as u64);
                    return Some(mk_bvar(&idx));
                }
            }
            return None;
        }
        None
    })
}

/// `lower_loose_bvars(e, s, d)`.
pub fn lower_loose_bvars(e: &Obj, s: u32, d: u32) -> Obj {
    if d == 0 || s >= get_loose_bvar_range(e) {
        return e.clone();
    }
    replace_offset(e, &mut |e, offset| {
        let s1 = s.wrapping_add(offset);
        if s1 < s {
            return Some(e.clone());
        }
        if s1 >= get_loose_bvar_range(e) {
            return Some(e.clone());
        }
        if is_bvar(e) && nat_ge_u32(bvar_idx(e), s1) {
            let dn = Nat::from_u64(u64::from(d));
            Some(mk_bvar(&Nat::sub(bvar_idx(e), &dn)))
        } else {
            None
        }
    })
}

/// `lift_loose_bvars(e, s, d)`.
pub fn lift_loose_bvars(e: &Obj, s: u32, d: u32) -> Obj {
    if d == 0 || s >= get_loose_bvar_range(e) {
        return e.clone();
    }
    replace_offset(e, &mut |e, offset| {
        let s1 = s.wrapping_add(offset);
        if s1 < s {
            return Some(e.clone());
        }
        if s1 >= get_loose_bvar_range(e) {
            return Some(e.clone());
        }
        if is_bvar(e) && nat_ge_u32(bvar_idx(e), s.wrapping_add(offset)) {
            let dn = Nat::from_u64(u64::from(d));
            Some(mk_bvar(&Nat::add(bvar_idx(e), &dn)))
        } else {
            None
        }
    })
}

/// `for_each_offset_fn`.
struct ForEachOffset<'f, F: FnMut(&Obj, u32) -> bool> {
    cache: FxHashSet<(usize, u32)>,
    f: &'f mut F,
}

impl<F: FnMut(&Obj, u32) -> bool> ForEachOffset<'_, F> {
    fn visited(&mut self, e: &Obj, offset: u32) -> bool {
        if is_likely_unshared(e) {
            return false;
        }
        !self.cache.insert((e.raw() as usize, offset))
    }

    fn apply(&mut self, e: &Obj, offset: u32) {
        if matches!(
            expr_kind(e),
            ExprKind::Const | ExprKind::BVar | ExprKind::Sort
        ) {
            (self.f)(e, offset);
            return;
        }
        if self.visited(e, offset) {
            return;
        }
        if !(self.f)(e, offset) {
            return;
        }
        match expr_kind(e) {
            ExprKind::Const
            | ExprKind::BVar
            | ExprKind::Sort
            | ExprKind::Lit
            | ExprKind::MVar
            | ExprKind::FVar => {}
            ExprKind::MData => self.apply(mdata_expr(e), offset),
            ExprKind::Proj => self.apply(proj_expr(e), offset),
            ExprKind::App => {
                self.apply(app_fn(e), offset);
                self.apply(app_arg(e), offset);
            }
            ExprKind::Lambda | ExprKind::Pi => {
                self.apply(binding_domain(e), offset);
                self.apply(binding_body(e), offset + 1);
            }
            ExprKind::Let => {
                self.apply(let_type(e), offset);
                self.apply(let_value(e), offset);
                self.apply(let_body(e), offset + 1);
            }
        }
    }
}

/// `for_each(e, f(e, offset))`.
pub fn for_each_offset(e: &Obj, f: &mut impl FnMut(&Obj, u32) -> bool) {
    ForEachOffset {
        cache: FxHashSet::default(),
        f,
    }
    .apply(e, 0);
}

/// `find(e, p)`: a copy of the first subterm satisfying `p`.
pub fn find_offset(e: &Obj, p: &mut impl FnMut(&Obj, u32) -> bool) -> Option<Obj> {
    let mut result: Option<Obj> = None;
    for_each_offset(e, &mut |e, offset| {
        if result.is_some() {
            false
        } else if p(e, offset) {
            result = Some(e.clone());
            false
        } else {
            true
        }
    });
    result
}

/// `has_loose_bvar(e, i)`.
pub fn has_loose_bvar(e: &Obj, i: u32) -> bool {
    if !has_loose_bvars(e) {
        return false;
    }
    let mut found = false;
    for_each_offset(e, &mut |e, offset| {
        if found {
            return false;
        }
        let n_i = i.wrapping_add(offset);
        if n_i < i {
            return false;
        }
        if n_i >= get_loose_bvar_range(e) {
            return false;
        }
        if is_bvar(e) {
            let v = Nat::view(bvar_idx(e));
            if v.is_small() && v.get_small_value() == n_i as usize {
                found = true;
            }
        }
        true
    });
    found
}

/// `expr_eq_fn<false>`.
struct ExprEq {
    cache: Option<FxHashSet<(usize, usize)>>,
    counter: usize,
}

impl ExprEq {
    fn check_cache(&mut self, a: &Obj, b: &Obj) -> bool {
        if a.is_exclusive() || b.is_exclusive() {
            return false;
        }
        let c = self.cache.get_or_insert_with(FxHashSet::default);
        !c.insert((a.raw() as usize, b.raw() as usize))
    }

    fn apply(&mut self, a: &Obj, b: &Obj, root: bool) -> bool {
        if a.ptr_eq(b) {
            return true;
        }
        if expr_hash(a) != expr_hash(b) {
            return false;
        }
        if expr_kind(a) != expr_kind(b) {
            return false;
        }
        match expr_kind(a) {
            ExprKind::BVar => return Nat::eq(bvar_idx(a), bvar_idx(b)),
            ExprKind::Lit => return literal_eq(lit_value(a), lit_value(b)),
            ExprKind::MVar => return name_eq(mvar_name(a), mvar_name(b)),
            ExprKind::FVar => return name_eq(fvar_name(a), fvar_name(b)),
            ExprKind::Sort => return level_eq(sort_level(a), sort_level(b)),
            _ => {}
        }
        if !root && self.check_cache(a, b) {
            return true;
        }
        self.counter += 1;
        match expr_kind(a) {
            ExprKind::MData => {
                self.apply(mdata_expr(a), mdata_expr(b), false)
                    && kvmap_eq(mdata_data(a), mdata_data(b))
            }
            ExprKind::Proj => {
                self.apply(proj_expr(a), proj_expr(b), false)
                    && name_eq(proj_sname(a), proj_sname(b))
                    && Nat::eq(proj_idx(a), proj_idx(b))
            }
            ExprKind::Const => {
                name_eq(const_name(a), const_name(b))
                    && levels_list_eq(const_levels(a), const_levels(b))
            }
            ExprKind::App => {
                if !self.apply(app_arg(a), app_arg(b), false) {
                    return false;
                }
                let (mut ca, mut cb) = (app_fn(a), app_fn(b));
                loop {
                    if !is_app(ca) {
                        break;
                    }
                    if !is_app(cb) {
                        return false;
                    }
                    if !self.apply(app_arg(ca), app_arg(cb), false) {
                        return false;
                    }
                    ca = app_fn(ca);
                    cb = app_fn(cb);
                }
                self.apply(ca, cb, false)
            }
            ExprKind::Lambda | ExprKind::Pi => {
                self.apply(binding_domain(a), binding_domain(b), false)
                    && self.apply(binding_body(a), binding_body(b), false)
            }
            ExprKind::Let => {
                self.apply(let_type(a), let_type(b), false)
                    && self.apply(let_value(a), let_value(b), false)
                    && self.apply(let_body(a), let_body(b), false)
                    && let_nondep(a) == let_nondep(b)
            }
            _ => unreachable!(),
        }
    }
}

impl Drop for ExprEq {
    fn drop(&mut self) {
        if self.counter > 0 {
            slean_leanobj::abi::add_heartbeats(self.counter as u64);
        }
    }
}

fn levels_list_eq(a: &Obj, b: &Obj) -> bool {
    let (mut a, mut b) = (a, b);
    loop {
        match (list_is_nil(a), list_is_nil(b)) {
            (true, true) => return true,
            (false, false) => {
                if !level_eq(list_head(a), list_head(b)) {
                    return false;
                }
                a = list_tail(a);
                b = list_tail(b);
            }
            _ => return false,
        }
    }
}

/// `operator==` on `KVMap`: `list_ref`'s (a shared tail is equal) over `pair_ref`'s
/// (`Name` then `DataValue`).
fn kvmap_eq(a: &Obj, b: &Obj) -> bool {
    let (mut a, mut b) = (a, b);
    while !a.is_scalar() && !b.is_scalar() {
        if a.ptr_eq(b) {
            return true;
        }
        let (pa, pb) = (list_head(a), list_head(b));
        if !name_eq(pa.field(0), pb.field(0)) {
            return false;
        }
        if unsafe { lean_data_value_beq(pa.field(1).to_obj_arg(), pb.field(1).to_obj_arg()) } == 0 {
            return false;
        }
        a = list_tail(a);
        b = list_tail(b);
    }
    a.is_scalar() && b.is_scalar()
}

/// `operator==` on expressions (`is_equal`): structural, up to binder names and infos.
pub fn is_equal(a: &Obj, b: &Obj) -> bool {
    ExprEq {
        cache: None,
        counter: 0,
    }
    .apply(a, b, true)
}

/// `cheap_beta_reduce`.
pub fn cheap_beta_reduce(e: &Obj) -> Obj {
    if !is_app(e) {
        return e.clone();
    }
    let mut f = get_app_fn(e).clone();
    if !is_lambda(&f) {
        return e.clone();
    }
    let mut args: Vec<Obj> = Vec::new();
    get_app_args(e, &mut args);
    let mut i = 0;
    while is_lambda(&f) && i < args.len() {
        i += 1;
        f = binding_body(&f).clone();
    }
    if !has_loose_bvars(&f) {
        mk_app_n(&f, &args[i..])
    } else if is_bvar(&f) {
        let k = Nat::view(bvar_idx(&f)).get_small_value();
        mk_app_n(&args[i - k - 1], &args[i..])
    } else {
        e.clone()
    }
}

/// `map_reuse` on a `levels` list.
fn map_reuse_levels(l: &Obj, f: &mut impl FnMut(&Obj) -> Obj) -> Obj {
    if list_is_nil(l) {
        return l.clone();
    }
    let mut cells: Vec<&Obj> = Vec::new();
    let mut c = l;
    while !list_is_nil(c) {
        cells.push(c);
        c = list_tail(c);
    }
    let mut it = cells.len();
    while it > 0 {
        it -= 1;
        let curr = cells[it];
        let h = list_head(curr);
        let new_h = f(h);
        if !new_h.ptr_eq(h) {
            let t = list_tail(curr);
            let mut r = crate::obj::list_cons(&new_h, t);
            drop(new_h);
            while it > 0 {
                it -= 1;
                let curr = cells[it];
                let nh = f(list_head(curr));
                r = crate::obj::list_cons(&nh, &r);
            }
            return r;
        }
    }
    l.clone()
}

/// `instantiate_lparams(e, lps, ls)`.
pub fn instantiate_lparams(e: &Obj, lps: &Obj, ls: &Obj) -> Obj {
    if !has_univ_param(e) {
        return e.clone();
    }
    replace_offset(e, &mut |e, _| {
        if !has_univ_param(e) {
            return Some(e.clone());
        }
        if is_const(e) {
            let nl = map_reuse_levels(const_levels(e), &mut |l| instantiate_level(l, lps, ls));
            Some(update_const(e, &nl))
        } else if is_sort(e) {
            let l = instantiate_level(sort_level(e), lps, ls);
            Some(update_sort(e, &l))
        } else {
            None
        }
    })
}

/// `instantiate_type_lparams`.
pub fn instantiate_type_lparams(info: &ConstantInfo, ls: &Obj) -> Obj {
    if info.get_num_lparams() != crate::obj::list_length(ls) {
        panic!("#universes mismatch at instantiateTypeLevelParams");
    }
    if list_is_nil(ls) || !has_univ_param(info.get_type()) {
        return info.get_type().clone();
    }
    instantiate_lparams(info.get_type(), info.get_lparams(), ls)
}

/// `instantiate_value_lparams`.
pub fn instantiate_value_lparams(info: &ConstantInfo, ls: &Obj) -> Obj {
    if info.get_num_lparams() != crate::obj::list_length(ls) {
        panic!("#universes mismatch at instantiateValueLevelParams");
    }
    if list_is_nil(ls) || !has_univ_param(&info.get_value()) {
        return info.get_value();
    }
    instantiate_lparams(&info.get_value(), info.get_lparams(), ls)
}

fn has_loose_bvars_in_domain(b: &Obj, vidx: u32, strict: bool) -> bool {
    if is_pi(b) {
        if has_loose_bvar(binding_domain(b), vidx) {
            if binding_info(b).is_explicit()
                || has_loose_bvars_in_domain(binding_body(b), 0, strict)
            {
                return true;
            }
        }
        has_loose_bvars_in_domain(binding_body(b), vidx + 1, strict)
    } else if !strict {
        has_loose_bvar(b, vidx)
    } else {
        false
    }
}

fn infer_implicit_n(t: &Obj, num_params: u32, strict: bool) -> Obj {
    if num_params == 0 {
        t.clone()
    } else if is_pi(t) {
        let new_body = infer_implicit_n(binding_body(t), num_params - 1, strict);
        if !binding_info(t).is_explicit() {
            update_binding(t, binding_domain(t), &new_body)
        } else if has_loose_bvars_in_domain(&new_body, 0, strict) {
            update_binding_bi(t, binding_domain(t), &new_body, BinderInfo::Implicit)
        } else {
            update_binding(t, binding_domain(t), &new_body)
        }
    } else {
        t.clone()
    }
}

/// `infer_implicit(t, strict)`.
pub fn infer_implicit(t: &Obj, strict: bool) -> Obj {
    infer_implicit_n(t, u32::MAX, strict)
}
