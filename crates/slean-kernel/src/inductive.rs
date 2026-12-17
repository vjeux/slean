//! Inductive types: checking a (mutual, nested) inductive declaration and generating
//! its constructors and recursors.
//!
//! A port of Lean 4's `src/kernel/inductive.cpp` (v4.36.0): `add_inductive_fn`,
//! `elim_nested_inductive_fn`, `check_uniform_ind_occs` and the restoration of nested
//! occurrences.

use std::rc::Rc;

use rustc_hash::FxHashMap;
use slean_term::decl::*;
use slean_term::*;

use crate::expr::*;
use crate::level::LevelOps;
use crate::tc::{Checker, R, reject};

/// What the constants of an inductive block's own terms may name while one of its
/// checks runs (Lean's environment at that point of `add_inductive_fn`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum BlockVis {
    /// The constants declared before the block (its types' types).
    Before,
    /// Those and the block's inductive types, not its constructors or recursors (its
    /// constructors' types).
    Types,
    /// Those and every constant of the block (its recursors' types).
    All,
}

/// Another checker for the closed terms of an inductive block (the evaluation-based one,
/// whose caches outlive the block): the reference port asks it to type-check a term instead of
/// checking it itself. The terms are the port's (`src`, its overlay of the store): the other
/// checker reads them, or copies of them in its own overlay of the same store.
pub(crate) trait BlockChecker {
    /// Type-checks the closed term `e`, with universe parameters `lparams`, seeing the
    /// constants `vis` names. `Ok(false)`: not checked (the caller checks the term itself).
    fn check_block_term(
        &mut self,
        src: &Local<'_>,
        e: ExprId,
        lparams: &[NameId],
        vis: BlockVis,
    ) -> R<bool>;
    /// Starts deciding for block `d`, checking its terms in its safety mode (an unsafe block's
    /// may use unsafe constants), its inductive types declared as [`BlockVis::Types`] has them
    /// where the checker's environment does not hold the block.
    fn begin_block(&mut self, src: &Local<'_>, d: &IndDecl);
    /// Declares the constants the block generated (`generated`, from `src`), which
    /// [`BlockVis::All`] sees, where the checker's environment does not hold the block.
    fn declare_generated(&mut self, src: &Local<'_>, generated: &[ConstantInfo]);
    /// The first of the `n` parameters of `b` whose type is not definitionally that of the same
    /// parameter of `a`, the block's first type, its binders exposed by `whnf` (each pair under one
    /// local of `a`'s parameter's type): `b` another of the block's types when `b_whnf`, its binders
    /// exposed by `whnf` too, else a constructor's type, read as written (Lean's
    /// `check_inductive_types` and `check_constructors`). Store terms, with universe parameters
    /// `lparams`, seeing the constants `vis` names. `Ok(None)`: not decided (the caller compares
    /// them itself); `Ok(Some(None))`: every parameter both have matches.
    fn params_differ(
        &mut self,
        src: &Local<'_>,
        a: ExprId,
        b: ExprId,
        n: usize,
        b_whnf: bool,
        lparams: &[NameId],
        vis: BlockVis,
    ) -> R<Option<Option<usize>>>;
}

/// A constructor of an inductive declaration.
#[derive(Clone, Debug)]
pub struct IndCtor {
    /// Name.
    pub name: NameId,
    /// Type.
    pub ty: ExprId,
}

/// One inductive type of a declaration.
#[derive(Clone, Debug)]
pub struct IndType {
    /// Name.
    pub name: NameId,
    /// Type.
    pub ty: ExprId,
    /// Constructors.
    pub ctors: Vec<IndCtor>,
    /// Lean 4.38's flags (spec 014 FR27), which a Lean 4.38 export declares: the type is then
    /// checked as Lean 4.38 checks it. None from Lean v4.36.
    pub flags: Option<IndFlags>,
}

/// Lean's `inductive_decl`.
#[derive(Clone, Debug)]
pub struct IndDecl {
    /// Universe parameters.
    pub lparams: Vec<NameId>,
    /// Number of parameters.
    pub nparams: u32,
    /// The types.
    pub types: Vec<IndType>,
    /// `unsafe inductive`
    pub is_unsafe: bool,
}

// -------------------------------------------------------------------------------------
// Name helpers
// -------------------------------------------------------------------------------------

/// `Name.appendAfter` (Init/Prelude.lean, through `Name.modifyBase`): the suffix goes on the
/// name's base, before its macro scopes (`a._@.M._hyg.3` gives `a_ih._@.M._hyg.3`).
pub(crate) fn append_after<T: TermsMut>(st: &mut T, n: NameId, suffix: &str) -> NameId {
    match split_macro_scopes(st, n) {
        Some((base, scopes)) => {
            let base = append_after_base(st, base, suffix);
            scopes.iter().fold(base, |p, part| match *part {
                NamePart::Str(ref s) => st.mk_name_str(p, s),
                NamePart::Num(k) => st.mk_name_num(p, k),
            })
        }
        None => append_after_base(st, n, suffix),
    }
}

fn append_after_base<T: TermsMut>(st: &mut T, n: NameId, suffix: &str) -> NameId {
    match st.name_view(n) {
        NameView::Str(p, s) => {
            let s2 = format!("{}{}", st.str(s), suffix);
            st.mk_name_str(p, &s2)
        }
        _ => st.mk_name_str(n, suffix),
    }
}

/// One component of a name.
enum NamePart {
    Str(String),
    Num(u64),
}

/// `Name.hasMacroScopes` and `extractMacroScopes`, as `Name.modifyBase` uses them: a name whose
/// last string component is `_hyg` splits into its base (the components before the `_@` nearest
/// that `_hyg`) and the rest, from that `_@` on.
fn split_macro_scopes<T: TermsMut>(st: &T, n: NameId) -> Option<(NameId, Vec<NamePart>)> {
    let mut parts = Vec::new();
    let mut ids = Vec::new();
    let mut m = n;
    loop {
        match st.name_view(m) {
            NameView::Anonymous => break,
            NameView::Str(p, s) => {
                parts.push(NamePart::Str(st.str(s).to_string()));
                ids.push(p);
                m = p;
            }
            NameView::Num(p, k) => {
                parts.push(NamePart::Num(k));
                ids.push(p);
                m = p;
            }
        }
    }
    // `parts[i]` is the i-th component from the end; `ids[i]` the name before it.
    let hyg = parts.iter().position(|p| !matches!(p, NamePart::Num(_)))?;
    if !matches!(&parts[hyg], NamePart::Str(s) if s == "_hyg") {
        return None;
    }
    let at =
        (hyg + 1..parts.len()).find(|&i| matches!(&parts[i], NamePart::Str(s) if s == "_@"))?;
    let base = ids[at];
    let mut rest: Vec<NamePart> = parts.drain(..=at).collect();
    rest.reverse();
    Some((base, rest))
}

/// `Name.appendIndexAfter`
pub(crate) fn append_index_after<T: TermsMut>(st: &mut T, n: NameId, i: u32) -> NameId {
    append_after(st, n, &format!("_{i}"))
}

/// `name::replace_prefix`
pub(crate) fn replace_prefix<T: TermsMut>(
    st: &mut T,
    n: NameId,
    prefix: NameId,
    new_prefix: NameId,
) -> NameId {
    if n == prefix {
        return new_prefix;
    }
    match st.name_view(n) {
        NameView::Anonymous => n,
        NameView::Str(p, s) => {
            let p2 = replace_prefix(st, p, prefix, new_prefix);
            if p2 == p {
                n
            } else {
                st.intern_name(NameView::Str(p2, s))
            }
        }
        NameView::Num(p, v) => {
            let p2 = replace_prefix(st, p, prefix, new_prefix);
            if p2 == p { n } else { st.mk_name_num(p2, v) }
        }
    }
}

/// `n1 + n2` on names.
pub(crate) fn name_concat<T: TermsMut>(st: &mut T, n1: NameId, n2: NameId) -> NameId {
    match st.name_view(n2) {
        NameView::Anonymous => n1,
        NameView::Str(p, s) => {
            let p2 = name_concat(st, n1, p);
            st.intern_name(NameView::Str(p2, s))
        }
        NameView::Num(p, v) => {
            let p2 = name_concat(st, n1, p);
            st.mk_name_num(p2, v)
        }
    }
}

/// Whether `p` is a prefix of `n` (or equal).
pub(crate) fn is_prefix_of<T: Terms>(st: &T, p: NameId, mut n: NameId) -> bool {
    loop {
        if n == p {
            return true;
        }
        match st.name_view(n) {
            NameView::Anonymous => return false,
            NameView::Str(q, _) | NameView::Num(q, _) => n = q,
        }
    }
}

// -------------------------------------------------------------------------------------
// Checks shared with declarations
// -------------------------------------------------------------------------------------

impl Checker<'_> {
    /// `check_name`: the name must not be declared yet, nor be the anonymous name, the checkers'
    /// placeholder (spec 014 FR20).
    pub fn check_name(&mut self, n: NameId) -> R<()> {
        crate::builtins::check_not_anonymous(n)?;
        self.check_name_free(n)
    }

    /// The name must not be declared yet.
    pub(crate) fn check_name_free(&mut self, n: NameId) -> R<()> {
        self.ensure(n)?;
        if self.find_const(n).is_some() {
            return self.reject_at(
                format!(
                    "constant has already been declared '{}'",
                    self.st.name_to_string(n)
                ),
                crate::tc::Detail::AlreadyDeclared(n),
            );
        }
        // A constant the loader holds is declared already, though the check holds its own copy
        // of the declaration (spec 014 FR20).
        if self.env.get(n).is_none()
            && let Some(l) = self.loader
        {
            match l.load_info(n, &mut self.st) {
                Ok(Some(_)) => {
                    return self.reject_at(
                        format!(
                            "constant has already been declared '{}'",
                            self.st.name_to_string(n)
                        ),
                        crate::tc::Detail::AlreadyDeclared(n),
                    );
                }
                Ok(None) => {}
                Err(m) => {
                    return crate::tc::decline(format!(
                        "constant '{}' could not be loaded: {m}",
                        self.st.name_to_string(n)
                    ));
                }
            }
        }
        Ok(())
    }

    /// `check_no_metavar_no_fvar`
    pub fn check_no_mvar_no_fvar(&self, n: NameId, e: ExprId) -> R<()> {
        let node = self.st.expr(e);
        if node.has_mvar() {
            return self.reject_at(
                format!(
                    "declaration has metavariables '{}'",
                    self.st.name_to_string(n)
                ),
                crate::tc::Detail::DeclHasMVars(n, e),
            );
        }
        if node.has_fvar() {
            return self.reject_at(
                format!(
                    "declaration has free variables '{}'",
                    self.st.name_to_string(n)
                ),
                crate::tc::Detail::DeclHasFVars(n, e),
            );
        }
        Ok(())
    }

    /// `check_duplicated_univ_params`
    pub fn check_duplicated_univ_params(&self, ls: &[NameId]) -> R<()> {
        for (i, p) in ls.iter().enumerate() {
            if ls[i + 1..].contains(p) {
                return crate::tc::reject_other(format!(
                    "failed to add declaration to environment, duplicate universe level parameter: '{}'",
                    self.st.name_to_string(*p)
                ));
            }
        }
        Ok(())
    }

    fn check_no_nested_aux(&self, n: NameId, e: ExprId) -> R<()> {
        let nested = self.names.nested;
        let st = &self.st;
        if find(st, e, &mut |_, node| match node.view() {
            ExprView::Const(c, _) => is_prefix_of(st, nested, c),
            ExprView::Proj(s, _, _) => is_prefix_of(st, nested, s),
            _ => false,
        }) {
            return crate::tc::reject_other(format!(
                "invalid declaration '{}', it uses the reserved prefix '_nested'",
                self.st.name_to_string(n)
            ));
        }
        Ok(())
    }

    fn check_uniform_ind_occs(&mut self, d: &IndDecl) -> R<()> {
        let nparams = d.nparams as usize;
        let lvls: Vec<LevelId> = d.lparams.iter().map(|&p| self.st.mk_param(p)).collect();
        let lvls = self.st.intern_levels(&lvls);
        let ind_names: Vec<NameId> = d.types.iter().map(|t| t.name).collect();
        for t in &d.types {
            for c in &t.ctors {
                let mut seen: FxHashMap<(u32, u32), ()> = FxHashMap::default();
                let mut stack = vec![(c.ty, 0u32)];
                while let Some((e, offset)) = stack.pop() {
                    if seen.insert((e.raw(), offset), ()).is_some() {
                        continue;
                    }
                    let (f, args) = {
                        let mut a = Vec::new();
                        let f = self.st.app_spine(e, &mut a);
                        (f, a)
                    };
                    let mut descend = true;
                    if let ExprView::Const(fc, fl) = self.st.expr_view(f)
                        && ind_names.contains(&fc)
                        && args.len() <= nparams
                    {
                        let mut ok =
                            args.len() == nparams && offset as usize >= nparams && fl == lvls;
                        for (i, &a) in args.iter().enumerate() {
                            if !ok {
                                break;
                            }
                            ok = self.st.expr_view(a) == ExprView::BVar(offset - 1 - i as u32);
                        }
                        if !ok {
                            return crate::tc::reject_other(format!(
                                "invalid occurrence of datatype '{}' being declared: it must be applied to the parameters and universe levels of the mutual declaration",
                                self.st.name_to_string(fc)
                            ));
                        }
                        descend = false;
                    }
                    if descend {
                        match self.st.expr_view(e) {
                            ExprView::App(f, a) => {
                                stack.push((a, offset));
                                stack.push((f, offset));
                            }
                            ExprView::Lam(_, ty, b, _) | ExprView::Pi(_, ty, b, _) => {
                                stack.push((b, offset + 1));
                                stack.push((ty, offset));
                            }
                            ExprView::Let(_, ty, v, b, _) => {
                                stack.push((b, offset + 1));
                                stack.push((v, offset));
                                stack.push((ty, offset));
                            }
                            ExprView::MData(_, x) | ExprView::Proj(_, _, x) => {
                                stack.push((x, offset))
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn add_to_overlay(&mut self, info: ConstantInfo) -> R<()> {
        self.check_name(info.name())?;
        self.overlay.insert(info.name(), Rc::new(info));
        Ok(())
    }

    fn get_overlay_or_env(&mut self, n: NameId) -> R<Rc<ConstantInfo>> {
        self.ensure(n)?;
        match self.find_const(n) {
            Some(c) => Ok(Rc::new((*c).clone())),
            None => reject(format!("unknown constant '{}'", self.st.name_to_string(n))),
        }
    }

    /// Checks an inductive declaration and returns the constants Lean's kernel adds for
    /// it (types, constructors, recursors, in that order). The environment is not
    /// changed; `self.overlay` is used and cleared.
    pub fn add_inductive(&mut self, d: &IndDecl) -> R<Vec<ConstantInfo>> {
        self.value_missing = false;
        let r = self
            .add_inductive_with(d, None)
            .map(|(generated, _)| generated);
        self.settle(r)
    }

    /// [`Checker::add_inductive`], with `nbe` type-checking the types of the declaration's
    /// inductive types and constructors (the declaration's own terms, from the store) when the
    /// declaration is safe and has no nested occurrence. Returns, with the constants, whether
    /// the recursors' types are left to check: with `nbe`, the caller checks the export's
    /// recursor types once they are known to equal the generated ones.
    pub(crate) fn add_inductive_with(
        &mut self,
        d: &IndDecl,
        nbe: Option<&mut dyn BlockChecker>,
    ) -> R<(Vec<ConstantInfo>, bool)> {
        self.ambient.clear();
        // Cached facts may mention the constants of the overlay, which this function
        // replaces (auxiliary types for nested occurrences, then restored constants) and
        // finally removes: no cache entry may survive such a change.
        self.overlay.clear();
        self.clear_caches();
        let r = self.add_inductive_core(d, nbe);
        self.overlay.clear();
        self.clear_caches();
        r
    }

    fn add_inductive_core(
        &mut self,
        d: &IndDecl,
        nbe: Option<&mut dyn BlockChecker>,
    ) -> R<(Vec<ConstantInfo>, bool)> {
        // Lean v4.37 refuses loose bound variables here too (environment.cpp's `add_inductive`).
        let loose = |tc: &Self, e: ExprId| -> R<()> {
            if tc.v4_37 && tc.st.expr(e).loose_bvar_range() > 0 {
                return crate::tc::reject_other(
                    "type checker does not support loose bound variables, replace them with free variables before invoking it",
                );
            }
            Ok(())
        };
        for t in &d.types {
            self.check_no_mvar_no_fvar(t.name, t.ty)?;
            loose(self, t.ty)?;
            self.check_no_nested_aux(t.name, t.ty)?;
            for c in &t.ctors {
                self.check_no_mvar_no_fvar(c.name, c.ty)?;
                loose(self, c.ty)?;
                self.check_no_nested_aux(c.name, c.ty)?;
            }
        }
        self.check_uniform_ind_occs(d)?;
        let res = ElimNested::run(self, d)?;
        let nnested = res.aux2nested.len() as u32;
        let saved_safety = self.safety;
        self.safety = if d.is_unsafe {
            DefinitionSafety::Unsafe
        } else {
            DefinitionSafety::Safe
        };
        // The block checker sees the export's terms, in the declaration's safety mode.
        let mut nbe = nbe;
        if let Some(n) = nbe.as_deref_mut() {
            n.begin_block(&self.st, d);
        }
        let deferred = nbe.is_some();
        let r = AddInductive::new(&res.aux_decl, nnested, d, nbe).run(self);
        self.safety = saved_safety;
        let generated = r?;
        if nnested == 0 {
            return Ok((generated, deferred));
        }
        // Restore the nested occurrences.
        let aux_env: FxHashMap<NameId, Rc<ConstantInfo>> = std::mem::take(&mut self.overlay);
        self.clear_caches();
        let aux_get = |n: NameId| aux_env.get(&n).cloned();
        let all_ind_names: Vec<NameId> = d.types.iter().map(|t| t.name).collect();
        let main_name = d.types[0].name;
        let main_all = match aux_get(main_name).as_deref() {
            Some(ConstantInfo::Induct(v)) => v.all.clone(),
            _ => return reject("failed to restore nested inductive types"),
        };
        let mut aux_rec_names = Vec::new();
        let mut aux_rec_map: FxHashMap<NameId, NameId> = FxHashMap::default();
        let rec_suffix = self.names.rec_;
        let main_rec = name_concat(&mut self.st, main_name, rec_suffix);
        let mut next_idx = 1;
        for (i, &ind_name) in main_all.iter().enumerate() {
            if i >= d.types.len() {
                let old = name_concat(&mut self.st, ind_name, rec_suffix);
                let new = append_index_after(&mut self.st, main_rec, next_idx);
                next_idx += 1;
                aux_rec_names.push(old);
                aux_rec_map.insert(old, new);
            }
        }
        let mut out = Vec::new();
        let mut new_rec_names = Vec::new();
        let process_rec =
            |tc: &mut Checker<'_>, out: &mut Vec<ConstantInfo>, rec_name: NameId| -> R<()> {
                let new_rec_name = aux_rec_map.get(&rec_name).copied().unwrap_or(rec_name);
                let Some(info) = aux_get(rec_name) else {
                    return reject("failed to restore nested inductive types, missing recursor");
                };
                let ConstantInfo::Rec(rv) = &*info else {
                    return reject("failed to restore nested inductive types, recursor expected");
                };
                let new_ty = res.restore_nested(tc, rv.cval.ty, &aux_env, &aux_rec_map)?;
                let mut rules = Vec::new();
                for rule in &rv.rules {
                    let rhs = res.restore_nested(tc, rule.rhs, &aux_env, &aux_rec_map)?;
                    let ctor = if new_rec_name != rec_name {
                        res.restore_constructor_name(tc, &aux_env, rule.ctor)?
                    } else {
                        rule.ctor
                    };
                    rules.push(RecursorRule {
                        ctor,
                        nfields: rule.nfields,
                        rhs,
                    });
                }
                let ci = ConstantInfo::Rec(RecursorVal {
                    cval: ConstantVal {
                        name: new_rec_name,
                        level_params: rv.cval.level_params.clone(),
                        ty: new_ty,
                    },
                    all: all_ind_names.clone(),
                    num_params: rv.num_params,
                    num_indices: rv.num_indices,
                    num_motives: rv.num_motives,
                    num_minors: rv.num_minors,
                    rules,
                    k: rv.k,
                    is_unsafe: rv.is_unsafe,
                });
                tc.add_to_overlay(ci.clone())?;
                out.push(ci);
                Ok(())
            };
        let mut ctor_out = Vec::new();
        for t in &d.types {
            let Some(info) = aux_get(t.name) else {
                return reject("failed to restore nested inductive types");
            };
            let ConstantInfo::Induct(iv) = &*info else {
                return reject("failed to restore nested inductive types");
            };
            let ind = ConstantInfo::Induct(InductiveVal {
                all: all_ind_names.clone(),
                ..iv.clone()
            });
            self.add_to_overlay(ind.clone())?;
            out.push(ind);
            for &cn in &iv.ctors {
                let Some(ci) = aux_get(cn) else {
                    return reject("failed to restore nested inductive types");
                };
                let ConstantInfo::Ctor(cv) = &*ci else {
                    return reject("failed to restore nested inductive types");
                };
                let ty = res.restore_nested(self, cv.cval.ty, &aux_env, &FxHashMap::default())?;
                let c = ConstantInfo::Ctor(ConstructorVal {
                    cval: ConstantVal {
                        ty,
                        ..cv.cval.clone()
                    },
                    ..cv.clone()
                });
                self.add_to_overlay(c.clone())?;
                ctor_out.push(c);
            }
            let rn = name_concat(&mut self.st, t.name, rec_suffix);
            process_rec(self, &mut ctor_out, rn)?;
            new_rec_names.push(aux_rec_map.get(&rn).copied().unwrap_or(rn));
        }
        for &ar in &aux_rec_names {
            process_rec(self, &mut ctor_out, ar)?;
            new_rec_names.push(aux_rec_map[&ar]);
        }
        // Type check the nested occurrences and everything restore rewrote.
        let saved_safety = self.safety;
        self.safety = if d.is_unsafe {
            DefinitionSafety::Unsafe
        } else {
            DefinitionSafety::Safe
        };
        let r = (|| -> R<()> {
            // In the local context of the parameters, as Lean's kernel checks them (spec 014 FR31:
            // its exception's), then in an empty one.
            self.ambient = res
                .params
                .iter()
                .filter_map(|&p| match self.st.expr_view(p) {
                    ExprView::FVar(FVarId(i)) => Some(i),
                    _ => None,
                })
                .collect();
            // Each with a new type checker of Lean's (spec 014 FR15: its unfoldings counted as Lean's).
            self.fresh_for_counts();
            for &(_, nested) in &res.aux2nested {
                self.check(nested, &d.lparams)?;
            }
            self.ambient.clear();
            self.fresh_for_counts();
            for t in &d.types {
                for c in &t.ctors {
                    let ty = self.get_overlay_or_env(c.name)?.cval().ty;
                    self.check(ty, &d.lparams)?;
                }
            }
            for &rn in &new_rec_names {
                let info = self.get_overlay_or_env(rn)?;
                let ConstantInfo::Rec(rv) = &*info else {
                    return reject("recursor expected");
                };
                self.check(rv.cval.ty, &rv.cval.level_params)?;
                for rule in &rv.rules {
                    self.check(rule.rhs, &rv.cval.level_params)?;
                }
            }
            Ok(())
        })();
        self.safety = saved_safety;
        r?;
        out.extend(ctor_out);
        Ok((out, false))
    }
}

// -------------------------------------------------------------------------------------
// add_inductive_fn
// -------------------------------------------------------------------------------------

struct RecInfo {
    c: ExprId,
    minors: Vec<ExprId>,
    indices: Vec<ExprId>,
    major: ExprId,
}

struct AddInductive<'d, 'n> {
    d: &'d IndDecl,
    /// The declaration as the export states it (its terms are the store's), for `nbe`.
    orig: &'d IndDecl,
    /// The checker of the export's terms (see [`BlockChecker`]), for a safe declaration: it
    /// decides whether the declaration's own types and constructors' types are well typed and
    /// whether their parameters are the block's.
    nbe: Option<&'n mut dyn BlockChecker>,
    nparams: usize,
    nnested: u32,
    levels: Vec<LevelId>,
    levels_id: LevelsId,
    nindices: Vec<u32>,
    result_level: LevelId,
    is_not_zero: bool,
    params: Vec<ExprId>,
    ind_consts: Vec<ExprId>,
    ind_names: Vec<NameId>,
    elim_level: LevelId,
    elim_param: Option<NameId>,
    k_target: bool,
    rec_infos: Vec<RecInfo>,
    out: Vec<ConstantInfo>,
    /// Lean 4.38's flags of the block's types (spec 014 FR27), when its export declares them:
    /// the block is then checked as Lean 4.38 checks it.
    flags: Option<Vec<IndFlags>>,
    /// Lean 4.38's `m_is_impredicative`, `m_has_large_elim`, `m_has_projs` and `m_has_eta`.
    is_impredicative: bool,
    has_large_elim: bool,
    has_projs: Vec<bool>,
    has_eta: Vec<bool>,
}

impl<'d, 'n> AddInductive<'d, 'n> {
    fn new(
        d: &'d IndDecl,
        nnested: u32,
        orig: &'d IndDecl,
        nbe: Option<&'n mut dyn BlockChecker>,
    ) -> Self {
        let flags: Option<Vec<IndFlags>> = d.types.iter().map(|t| t.flags).collect();
        AddInductive {
            d,
            orig,
            // Lean 4.38 checks the constructors with the block's types as axioms: the reference
            // port checks a block with flags whole.
            nbe: nbe.filter(|_| flags.is_none()),
            nparams: d.nparams as usize,
            nnested,
            levels: Vec::new(),
            levels_id: LevelsId::EMPTY,
            nindices: Vec::new(),
            result_level: LevelId::ZERO,
            is_not_zero: false,
            params: Vec::new(),
            ind_consts: Vec::new(),
            ind_names: d.types.iter().map(|t| t.name).collect(),
            elim_level: LevelId::ZERO,
            elim_param: None,
            k_target: false,
            rec_infos: Vec::new(),
            out: Vec::new(),
            flags,
            is_impredicative: false,
            has_large_elim: false,
            has_projs: Vec::new(),
            has_eta: Vec::new(),
        }
    }

    fn run(mut self, tc: &mut Checker<'_>) -> R<Vec<ConstantInfo>> {
        if let Some(flags) = &self.flags {
            tc.block_flags = self
                .d
                .types
                .iter()
                .map(|t| t.name)
                .zip(flags.iter().copied())
                .collect();
            let r = self.run_renovated(tc);
            tc.block_flags.clear();
            return r;
        }
        tc.check_duplicated_univ_params(&self.d.lparams)?;
        self.check_inductive_types(tc)?;
        self.declare_inductive_types(tc)?;
        self.check_constructors(tc)?;
        self.declare_constructors(tc)?;
        self.init_elim_level(tc)?;
        self.init_k_target(tc);
        self.mk_rec_infos(tc)?;
        self.declare_recursors(tc)?;
        self.check_recursors(tc)?;
        Ok(self.out)
    }

    /// Lean 4.38's `add_inductive_fn::operator()` (src/kernel/inductive.cpp, Lean 4.38.0), for a
    /// block whose types declare its flags (spec 014 FR27): the flags are checked against the
    /// declaration, the constructors with the block's types as axioms, large elimination and
    /// computation rules only for a type declaring large elimination.
    fn run_renovated(&mut self, tc: &mut Checker<'_>) -> R<Vec<ConstantInfo>> {
        tc.check_duplicated_univ_params(&self.d.lparams)?;
        self.check_inductive_types(tc)?;
        self.init_projs_eta(tc)?;
        self.init_k_target_renovated(tc)?;
        self.check_large_elim()?;
        self.init_elim_level(tc)?;
        // `check_constructors` in an environment where the block's types are axioms (Lean's
        // issue #16649): nothing may use that they are inductive.
        for it in &self.d.types {
            tc.check_name(it.name)?;
            tc.add_to_overlay(ConstantInfo::Axiom(AxiomVal {
                cval: ConstantVal {
                    name: it.name,
                    level_params: self.d.lparams.clone(),
                    ty: it.ty,
                },
                is_unsafe: self.d.is_unsafe,
            }))?;
        }
        let r = self.check_constructors(tc);
        for it in &self.d.types {
            tc.overlay.remove(&it.name);
        }
        tc.clear_caches();
        r?;
        self.declare_inductive_types(tc)?;
        self.declare_constructors(tc)?;
        self.mk_rec_infos(tc)?;
        self.declare_recursors(tc)?;
        self.check_recursors(tc)?;
        Ok(std::mem::take(&mut self.out))
    }

    /// Lean 4.38's `init_projs_eta`.
    fn init_projs_eta(&mut self, tc: &Checker<'_>) -> R<()> {
        let flags = self.flags.clone().expect("a block with flags");
        let rec = self.is_rec(tc);
        for (idx, it) in self.d.types.iter().enumerate() {
            let f = flags[idx];
            if !f.has_projections {
                if f.has_eta {
                    return reject("Type cannot have eta with no projections");
                }
                self.has_projs.push(false);
                self.has_eta.push(false);
                continue;
            }
            if it.ctors.len() != 1 {
                return reject(
                    "Type cannot have projections: it doesn't have exactly one constructor",
                );
            }
            if self.nindices[idx] != 0 {
                return reject("Types cannot have projections: it has indices");
            }
            if self.is_impredicative {
                return reject("Impredicative types cannot have projections");
            }
            self.has_projs.push(true);
            if f.has_eta {
                if rec {
                    return reject("Recursive types cannot be eta-expandable");
                }
                self.has_eta.push(true);
            } else {
                self.has_eta.push(false);
            }
        }
        Ok(())
    }

    /// Lean 4.38's `init_K_target`: the declared `isK` holds only for a type K allows.
    fn init_k_target_renovated(&mut self, tc: &mut Checker<'_>) -> R<()> {
        let flags = self.flags.clone().expect("a block with flags");
        self.k_target = flags[0].is_k;
        if !self.k_target {
            if flags[1..].iter().any(|f| f.is_k) {
                return reject("Type is incorrectly marked as K-like");
            }
            return Ok(());
        }
        if !(self.d.types.len() == 1
            && tc.st.normalizes_to_zero(self.result_level)
            && self.d.types[0].ctors.len() == 1)
        {
            return reject("Type is incorrectly marked as K-like");
        }
        let mut it = self.d.types[0].ctors[0].ty;
        let mut i = 0;
        while let Some((_, b)) = Self::pi_parts(tc, it) {
            if i < self.nparams {
                it = b;
            } else {
                return reject("Type is incorrectly marked as K-like");
            }
            i += 1;
        }
        Ok(())
    }

    /// Lean 4.38's `check_large_elim`: a type declaring large elimination never lives in `Prop`,
    /// or is a single, predicative inductive predicate with no constructor, or one with eta or K.
    fn check_large_elim(&self) -> R<()> {
        if !self.has_large_elim {
            return Ok(());
        }
        let wrong = || reject("Type is incorrectly marked as having large elimination");
        if self.is_impredicative {
            return wrong();
        }
        if self.is_not_zero {
            return Ok(());
        }
        if self.d.types.len() > 1 {
            return wrong();
        }
        let n = self.d.types[0].ctors.len();
        if n == 0 || (n == 1 && (self.has_eta[0] || self.k_target)) {
            return Ok(());
        }
        wrong()
    }

    fn mk_local_decl(&self, tc: &mut Checker<'_>, n: NameId, t: ExprId, bi: BinderInfo) -> ExprId {
        let t = consume_type_annotations(&mut tc.st, &tc.names, t);
        let fv = tc.mk_local_decl(n, t, bi);
        // In the local context of the block's later checks, as in Lean's (spec 014 FR31).
        tc.ambient.push((tc.lctx.len() - 1) as u32);
        fv
    }

    fn mk_local_decl_for(&self, tc: &mut Checker<'_>, t: ExprId) -> ExprId {
        let ExprView::Pi(n, d, _, bi) = tc.st.expr_view(t) else {
            unreachable!("pi expected")
        };
        self.mk_local_decl(tc, n, d, bi)
    }

    fn param_type(&self, tc: &Checker<'_>, i: usize) -> ExprId {
        tc.local_decl(self.params[i]).expect("parameter").ty
    }

    fn pi_parts(tc: &Checker<'_>, t: ExprId) -> Option<(ExprId, ExprId)> {
        match tc.st.expr_view(t) {
            ExprView::Pi(_, d, b, _) => Some((d, b)),
            _ => None,
        }
    }

    fn check_inductive_types(&mut self, tc: &mut Checker<'_>) -> R<()> {
        self.levels = self.d.lparams.iter().map(|&p| tc.st.mk_param(p)).collect();
        self.levels_id = tc.st.intern_levels(&self.levels);
        let mut first = true;
        for (ti, it) in self.d.types.iter().enumerate() {
            tc.check_name(it.name)?;
            let rec_name = name_concat(&mut tc.st, it.name, tc.names.rec_);
            tc.check_name(rec_name)?;
            tc.check_no_mvar_no_fvar(it.name, it.ty)?;
            // Its type is checked in the environment before the block. A nested block's types are
            // the export's (its auxiliary types come after them), each with the type the
            // auxiliary block gives it: the evaluation-based checker checks the export's terms.
            let orig = self.orig.types.get(ti).map(|o| o.ty);
            debug_assert!(orig.is_none() || self.orig.types[ti].name == it.name);
            let checked = match (self.nbe.as_deref_mut(), orig) {
                (Some(nbe), Some(o)) => {
                    nbe.check_block_term(&tc.st, o, &self.d.lparams, BlockVis::Before)?
                }
                _ => false,
            };
            if !checked {
                tc.fresh_for_counts();
                tc.check(it.ty, &self.d.lparams)?;
            }
            // Whether its parameters are the first type's: the evaluation-based checker's decision
            // on the export's terms (spec 014 FR15). An auxiliary type of a nested block has the
            // block's own parameters.
            let differ = match (self.nbe.as_deref_mut(), orig) {
                (Some(nbe), Some(o)) if !first => nbe.params_differ(
                    &tc.st,
                    self.orig.types[0].ty,
                    o,
                    self.nparams,
                    true,
                    &self.d.lparams,
                    BlockVis::Before,
                )?,
                _ => None,
            };
            self.nindices.push(0);
            let mut i = 0;
            tc.fresh_for_counts();
            let mut ty = tc.whnf(it.ty)?;
            while let Some((dom, body)) = Self::pi_parts(tc, ty) {
                if i < self.nparams {
                    if first {
                        let p = self.mk_local_decl_for(tc, ty);
                        self.params.push(p);
                        ty = instantiate1(&mut tc.st, body, p);
                    } else {
                        let same = match differ {
                            Some(d) => d != Some(i),
                            None => {
                                let pt = self.param_type(tc, i);
                                tc.fresh_for_counts();
                                tc.is_def_eq(dom, pt)?
                            }
                        };
                        if !same {
                            return crate::tc::reject_other(
                                "parameters of all inductive datatypes must match",
                            );
                        }
                        ty = instantiate1(&mut tc.st, body, self.params[i]);
                    }
                    i += 1;
                } else {
                    let l = self.mk_local_decl_for(tc, ty);
                    ty = instantiate1(&mut tc.st, body, l);
                    *self.nindices.last_mut().expect("pushed") += 1;
                }
                tc.fresh_for_counts();
                ty = tc.whnf(ty)?;
            }
            if i != self.nparams {
                return crate::tc::reject_other(
                    "number of parameters mismatch in inductive datatype declaration",
                );
            }
            tc.fresh_for_counts();
            let s = tc.ensure_sort_for(ty, ty)?;
            let ExprView::Sort(l) = tc.st.expr_view(s) else {
                unreachable!()
            };
            if first {
                self.result_level = l;
                self.is_not_zero = tc.st.is_not_zero(l);
                // Lean 4.38 (spec 014 FR27): the block declares its impredicativity and large
                // elimination on its first type.
                if let Some(f) = it.flags {
                    self.has_large_elim = f.has_large_elim;
                    self.is_impredicative = f.is_impredicative;
                    if self.is_impredicative && !tc.st.normalizes_to_zero(l) {
                        return reject(
                            "inductive datatype marked as impredicative must always live in Prop",
                        );
                    }
                }
            } else {
                if !tc.st.level_equiv(l, self.result_level) {
                    return crate::tc::reject_other(
                        "mutually inductive types must live in the same universe",
                    );
                }
                if let Some(f) = it.flags {
                    if f.is_impredicative != self.is_impredicative {
                        return reject(
                            "mutually defined inductive types must all have the same impredicativity tag",
                        );
                    }
                    if f.has_large_elim != self.has_large_elim {
                        return reject(
                            "mutually defined inductive types must all have the same large elimination tag",
                        );
                    }
                }
            }
            let c = tc.st.mk_const(it.name, self.levels_id);
            self.ind_consts.push(c);
            first = false;
        }
        Ok(())
    }

    fn has_ind_occ(&self, tc: &Checker<'_>, t: ExprId) -> bool {
        let names = &self.ind_names;
        find(
            &tc.st,
            t,
            &mut |_, n| matches!(n.view(), ExprView::Const(c, _) if names.contains(&c)),
        )
    }

    fn is_rec(&self, tc: &Checker<'_>) -> bool {
        for it in &self.d.types {
            for c in &it.ctors {
                let mut t = c.ty;
                while let Some((d, b)) = Self::pi_parts(tc, t) {
                    if self.has_ind_occ(tc, d) {
                        return true;
                    }
                    t = b;
                }
            }
        }
        false
    }

    fn is_reflexive(&self, tc: &mut Checker<'_>) -> bool {
        for it in &self.d.types {
            for c in &it.ctors {
                let mut t = c.ty;
                while let Some((d, b)) = Self::pi_parts(tc, t) {
                    if tc.st.expr(d).kind() == ExprKind::Pi && self.has_ind_occ(tc, d) {
                        return true;
                    }
                    let l = self.mk_local_decl_for(tc, t);
                    t = instantiate1(&mut tc.st, b, l);
                }
            }
        }
        false
    }

    fn declare_inductive_types(&mut self, tc: &mut Checker<'_>) -> R<()> {
        let rec = self.is_rec(tc);
        let reflexive = self.is_reflexive(tc);
        for (idx, it) in self.d.types.iter().enumerate() {
            let info = ConstantInfo::Induct(InductiveVal {
                cval: ConstantVal {
                    name: it.name,
                    level_params: self.d.lparams.clone(),
                    ty: it.ty,
                },
                num_params: self.d.nparams,
                num_indices: self.nindices[idx],
                all: self.ind_names.clone(),
                ctors: it.ctors.iter().map(|c| c.name).collect(),
                num_nested: self.nnested,
                is_rec: rec,
                is_unsafe: self.d.is_unsafe,
                is_reflexive: reflexive,
            });
            tc.add_to_overlay(info.clone())?;
            self.out.push(info);
        }
        Ok(())
    }

    fn is_valid_ind_app_idx(&self, tc: &Checker<'_>, t: ExprId, i: usize) -> bool {
        let mut args = Vec::new();
        let f = tc.st.app_spine(t, &mut args);
        if f != self.ind_consts[i] || args.len() != self.nparams + self.nindices[i] as usize {
            return false;
        }
        for k in 0..self.nparams {
            if self.params[k] != args[k] {
                return false;
            }
        }
        for &a in &args[self.nparams..] {
            if self.has_ind_occ(tc, a) {
                return false;
            }
        }
        true
    }

    fn is_valid_ind_app(&self, tc: &Checker<'_>, t: ExprId) -> Option<usize> {
        (0..self.d.types.len()).find(|&i| self.is_valid_ind_app_idx(tc, t, i))
    }

    fn is_rec_argument(&self, tc: &mut Checker<'_>, t: ExprId) -> R<Option<usize>> {
        tc.fresh_for_counts();
        let mut t = tc.whnf(t)?;
        while let Some((_, b)) = Self::pi_parts(tc, t) {
            let l = self.mk_local_decl_for(tc, t);
            let i = instantiate1(&mut tc.st, b, l);
            tc.fresh_for_counts();
            t = tc.whnf(i)?;
        }
        Ok(self.is_valid_ind_app(tc, t))
    }

    fn check_positivity(
        &self,
        tc: &mut Checker<'_>,
        t: ExprId,
        cname: NameId,
        arg_idx: usize,
    ) -> R<()> {
        tc.fresh_for_counts();
        let t = tc.whnf(t)?;
        if !self.has_ind_occ(tc, t) {
            Ok(())
        } else if let Some((d, b)) = Self::pi_parts(tc, t) {
            if self.has_ind_occ(tc, d) {
                return crate::tc::reject_other(format!(
                    "arg #{} of '{}' has a non positive occurrence of the datatypes being declared",
                    arg_idx + 1,
                    tc.st.name_to_string(cname)
                ));
            }
            let l = self.mk_local_decl_for(tc, t);
            let i = instantiate1(&mut tc.st, b, l);
            self.check_positivity(tc, i, cname, arg_idx)
        } else if self.is_valid_ind_app(tc, t).is_some() {
            Ok(())
        } else {
            crate::tc::reject_other(format!(
                "arg #{} of '{}' contains a non valid occurrence of the datatypes being declared",
                arg_idx + 1,
                tc.st.name_to_string(cname)
            ))
        }
    }

    fn check_constructors(&mut self, tc: &mut Checker<'_>) -> R<()> {
        for (idx, it) in self.d.types.iter().enumerate() {
            let mut found: Vec<NameId> = Vec::new();
            for (ci, c) in it.ctors.iter().enumerate() {
                if found.contains(&c.name) {
                    return crate::tc::reject_other(format!(
                        "duplicate constructor name '{}'",
                        tc.st.name_to_string(c.name)
                    ));
                }
                found.push(c.name);
                tc.check_name(c.name)?;
                tc.check_no_mvar_no_fvar(c.name, c.ty)?;
                // Its type is checked with the block's types declared, not its constructors
                // or recursors: the export's (a nested block's constructor of one of its own types
                // names a nested occurrence the auxiliary block replaces by a type of the same
                // type).
                let orig = self
                    .orig
                    .types
                    .get(idx)
                    .and_then(|t| t.ctors.get(ci))
                    .map(|o| o.ty);
                debug_assert!(orig.is_none() || self.orig.types[idx].ctors[ci].name == c.name);
                let checked = match (self.nbe.as_deref_mut(), orig) {
                    (Some(nbe), Some(o)) => {
                        nbe.check_block_term(&tc.st, o, &self.d.lparams, BlockVis::Types)?
                    }
                    _ => false,
                };
                if !checked {
                    tc.fresh_for_counts();
                    tc.check(c.ty, &self.d.lparams)?;
                }
                // Whether its parameters are the block's: the evaluation-based checker's decision
                // on the export's terms (spec 014 FR15).
                let differ = match (self.nbe.as_deref_mut(), orig) {
                    (Some(nbe), Some(o)) => nbe.params_differ(
                        &tc.st,
                        self.orig.types[0].ty,
                        o,
                        self.nparams,
                        false,
                        &self.d.lparams,
                        BlockVis::Types,
                    )?,
                    _ => None,
                };
                let mut t = c.ty;
                let mut i = 0;
                while let Some((d, b)) = Self::pi_parts(tc, t) {
                    if i < self.nparams {
                        let same = match differ {
                            Some(x) => x != Some(i),
                            None => {
                                let pt = self.param_type(tc, i);
                                tc.fresh_for_counts();
                                tc.is_def_eq(d, pt)?
                            }
                        };
                        if !same {
                            return crate::tc::reject_other(format!(
                                "arg #{} of '{}' does not match inductive datatypes parameters'",
                                i + 1,
                                tc.st.name_to_string(c.name)
                            ));
                        }
                        t = instantiate1(&mut tc.st, b, self.params[i]);
                    } else {
                        tc.fresh_for_counts();
                        let s = tc.ensure_type(d)?;
                        let ExprView::Sort(sl) = tc.st.expr_view(s) else {
                            unreachable!()
                        };
                        // Lean 4.38 (spec 014 FR27): a field may be larger than the type only in an
                        // impredicative type, which declares it; Lean v4.36: in one in `Prop`.
                        let impredicative = if self.flags.is_some() {
                            self.is_impredicative
                        } else {
                            tc.st.normalizes_to_zero(self.result_level)
                        };
                        if !(tc.st.level_geq(self.result_level, sl) || impredicative) {
                            return crate::tc::reject_other(format!(
                                "universe level of type_of(arg #{}) of '{}' is too big for the corresponding inductive datatype",
                                i + 1,
                                tc.st.name_to_string(c.name)
                            ));
                        }
                        if !self.d.is_unsafe {
                            self.check_positivity(tc, d, c.name, i)?;
                        }
                        let l = self.mk_local_decl_for(tc, t);
                        t = instantiate1(&mut tc.st, b, l);
                    }
                    i += 1;
                }
                if !self.is_valid_ind_app_idx(tc, t, idx) {
                    return crate::tc::reject_other(format!(
                        "invalid return type for '{}'",
                        tc.st.name_to_string(c.name)
                    ));
                }
            }
        }
        Ok(())
    }

    fn declare_constructors(&mut self, tc: &mut Checker<'_>) -> R<()> {
        for it in &self.d.types {
            for (cidx, c) in it.ctors.iter().enumerate() {
                let mut arity = 0;
                let mut t = c.ty;
                while let Some((_, b)) = Self::pi_parts(tc, t) {
                    t = b;
                    arity += 1;
                }
                let info = ConstantInfo::Ctor(ConstructorVal {
                    cval: ConstantVal {
                        name: c.name,
                        level_params: self.d.lparams.clone(),
                        ty: c.ty,
                    },
                    induct: it.name,
                    cidx: cidx as u32,
                    num_params: self.d.nparams,
                    num_fields: arity - self.d.nparams,
                    is_unsafe: self.d.is_unsafe,
                });
                tc.add_to_overlay(info.clone())?;
                self.out.push(info);
            }
        }
        Ok(())
    }

    fn elim_only_at_universe_zero(&self, tc: &mut Checker<'_>) -> R<bool> {
        if self.is_not_zero {
            return Ok(false);
        }
        if self.d.types.len() > 1 {
            return Ok(true);
        }
        let n = self.d.types[0].ctors.len();
        if n > 1 {
            return Ok(true);
        }
        if n == 0 {
            return Ok(false);
        }
        let mut ty = self.d.types[0].ctors[0].ty;
        let mut i = 0;
        let mut to_check = Vec::new();
        while let Some((d, b)) = Self::pi_parts(tc, ty) {
            let fv = self.mk_local_decl_for(tc, ty);
            if i >= self.nparams {
                tc.fresh_for_counts();
                let s = tc.ensure_type(d)?;
                let ExprView::Sort(sl) = tc.st.expr_view(s) else {
                    unreachable!()
                };
                if !tc.st.normalizes_to_zero(sl) {
                    to_check.push(fv);
                }
            }
            ty = instantiate1(&mut tc.st, b, fv);
            i += 1;
        }
        let mut result_args = Vec::new();
        tc.st.app_spine(ty, &mut result_args);
        Ok(to_check.iter().any(|a| !result_args.contains(a)))
    }

    fn init_elim_level(&mut self, tc: &mut Checker<'_>) -> R<()> {
        // Lean 4.38 (spec 014 FR27): as the block declares it (`check_large_elim` checked it).
        let small = if self.flags.is_some() {
            !self.has_large_elim
        } else {
            self.elim_only_at_universe_zero(tc)?
        };
        if small {
            self.elim_level = LevelId::ZERO;
        } else {
            let base = tc.names.u_;
            let mut u = base;
            let mut i = 1;
            while self.d.lparams.contains(&u) {
                u = append_index_after(&mut tc.st, base, i);
                i += 1;
            }
            self.elim_level = tc.st.mk_param(u);
            self.elim_param = Some(u);
        }
        Ok(())
    }

    fn init_k_target(&mut self, tc: &mut Checker<'_>) {
        self.k_target = self.d.types.len() == 1
            && tc.st.normalizes_to_zero(self.result_level)
            && self.d.types[0].ctors.len() == 1;
        if !self.k_target {
            return;
        }
        let mut it = self.d.types[0].ctors[0].ty;
        let mut i = 0;
        while let Some((_, b)) = Self::pi_parts(tc, it) {
            if i < self.nparams {
                it = b;
            } else {
                self.k_target = false;
                break;
            }
            i += 1;
        }
    }

    fn get_i_indices(&self, tc: &Checker<'_>, t: ExprId) -> R<(usize, Vec<ExprId>)> {
        let Some(r) = self.is_valid_ind_app(tc, t) else {
            return reject("ill-formed inductive datatype");
        };
        let mut args = Vec::new();
        tc.st.app_spine(t, &mut args);
        Ok((r, args[self.nparams..].to_vec()))
    }

    /// The fields of a constructor as fresh locals, the recursive ones, and the result
    /// type with parameters and fields instantiated.
    fn ctor_fields(
        &self,
        tc: &mut Checker<'_>,
        ty: ExprId,
        want_rec: bool,
    ) -> R<(Vec<ExprId>, Vec<ExprId>, ExprId)> {
        let mut b_u = Vec::new();
        let mut u = Vec::new();
        let mut t = ty;
        let mut i = 0;
        while let Some((d, b)) = Self::pi_parts(tc, t) {
            if i < self.nparams {
                t = instantiate1(&mut tc.st, b, self.params[i]);
            } else {
                let l = self.mk_local_decl_for(tc, t);
                b_u.push(l);
                if want_rec && self.is_rec_argument(tc, d)?.is_some() {
                    u.push(l);
                }
                t = instantiate1(&mut tc.st, b, l);
            }
            i += 1;
        }
        Ok((b_u, u, t))
    }

    /// For a recursive field `u_i`: its own binders and the indices of its result type.
    fn rec_field(&self, tc: &mut Checker<'_>, u_i: ExprId) -> R<(Vec<ExprId>, usize, Vec<ExprId>)> {
        tc.fresh_for_counts();
        let t = tc.infer(u_i)?;
        tc.fresh_for_counts();
        let mut u_i_ty = tc.whnf(t)?;
        let mut xs = Vec::new();
        while let Some((_, b)) = Self::pi_parts(tc, u_i_ty) {
            let x = self.mk_local_decl_for(tc, u_i_ty);
            xs.push(x);
            let i = instantiate1(&mut tc.st, b, x);
            tc.fresh_for_counts();
            u_i_ty = tc.whnf(i)?;
        }
        let (it_idx, it_indices) = self.get_i_indices(tc, u_i_ty)?;
        Ok((xs, it_idx, it_indices))
    }

    fn mk_rec_infos(&mut self, tc: &mut Checker<'_>) -> R<()> {
        let ntypes = self.d.types.len();
        for d_idx in 0..ntypes {
            tc.fresh_for_counts();
            let mut t = tc.whnf(self.d.types[d_idx].ty)?;
            let mut i = 0;
            let mut indices = Vec::new();
            while let Some((_, b)) = Self::pi_parts(tc, t) {
                if i < self.nparams {
                    t = instantiate1(&mut tc.st, b, self.params[i]);
                } else {
                    let idx = self.mk_local_decl_for(tc, t);
                    indices.push(idx);
                    t = instantiate1(&mut tc.st, b, idx);
                }
                i += 1;
                tc.fresh_for_counts();
                t = tc.whnf(t)?;
            }
            let app = tc.st.mk_apps(self.ind_consts[d_idx], &self.params);
            let app = tc.st.mk_apps(app, &indices);
            let tname = tc.names.t_;
            let major = self.mk_local_decl(tc, tname, app, BinderInfo::Default);
            let mut c_ty = tc.st.mk_sort(self.elim_level);
            c_ty = tc.mk_pi(&[major], c_ty);
            c_ty = tc.mk_pi(&indices, c_ty);
            let c_name = if ntypes > 1 {
                append_index_after(&mut tc.st, tc.names.motive, d_idx as u32 + 1)
            } else {
                tc.names.motive
            };
            let c = self.mk_local_decl(tc, c_name, c_ty, BinderInfo::Default);
            self.rec_infos.push(RecInfo {
                c,
                minors: Vec::new(),
                indices,
                major,
            });
        }
        for d_idx in 0..ntypes {
            let it = self.d.types[d_idx].clone();
            for c in &it.ctors {
                let (b_u, u, t) = self.ctor_fields(tc, c.ty, true)?;
                let (it_idx, it_indices) = self.get_i_indices(tc, t)?;
                let mut c_app = tc.st.mk_apps(self.rec_infos[it_idx].c, &it_indices);
                let cc = tc.st.mk_const(c.name, self.levels_id);
                let intro = tc.st.mk_apps(cc, &self.params);
                let intro = tc.st.mk_apps(intro, &b_u);
                c_app = tc.st.mk_app(c_app, intro);
                let mut v = Vec::new();
                for &u_i in &u {
                    let (xs, it_idx2, it_indices2) = self.rec_field(tc, u_i)?;
                    let c2 = tc.st.mk_apps(self.rec_infos[it_idx2].c, &it_indices2);
                    let u_app = tc.st.mk_apps(u_i, &xs);
                    let c_app2 = tc.st.mk_app(c2, u_app);
                    let v_i_ty = tc.mk_pi(&xs, c_app2);
                    let uname = tc.local_decl(u_i).expect("field").name;
                    let ih_name = append_after(&mut tc.st, uname, "_ih");
                    let v_i = self.mk_local_decl(tc, ih_name, v_i_ty, BinderInfo::Default);
                    v.push(v_i);
                }
                let inner = tc.mk_pi(&v, c_app);
                let minor_ty = tc.mk_pi(&b_u, inner);
                let minor_name = replace_prefix(&mut tc.st, c.name, it.name, NameId::ANONYMOUS);
                let minor = self.mk_local_decl(tc, minor_name, minor_ty, BinderInfo::Default);
                self.rec_infos[d_idx].minors.push(minor);
            }
        }
        Ok(())
    }

    fn rec_levels(&self, tc: &mut Checker<'_>) -> LevelsId {
        let mut ls = Vec::new();
        if self.elim_param.is_some() {
            ls.push(self.elim_level);
        }
        ls.extend_from_slice(&self.levels);
        tc.st.intern_levels(&ls)
    }

    fn rec_lparams(&self) -> Vec<NameId> {
        let mut ps = Vec::new();
        if let Some(u) = self.elim_param {
            ps.push(u);
        }
        ps.extend_from_slice(&self.d.lparams);
        ps
    }

    fn cs_and_minors(&self) -> (Vec<ExprId>, Vec<ExprId>) {
        let cs = self.rec_infos.iter().map(|r| r.c).collect();
        let minors = self
            .rec_infos
            .iter()
            .flat_map(|r| r.minors.iter().copied())
            .collect();
        (cs, minors)
    }

    fn mk_rec_rules(
        &self,
        tc: &mut Checker<'_>,
        d_idx: usize,
        cs: &[ExprId],
        minors: &[ExprId],
        minor_idx: &mut usize,
    ) -> R<Vec<RecursorRule>> {
        let lvls = self.rec_levels(tc);
        let mut rules = Vec::new();
        // Lean 4.38 (spec 014 FR27): a type without large elimination has no computation rules.
        if self.flags.is_some() && !self.has_large_elim {
            return Ok(rules);
        }
        for c in &self.d.types[d_idx].ctors {
            let (b_u, u, _) = self.ctor_fields(tc, c.ty, true)?;
            let mut v = Vec::new();
            for &u_i in &u {
                let (xs, it_idx, it_indices) = self.rec_field(tc, u_i)?;
                let rec_name = name_concat(&mut tc.st, self.d.types[it_idx].name, tc.names.rec_);
                let mut rec_app = tc.st.mk_const(rec_name, lvls);
                rec_app = tc.st.mk_apps(rec_app, &self.params);
                rec_app = tc.st.mk_apps(rec_app, cs);
                rec_app = tc.st.mk_apps(rec_app, minors);
                rec_app = tc.st.mk_apps(rec_app, &it_indices);
                let u_app = tc.st.mk_apps(u_i, &xs);
                rec_app = tc.st.mk_app(rec_app, u_app);
                v.push(tc.mk_lambda(&xs, rec_app));
            }
            let e_app = tc.st.mk_apps(minors[*minor_idx], &b_u);
            let e_app = tc.st.mk_apps(e_app, &v);
            let mut rhs = tc.mk_lambda(&b_u, e_app);
            rhs = tc.mk_lambda(minors, rhs);
            rhs = tc.mk_lambda(cs, rhs);
            rhs = tc.mk_lambda(&self.params, rhs);
            rules.push(RecursorRule {
                ctor: c.name,
                nfields: b_u.len() as u32,
                rhs,
            });
            *minor_idx += 1;
        }
        Ok(rules)
    }

    fn declare_recursors(&mut self, tc: &mut Checker<'_>) -> R<()> {
        let (cs, minors) = self.cs_and_minors();
        let mut minor_idx = 0;
        for d_idx in 0..self.d.types.len() {
            let info = &self.rec_infos[d_idx];
            let (c, indices, major) = (info.c, info.indices.clone(), info.major);
            let c_app = tc.st.mk_apps(c, &indices);
            let c_app = tc.st.mk_app(c_app, major);
            let mut rec_ty = tc.mk_pi(&[major], c_app);
            rec_ty = tc.mk_pi(&indices, rec_ty);
            rec_ty = tc.mk_pi(&minors, rec_ty);
            rec_ty = tc.mk_pi(&cs, rec_ty);
            rec_ty = tc.mk_pi(&self.params, rec_ty);
            rec_ty = infer_implicit(&mut tc.st, rec_ty, true);
            let rules = self.mk_rec_rules(tc, d_idx, &cs, &minors, &mut minor_idx)?;
            let rec_name = name_concat(&mut tc.st, self.d.types[d_idx].name, tc.names.rec_);
            let info = ConstantInfo::Rec(RecursorVal {
                cval: ConstantVal {
                    name: rec_name,
                    level_params: self.rec_lparams(),
                    ty: rec_ty,
                },
                all: self.ind_names.clone(),
                num_params: self.d.nparams,
                num_indices: self.nindices[d_idx],
                num_motives: cs.len() as u32,
                num_minors: minors.len() as u32,
                rules,
                k: self.k_target,
                is_unsafe: self.d.is_unsafe,
            });
            tc.add_to_overlay(info.clone())?;
            self.out.push(info);
        }
        Ok(())
    }

    fn check_recursors(&mut self, tc: &mut Checker<'_>) -> R<()> {
        let (cs, minors) = self.cs_and_minors();
        let rec_lps = self.rec_lparams();
        let rec_lvls = self.rec_levels(tc);
        for d_idx in 0..self.d.types.len() {
            let rec_name = name_concat(&mut tc.st, self.d.types[d_idx].name, tc.names.rec_);
            let rec_ty = tc.get_const(rec_name)?.cval().ty;
            // With a block checker, the caller checks the export's recursor type once it is
            // known to equal this one (`Checker::check_inductive_block`).
            if self.nbe.is_none() {
                tc.fresh_for_counts();
                tc.check(rec_ty, &rec_lps)?;
            }
            let mut rec_pre = tc.st.mk_const(rec_name, rec_lvls);
            rec_pre = tc.st.mk_apps(rec_pre, &self.params);
            rec_pre = tc.st.mk_apps(rec_pre, &cs);
            rec_pre = tc.st.mk_apps(rec_pre, &minors);
            for c in self.d.types[d_idx].ctors.clone() {
                let (b_u, _, t) = self.ctor_fields(tc, c.ty, false)?;
                let (_, it_indices) = self.get_i_indices(tc, t)?;
                let cc = tc.st.mk_const(c.name, self.levels_id);
                let intro = tc.st.mk_apps(cc, &self.params);
                let intro = tc.st.mk_apps(intro, &b_u);
                let lhs = tc.st.mk_apps(rec_pre, &it_indices);
                let lhs = tc.st.mk_app(lhs, intro);
                tc.fresh_for_counts();
                let expected = tc.infer(lhs)?;
                let reduct = tc.whnf(lhs)?;
                let actual = tc.infer(reduct)?;
                if !tc.is_def_eq(actual, expected)? {
                    return crate::tc::reject_other(format!(
                        "generated recursor computation rule for '{}' is not type-preserving",
                        tc.st.name_to_string(c.name)
                    ));
                }
            }
        }
        Ok(())
    }
}

// -------------------------------------------------------------------------------------
// elim_nested_inductive_fn
// -------------------------------------------------------------------------------------

struct ElimNested {
    params: Vec<ExprId>,
    /// `(auxiliary type, nested occurrence I Ds)`; the occurrence mentions `params`.
    aux2nested: Vec<(NameId, ExprId)>,
    aux_decl: IndDecl,
}

struct ElimState<'d> {
    d: &'d IndDecl,
    lvls: LevelsId,
    params: Vec<ExprId>,
    nested_aux: Vec<(ExprId, NameId)>,
    new_types: Vec<IndType>,
    next_idx: u32,
}

impl ElimNested {
    fn run(tc: &mut Checker<'_>, d: &IndDecl) -> R<ElimNested> {
        let lv: Vec<LevelId> = d.lparams.iter().map(|&p| tc.st.mk_param(p)).collect();
        let lvls = tc.st.intern_levels(&lv);
        let mut s = ElimState {
            d,
            lvls,
            params: Vec::new(),
            nested_aux: Vec::new(),
            new_types: d.types.clone(),
            next_idx: 1,
        };
        if s.new_types.is_empty() {
            return crate::tc::reject_other(
                "invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type.",
            );
        }
        let mut params = Vec::new();
        s.get_params(tc, s.new_types[0].ty, &mut params)?;
        s.params = params;
        let mut qhead = 0;
        while qhead < s.new_types.len() {
            let it = s.new_types[qhead].clone();
            let mut new_ctors = Vec::new();
            for c in &it.ctors {
                let mut as_ = Vec::new();
                let ct = s.get_params(tc, c.ty, &mut as_)?;
                let nt = s.replace_all_nested(tc, &as_, ct)?;
                let nt = tc.mk_pi(&as_, nt);
                new_ctors.push(IndCtor {
                    name: c.name,
                    ty: nt,
                });
            }
            s.new_types[qhead].ctors = new_ctors;
            qhead += 1;
        }
        let aux2nested = s.nested_aux.iter().map(|&(e, n)| (n, e)).collect();
        Ok(ElimNested {
            params: s.params,
            aux2nested,
            aux_decl: IndDecl {
                lparams: d.lparams.clone(),
                nparams: d.nparams,
                types: s.new_types,
                is_unsafe: d.is_unsafe,
            },
        })
    }

    fn nested_of(&self, aux: NameId) -> Option<ExprId> {
        self.aux2nested.iter().find(|p| p.0 == aux).map(|p| p.1)
    }

    fn get_nested_if_aux_constructor(
        &self,
        aux_env: &FxHashMap<NameId, Rc<ConstantInfo>>,
        c: NameId,
    ) -> Option<(ExprId, NameId)> {
        let info = aux_env.get(&c)?;
        let ConstantInfo::Ctor(cv) = &**info else {
            return None;
        };
        Some((self.nested_of(cv.induct)?, cv.induct))
    }

    fn restore_constructor_name(
        &self,
        tc: &mut Checker<'_>,
        aux_env: &FxHashMap<NameId, Rc<ConstantInfo>>,
        cname: NameId,
    ) -> R<NameId> {
        let Some((nested, aux_i)) = self.get_nested_if_aux_constructor(aux_env, cname) else {
            return reject(
                "failed to restore nested inductive types, not a constructor of an auxiliary type",
            );
        };
        let ExprView::Const(i_name, _) = tc.st.expr_view(tc.st.app_head(nested)) else {
            return reject(
                "failed to restore nested inductive types, nested occurrence is not an inductive type application",
            );
        };
        Ok(replace_prefix(&mut tc.st, cname, aux_i, i_name))
    }

    fn restore_nested(
        &self,
        tc: &mut Checker<'_>,
        mut e: ExprId,
        aux_env: &FxHashMap<NameId, Rc<ConstantInfo>>,
        rec_map: &FxHashMap<NameId, NameId>,
    ) -> R<ExprId> {
        let pi = tc.st.expr(e).kind() == ExprKind::Pi;
        let mut as_ = Vec::new();
        for _ in 0..self.params.len() {
            let (n, d, b, bi) = match tc.st.expr_view(e) {
                ExprView::Pi(n, d, b, bi) | ExprView::Lam(n, d, b, bi) => (n, d, b, bi),
                _ => {
                    return crate::tc::reject_other(
                        "failed to restore nested inductive types, fewer binders than parameters",
                    );
                }
            };
            let fv = tc.mk_local_decl(n, d, bi);
            as_.push(fv);
            e = instantiate1(&mut tc.st, b, fv);
        }
        let np = self.params.len();
        let mut err: Option<Box<crate::tc::KernelError>> = None;
        let params = self.params.clone();
        let e2 = replace(&mut tc.st, e, 0, &mut |st, t, _| {
            if err.is_some() {
                return Some(t);
            }
            if let ExprView::Const(c, ls) = st.expr_view(t)
                && let Some(&nn) = rec_map.get(&c)
            {
                return Some(st.mk_const(nn, ls));
            }
            let mut args = Vec::new();
            let f = st.app_spine(t, &mut args);
            let ExprView::Const(fc, _) = st.expr_view(f) else {
                return None;
            };
            if let Some(nested) = self.nested_of(fc) {
                if args.len() < np {
                    err = Some(Box::new(crate::tc::KernelError {
                            failure: crate::tc::Failure::Reject,
                            msg: "failed to restore nested inductive types, auxiliary type is not applied to all parameters".into(),
                            detail: None,
                        }));
                    return Some(t);
                }
                let ab = abstract_fvars(st, nested, &params);
                let new_t = instantiate_rev(st, ab, &as_);
                return Some(st.mk_apps(new_t, &args[np..]));
            }
            if let Some((nested, aux_i)) = self.get_nested_if_aux_constructor(aux_env, fc) {
                if args.len() < np {
                    err = Some(Box::new(crate::tc::KernelError {
                            failure: crate::tc::Failure::Reject,
                            msg: "failed to restore nested inductive types, auxiliary constructor is not applied to all parameters".into(),
                            detail: None,
                        }));
                    return Some(t);
                }
                let ab = abstract_fvars(st, nested, &params);
                let new_nested = instantiate_rev(st, ab, &as_);
                let mut i_args = Vec::new();
                let i = st.app_spine(new_nested, &mut i_args);
                let ExprView::Const(i_name, i_ls) = st.expr_view(i) else {
                    err = Some(Box::new(crate::tc::KernelError {
                            failure: crate::tc::Failure::Reject,
                            msg: "failed to restore nested inductive types, nested occurrence is not an inductive type application".into(),
                            detail: None,
                        }));
                    return Some(t);
                };
                let new_fn_name = replace_prefix(st, fc, aux_i, i_name);
                let new_fn = st.mk_const(new_fn_name, i_ls);
                let r = st.mk_apps(new_fn, &i_args);
                return Some(st.mk_apps(r, &args[np..]));
            }
            None
        });
        if let Some(e) = err {
            return Err(e);
        }
        Ok(if pi {
            tc.mk_pi(&as_, e2)
        } else {
            tc.mk_lambda(&as_, e2)
        })
    }
}

impl ElimState<'_> {
    fn get_params(
        &self,
        tc: &mut Checker<'_>,
        mut ty: ExprId,
        params: &mut Vec<ExprId>,
    ) -> R<ExprId> {
        for _ in 0..self.d.nparams {
            let ExprView::Pi(n, d, b, bi) = tc.st.expr_view(ty) else {
                return crate::tc::reject_other(
                    "invalid inductive datatype declaration, incorrect number of parameters",
                );
            };
            let p = tc.mk_local_decl(n, d, bi);
            params.push(p);
            ty = instantiate1(&mut tc.st, b, p);
        }
        Ok(ty)
    }

    fn replace_params(&self, tc: &mut Checker<'_>, e: ExprId, as_: &[ExprId]) -> ExprId {
        let ab = abstract_fvars(&mut tc.st, e, as_);
        instantiate_rev(&mut tc.st, ab, &self.params)
    }

    fn mk_unique_name(&mut self, tc: &mut Checker<'_>, n: NameId) -> NameId {
        loop {
            let r = append_index_after(&mut tc.st, n, self.next_idx);
            self.next_idx += 1;
            // A load that fails leaves the name unknown, and marks the check.
            let _ = tc.ensure(r);
            if tc.find_const(r).is_none() {
                return r;
            }
        }
    }

    fn instantiate_pi_params(
        &self,
        tc: &mut Checker<'_>,
        mut e: ExprId,
        args: &[ExprId],
    ) -> R<ExprId> {
        for _ in 0..args.len() {
            match tc.st.expr_view(e) {
                ExprView::Pi(_, _, b, _) => e = b,
                _ => {
                    return crate::tc::reject_other(
                        "invalid nested inductive datatype, ill-formed declaration",
                    );
                }
            }
        }
        Ok(instantiate_rev(&mut tc.st, e, args))
    }

    fn is_nested_inductive_app(&self, tc: &Checker<'_>, e: ExprId) -> R<Option<InductiveVal>> {
        if tc.st.expr(e).kind() != ExprKind::App {
            return Ok(None);
        }
        let mut args = Vec::new();
        let f = tc.st.app_spine(e, &mut args);
        let ExprView::Const(fc, _) = tc.st.expr_view(f) else {
            return Ok(None);
        };
        let iv = match tc.find_const(fc).as_deref() {
            Some(ConstantInfo::Induct(v)) => v.clone(),
            _ => return Ok(None),
        };
        let np = iv.num_params as usize;
        if np > args.len() {
            return Ok(None);
        }
        let mut is_nested = false;
        let mut loose = false;
        let names: Vec<NameId> = self.new_types.iter().map(|t| t.name).collect();
        for &a in &args[..np] {
            if tc.st.expr(a).loose_bvar_range() > 0 {
                loose = true;
            }
            if find(
                &tc.st,
                a,
                &mut |_, n| matches!(n.view(), ExprView::Const(c, _) if names.contains(&c)),
            ) {
                is_nested = true;
            }
        }
        if !is_nested {
            return Ok(None);
        }
        if loose {
            return crate::tc::reject_other(format!(
                "invalid nested inductive datatype '{}', nested inductive datatypes parameters cannot contain local variables.",
                tc.st.name_to_string(fc)
            ));
        }
        Ok(Some(iv))
    }

    fn replace_if_nested(
        &mut self,
        tc: &mut Checker<'_>,
        as_: &[ExprId],
        e: ExprId,
    ) -> R<Option<ExprId>> {
        tc.ensure_head(e)?;
        let Some(iv) = self.is_nested_inductive_app(tc, e)? else {
            return Ok(None);
        };
        let mut args = Vec::new();
        let f = tc.st.app_spine(e, &mut args);
        let ExprView::Const(i_name, i_lvls) = tc.st.expr_view(f) else {
            unreachable!()
        };
        let np = iv.num_params as usize;
        let i_as = tc.st.mk_apps(f, &args[..np]);
        let i_params = self.replace_params(tc, i_as, as_);
        // Structural equality, as Lean's `==` on terms: the overlay's terms need not be
        // the store's ids for the same term.
        if let Some(&(_, aux)) = self
            .nested_aux
            .iter()
            .find(|p| crate::expr::expr_eqv(&tc.st, p.0, i_params))
        {
            let c = tc.st.mk_const(aux, self.lvls);
            let c = tc.st.mk_apps(c, as_);
            return Ok(Some(tc.st.mk_apps(c, &args[np..])));
        }
        let mut result = None;
        for &j_name in &iv.all {
            let j_info = tc.get_const(j_name)?;
            let ConstantInfo::Induct(jv) = &*j_info else {
                return reject("inductive type expected");
            };
            let j = tc.st.mk_const(j_name, i_lvls);
            let j_as = tc.st.mk_apps(j, &args[..np]);
            let nested_prefix = name_concat(&mut tc.st, tc.names.nested, j_name);
            let aux_j_name = self.mk_unique_name(tc, nested_prefix);
            let ls: Vec<LevelId> = tc.st.levels(i_lvls).to_vec();
            let jt = instantiate_lparams(&mut tc.st, jv.cval.ty, &jv.cval.level_params, &ls, false);
            let jt = self.instantiate_pi_params(tc, jt, &args[..np])?;
            let aux_j_type = tc.mk_pi(as_, jt);
            let rp = self.replace_params(tc, j_as, as_);
            self.nested_aux.push((rp, aux_j_name));
            if j_name == i_name {
                let c = tc.st.mk_const(aux_j_name, self.lvls);
                let c = tc.st.mk_apps(c, as_);
                result = Some(tc.st.mk_apps(c, &args[np..]));
            }
            let mut aux_ctors = Vec::new();
            for &jc in &jv.ctors {
                let jc_info = tc.get_const(jc)?;
                let aux_c_name = replace_prefix(&mut tc.st, jc, j_name, aux_j_name);
                let (cty, cps) = (jc_info.cval().ty, jc_info.cval().level_params.clone());
                let ct = instantiate_lparams(&mut tc.st, cty, &cps, &ls, false);
                let ct = self.instantiate_pi_params(tc, ct, &args[..np])?;
                let ct = tc.mk_pi(as_, ct);
                aux_ctors.push(IndCtor {
                    name: aux_c_name,
                    ty: ct,
                });
            }
            self.new_types.push(IndType {
                name: aux_j_name,
                ty: aux_j_type,
                ctors: aux_ctors,
                // Lean 4.38 (`elim_nested_inductive_fn`): the block's impredicativity and large
                // elimination, the nested type's K and projections, no eta.
                flags: self.d.types[0]
                    .flags
                    .zip(tc.flags_of(j_name))
                    .map(|(b, j)| IndFlags {
                        is_impredicative: b.is_impredicative,
                        is_k: j.is_k,
                        has_projections: j.has_projections,
                        has_eta: false,
                        has_large_elim: b.has_large_elim,
                    }),
            });
        }
        match result {
            Some(r) => Ok(Some(r)),
            None => reject("invalid nested inductive datatype"),
        }
    }

    fn replace_all_nested(&mut self, tc: &mut Checker<'_>, as_: &[ExprId], e: ExprId) -> R<ExprId> {
        // A memoized top-down replace that can fail.
        let mut cache: FxHashMap<u32, ExprId> = FxHashMap::default();
        self.replace_nested_rec(tc, as_, e, &mut cache)
    }

    fn replace_nested_rec(
        &mut self,
        tc: &mut Checker<'_>,
        as_: &[ExprId],
        e: ExprId,
        cache: &mut FxHashMap<u32, ExprId>,
    ) -> R<ExprId> {
        if let Some(&r) = cache.get(&e.raw()) {
            return Ok(r);
        }
        let r = if let Some(r) = self.replace_if_nested(tc, as_, e)? {
            r
        } else {
            match tc.st.expr_view(e) {
                ExprView::App(f, a) => {
                    let f2 = self.replace_nested_rec(tc, as_, f, cache)?;
                    let a2 = self.replace_nested_rec(tc, as_, a, cache)?;
                    tc.st.mk_app(f2, a2)
                }
                ExprView::Lam(n, t, b, bi) => {
                    let t2 = self.replace_nested_rec(tc, as_, t, cache)?;
                    let b2 = self.replace_nested_rec(tc, as_, b, cache)?;
                    tc.st.mk_lam(n, t2, b2, bi)
                }
                ExprView::Pi(n, t, b, bi) => {
                    let t2 = self.replace_nested_rec(tc, as_, t, cache)?;
                    let b2 = self.replace_nested_rec(tc, as_, b, cache)?;
                    tc.st.mk_pi(n, t2, b2, bi)
                }
                ExprView::Let(n, t, v, b, nd) => {
                    let t2 = self.replace_nested_rec(tc, as_, t, cache)?;
                    let v2 = self.replace_nested_rec(tc, as_, v, cache)?;
                    let b2 = self.replace_nested_rec(tc, as_, b, cache)?;
                    tc.st.mk_let(n, t2, v2, b2, nd)
                }
                ExprView::MData(m, x) => {
                    let x2 = self.replace_nested_rec(tc, as_, x, cache)?;
                    tc.st.mk_mdata(m, x2)
                }
                ExprView::Proj(s, i, x) => {
                    let x2 = self.replace_nested_rec(tc, as_, x, cache)?;
                    tc.st.mk_proj(s, i, x2)
                }
                _ => e,
            }
        };
        cache.insert(e.raw(), r);
        Ok(r)
    }
}

#[cfg(test)]
mod name_tests {
    use super::append_after;
    use slean_term::*;

    /// spec 014 FR15: generated names are Lean's. `Name.appendAfter` (through `Name.modifyBase`)
    /// puts the suffix on the name's base, before its macro scopes, so the induction hypotheses of
    /// a recursor slean-kernel generates are named as Lean's kernel names them (`a_ih._@.M._hyg.0`,
    /// not `a._@.M._hyg.0._ih`).
    #[test]
    fn suffixes_go_before_macro_scopes() {
        let store = Store::new();
        let mut b = store.builder();
        let a = b.mk_name_str(NameId::ANONYMOUS, "a");
        let at = b.mk_name_str(a, "_@");
        let m = b.mk_name_str(at, "_internal");
        let hyg = b.mk_name_str(m, "_hyg");
        let scoped = b.mk_name_num(hyg, 0);
        let r = append_after(&mut b, scoped, "_ih");
        assert_eq!(b.name_to_string(r), "a_ih._@._internal._hyg.0");
        let ctx = b.mk_name_str(at, "M");
        let ctx = b.mk_name_num(ctx, 27);
        let ctx = b.mk_name_str(ctx, "_hygCtx");
        let ctx = b.mk_name_str(ctx, "_hyg");
        let ctx = b.mk_name_num(ctx, 42);
        let r = append_after(&mut b, ctx, "_1");
        assert_eq!(b.name_to_string(r), "a_1._@.M.27._hygCtx._hyg.42");
        let x = b.mk_name_str(NameId::ANONYMOUS, "x");
        let r = append_after(&mut b, x, "_ih");
        assert_eq!(b.name_to_string(r), "x_ih");
        let x1 = b.mk_name_num(x, 1);
        let r = append_after(&mut b, x1, "_ih");
        assert_eq!(b.name_to_string(r), "x.1._ih");
    }
}
