//! Port of `Lean.Compiler.LCNF.ExplicitRC` (`src/Lean/Compiler/LCNF/ExplicitRC.lean`, Lean v4.35.0,
//! Copyright Lean FRO, LLC, Apache 2.0): explicit `inc`/`dec` instructions from a backward liveness
//! analysis, with borrowed parameters and derived borrows (values projected from borrowed values).
//!
//! The derived value tree is collected once per declaration before the analysis
//! (`CollectDerivedValInfo`). `RcM`'s context is Rust data (spec 023 FR71), scoped like Lean's
//! `withReader` by an undo log; the live-variable sets and the tree's sets of children stay Lean's
//! `Std.HashSet`s (lean-containers) and are built by the same operations in the same order, so
//! their iteration order, which decides the order derived borrows are found in and breaks ties when
//! the alternatives' prologs are sorted, is Lean's. The pass structure stays Lean's.

use crate::compiler::lcnf::impure::lcnf_m::{
    code_update_alts, code_update_cont, code_update_jp, code_update_let, expr_is_definite_ref,
    expr_is_possible_ref, find_fun_decl, fun_decl_update, let_decl_update,
};
use lean_obj::{LArray, Nat, Value};
use lean_types::Option as LOption;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Code, CodeView, CtorInfo, Decl, DeclValue, DeclValueView, LetDecl,
    LetValue, LetValueView, Param,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::hash_set::basic::HashSet as LeanHashSet;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap as HashMap;
use slean_rt::containers::hash_set::HashSetExt;

type Res<T> = Result<T, Exception>;
type FSet = LeanHashSet<FVarId>;

names! {
    ARRAY_GET_INTERNAL = "Array.getInternal";
    ARRAY_GET_BANG_INTERNAL = "Array.get!Internal";
    ARRAY_UGET = "Array.uget";
    ARRAY_GET_INTERNAL_BORROWED = "Array.getInternalBorrowed";
    ARRAY_GET_BANG_INTERNAL_BORROWED = "Array.get!InternalBorrowed";
    ARRAY_UGET_BORROWED = "Array.ugetBorrowed";
    EXPLICIT_RC = "explicitRc";
}

fn alt_code(alt: &Alt) -> &Code {
    crate::compiler::lcnf::impure::emit_util::alt_code(alt)
}

/// `alt.updateCode k`.
fn alt_update_code(alt: &Alt, k: Code) -> Alt {
    if alt_code(alt).as_obj().ptr_eq(k.as_obj()) {
        return alt.clone();
    }
    match alt.view() {
        AltView::Alt {
            ctor_name, params, ..
        } => Alt::alt(ctor_name.clone(), params.clone(), k),
        AltView::CtorAlt { info, .. } => Alt::ctor_alt(info.clone(), k),
        _ => Alt::default(k),
    }
}

// ---------------------------------------------------------------------------------------------
// The derived value analysis (`CollectDerivedValInfo`)
// ---------------------------------------------------------------------------------------------

/// `DerivedValInfo`: the values a value may derive from (all set except for parameters, which
/// derive from nothing), and the values derived from it.
#[derive(Clone)]
struct DerivedValInfo {
    parents: Vec<FVarId>,
    children: FSet,
}

/// `CollectDerivedValInfo.State`: the dependency graph of values and the values borrowed by nature
/// (borrowed parameters, variables initialized from constants), over `CompilerM`.
struct Collect<'b, 'a> {
    m: &'b mut CompilerM<'a>,
    var_map: HashMap<FVarId, DerivedValInfo>,
    borrowed_values: FSet,
}

impl Collect<'_, '_> {
    /// `addDerivedValue parents child`: `child` added to its parents' children, then its own entry.
    fn add_derived_value(&mut self, parents: Vec<FVarId>, child: &FVarId) {
        for parent in &parents {
            if let Some(info) = self.var_map.get_mut(parent) {
                info.children =
                    std::mem::replace(&mut info.children, FSet::empty()).insert(child.clone());
            }
        }
        self.var_map.insert(
            child.clone(),
            DerivedValInfo {
                parents,
                children: FSet::empty(),
            },
        );
    }

    /// `addBorrowedValue fvarId`.
    fn add_borrowed_value(&mut self, f: &FVarId) {
        self.borrowed_values =
            std::mem::replace(&mut self.borrowed_values, FSet::empty()).insert(f.clone());
    }

    /// `addDerivedLetValue parents child`: a reference `child` derived from its parents that may be
    /// references, borrowed by nature when there is none.
    fn add_derived_let_value(&mut self, parents: Vec<FVarId>, child: &FVarId) -> Res<()> {
        let t = crate::compiler::lcnf::compiler_m_ports::get_type(self.m, child)?;
        if !expr_is_possible_ref(&t) {
            return Ok(());
        }
        let mut refs = Vec::with_capacity(parents.len());
        for parent in parents {
            let t = crate::compiler::lcnf::compiler_m_ports::get_type(self.m, &parent)?;
            if expr_is_possible_ref(&t) {
                refs.push(parent);
            }
        }
        let no_parent = refs.is_empty();
        self.add_derived_value(refs, child);
        if no_parent {
            self.add_borrowed_value(child);
        }
        Ok(())
    }

    /// `visitParam p`.
    fn visit_param(&mut self, p: &Param) {
        self.add_derived_value(Vec::new(), p.fvar_id());
        if p.borrow() && expr_is_possible_ref(p.r#type()) {
            self.add_borrowed_value(p.fvar_id());
        }
    }

    /// `removeFromParents child`: a `reset` target must be owned, so it is no longer derived.
    fn remove_from_parents(&mut self, child: &FVarId) {
        let Some(parents) = self.var_map.get(child).map(|e| e.parents.clone()) else {
            return;
        };
        for parent in parents {
            if let Some(info) = self.var_map.get_mut(&parent) {
                info.children = std::mem::replace(&mut info.children, FSet::empty()).erase(child);
            }
        }
    }

    /// `collectCode code`.
    fn collect_code(&mut self, code: &Code) -> Res<()> {
        match code.view() {
            CodeView::Let { decl, k } => {
                let child = decl.fvar_id();
                // Keep in sync with PropagateBorrow, InferBorrow
                match decl.value().view() {
                    LetValueView::Oproj { var, .. } => {
                        self.add_derived_let_value(vec![var.clone()], child)?
                    }
                    LetValueView::Fap { r#fn, args } if r#fn == ARRAY_GET_INTERNAL.get() => {
                        if let ArgView::Fvar { fvar_id } = arg_bang(args, 1).view() {
                            self.add_derived_let_value(vec![fvar_id.clone()], child)?;
                        }
                    }
                    LetValueView::Fap { r#fn, args } if r#fn == ARRAY_GET_BANG_INTERNAL.get() => {
                        // Execution may continue after a panic: the value may derive from either
                        // the `Inhabited` instance or the `Array` argument.
                        let mut parents = Vec::new();
                        if let ArgView::Fvar { fvar_id } = arg_bang(args, 1).view() {
                            parents.push(fvar_id.clone());
                        }
                        if let ArgView::Fvar { fvar_id } = arg_bang(args, 2).view() {
                            parents.push(fvar_id.clone());
                        }
                        self.add_derived_let_value(parents, child)?;
                    }
                    LetValueView::Fap { r#fn, args } if r#fn == ARRAY_UGET.get() => {
                        if let ArgView::Fvar { fvar_id } = arg_bang(args, 1).view() {
                            self.add_derived_let_value(vec![fvar_id.clone()], child)?;
                        }
                    }
                    LetValueView::Fap { args, .. } if args.is_empty() => {
                        self.add_derived_let_value(Vec::new(), child)?
                    }
                    LetValueView::Reset { var, .. } => self.remove_from_parents(var),
                    _ => {}
                }
                self.collect_code(k)
            }
            CodeView::Jp { decl, k } => {
                for p in decl.params().iter() {
                    self.visit_param(p);
                }
                self.collect_code(decl.value())?;
                self.collect_code(k)
            }
            CodeView::Cases { cases } => {
                for alt in cases.view().alts.iter() {
                    self.collect_code(alt_code(alt))?;
                }
                Ok(())
            }
            CodeView::Sset { k, .. } | CodeView::Uset { k, .. } => self.collect_code(k),
            CodeView::Return { .. } | CodeView::Jmp { .. } | CodeView::Unreach { .. } => Ok(()),
            _ => {
                crate::compiler::unreachable_unit(
                    "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.CollectDerivedValInfo.collectCode",
                    "Lean.Compiler.LCNF.ExplicitRC",
                    150,
                    59,
                );
                Ok(())
            }
        }
    }
}

/// `CollectDerivedValInfo.collect ps code`: the derived value tree and the values borrowed by
/// nature.
fn collect_derived_val_info(
    m: &mut CompilerM<'_>,
    ps: &LArray<Param>,
    code: &Code,
) -> Res<(HashMap<FVarId, DerivedValInfo>, FSet)> {
    let mut c = Collect {
        m,
        var_map: HashMap::default(),
        borrowed_values: FSet::empty(),
    };
    for p in ps.iter() {
        c.visit_param(p);
    }
    c.collect_code(code)?;
    Ok((c.var_map, c.borrowed_values))
}

// ---------------------------------------------------------------------------------------------
// Variables and live sets
// ---------------------------------------------------------------------------------------------

/// `VarInfo`.
#[derive(Clone, Default)]
struct VarInfo {
    is_possible_ref: bool,
    is_definite_ref: bool,
    persistent: bool,
    idx: usize,
    ctor_info: Option<CtorInfo>,
}

/// `LiveVars`: the live variables that can be killed, and the ones live as borrows.
#[derive(Clone)]
struct LiveVars {
    vars: FSet,
    borrows: FSet,
}

impl Default for LiveVars {
    fn default() -> Self {
        LiveVars {
            vars: FSet::empty(),
            borrows: FSet::empty(),
        }
    }
}

/// `Std.HashSet.union m₁ m₂`: the smaller set's elements inserted into the larger one.
fn set_union(a: FSet, b: FSet) -> FSet {
    let (from, to) = match a.size() <= b.size() {
        true => (a, b),
        false => (b, a),
    };
    from.fold_in_any_order(to, |acc, x| acc.insert(x.clone())) // order: a set
}

/// `LiveVars.union`.
fn live_union(a: LiveVars, b: LiveVars) -> LiveVars {
    LiveVars {
        vars: set_union(a.vars, b.vars),
        borrows: set_union(a.borrows, b.borrows),
    }
}

/// One undoable change of the context, for `withReader`'s scoping.
enum Undo {
    VarMap(FVarId, Option<VarInfo>),
    JpLive(FVarId, Option<LiveVars>),
    Idx(usize),
}

/// `Context`: the values borrowed by nature and the derived value tree, fixed for the
/// declaration, and the scoped information about the variables and join points in scope.
struct Ctx {
    borrowed_values: FSet,
    derived: HashMap<FVarId, DerivedValInfo>,
    var_map: HashMap<FVarId, VarInfo>,
    jp_live: HashMap<FVarId, LiveVars>,
    idx: usize,
    undo: Vec<Undo>,
}

impl Ctx {
    fn mark(&self) -> usize {
        self.undo.len()
    }

    /// Leaves the scope opened at `mark`.
    fn restore(&mut self, mark: usize) {
        while self.undo.len() > mark {
            match self.undo.pop().expect("undo entry") {
                Undo::VarMap(k, v) => match v {
                    Some(v) => {
                        self.var_map.insert(k, v);
                    }
                    None => {
                        self.var_map.remove(&k);
                    }
                },
                Undo::JpLive(k, v) => match v {
                    Some(v) => {
                        self.jp_live.insert(k, v);
                    }
                    None => {
                        self.jp_live.remove(&k);
                    }
                },
                Undo::Idx(i) => self.idx = i,
            }
        }
    }

    fn set_var(&mut self, k: FVarId, v: VarInfo) {
        let old = self.var_map.insert(k.clone(), v);
        self.undo.push(Undo::VarMap(k, old));
    }

    fn set_idx(&mut self, i: usize) {
        self.undo.push(Undo::Idx(self.idx));
        self.idx = i;
    }
}

/// `args[i]!` (`Arg`'s default, `.erased`, out of bounds).
fn arg_bang(args: &LArray<Arg>, i: usize) -> Arg {
    match args.get(i) {
        Some(a) => a.clone(),
        None => crate::compiler_ir::array_get_bang_out_of_bounds(Arg::erased()),
    }
}

/// `ps[i]!.borrow`.
fn param_borrow_bang(ps: &LArray<Param>, i: usize) -> bool {
    match ps.get(i) {
        Some(p) => p.borrow(),
        None => crate::compiler_ir::array_get_bang_out_of_bounds(false),
    }
}

/// `CtorInfo.isRef`.
fn ctor_is_ref(c: &CtorInfo) -> bool {
    let zero = Nat::small(0);
    c.size() > &zero || c.usize() > &zero || c.ssize() > &zero
}

/// `LetValue.isPersistent`: a global constant.
fn let_value_is_persistent(v: &LetValue) -> bool {
    matches!(v.view(), LetValueView::Fap { args, .. } if args.is_empty())
}

fn arg_eq(a: &Arg, b: &Arg) -> bool {
    match (a.view(), b.view()) {
        (ArgView::Fvar { fvar_id: x }, ArgView::Fvar { fvar_id: y }) => x == y,
        (ArgView::Erased, ArgView::Erased) => true,
        _ => false,
    }
}

/// `isFirstOcc args i`: `args[i]` does not occur before position `i`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.isFirstOcc",
    boxed
)]
pub fn is_first_occ(args: &LArray<Arg>, i: Nat) -> bool {
    let i = i.to_small().unwrap_or(usize::MAX);
    let x = arg_bang(args, i);
    (0..i).all(|j| !arg_eq(&arg_bang(args, j), &x))
}

fn is_first_occ_at(args: &LArray<Arg>, i: usize) -> bool {
    let x = arg_bang(args, i);
    (0..i).all(|j| !arg_eq(&arg_bang(args, j), &x))
}

/// `isBorrowParamAux arg args consumeParamPred`: `arg` occurs at a position not consumed.
fn is_borrow_param_aux(arg: &FVarId, args: &LArray<Arg>, consume: &dyn Fn(usize) -> bool) -> bool {
    args.iter().enumerate().any(|(i, a)| match a.view() {
        ArgView::Fvar { fvar_id } => fvar_id == arg && !consume(i),
        _ => false,
    })
}

/// `isBorrowParam arg args ps`: `arg` is also passed to a borrowed parameter of `ps`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.isBorrowParam", lends = [2], boxed
)]
pub fn is_borrow_param(arg: &FVarId, args: &LArray<Arg>, ps: &LArray<Param>) -> bool {
    is_borrow_param_aux(arg, args, &|i| !param_borrow_bang(ps, i))
}

/// `getNumConsumptions arg args consumeParamPred`: how many consumed positions pass `arg`.
fn get_num_consumptions(
    arg: &FVarId,
    args: &LArray<Arg>,
    consume: &dyn Fn(usize) -> bool,
) -> usize {
    args.iter()
        .enumerate()
        .filter(|(i, a)| {
            matches!(a.view(), ArgView::Fvar { fvar_id } if fvar_id == arg) && consume(*i)
        })
        .count()
}

// ---------------------------------------------------------------------------------------------
// `RcM`
// ---------------------------------------------------------------------------------------------

struct Rc<'b, 'a> {
    m: &'b mut CompilerM<'a>,
    ctx: Ctx,
    /// `State.liveVars`: the variables live *after* the current program point.
    live: LiveVars,
}

impl Rc<'_, '_> {
    /// `getVarInfo fvarId`.
    fn var_info(&self, f: &FVarId) -> VarInfo {
        match self.ctx.var_map.get(f) {
            Some(i) => i.clone(),
            // `varMap : FVarIdMap VarInfo`, a tree map.
            None => crate::compiler_ir::tree_map_get_bang_missing(VarInfo::default()),
        }
    }

    fn is_live(&self, f: &FVarId) -> bool {
        self.live.vars.contains(f)
    }

    fn is_borrowed(&self, f: &FVarId) -> bool {
        self.live.borrows.contains(f)
    }

    /// `addDescendants fvarId derivedValMap liveVars shouldAdd`: the values transitively derived
    /// from `f` whose parents are all accessible, added as borrows when they pass `should_add`.
    fn add_descendants(
        &self,
        f: &FVarId,
        live: LiveVars,
        should_add: &dyn Fn(&FVarId) -> bool,
    ) -> LiveVars {
        let Some(info) = self.ctx.derived.get(f) else {
            return live;
        };
        // order: what's added is the same in any. A value comes in once all its parents are in, and whichever of these comes last goes through its children again
        info.children.fold_in_any_order(live, |mut live, child| {
            // `derivedValMap.get! child`
            let parents_ok = match self.ctx.derived.get(child) {
                Some(c) => c
                    .parents
                    .iter()
                    .all(|p| live.vars.contains(p) || live.borrows.contains(p)),
                None => crate::compiler_ir::hash_map_get_bang_missing(true),
            };
            if parents_ok && should_add(child) {
                live.borrows = live.borrows.insert(child.clone());
            }
            self.add_descendants(child, live, should_add)
        })
    }

    /// `useVar fvarId shouldBorrow`: `f` live from here on; the values derived from it that are not
    /// live stay borrowed (when `should_borrow` agrees).
    fn use_var(&mut self, f: &FVarId, should_borrow: &dyn Fn(&FVarId) -> bool) {
        if self.is_live(f) {
            return;
        }
        let mut live = std::mem::take(&mut self.live);
        live.vars = live.vars.insert(f.clone());
        let vars = live.vars.clone();
        self.live = self.add_descendants(f, live, &|y| !vars.contains(y) && should_borrow(y));
    }

    /// `useArgs args`.
    fn use_args(&mut self, args: &LArray<Arg>) {
        for arg in args.iter() {
            if let ArgView::Fvar { fvar_id } = arg.view() {
                self.use_var(fvar_id, &|y| {
                    args.iter().all(|a| match a.view() {
                        ArgView::Fvar { fvar_id: z } => y != z,
                        _ => true,
                    })
                });
            }
        }
    }

    /// `useLetValue value`.
    fn use_let_value(&mut self, value: &LetValue) {
        match value.view() {
            LetValueView::Oproj { var, .. }
            | LetValueView::Uproj { var, .. }
            | LetValueView::Sproj { var, .. }
            | LetValueView::Reset { var, .. } => self.use_var(var, &|_| true),
            LetValueView::Box { fvar_id, .. } | LetValueView::Unbox { fvar_id } => {
                self.use_var(fvar_id, &|_| true)
            }
            LetValueView::Ctor { args, .. }
            | LetValueView::Fap { args, .. }
            | LetValueView::Pap { args, .. } => self.use_args(args),
            LetValueView::Fvar { fvar_id, args } => {
                self.use_var(fvar_id, &|_| true);
                self.use_args(args);
            }
            LetValueView::Reuse { var, args, .. } => {
                self.use_var(var, &|_| true);
                self.use_args(args);
            }
            LetValueView::Lit { .. } | LetValueView::Erased => {}
            _ => {
                crate::compiler::unreachable_unit(
                    "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.useLetValue",
                    "Lean.Compiler.LCNF.ExplicitRC",
                    382,
                    20,
                );
            }
        }
    }

    /// `bindVar fvarId`.
    fn bind_var(&mut self, f: &FVarId) {
        let live = std::mem::take(&mut self.live);
        self.live = LiveVars {
            vars: live.vars.erase(f),
            borrows: live.borrows.erase(f),
        };
    }

    /// `setRetLiveVars`: no value live after the function's end, the values borrowed by nature and
    /// the borrows derived from them still around.
    fn set_ret_live_vars(&mut self) {
        self.live = self
            .ctx
            .borrowed_values
            // order: the same
            .fold_in_any_order(LiveVars::default(), |mut live, x| {
                live.borrows = live.borrows.insert(x.clone());
                self.add_descendants(x, live, &|_| true)
            });
    }

    /// `addInc fvarId k n`.
    fn add_inc(&self, f: &FVarId, k: Code, n: usize) -> Code {
        if n == 0 {
            return k;
        }
        let info = self.var_info(f);
        Code::inc(
            f.clone(),
            Nat::from_u64(n as u64),
            !info.is_definite_ref,
            info.persistent,
            k,
        )
    }

    /// `addDec fvarId k`.
    fn add_dec(&self, f: &FVarId, k: Code) -> Code {
        let info = self.var_info(f);
        match &info.ctor_info {
            Some(c) => {
                if ctor_is_ref(c) {
                    Code::dec(
                        f.clone(),
                        Nat::small(1),
                        false,
                        info.persistent,
                        LOption::some(c.size().clone()),
                        k,
                    )
                } else {
                    k
                }
            }
            None => Code::dec(
                f.clone(),
                Nat::small(1),
                !info.is_definite_ref,
                info.persistent,
                LOption::none(),
                k,
            ),
        }
    }

    /// `addPrologForAlt altLiveVars k`: the alternative's `dec`s of the values live only in other
    /// alternatives, after its `inc`s of the derived values no longer kept alive by a parent here.
    fn add_prolog_for_alt(&self, alt_live: &LiveVars, k: Code) -> Code {
        let mut incs: Vec<(FVarId, usize)> = Vec::new();
        let mut decs: Vec<(FVarId, usize)> = Vec::new();
        // order: sorted below
        self.live.vars.fold_in_any_order((), |(), f| {
            let info = self.var_info(f);
            if !alt_live.vars.contains(f) {
                if info.is_possible_ref && !self.is_borrowed(f) {
                    decs.push((f.clone(), info.idx));
                }
            } else if self.is_borrowed(f) && !alt_live.borrows.contains(f) {
                incs.push((f.clone(), info.idx));
            }
        });
        // (one that a `case` is on has the number of the next one: they stay as they came)
        let sort = |all: &mut Vec<(FVarId, usize)>| {
            slean_base::sort::qsort(all, |a, b| a.1 < b.1);
            if all.windows(2).any(|w| w[0].1 == w[1].1) {
                lean_obj::numbers::show(all.iter().map(|(v, _)| v.as_obj()));
            }
        };
        sort(&mut decs);
        let mut k = k;
        for (v, _) in &decs {
            k = self.add_dec(v, k);
        }
        sort(&mut incs);
        for (v, _) in &incs {
            k = self.add_inc(v, k, 1);
        }
        k
    }

    /// `addIncBeforeAux args consumeParamPred k`.
    fn add_inc_before_aux(
        &self,
        args: &LArray<Arg>,
        consume: &dyn Fn(usize) -> bool,
        k: Code,
    ) -> Code {
        let mut k = k;
        for (i, arg) in args.iter().enumerate() {
            let ArgView::Fvar { fvar_id } = arg.view() else {
                continue;
            };
            let info = self.var_info(fvar_id);
            if !info.is_possible_ref || !is_first_occ_at(args, i) {
                continue;
            }
            let n = get_num_consumptions(fvar_id, args, consume);
            let n = if self.is_live(fvar_id)
                || self.is_borrowed(fvar_id)
                || is_borrow_param_aux(fvar_id, args, consume)
            {
                n
            } else {
                n.saturating_sub(1)
            };
            k = self.add_inc(fvar_id, k, n);
        }
        k
    }

    /// `addIncBefore args ps k`.
    fn add_inc_before(&self, args: &LArray<Arg>, ps: &LArray<Param>, k: Code) -> Code {
        self.add_inc_before_aux(args, &|i| !param_borrow_bang(ps, i), k)
    }

    /// `addIncBeforeConsumeAll args k`.
    fn add_inc_before_consume_all(&self, args: &LArray<Arg>, k: Code) -> Code {
        self.add_inc_before_aux(args, &|_| true, k)
    }

    /// `addDecAfterFullApp args ps k`.
    fn add_dec_after_full_app(&self, args: &LArray<Arg>, ps: &LArray<Param>, k: Code) -> Code {
        let mut k = k;
        for (i, arg) in args.iter().enumerate() {
            let ArgView::Fvar { fvar_id } = arg.view() else {
                continue;
            };
            let info = self.var_info(fvar_id);
            if info.is_possible_ref
                && is_first_occ_at(args, i)
                && is_borrow_param(fvar_id, args, ps)
                && !self.is_live(fvar_id)
                && !self.is_borrowed(fvar_id)
            {
                k = self.add_dec(fvar_id, k);
            }
        }
        k
    }

    /// `addDecIfNeeded fvarId k`.
    fn add_dec_if_needed(&self, f: &FVarId, k: Code) -> Code {
        let info = self.var_info(f);
        if info.is_possible_ref && !self.is_borrowed(f) && !self.is_live(f) {
            self.add_dec(f, k)
        } else {
            k
        }
    }

    /// `addDecForDeadParams ps k`.
    fn add_dec_for_dead_params(&mut self, ps: &LArray<Param>, k: Code) -> Code {
        let mut k = k;
        for p in ps.iter() {
            k = self.add_dec_if_needed(p.fvar_id(), k);
            self.bind_var(p.fvar_id());
        }
        k
    }

    /// `withParams ps`'s context change; `restore` the returned mark to leave it.
    fn enter_params(&mut self, ps: &LArray<Param>) -> usize {
        let mark = self.ctx.mark();
        for p in ps.iter() {
            let info = VarInfo {
                is_possible_ref: expr_is_possible_ref(p.r#type()),
                is_definite_ref: expr_is_definite_ref(p.r#type()),
                persistent: false,
                idx: self.ctx.idx,
                ctor_info: None,
            };
            self.ctx.set_var(p.fvar_id().clone(), info);
            self.ctx.set_idx(self.ctx.idx + 1);
        }
        mark
    }

    /// `withLetDecl decl`'s context change.
    fn enter_let(&mut self, decl: &LetDecl) -> usize {
        let mark = self.ctx.mark();
        let ctor_info = match decl.value().view() {
            LetValueView::Ctor { i, .. } => Some(i.clone()),
            _ => None,
        };
        let info = VarInfo {
            is_possible_ref: expr_is_possible_ref(decl.r#type()),
            is_definite_ref: expr_is_definite_ref(decl.r#type()),
            persistent: let_value_is_persistent(decl.value()),
            idx: self.ctx.idx,
            ctor_info,
        };
        self.ctx.set_var(decl.fvar_id().clone(), info);
        self.ctx.set_idx(self.ctx.idx + 1);
        mark
    }

    /// `withCtorAlt discr c`'s context change.
    fn enter_ctor_alt(&mut self, discr: &FVarId, c: &CtorInfo) -> usize {
        let mark = self.ctx.mark();
        if let Some(info) = self.ctx.var_map.get(discr).cloned() {
            let is_ref = ctor_is_ref(c);
            let info = VarInfo {
                is_possible_ref: is_ref,
                is_definite_ref: is_ref,
                idx: self.ctx.idx + 1,
                ctor_info: Some(c.clone()),
                ..info
            };
            self.ctx.set_var(discr.clone(), info);
        }
        self.ctx.set_idx(self.ctx.idx + 1);
        mark
    }

    /// `LetDecl.explicitRc code decl k`.
    fn let_decl(&mut self, code: &Code, decl: &LetDecl, k: Code) -> Res<Code> {
        // `decl.fvarId` may be unused in `k`; the `let` stays (its value may have effects).
        let k = self.add_dec_if_needed(decl.fvar_id(), k);
        let k = match decl.value().view() {
            LetValueView::Ctor { args, .. }
            | LetValueView::Reuse { args, .. }
            | LetValueView::Pap { args, .. } => {
                self.add_inc_before_consume_all(args, code_update_let(code, decl.clone(), k))
            }
            LetValueView::Oproj { var, .. } => {
                let k = self.add_dec_if_needed(var, k);
                let k = if self.is_borrowed(decl.fvar_id()) {
                    k
                } else {
                    self.add_inc(decl.fvar_id(), k, 1)
                };
                code_update_let(code, decl.clone(), k)
            }
            LetValueView::Uproj { var, .. } | LetValueView::Sproj { var, .. } => {
                let k = self.add_dec_if_needed(var, k);
                code_update_let(code, decl.clone(), k)
            }
            LetValueView::Unbox { fvar_id } => {
                let k = self.add_dec_if_needed(fvar_id, k);
                code_update_let(code, decl.clone(), k)
            }
            LetValueView::Fap { r#fn, args } => {
                let ps = match crate::compiler::lcnf::phase_ext::get_impure_signature(
                    self.m.inner_mut(),
                    r#fn.clone(),
                )?
                .get()
                {
                    Some(sig) => sig.params().clone(),
                    None => crate::compiler_ir::option_get_bang_none(LArray::from_vec(Vec::new())),
                };
                let k = self.add_dec_after_full_app(args, &ps, k);
                let borrowed = self.is_borrowed(decl.fvar_id());
                let value = if borrowed && r#fn == ARRAY_GET_INTERNAL.get() {
                    LetValue::fap(ARRAY_GET_INTERNAL_BORROWED.get().clone(), args.clone())
                } else if borrowed && r#fn == ARRAY_GET_BANG_INTERNAL.get() {
                    LetValue::fap(ARRAY_GET_BANG_INTERNAL_BORROWED.get().clone(), args.clone())
                } else if borrowed && r#fn == ARRAY_UGET.get() {
                    LetValue::fap(ARRAY_UGET_BORROWED.get().clone(), args.clone())
                } else {
                    decl.value().clone()
                };
                let decl = let_decl_update(self.m, decl, decl.r#type().clone(), value);
                let k = code_update_let(code, decl, k);
                self.add_inc_before(args, &ps, k)
            }
            LetValueView::Fvar { fvar_id, args } => {
                let all_args = args.clone().push(Arg::fvar(fvar_id.clone()));
                self.add_inc_before_consume_all(&all_args, code_update_let(code, decl.clone(), k))
            }
            LetValueView::Lit { .. }
            | LetValueView::Box { .. }
            | LetValueView::Reset { .. }
            | LetValueView::Erased => code_update_let(code, decl.clone(), k),
            _ => {
                crate::compiler::unreachable_unit(
                    "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.LetDecl.explicitRc",
                    "Lean.Compiler.LCNF.ExplicitRC",
                    602,
                    22,
                );
                default_impure_code()
            }
        };
        self.use_let_value(decl.value());
        self.bind_var(decl.fvar_id());
        Ok(k)
    }

    /// `Code.explicitRc code`.
    fn code(&mut self, code: &Code) -> Res<Code> {
        match code.view() {
            CodeView::Let { decl, k } => {
                let mark = self.enter_let(decl);
                let r = self.code(k).and_then(|k| self.let_decl(code, decl, k));
                self.ctx.restore(mark);
                r
            }
            CodeView::Jp { decl, k } => {
                let mark = self.enter_params(decl.params());
                let saved = std::mem::take(&mut self.live);
                let r = self.code(decl.value()).map(|value| {
                    let value = self.add_dec_for_dead_params(decl.params(), value);
                    fun_decl_update(
                        self.m,
                        decl,
                        decl.r#type().clone(),
                        decl.params().clone(),
                        value,
                    )
                });
                let jp_live = std::mem::replace(&mut self.live, saved);
                self.ctx.restore(mark);
                let decl = r?;
                let mark = self.ctx.mark();
                let old = self.ctx.jp_live.insert(decl.fvar_id().clone(), jp_live);
                self.ctx
                    .undo
                    .push(Undo::JpLive(decl.fvar_id().clone(), old));
                let r = self.code(k);
                self.ctx.restore(mark);
                Ok(code_update_jp(code, decl, r?))
            }
            CodeView::Cases { cases } => {
                let cv = cases.view();
                let discr = cv.discr.clone();
                let mut visited: Vec<(Alt, LiveVars)> = Vec::with_capacity(cv.alts.len());
                for alt in cv.alts.iter() {
                    let saved = std::mem::take(&mut self.live);
                    let r = match alt.view() {
                        AltView::CtorAlt { info, code: k } => {
                            let mark = self.enter_ctor_alt(&discr, info);
                            let r = self.code(k).map(|k| alt_update_code(alt, k));
                            self.ctx.restore(mark);
                            r
                        }
                        _ => self.code(alt_code(alt)).map(|k| alt_update_code(alt, k)),
                    };
                    let collected = std::mem::replace(&mut self.live, saved);
                    visited.push((r?, collected));
                }
                let case_live = visited.iter().fold(LiveVars::default(), |acc, (_, l)| {
                    live_union(acc, l.clone())
                });
                self.live = case_live;
                self.use_var(&discr, &|_| true);
                let mut alts = Vec::with_capacity(visited.len());
                for (alt, alt_live) in &visited {
                    let k = alt_code(alt).clone();
                    let alt = match alt.view() {
                        AltView::CtorAlt { info, .. } => {
                            let mark = self.enter_ctor_alt(&discr, info);
                            let k = self.add_prolog_for_alt(alt_live, k);
                            self.ctx.restore(mark);
                            alt_update_code(alt, k)
                        }
                        _ => {
                            let k = self.add_prolog_for_alt(alt_live, k);
                            alt_update_code(alt, k)
                        }
                    };
                    alts.push(alt);
                }
                Ok(code_update_alts(code, LArray::from_vec(alts)))
            }
            CodeView::Jmp { fvar_id, args } => {
                let jp_live = match self.ctx.jp_live.get(fvar_id) {
                    Some(l) => l.clone(),
                    // `jpLiveVarMap : FVarIdMap LiveVars`, a tree map.
                    None => crate::compiler_ir::tree_map_get_bang_missing(LiveVars::default()),
                };
                // When jumping to a jp we must ensure all the values it might want to use are
                // still alive.
                self.live = jp_live;
                let pu = crate::compiler::lcnf::compiler_m::get_purity(self.m);
                let ps = match find_fun_decl(self.m, pu, fvar_id) {
                    Some(d) => d.params().clone(),
                    None => crate::compiler_ir::option_get_bang_none(LArray::from_vec(Vec::new())),
                };
                let code = self.add_inc_before(args, &ps, code.clone());
                self.use_args(args);
                Ok(code)
            }
            CodeView::Return { fvar_id } => {
                self.set_ret_live_vars();
                let info = self.var_info(fvar_id);
                self.use_var(fvar_id, &|_| true);
                if info.is_possible_ref && self.is_borrowed(fvar_id) {
                    Ok(self.add_inc(fvar_id, code.clone(), 1))
                } else {
                    Ok(code.clone())
                }
            }
            CodeView::Uset { fvar_id, k, .. } | CodeView::Sset { fvar_id, k, .. } => {
                let k = self.code(k)?;
                // Only the variables that are references at run time are tracked.
                self.use_var(fvar_id, &|_| true);
                Ok(code_update_cont(code, k))
            }
            CodeView::Unreach { .. } => {
                self.set_ret_live_vars();
                Ok(code.clone())
            }
            _ => {
                crate::compiler::unreachable_unit(
                    "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.Code.explicitRc",
                    "Lean.Compiler.LCNF.ExplicitRC",
                    678,
                    59,
                );
                Ok(default_impure_code())
            }
        }
    }
}

/// `Code .impure`'s `default`.
pub(crate) fn default_impure_code() -> Code {
    crate::compiler::lcnf::basic_ports::entries::default_code(
        lean_types::lean::compiler::lcnf::basic::Purity::Impure,
    )
}

/// `Decl.explicitRc decl` (private).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.Decl.explicitRc",
    boxed
)]
pub fn decl_explicit_rc(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let value = match decl.value().view() {
        DeclValueView::Code { code } => {
            let sig = decl.to_signature();
            let (derived, borrowed_values) = collect_derived_val_info(m, sig.params(), code)?;
            let mut rc = Rc {
                m,
                ctx: Ctx {
                    borrowed_values,
                    derived,
                    var_map: HashMap::default(),
                    jp_live: HashMap::default(),
                    idx: 0,
                    undo: Vec::new(),
                },
                live: LiveVars::default(),
            };
            let mark = rc.enter_params(sig.params());
            let r = rc
                .code(code)
                .map(|code| rc.add_dec_for_dead_params(sig.params(), code));
            rc.ctx.restore(mark);
            DeclValue::code(r?)
        }
        _ => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

lean_obj::import! {
    /// `Decl.explicitRc` as a closure over its exported entry.
    pap fn decl_explicit_rc_closure() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___boxed" / 6;
}

/// `explicitRc : Pass`: `Pass.mkPerDeclaration `explicitRc .impure Decl.explicitRc`, built once.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.explicitRc",
    module = "Lean.Compiler.LCNF.ExplicitRC"
)]
pub fn explicit_rc_pass() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    static V: lean_obj::LeanLazy<lean_types::lean::compiler::lcnf::pass_manager::Pass> =
        lean_obj::LeanLazy::new(|| {
            crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
                EXPLICIT_RC.get().clone(),
                lean_types::lean::compiler::lcnf::compiler_m::Phase::Impure,
                decl_explicit_rc_closure().into_obj(),
                Nat::small(0),
            )
        });
    V.get().clone()
}

/// `builtin_initialize registerTraceClass `Compiler.explicitRc (inherited := true)`: its
/// `initFn` (startup code, compiler-ir's; the module's port is kernel's).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ExplicitRC.3791338971._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::trace::register_trace_classes(
        &[(name!("Compiler.explicitRc"), true)],
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Compiler", "LCNF", "ExplicitRC"],
            &["Lean", "Compiler", "LCNF", "initFn"],
            3791338971,
            2,
        ),
    )
}
