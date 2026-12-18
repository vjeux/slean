//! Port of Lean v4.37.0's `src/Lean/Meta/Match/DiteTree.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0; author Leonardo de Moura): `splitDiteTree`, which proves the equations
//! of `match` expressions with value patterns. The match compiler generates a tree of tests
//! `dite (x = v) (Eq.ndrec_symm m) e`; the goal `tree = rhs` of an alternative with overlapping
//! patterns has one hypothesis `... → False` per previous alternative. The traversal keeps the
//! hypothesis `h : x = v` of each test that succeeded (replacing `x` with `v` only in `rhs`),
//! indexes the hypotheses `... → False` by the tests `x = v` in them, and at each test tries only
//! the hypotheses whose tests have all succeeded. At a leaf that is not a test it substitutes the
//! kept equalities and returns the goal.
//!
//! The tests, the index, its nodes and the kept equalities are private to the module: they are
//! Rust values here (the index's edges keyed by Lean's own `BEq`/`Hashable` of `FVarId × Expr`).
//! The module's compiled entries are `splitDiteTree` and the derived `Inhabited Node` instance
//! its initializer computes.

use crate::m;
use crate::meta::basic::{LocalDeclExt as _, MetaM, MetaOps as _, TransparencyMode};
use crate::meta::expr_match::safe::{app_args, spine_ref};
use crate::meta_match::util::*;
use lean_obj::{LArray, Nat};
use lean_types::Prod;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, MVarId};
use lean_types::prelude::*;
use slean_leanobj::fx::FxHashMap;

crate::meta_match_name! {
    DITE = "dite",
    EQ = "Eq",
    EQ_NDREC_SYMM = "Eq.ndrec_symm",
    DITE_NDREC_SYMM_EQ = "dite_ndrec_symm_eq",
    FLOAT = "Float",
    FLOAT32 = "Float32",
    X = "x",
    H = "h",
}

/// `Test`: the test `x = v`, `v` in normal form, so that two tests on the same variable denote
/// the same test iff they are structurally equal (`mkTest`).
type Test = (FVarId, Expr);

/// `isValue v`: `v` can be used in a test, it does not depend on the context.
fn is_value(v: &Expr) -> bool {
    use crate::data::vocab::expr::{has_fvar, has_loose_bvars, has_mvar};
    !has_fvar(v) && !has_loose_bvars(v) && !has_mvar(v)
}

/// `mkTest x v`: the test `x = v`, `v` normalized because the same value can be written in
/// different ways (`(7 : Fin 3)` and `(1 : Fin 3)`, or the `Float` literals `5` and `5.0`): with
/// `normMatchValue` when `x`'s type is `Float` or `Float32`, with `normLitValue` otherwise.
fn mk_test(m: &mut MetaM<'_>, x: &FVarId, v: &Expr) -> R<Test> {
    let ty = m.with_transparency(TransparencyMode::Implicit, |m| {
        let ty = get_fvar_type(m, x)?;
        whnf(m, &ty)
    })?;
    let v = if is_const_of(&ty, FLOAT.get()) || is_const_of(&ty, FLOAT32.get()) {
        crate::meta_match::match_::value::norm_match_value(m, v)?
    } else {
        crate::meta::lit_values::norm_lit_value(m, v)?
    };
    Ok((x.clone(), v))
}

/// `Node`: a node of the [`Index`].
#[derive(Default)]
struct Node {
    /// The hypotheses whose tests are exactly the ones on the path from the root to this node
    /// (only the equalities between a variable and a value are tests, so several hypotheses can
    /// share them); `closeUsing` tries each of them.
    hyps: Vec<FVarId>,
    /// The edges leaving this node: a test, and the position of its target in `Index.nodes`.
    children: FxHashMap<Test, usize>,
}

/// `Index`: a trie with a single root over the hypotheses of the form `... → False`. Each edge is
/// a test `x = v`, and each hypothesis is stored at the node its tests reach, sorted by the fixed
/// order `var_pos` on the variables. Given the tests that succeeded on the path from the tree's
/// root to the current position, it retrieves the hypotheses whose tests have all succeeded.
struct Index {
    /// The variables tested in the tree and their positions in a fixed order, used only to sort
    /// tests: a hypothesis's tests when it is inserted, the tests that succeeded on retrieval.
    var_pos: FxHashMap<FVarId, usize>,
    /// The nodes of the trie; the root is at position `0`.
    nodes: Vec<Node>,
}

/// `collectVars tree`: the variables tested in `tree`, each at the position of its first test in
/// `tree.forEach`'s order. That order is a pre-order (a binder's domain before its body, an
/// application's function before its argument); `visit` records a variable the first time only,
/// so the subterms the traversal skips as already visited (Lean's cache compares them up to
/// `Expr.eqv`, the traversal here by pointer) record nothing new, and the positions are Lean's.
fn collect_vars(tree: &Expr) -> FxHashMap<FVarId, usize> {
    let mut var_pos = FxHashMap::default();
    slean_leanobj::for_each::ForEach::<_, true>::new(|e: &Expr| {
        collect_vars_visit(&mut var_pos, e);
        true
    })
    .apply(tree);
    var_pos
}

/// `collectVars.visit e`: the variable of a test `dite (x = v) …`, `v` a value, numbered if new.
fn collect_vars_visit(var_pos: &mut FxHashMap<FVarId, usize>, e: &Expr) {
    let Some(dite) = app_args(e, DITE.get(), 5) else {
        return;
    };
    let Some(eq) = app_args(&dite[1], EQ.get(), 3) else {
        return;
    };
    let ExprView::Fvar { fvar_id } = eq[1].view() else {
        return;
    };
    if is_value(&eq[2]) {
        let n = var_pos.len();
        var_pos.entry(fvar_id.clone()).or_insert(n);
    }
}

/// `e.eq?`: the type, left-hand side and right-hand side of an `Eq` application.
fn eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    crate::data::util::recognizers::eq_q(e)
        .get()
        .map(|p: &Prod<Expr, Prod<Expr, Expr>>| {
            (
                p.fst().clone(),
                p.snd().fst().clone(),
                p.snd().snd().clone(),
            )
        })
}

/// `collectTests varPos type`: the tests `x = v` in the hypothesis type `type`, `x` a variable of
/// `varPos`; the tests of `∀ ys, some (x, y) = some ("a", ys) → z = 0 → False` are `x = "a"` and
/// `z = 0`. (`go`'s tail recursion over the binders is this loop.)
fn collect_tests(m: &mut MetaM<'_>, var_pos: &FxHashMap<FVarId, usize>, ty: &Expr) -> R<Vec<Test>> {
    let mut tests = Vec::new();
    let mut ty = ty;
    while let ExprView::ForallE {
        binder_type: d,
        body: b,
        ..
    } = ty.view()
    {
        if let Some((_, lhs, rhs)) = eq_q(d)
            && !slean_leanobj::loose_bvars::has_loose_bvar_at(b, &Nat::small(0))
        {
            collect_tests_visit(m, var_pos, &lhs, &rhs, &mut tests)?;
        }
        ty = b;
    }
    Ok(tests)
}

/// `collectTests.visit lhs rhs tests`: a test when `lhs` is a variable of `varPos` and `rhs` a
/// value; through applications of the same constant to as many arguments, the arguments' tests.
fn collect_tests_visit(
    m: &mut MetaM<'_>,
    var_pos: &FxHashMap<FVarId, usize>,
    lhs: &Expr,
    rhs: &Expr,
    tests: &mut Vec<Test>,
) -> R<()> {
    if let ExprView::Fvar { fvar_id } = lhs.view() {
        if var_pos.contains_key(fvar_id) && is_value(rhs) {
            tests.push(mk_test(m, fvar_id, rhs)?);
        }
        return Ok(());
    }
    let ExprView::Const {
        decl_name: decl_name1,
        ..
    } = get_app_fn(lhs).view()
    else {
        return Ok(());
    };
    let ExprView::Const {
        decl_name: decl_name2,
        ..
    } = get_app_fn(rhs).view()
    else {
        return Ok(());
    };
    if !(decl_name1 == decl_name2 && get_app_num_args(lhs) == get_app_num_args(rhs)) {
        return Ok(());
    }
    for (lhs_arg, rhs_arg) in get_app_args(lhs).iter().zip(get_app_args(rhs).iter()) {
        collect_tests_visit(m, var_pos, lhs_arg, rhs_arg, tests)?;
    }
    Ok(())
}

impl Index {
    /// `Index.sort index tests`: `tests` sorted by `varPos` with Lean's `Array.qsort` (not stable:
    /// tests on the same variable end where Lean's puts them). Every variable of `tests` is in
    /// `varPos`: `collectTests` makes tests only on those, and `retrieve` filters the others out.
    fn sort(&self, tests: &mut [Test]) {
        crate::data::util::misc::lean_qsort(tests, &mut |(x1, _): &Test, (x2, _): &Test| {
            self.var_pos[x1] < self.var_pos[x2]
        });
    }

    /// `Index.insert index fvarId tests`: the path of the sorted `tests` from the root, the
    /// missing nodes created, and `fvarId` stored at its last node.
    fn insert(&mut self, fvar_id: FVarId, mut tests: Vec<Test>) {
        self.sort(&mut tests);
        let mut i = 0;
        for test in tests {
            if let Some(&j) = self.nodes[i].children.get(&test) {
                i = j;
            } else {
                let j = self.nodes.len();
                self.nodes[i].children.insert(test, j);
                self.nodes.push(Node::default());
                i = j;
            }
        }
        self.nodes[i].hyps.push(fvar_id);
    }

    /// `Index.retrieve index kept test`: the hypotheses whose tests are all in `kept` and include
    /// `test`, the last test that succeeded (the other ones have been tried already). The tests of
    /// `kept` are followed from the root in `varPos` order; `active` holds the nodes reached by a
    /// subset of the tests visited so far, and whether `test` is on the path to each.
    fn retrieve(&self, kept: &[KeptEq], test: &Test) -> Vec<FVarId> {
        let mut tests: Vec<Test> = kept
            .iter()
            .filter(|k| self.var_pos.contains_key(&k.test.0))
            .map(|k| k.test.clone())
            .collect();
        self.sort(&mut tests);
        let mut active: Vec<(usize, bool)> = vec![(0, false)];
        for test2 in &tests {
            let is_test = test2 == test;
            // `for (i, hasTest) in active`: the array as this test found it, not the nodes it adds.
            for k in 0..active.len() {
                let (i, has_test) = active[k];
                if let Some(&j) = self.nodes[i].children.get(test2) {
                    active.push((j, has_test || is_test));
                }
            }
        }
        let mut hyps = Vec::new();
        for &(i, has_test) in &active {
            if has_test {
                hyps.extend(self.nodes[i].hyps.iter().cloned());
            }
        }
        hyps
    }
}

/// `mkIndex tree`: the index of the local context's hypotheses of the form `... → False` over the
/// variables tested in `tree`.
fn mk_index(m: &mut MetaM<'_>, tree: &Expr) -> R<Index> {
    let mut index = Index {
        var_pos: collect_vars(tree),
        nodes: vec![Node::default()],
    };
    for local_decl in lctx_decls(m.lctx()) {
        if !local_decl.is_implementation_detail() {
            let ty = instantiate_mvars(m, local_decl.type_().clone());
            if crate::simp::rewrite::is_eqn_thm_hypothesis(&ty) {
                let tests = collect_tests(m, &index.var_pos, &ty)?;
                if !tests.is_empty() {
                    index.insert(local_decl.fvar_id().clone(), tests);
                }
            }
        }
    }
    Ok(index)
}

/// `KeptEq`: an equality `h : x = v` kept in the local context after a test.
#[derive(Clone)]
struct KeptEq {
    test: Test,
    /// The value in the type of `h`, not necessarily in normal form.
    v: Expr,
    h: FVarId,
}

/// `closeUsing mvarId kept hyp`: closes `mvarId` with the hypothesis `hyp : ... → False`, its type
/// rewritten with the kept equalities, when `mkGenDiseqFalseProof?` proves `False` from it.
fn close_using(m: &mut MetaM<'_>, mvar_id: &MVarId, kept: &[KeptEq], hyp: &FVarId) -> R<bool> {
    m.with_mvar_context(mvar_id, |m| {
        let mut proof = mk_fvar(hyp);
        let ty = get_fvar_type(m, hyp)?;
        let mut ty = instantiate_mvars(m, ty);
        for KeptEq { test: (x, _), v, h } in kept {
            if crate::data::vocab::expr2::contains_fvar(&ty, x) {
                let x_type = get_fvar_type(m, x)?;
                let x = mk_fvar(x);
                let body =
                    slean_leanobj::abstract_::abstract_core(&ty, 1, std::slice::from_ref(&x));
                let motive = crate::data::vocab::expr::mk_lambda(
                    X.get().clone(),
                    BinderInfo::Default,
                    x_type,
                    body,
                );
                proof = crate::meta::app_builder::mk_eq_nd_rec(m, motive, proof, mk_fvar(h))?;
                ty = crate::data::vocab::expr2::replace_fvar(&ty, x, v);
            }
        }
        let Some(false_proof) =
            crate::tactic::meta::tactic::contradiction::mk_gen_diseq_false_proof_q(m, &proof, &ty)?
        else {
            return Ok(false);
        };
        let target = get_mvar_type(m, mvar_id)?;
        let val = crate::meta::app_builder::mk_false_elim(m, target, false_proof)?;
        assign(m, mvar_id, val);
        Ok(true)
    })
}

/// `Split`: the goal `dite (x = v) (Eq.ndrec_symm m) e = rhs`, split.
struct Split {
    test: Test,
    /// The value `v`.
    v: Expr,
    /// The goal `m = rhs[x := v]`.
    mvar_id_true: MVarId,
    /// The hypothesis `x = v` of `mvar_id_true`.
    h: FVarId,
    /// The goal `e h = rhs`, where `h : ¬ x = v`.
    mvar_id_false: MVarId,
}

/// `#[mkBVar 0]`.
fn bvar0() -> LArray<Expr> {
    LArray::from_vec(vec![Expr::bvar(Nat::small(0))])
}

/// `split? mvarId`: the goal `dite (x = v) (Eq.ndrec_symm m) e = rhs` split with
/// `dite_ndrec_symm_eq`; `none` when the goal does not have this form, or `x` cannot be replaced
/// with `v` in `rhs` without rewriting the hypotheses (e.g., `rhs` contains a variable whose type
/// depends on `x`).
fn split_q(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<Option<Split>> {
    m.with_mvar_context(mvar_id, |m| {
        let target = get_mvar_type(m, mvar_id)?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            return Ok(None);
        };
        // `let_expr dite@dite β c inst t e := lhs`
        let (dite, dite_args) = spine_ref(&lhs);
        if dite_args.len() != 5 || !is_const_of(dite, DITE.get()) {
            return Ok(None);
        }
        let v1 = const_levels(dite);
        let [beta, c, inst, t, e] = [0, 1, 2, 3, 4].map(|i| dite_args[i].clone());
        // `let_expr Eq@Eq α x v := c`
        let (eq, eq_args) = spine_ref(&c);
        if eq_args.len() != 3 || !is_const_of(eq, EQ.get()) {
            return Ok(None);
        }
        let eq_levels = const_levels(eq);
        let [alpha, x, v] = [0, 1, 2].map(|i| eq_args[i].clone());
        let ExprView::Fvar { fvar_id } = x.view() else {
            return Ok(None);
        };
        let fvar_id = fvar_id.clone();
        if !is_value(&v) {
            return Ok(None);
        }
        let Some(ndrec) = app_args(&t, EQ_NDREC_SYMM.get(), 5) else {
            return Ok(None);
        };
        let [_, v2, motive, mm, x2] = [0, 1, 2, 3, 4].map(|i| ndrec[i].clone());
        if !(v2 == v && x2 == x) {
            return Ok(None);
        }
        let r = crate::data::vocab::expr::mk_lambda(
            X.get().clone(),
            BinderInfo::Default,
            alpha.clone(),
            slean_leanobj::abstract_::abstract_core(&rhs, 1, std::slice::from_ref(&x)),
        );
        if !crate::meta::check::is_type_correct(m, &r)? {
            return Ok(None);
        }
        let r_type = crate::data::vocab::expr::mk_forall(
            X.get().clone(),
            BinderInfo::Default,
            alpha.clone(),
            crate::data::vocab::expr2::beta(motive.clone(), bvar0()),
        );
        let r_inferred = infer_type(m, &r)?;
        if !is_def_eq(m, &r_inferred, &r_type)? {
            return Ok(None);
        }
        // `mkGoal lhs rhs type`
        let mk_goal = |lhs: Expr, rhs: Expr, ty: Expr| {
            mk_app_n(mk_const(EQ.get().clone(), v1.clone()), &[ty, lhs, rhs])
        };
        let tag = get_tag(m, mvar_id)?;
        let goal_true = mk_goal(
            mm.clone(),
            crate::data::vocab::expr2::replace_fvar(&rhs, x.clone(), &v),
            crate::data::vocab::expr2::beta(motive.clone(), LArray::from_vec(vec![v.clone()])),
        );
        let type_true = mk_arrow(m, c.clone(), goal_true)?;
        let mvar_true = mk_fresh_expr_synthetic_opaque_mvar(m, type_true, tag.clone())?;
        // `mkForallFVars` is not used here: it would traverse the remaining tree.
        let type_false = crate::data::vocab::expr::mk_forall(
            H.get().clone(),
            BinderInfo::Default,
            crate::data::vocab::expr3::mk_not(c),
            mk_goal(
                crate::data::vocab::expr2::beta(e.clone(), bvar0()),
                rhs,
                beta,
            ),
        );
        let mvar_false = mk_fresh_expr_synthetic_opaque_mvar(m, type_false, tag)?;
        let mut levels = vec_of(&eq_levels);
        levels.extend(vec_of(&v1));
        assign(
            m,
            mvar_id,
            mk_app_n(
                mk_const(DITE_NDREC_SYMM_EQ.get().clone(), list(levels)),
                &[
                    alpha,
                    v.clone(),
                    x,
                    inst,
                    motive,
                    mm,
                    e,
                    r,
                    mvar_true.clone(),
                    mvar_false.clone(),
                ],
            ),
        );
        let (h, mvar_id_true) =
            crate::meta::meta_tactic::intro::intro1(m, &mvar_id_of(&mvar_true))?;
        let (_, mvar_id_false) =
            crate::meta::meta_tactic::intro::intro1(m, &mvar_id_of(&mvar_false))?;
        let test = mk_test(m, &fvar_id, &v)?;
        Ok(Some(Split {
            test,
            v,
            mvar_id_true,
            h,
            mvar_id_false,
        }))
    })
}

/// `substKept mvarId kept`: the kept equalities substituted in `mvarId`.
fn subst_kept(m: &mut MetaM<'_>, mvar_id: MVarId, kept: &[KeptEq]) -> R<MVarId> {
    let mut mvar_id = mvar_id;
    let mut fvar_subst = subst_empty();
    for KeptEq { h, .. } in kept {
        let h = fvar_id_of(&subst_get(&fvar_subst, h));
        (fvar_subst, mvar_id) = crate::meta::meta_tactic::subst::subst_core(
            m, &mvar_id, &h, false, fvar_subst, true, false,
        )?;
    }
    Ok(mvar_id)
}

/// `visit index mvarId kept`: the traversal of the tree in the goal `mvarId : tree = rhs`, `kept`
/// the equalities of the tests that succeeded; the goals it does not close are pushed on `goals`
/// (`M`'s state). The `else` branch of a test, `visitSplit`'s last call, is a tail call: it is
/// this loop's next round, so a chain of tests (one per alternative) takes no native stack.
fn visit(
    m: &mut MetaM<'_>,
    index: &Index,
    mvar_id: MVarId,
    kept: &[KeptEq],
    goals: &mut Vec<MVarId>,
) -> R<()> {
    let mut mvar_id = mvar_id;
    loop {
        let g = crate::meta::meta_tactic::replace::modify_target_eq_lhs(m, &mvar_id, |m, e| {
            crate::meta::whnf::whnf_core(m, e)
        })?;
        if let Some(s) = split_q(m, &g)? {
            mvar_id = visit_split_true(m, index, s, kept, goals)?;
            continue;
        }
        // `(do mvarId.refl; return true) <|> return false`
        let closed = crate::meta::basic_misc::or_else(
            m,
            |m| crate::meta::meta_tactic::refl::refl(m, &g, true).map(|()| true),
            |_| Ok(false),
        )?;
        if !closed {
            let g = subst_kept(m, g, kept)?;
            goals.push(g);
        }
        return Ok(());
    }
}

/// The `then` branch of `visitSplit index s kept`: closed by a hypothesis the index retrieves for
/// the tests that succeeded, or visited with `s`'s equality kept. Returns the `else` branch's
/// goal, which the caller visits with `kept`.
fn visit_split_true(
    m: &mut MetaM<'_>,
    index: &Index,
    s: Split,
    kept: &[KeptEq],
    goals: &mut Vec<MVarId>,
) -> R<MVarId> {
    let mut kept_true = kept.to_vec();
    kept_true.push(KeptEq {
        test: s.test.clone(),
        v: s.v,
        h: s.h,
    });
    let hyps = index.retrieve(&kept_true, &s.test);
    let mut closed = false;
    for hyp in &hyps {
        if close_using(m, &s.mvar_id_true, &kept_true, hyp)? {
            closed = true;
            break;
        }
    }
    if !closed {
        visit(m, index, s.mvar_id_true, &kept_true, goals)?;
    }
    Ok(s.mvar_id_false)
}

/// `visitSplit index s kept`.
fn visit_split(
    m: &mut MetaM<'_>,
    index: &Index,
    s: Split,
    kept: &[KeptEq],
    goals: &mut Vec<MVarId>,
) -> R<()> {
    let mvar_id_false = visit_split_true(m, index, s, kept, goals)?;
    visit(m, index, mvar_id_false, kept, goals)
}

/// `splitDiteTree mvarId`: given a goal `tree = rhs` where `tree` is a tree of tests
/// `dite (x = v) (Eq.ndrec_symm m) e`, traverses the tree and closes the branches that a
/// hypothesis of the form `... → False` refutes, or whose sides are definitionally equal; the
/// goals of the remaining branches. Throws when the goal does not have this form.
pub fn split_dite_tree(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<Vec<MVarId>> {
    m.with_mvar_context(&mvar_id, |m| {
        let target = get_mvar_type(m, &mvar_id)?;
        let Some((_, tree, _)) = eq_q(&target) else {
            return throw_error(m, m!("equality expected"));
        };
        let Some(s) = split_q(m, &mvar_id)? else {
            return throw_error(m, m!("`dite (x = v) (Eq.ndrec_symm m) e` expected"));
        };
        let index = mk_index(m, &tree)?;
        let mut goals = Vec::new();
        visit_split(m, &index, s, &[], &mut goals)?;
        Ok(goals)
    })
}

/// The export of `splitDiteTree mvarId`.
#[lean_obj::lean_export("Lean.Meta.Match.splitDiteTree", boxed)]
pub fn entry_split_dite_tree(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<LArray<MVarId>> {
    split_dite_tree(m, mvar_id).map(LArray::from_vec)
}

/// This module's computed constants (spec 016): the derived `Inhabited Node` instance (lean-types
/// skips its functions), computed once on first use and kept persistent.
pub mod lean_consts {
    use lean_types::lean::meta::r#match::dite_tree::Node;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Match.DiteTree.instInhabitedNode.default", module = "Lean.Meta.Match.DiteTree")] pub c_l_lean_meta_match_ditetree_instinhabitednode_default "Lean.Meta.Match.DiteTree.instInhabitedNode.default" = {
        lean_obj::Value::into_obj(<Node as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Match.DiteTree.0.Lean.Meta.Match.DiteTree.instInhabitedNode", module = "Lean.Meta.Match.DiteTree")] pub c_l_private_lean_meta_match_ditetree_0_lean_meta_match_ditetree_instinhabitednode "_private.Lean.Meta.Match.DiteTree.0.Lean.Meta.Match.DiteTree.instInhabitedNode" = { c_l_lean_meta_match_ditetree_instinhabitednode_default() } }
}
